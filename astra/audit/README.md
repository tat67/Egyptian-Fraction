# 半素数エジプト分数の独立監査　手順2

対象は、相異なる素数 p < q の積だけからなる有限集合 T で、要素数が48以下かつ逆数和がちょうど1になるもの。Lean では `Audit/Fixed.lean` の `Audit.Target` で定義している。元の `cpp/solve_gpt.cpp` は変更していない。

## 結論を読む順番

1. **探索の数学的完全性と有限性は証明済み。** `Audit/Search.lean` の `raw_exact`、`targets_finite`、`Audit/Result.lean` の `Exec.exhaustive83`、`Exec.exhaustive79` を参照。Lean の実行用関数の返すリストは重複せず、所属条件は `Target` と同値。参照データも C++ の出力も探索の入力に使わない。
2. **保存した行の正しさは証明済み。** `Output.raw83` と `Output.raw79` は、実行直後の順序のまま整数リテラルにした各643行を検査する。各行は相異なる分母、正確な和、符号付き64ビット内の正の分母、`Cpp.report` による受理を満たす。各リストを集合として見ても重複がなく、`Data.listed` と一致する。`Output.same_rows` は二つのリストが置換であることを、`Output.observed_counts` は47項23件、48項620件を証明した。テキストファイルとリテラルのバイト対応は外部スクリプトでも照合した。
3. **全探索をコンパイルして二通りで完走。** 79と83は異なるしきい値と分割を使った。どちらも重複除去前643行。正規化後は各107238バイト、SHA-256 は `b8fd8eeaa9b7ba16c7404aebc05b24393cd0cbc879428ba49d0244ec4816d24b`。手順1の参照ファイルとバイト一致。分割した純粋関数を所定の順に結合したときの等しさは `Exec.frontier_eq` と `Exec.merged_eq`、しきい値間の置換同値は `Exec.independent` により証明済み。
4. **全解が高々643個という閉命題のカーネル検査は未完了。** 出力行の証明と全探索関数の証明を接続するには、`(Audit.Exec.parallel 83 1).length = 643` が必要。`Exec.at_least` は下界、`Exec.numerical_obligation` と `Output.open_goal` は必要十分条件。実行記録が示す結果を公理にしていない。無条件の最小項数の範囲は `minimum_window` の46以上47以下。全解分類、46項の排除、最小47の完全なカーネル証明は主張しない。
5. **C++ との対応は部分的。** `AUDIT_JA.md` の対応表を参照。C++ の翻訳単位・実行バイナリの形式意味論、全入力依存ガードの通過、コンパイラ、入出力は未検証。今回確認した範囲で両しきい値の結果に不一致はない。

## 保存データの照合とビルド

リポジトリの astra から `audit` に移る。Python 3 の標準ライブラリを使用し、最適化モードは使わない。通常の検査には SciPy は不要。ビルドのキャッシュと実行バイナリは同梱していない。

```sh
sha256sum -c SHA256SUMS
python3 scripts/verify_all.py
```

Lean は `lean-toolchain` に指定した v4.35.0-rc3、mathlib は `lake-manifest.json` に固定した `3cb72cfd416d1b5ec4b930d67648ef036a5df24f`。次のコマンドは依存ソースとキャッシュの取得時だけネットワークを使う。ビルドが完了したら CLI と公理を再検査できる。

```sh
python3 scripts/fetch_pinned.py
lake exe cache get $(cat cache-modules.txt)
python3 scripts/verify_all.py --build
python3 scripts/replay.py smoke
lake env leanchecker-paranoid --fresh --verbose Audit
```

`verify_all.py --build` は `lake build`、5実行ターゲットのビルド、`lake env lean Axioms.lean` を行い、公理を `propext`、`Classical.choice`、`Quot.sound` の部分集合に限定する。`smoke` は3実行ファイルに対してそれぞれ空・非空の2区間を実行する。検査用の標準入力で失敗したカーネル数値実験は `logs/kernel-*.log` に分離し、ビルドや定理の根拠に使わない。

## 全探索を再現する場合

保存記録だけを検査するなら上記で十分。実行から再現するには、ビルド後に別の存在しない作業パスを指定する。引数4は並列ワーカー数の上限。Linux のシンボリックリンクを使い、原簿を別に作成する。再開は同じ展開先から同じ作業パスを指定する。

```sh
python3 -u scripts/replay.py fresh ../fresh-replay 4
# 作業を中断した場合のみ
python3 -u scripts/replay.py resume ../fresh-replay 4
```

実際の計算に使ったワーカーは `Runner.lean`、`PrefixRunner.lean`、`Expanded.lean`。これらの既存の原簿に対して `run` を指定しても、完了済み区間は読み飛ばす。従来の `enumerate 83 1` は生成コードで接続のたびに大きな尾部表が再計算されるため、表を共有する上記の再現方法を推奨する。大きな分割深さはメモリ使用量を増やす。

## 監査記録

- `AUDIT_JA.md` は関数・枝刈り・実測・未解決条件を整理した報告。
- `Axioms.lean`、`logs/axioms.log`、各段階の `*-build.log`、`*-check.log` がビルドと検査の記録。
- `logs/both.sha256`、`logs/both-verification.log`、`logs/cli-rebuild.sha256` は出力・実行形式の照合記録。


## 追加検査の範囲

`AUDIT_JA.md` 第3a節は、新しく証明した星分割のマスク、更新、再帰と探索の対応を扱う。`scripts/replay.py smoke` を3種類の実行入口、各2件で確認した。集計に使用した全域実行は原簿方式での本計算。再現用の `fresh` で全域をもう一度やり直したものではない。再現に際しては保存済みログを書き換えず、新しい作業ディレクトリを使う。

`logs/star271-verified.log` は108ソースの確認、`lake build`、5実行ターゲットのビルド、新たな公理照合271件の記録。`logs/star271-fresh.log` はその版の `leanchecker-paranoid --fresh --verbose Audit` の終了コード0の記録。`logs/verdict-fresh.log` は以前の238件の版の再検査。
