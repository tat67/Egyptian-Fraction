# 検算の再現

指定コミットのリポジトリ直下にこのフォルダ内の .py と .patch をコピーして実行する。Python 3.10以降、Poppler、GCCを使用。検算は assert を使うため Python の最適化オプションは無効にする。原版のソースは変更しない。

```bash
set -eu
pdftotext -layout paper/paper.pdf paper.txt
cp validation48/cores48_two_bb.txt .
g++ -O3 -march=native -pthread semiprime48.cpp -o original
patch -o fast.cpp semiprime48.cpp < speed.patch
g++ -O3 -march=native -pthread fast.cpp -o fast
for k in 46 47; do
  ./original 2 --budget "$k" --dump "c$k" > "o$k"
  ./fast 2 --budget "$k" --dump "f$k" > "fo$k"
done
python3 compare.py
python3 audit.py
python3 ordered_stars.py
python3 complete48.py cores48_two_bb.txt 48 2
```

audit.py と ordered_stars.py はこのデータ用の反証チェックであり、新たな解が見つかると停止する。PDF照合は pdftotext の出力書式に依存する。log.patch は任意の表示・終了コード修正。両パッチは git apply でも適用できる。logs は今回の実行記録で、sbench は原版、fbench は改変版の上限46の測定。fclean47 は改変版の上限47単独実行。o46、o47、fo46、fo47 はコア出力時の記録で一部の計算が並行している。
