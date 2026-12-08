CXX      ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -pthread -Wall

all: a006585 a006585_check levels

a006585: a006585.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

# self-checking build: every factorisation, every reduction and every two-term node is verified
# by a second, independent computation (slow)
a006585_check: a006585.cpp
	$(CXX) -O2 -march=native -std=c++17 -pthread -DCHECK -o $@ $<

levels: levels.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

# quick tests (n <= 7, about a minute): see README.md, "Verification"
test: all
	./test.sh

clean:
	rm -f a006585 a006585_check levels

.PHONY: all test clean
