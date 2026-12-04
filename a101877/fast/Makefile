CXX ?= g++
CXXFLAGS ?= -O3 -march=native -fopenmp -pthread

all: ef dumpU

ef: ef.cpp core.h
	$(CXX) $(CXXFLAGS) -o $@ ef.cpp

dumpU: dumpU.cpp core.h
	$(CXX) $(CXXFLAGS) -o $@ dumpU.cpp

clean:
	rm -f ef dumpU
