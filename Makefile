# ABAZITH ENGINE · F E R M I ∞ H A R T · BSD-3-Clause
CC      ?= cc
CFLAGS  ?= -O2 -std=c11 -Wall -Wextra
LDLIBS  := -lncursesw -lm
TARGET  := abazith

.PHONY: all test asan playground clean

all: $(TARGET)

$(TARGET): abazith.c abazith_glyphs.h
	$(CC) $(CFLAGS) -o $@ $< $(LDLIBS)

test: $(TARGET)
	./$(TARGET) selftest

asan:
	$(CC) -O1 -g -std=c11 -Wall -Wextra -fsanitize=address,undefined \
		-fno-omit-frame-pointer -o abazith-asan abazith.c $(LDLIBS)

playground: $(TARGET)
	./$(TARGET) html abazith.html
	@echo "abra abazith.html no navegador"

clean:
	rm -f $(TARGET) abazith-asan abazith.html
