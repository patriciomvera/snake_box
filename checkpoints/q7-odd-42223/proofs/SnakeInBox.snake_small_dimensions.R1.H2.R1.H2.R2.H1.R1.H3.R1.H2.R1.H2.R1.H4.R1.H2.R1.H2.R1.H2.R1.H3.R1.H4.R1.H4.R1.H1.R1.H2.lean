import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert013446
namespace Q7.Orbit013446
open Cert013446
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1798843 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 53332287348821) (lf 3424633) (lf 141839281831940)) (node (lf 7969822190145161576584) (lf 15504023779) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8707709974640019669132) (lf 132507057873125) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 11806492700915523780640) (lf 2105473) (lf 11806492700915523780640) (lf 11806492700915523780640))) (node (node (lf 92919001325701) (lf 119311441666201) (lf 125356405981236) (lf 92919001325701)) (node (lf 6509830169) (lf 1062977070777794724) (lf 6509830169) (lf 6509830169)) (node (lf 103366442524836) (lf 132507192090855) (lf 103366442524836) (lf 103366442524836)) (node (lf 15436792007) (lf 3547567) (lf 15436792007) (lf 15436792007))) (node (node (lf 15944596496403) (lf 14967070931) (lf 2064508) (lf 15944596496403)) (node (lf 99517145063587) (lf 66528037642281) (lf 99517145063587) (lf 99517145063587)) (node (lf 12416524441) (lf 1024053) (lf 12416524441) (lf 12416524441)) (node (lf 14832738501) (lf 3391797) (lf 14832738501) (lf 14832738501))) (node (node (lf 7822230220957683957892) (lf 139103053717709) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15503515811) (lf 136905372803241) (lf 15503515811) (lf 15503515811)) (node (lf 68723570745373) (lf 1153058410315186360) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510599237829) (lf 3195211) (lf 121510599237829) (lf 121510599237829)))) (node (node (node (lf 10872832132) (lf 66526426882073) (lf 3219847) (lf 10872832132)) (node (lf 85837127663781805736280084) (lf 15504007331) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3288703017) (lf 139104127639725) (lf 3288703017) (lf 3288703017)) (node (lf 11953940561512800755716) (lf 8658034801) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 11611119757) (lf 123709622493337) (lf 131954818023496) (lf 11611119757)) (node (lf 11208532131) (lf 9076870068535266394278) (lf 11208532131) (lf 11208532131)) (node (lf 135252279607446) (lf 111225898279995991730552880) (lf 135252279607446) (lf 135252279607446)) (node (lf 99135754527527676485877768) (lf 3162383) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 117108257235091) (lf 53332555816989) (lf 117108257235091) (lf 117108257235091)) (node (lf 125906229436579) (lf 136904835916005) (lf 125906229436579) (lf 125906229436579)) (node (lf 136901614280873) (lf 16712130791) (lf 136901614280873) (lf 136901614280873)) (node (lf 62128917192781) (lf 3440961) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14429642899) (lf 1826911) (lf 14429642899) (lf 14429642899)) (node (lf 89464347826477860678582308) (lf 7449960491) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12684992669) (lf 16980599003) (lf 12684992669) (lf 12684992669)) (node (lf 972894631594852500) (lf 3440993) (lf 972894631594852500) (lf 972894631594852500)))) (node (node (node (lf 11074183301) (lf 53332287234073) (lf 1245208) (lf 11074183301)) (node (lf 8117414157133615890572) (lf 13134568226422339960868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11879686313) (lf 139104396091597) (lf 11879686313) (lf 11879686313)) (node (lf 125908377247941) (lf 141304224751841) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1319049) (lf 136904298930377) (lf 1753174) (lf 1319049)) (node (lf 1351717) (lf 62129454243913) (lf 1351717) (lf 1351717)) (node (lf 31339638497305) (lf 1859795) (lf 31339638497305) (lf 31339638497305)) (node (lf 8560262142083443769540) (lf 3473689) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 99516339658901) (lf 53332555702301) (lf 99516339658901) (lf 99516339658901)) (node (lf 125906229469349) (lf 136904835915977) (lf 125906229469349) (lf 125906229469349)) (node (lf 137451571331226) (lf 2023655) (lf 137451571331226) (lf 137451571331226)) (node (lf 14295916691) (lf 3547567) (lf 14295916691) (lf 14295916691))) (node (node (lf 84628054252200188107210772) (lf 14967062742) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8560118005452542083208) (lf 1941613) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 139100905971885) (lf 2072701) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232641372183) (lf 3391845) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 22541666164741) (lf 119311441764553) (lf 1376296) (lf 22541666164741)) (node (lf 2214846489) (lf 1062977070778040516) (lf 2214846489) (lf 2214846489)) (node (lf 11363464596172608667668) (lf 130307497500845) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 56630687899719) (lf 141303889133792) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1812127763) (lf 8265118743802991411352) (lf 1867876) (lf 1812127763)) (node (lf 55528357437477) (lf 62129454227529) (lf 55528357437477) (lf 55528357437477)) (node (lf 66524279021593) (lf 991317) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925325) (lf 3457321) (lf 1925325) (lf 1925325))) (node (node (lf 99516339626117) (lf 139103053766813) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412526040113556504708) (lf 136904835899593) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 141303956299993) (lf 8389107765) (lf 8389107765)) (node (lf 1744981) (lf 3424585) (lf 1744981) (lf 1744981))) (node (node (lf 119307280507029) (lf 106390194929471083827036192) (lf 119307280507029) (lf 119307280507029)) (node (lf 11611234467) (lf 62129722662957) (lf 11611234467) (lf 11611234467)) (node (lf 1441222253529727024) (lf 1153060609606910172) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 9076798002144061571222) (lf 3457393) (lf 9076798002144061571222) (lf 9076798002144061571222))))) (node (node (node (node (lf 1204357) (lf 53332287348809) (lf 3449251) (lf 1204357)) (node (lf 7969822190145161560200) (lf 15772459235) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7449468967) (lf 139104396091627) (lf 7449468967) (lf 7449468967)) (node (lf 1613893) (lf 70926889525345) (lf 1613893) (lf 1613893))) (node (node (lf 13490135177) (lf 136903762043033) (lf 1474612) (lf 13490135177)) (node (lf 10805813401) (lf 1892455) (lf 10805813401) (lf 10805813401)) (node (lf 103366442524820) (lf 16108085482) (lf 103366442524820) (lf 103366442524820)) (node (lf 1646665) (lf 3178761) (lf 1646665) (lf 1646665))) (node (node (lf 29139004497941) (lf 14698569883) (lf 29139004497941) (lf 29139004497941)) (node (lf 125905424130211) (lf 62129453998121) (lf 125905424130211) (lf 125905424130211)) (node (lf 16711622825) (lf 827477) (lf 16711622825) (lf 16711622825)) (node (lf 15906480325) (lf 3473717) (lf 15906480325) (lf 15906480325))) (node (node (lf 1237015) (lf 139103053717661) (lf 1237015) (lf 1237015)) (node (lf 126455112851618) (lf 136904835670185) (lf 126455112851618) (lf 126455112851618)) (node (lf 12685058221) (lf 1153058410315055288) (lf 12685058221) (lf 12685058221)) (node (lf 121510330671253) (lf 3244363) (lf 121510330671253) (lf 121510330671253)))) (node (node (node (lf 872488965) (lf 53332287332425) (lf 3391869) (lf 872488965)) (node (lf 85837127663781805736230924) (lf 1053968771944571042) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 62125695672361) (lf 139104396091621) (lf 62125695672361) (lf 62125695672361)) (node (lf 11953940565911115702276) (lf 8658034785) (lf 11953940565911115702276) (lf 11953940565911115702276))) (node (node (lf 95118293049477) (lf 136903762026697) (lf 1638472) (lf 95118293049477)) (node (lf 11476967587) (lf 9076843046387410583718) (lf 11476967587) (lf 11476967587)) (node (lf 1515577) (lf 111225898279994892218925104) (lf 1515577) (lf 1515577)) (node (lf 99135754527527676485861384) (lf 3211535) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 99516339626131) (lf 53332555767885) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517413531813) (lf 128108608659657) (lf 99517413531813) (lf 99517413531813)) (node (lf 136901614280857) (lf 16712130775) (lf 136901614280857) (lf 136901614280857)) (node (lf 62128917192777) (lf 3473729) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 117657945956498) (lf 53332690034775) (lf 117657945956498) (lf 117657945956498)) (node (lf 89464347826477860678582280) (lf 1630363545496281130) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16980091053) (lf 2072827) (lf 16980091053) (lf 16980091053)) (node (lf 990909030104334484) (lf 3490145) (lf 990909030104334484) (lf 990909030104334484)))) (node (node (node (lf 13221666949) (lf 66526963769369) (lf 1277980) (lf 13221666949)) (node (lf 6375596059) (lf 130307766132933) (lf 6375596059) (lf 6375596059)) (node (lf 16174686377) (lf 139104396091565) (lf 16174686377) (lf 16174686377)) (node (lf 125908377182341) (lf 141304224686305) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1450121) (lf 136904298930329) (lf 138553498501216) (lf 1450121)) (node (lf 24741763391523) (lf 62129454243881) (lf 24741763391523) (lf 24741763391523)) (node (lf 3825541145) (lf 137455464104146) (lf 3825541145) (lf 3825541145)) (node (lf 8560262138234951729288) (lf 3162395) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 117108525703317) (lf 123709890978005) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517413499013) (lf 136904835915945) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 2023639) (lf 1548349) (lf 1548349)) (node (lf 14698602707) (lf 3178821) (lf 14698602707) (lf 14698602707))) (node (node (lf 84628054252196339615170568) (lf 1843297) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8560118009301034123400) (lf 62129722712109) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 139100905971869) (lf 14020102025498287898684) (lf 139100905971869) (lf 139100905971869)) (node (lf 1540279456911376406) (lf 3359083) (lf 1540279456911376406) (lf 1540279456911376406)))) (node (node (node (lf 40134926082057) (lf 136903762043093) (lf 1409068) (lf 40134926082057)) (node (lf 2214830105) (lf 1062977070778040484) (lf 2214830105) (lf 2214830105)) (node (lf 103916265447589) (lf 139104127393965) (lf 103916265447589) (lf 103916265447589)) (node (lf 127008023060679) (lf 3187075) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10134659219) (lf 6376104027) (lf 1884262) (lf 10134659219)) (node (lf 55528894308389) (lf 62129454227497) (lf 55528894308389) (lf 55528894308389)) (node (lf 12416622761) (lf 991285) (lf 12416622761) (lf 12416622761)) (node (lf 1925339) (lf 3522857) (lf 1925339) (lf 1925339))) (node (node (lf 117108525670533) (lf 139103322218709) (lf 117108525670533) (lf 117108525670533)) (node (lf 1368103) (lf 136904835899561) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 141303956185305) (lf 4094009373) (lf 4094009373)) (node (lf 51132995510293) (lf 3457353) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 119307280507017) (lf 106390194929469984315408416) (lf 119307280507017) (lf 119307280507017)) (node (lf 1417261) (lf 68727060930605) (lf 1417261) (lf 1417261)) (node (lf 1441222253529727008) (lf 1153060609606910140) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 9076770979996205891734) (lf 3482023) (lf 9076770979996205891734) (lf 9076770979996205891734))))) (node (node (node (node (lf 1335429) (lf 66526963769431) (lf 3539321) (lf 1335429)) (node (lf 1270064574955216914) (lf 15369789603) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 62125695688749) (lf 139104127639781) (lf 62125695688749) (lf 62125695688749)) (node (lf 55531042054213) (lf 8658067569) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 110512261243017) (lf 123709622493385) (lf 125357748158536) (lf 110512261243017)) (node (lf 15100813465) (lf 131407143526599) (lf 15100813465) (lf 15100813465)) (node (lf 101167217803412) (lf 1974385) (lf 101167217803412) (lf 101167217803412)) (node (lf 99135754527527676485877828) (lf 3211529) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 46731190542357) (lf 9224371956933029675162) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517413499043) (lf 66527500509225) (lf 99517413499043) (lf 99517413499043)) (node (lf 16711622809) (lf 827445) (lf 16711622809) (lf 16711622809)) (node (lf 15906611405) (lf 3375425) (lf 15906611405) (lf 15906611405))) (node (node (lf 10268893331) (lf 139103053652125) (lf 10268893331) (lf 10268893331)) (node (lf 1384489) (lf 8855486620552901755048) (lf 1384489) (lf 1384489)) (node (lf 12685058205) (lf 1121531562716496056) (lf 12685058205) (lf 12685058205)) (node (lf 990910679573217476) (lf 3391829) (lf 990910679573217476) (lf 990910679573217476)))) (node (node (node (lf 4630683653) (lf 53332287332377) (lf 3416479) (lf 4630683653)) (node (lf 8117414157133615939732) (lf 1876069) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7583703085) (lf 132507057823949) (lf 7583703085) (lf 7583703085)) (node (lf 125907840344261) (lf 8657969249) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 18119770142) (lf 119311307448473) (lf 125358553464916) (lf 18119770142)) (node (lf 15235063971) (lf 9076870068535266164902) (lf 15235063971) (lf 15235063971)) (node (lf 3825639465) (lf 141303419363505) (lf 3825639465) (lf 3825639465)) (node (lf 119310502125705) (lf 3408153) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 117108525670547) (lf 68725987057749) (lf 117108525670547) (lf 117108525670547)) (node (lf 125905692598437) (lf 136905372803303) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548459) (lf 2040055) (lf 1548459) (lf 1548459)) (node (lf 14430150867) (lf 3506497) (lf 14430150867) (lf 14430150867))) (node (node (lf 1253401) (lf 53332690001951) (lf 1253401) (lf 1253401)) (node (lf 89464347826477860678565896) (lf 16040960235) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16980091037) (lf 2056427) (lf 16980091037) (lf 16980091037)) (node (lf 990910679573102740) (lf 3514795) (lf 990910679573102740) (lf 990910679573102740)))) (node (node (node (lf 13221798021) (lf 66526426767385) (lf 109962437656616) (lf 13221798021)) (node (lf 6375596055) (lf 128108474179749) (lf 6375596055) (lf 6375596055)) (node (lf 1482805) (lf 139104127590605) (lf 1482805) (lf 1482805)) (node (lf 954875284611965060) (lf 141303956250849) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 1712265) (lf 136903761928345) (lf 1835104) (lf 1712265)) (node (lf 29140078370853) (lf 66527500754985) (lf 29140078370853) (lf 29140078370853)) (node (lf 8120639529) (lf 1024121) (lf 8120639529) (lf 8120639529)) (node (lf 181426532859980) (lf 3391773) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 99516071190661) (lf 139103053766869) (lf 99516071190661) (lf 99516071190661)) (node (lf 125906229502117) (lf 136905372803301) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 2039929) (lf 4094074925) (lf 4094074925)) (node (lf 14430134419) (lf 3195205) (lf 14430134419) (lf 14430134419))) (node (node (lf 84628054252200188107210760) (lf 106390194929471084095537184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 58827026571307) (lf 59930565189677) (lf 58827026571307) (lf 58827026571307)) (node (lf 139100905906333) (lf 141304224653533) (lf 139100905906333) (lf 139100905906333)) (node (lf 119311441649815) (lf 3408241) (lf 119311441649815) (lf 119311441649815)))) (node (node (node (lf 1188989886728839172) (lf 119311441764505) (lf 116560312827956) (lf 1188989886728839172)) (node (lf 53328528777241) (lf 1044961022799544484) (lf 53328528777241) (lf 53328528777241)) (node (lf 101716973625493) (lf 62129856929839) (lf 101716973625493) (lf 101716973625493)) (node (lf 14362935495) (lf 3227907) (lf 14362935495) (lf 14362935495))) (node (node (lf 14161207443) (lf 6376087579) (lf 1966192) (lf 14161207443)) (node (lf 55528088969221) (lf 66527500738601) (lf 55528088969221) (lf 55528088969221)) (node (lf 12416622745) (lf 1024101) (lf 12416622745) (lf 12416622745)) (node (lf 15705260236) (lf 3162411) (lf 15705260236) (lf 15705260236))) (node (node (lf 117110136348821) (lf 123709890928797) (lf 117110136348821) (lf 117110136348821)) (node (lf 11342766243) (lf 128108474212521) (lf 11342766243) (lf 11342766243)) (node (lf 8389107757) (lf 141303956054201) (lf 8389107757) (lf 8389107757)) (node (lf 12544200349672429617172) (lf 3539273) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 7969822190145161576596) (lf 9445746397716005191888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 90673421238059478307651620) (lf 62129722466349) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1441222253529661472) (lf 1153060609606779068) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 9076798002144061472918) (lf 3539313) (lf 9076798002144061472918) (lf 9076798002144061472918))))) (node (node (node (node (lf 1335443) (lf 48934106505241) (lf 3187075) (lf 1335443)) (node (lf 14698127515) (lf 15772475619) (lf 14698127515) (lf 14698127515)) (node (lf 62125695688745) (lf 130307900350637) (lf 62125695688745) (lf 62125695688745)) (node (lf 11953868503918762827780) (lf 8658067553) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 1207006484530044932) (lf 136904298930389) (lf 126457259802696) (lf 1207006484530044932)) (node (lf 2886000675) (lf 9076870068535266394310) (lf 2886000675) (lf 2886000675)) (node (lf 103366241058964) (lf 111225898279995991999184944) (lf 103366241058964) (lf 103366241058964)) (node (lf 99135754527523827993837576) (lf 3195149) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 99516071190675) (lf 1810525) (lf 99516071190675) (lf 99516071190675)) (node (lf 125905692565667) (lf 132506789404901) (lf 125905692565667) (lf 125905692565667)) (node (lf 101716973658265) (lf 696373) (lf 101716973658265) (lf 101716973658265)) (node (lf 1712209) (lf 3408193) (lf 1712209) (lf 1712209))) (node (node (lf 14429659287) (lf 9298167940976811278492) (lf 14429659287) (lf 14429659287)) (node (lf 89462576903014139050622984) (lf 7449976939) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16980091061) (lf 16980599019) (lf 16980091061) (lf 16980091061)) (node (lf 990910679573217428) (lf 3359063) (lf 990910679573217428) (lf 990910679573217428)))) (node (node (node (lf 4630814725) (lf 48933972287513) (lf 3383707) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 59930162274341) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7583703081) (lf 132507057823917) (lf 7583703081) (lf 7583703081)) (node (lf 125908377215173) (lf 141304224751857) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1319053) (lf 136903762026649) (lf 1736788) (lf 1319053)) (node (lf 1017906985415508131) (lf 1908841) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 3825639449) (lf 2056403) (lf 3825639449) (lf 3825639449)) (node (lf 128106595131529) (lf 3424537) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 117110136283283) (lf 53332555767837) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517145063557) (lf 132506789404841) (lf 99517145063557) (lf 99517145063557)) (node (lf 2056381) (lf 16577781975) (lf 2056381) (lf 2056381)) (node (lf 14698586323) (lf 3522881) (lf 14698586323) (lf 14698586323))) (node (node (lf 84628054144109948558278664) (lf 15034212570) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8560118009301034123428) (lf 16846282987) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 103915996946589) (lf 2056411) (lf 103915996946589) (lf 103915996946589)) (node (lf 1761367) (lf 3539297) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1122313) (lf 123709622509781) (lf 126455112319016) (lf 1122313)) (node (lf 1318945) (lf 130307497435301) (lf 1318945) (lf 1318945)) (node (lf 33538661720085) (lf 139104127590573) (lf 33538661720085) (lf 33538661720085)) (node (lf 1026932878649892996) (lf 141304157569248) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 1712289) (lf 9150593986187843240136) (lf 131956697071716) (lf 1712289)) (node (lf 24741763391493) (lf 57731273269289) (lf 24741763391493) (lf 24741763391493)) (node (lf 8120639513) (lf 991333) (lf 8120639513) (lf 8120639513)) (node (lf 1794253) (lf 3424553) (lf 1794253) (lf 1794253))) (node (node (lf 117110136316053) (lf 121510733455517) (lf 117110136316053) (lf 117110136316053)) (node (lf 125906229436549) (lf 132506789388489) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094074909) (lf 13872528070709319761976) (lf 4094074909) (lf 4094074909)) (node (lf 981902380739747986) (lf 3375433) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 84628054252200188107194376) (lf 106390194929471084095471648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1342130966160039970) (lf 68727060930661) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1441184869865881632) (lf 141304224522429) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076798002144061571270) (lf 3441009) (lf 9076798002144061571270) (lf 9076798002144061571270)))) (node (node (node (lf 11342520453) (lf 136903762043081) (lf 123157382692916) (lf 11342520453)) (node (lf 6509830173) (lf 1062975421309026468) (lf 6509830173) (lf 6509830173)) (node (lf 846777897163456660) (lf 62129856897071) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15436677319) (lf 3482023) (lf 15436677319) (lf 15436677319))) (node (node (lf 1220629) (lf 14967087323) (lf 2031736) (lf 1220629)) (node (lf 55528894341157) (lf 57731139051561) (lf 55528894341157) (lf 55528894341157)) (node (lf 16711622837) (lf 1024085) (lf 16711622837) (lf 16711622837)) (node (lf 5167947789) (lf 3391789) (lf 5167947789) (lf 5167947789))) (node (node (lf 117110136283269) (lf 139103322218653) (lf 117110136283269) (lf 117110136283269)) (node (lf 15503532199) (lf 136905372803273) (lf 15503532199) (lf 15503532199)) (node (lf 33538661785629) (lf 1153058410315186392) (lf 33538661785629) (lf 33538661785629)) (node (lf 117112149942421) (lf 3162443) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7969822186296669536392) (lf 9445746397716005191840) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 90673421238059478307602444) (lf 59930162339885) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1441222253261226016) (lf 1139548160517701820) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1777753) (lf 3252619) (lf 1777753) (lf 1777753))))))
set_option maxRecDepth 65536 in
private def p1798843 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d2221c18f03c9 0x9ea222c24904d6 0x3ca223c1c904a2 0x22167c2cf01be) (w 0xf02224c0c1019e 0xffc1f1444b881a 0x600081b5073a 0x6f21cec40d07c9)) (q (w 0xf3a1f1c25504c2 0x100c1e443a18742 0xd821f2c401079f 0x2b414543ff85c2) (w 0x10060a483608517 0xd8a226c13f06c1 0x11460a2844f845e 0xa6a205c40d0815))) (q (q (w 0x49a229c2d5061e 0x101c1d1445580ba 0xe8e016801d0752 0x12602481d103cd) (w 0xea61e0840d0759 0xcca1e0c1cd03ed 0xa1c1914457839e 0x37c15582ad08b3)) (q (w 0x1176131837e88b7 0x2222fc1cd03f1 0x22230c04f00be 0x602231c0c901ae) (w 0x4cc0bf44658136 0x93c04f827488cf 0x11a6027812284eb 0xd92235c1cd03f5)))) (q (q (q (w 0x11be0a5846d845e 0xa561ad829503d1 0xf341f5c3ed07d5 0xd24164836087db) (w 0x11ce131837c88e3 0x4a223ac2d506bd 0x10241f0406b80d6 0xb601681b50756)) (q (w 0xeae1a5821b06c5 0xd7a23bc2850539 0xd8a23cc3490592 0xf1a23dc13f069a) (w 0xd9223ec1190896 0xc5c1bd447f85b2 0x120e02381228903 0xdea1dfc40d077d))) (q (q (w 0x30409044858626 0xfc620683f0890f 0x4a21cfc39f0785 0xd2c0d043c381ba) (w 0xf940c041a18692 0x66c1a781fa87cb 0xd141a3842c8337 0x122e0b881208913)) (q (w 0xde2246c0df01e1 0xed2247c1c30382 0x31424543b5881a 0x12461408298881b) (w 0x1082249c0c301e1 0x1076244841d0686 0x79a244c2df06bd 0x12560298263039a))))) (q (q (q (q (w 0x60224bc0f902a1 0xf840da449988fa 0x126e0c7829887c3 0x6d61cd83df0369) (w 0xe6e18082830531 0xa9a177c2ef0665 0x6f2190c321050e 0xb2c14e41918322)) (q (w 0x7aa1efc281031e 0x103c1f3449d839e 0x127612a849c87cf 0x6a616181cb0351) (w 0x1da24fc3cf075d 0x83e10784a18036 0xd7a251c1430831 0x43c24c44a585b2))) (q (q (w 0x128604e84a0894f 0x616105818503b9 0xec2254c23506c9 0x4a2255c3b907f6) (w 0x72c13d44ad80d2 0xf3e1e783b6895f 0x1282258c3910869 0xb1c14d44b3808a)) (q (w 0x12de06a8126896b 0x3b21dbc403076d 0xf941ab43cf879e 0x12e61c5809f07cb) (w 0xd7a1c4c38907c9 0x15c09144bb85a2 0x4dc08684b8897b 0xea403b44bf8426)))) (q (q (q (w 0x43409b83888753 0xebe20183ae8713 0x12ba250c2110941 0xb6c14e44c18422) (w 0x10f417b84388987 0xee217bc2e105b6 0x127c0c0439f873e 0xb7c1cb43b980ea)) (q (w 0x47a262c36506c6 0xd2c22f44c78292 0x82c101842f0862 0x74c137445f83fe) (w 0xf5a0e9c1fb03fa 0xb5c14c41fd87ce 0xf5e0e5832a85af 0xf4a1f3c0670101))) (q (q (w 0x33415041b5836a 0xa8618782a08993 0x12ca25fc15b097d 0xfcc17544b38416) (w 0xfec1ed42eb881e 0xfce1fd83f887b7 0xeea1ecc40307b1 0x101c1d943bb87a2)) (q (w 0xef620383bc8767 0xf521d3c409074d 0x10241f043d18812 0xf861a8845a87ab) (w 0x10aa1fcc2830665 0x10c210ac411042a 0x9121fdc435040a 0xcbc0f3424586de)))))) (q (q (q (q (q (w 0x101e05c80ec8807 0xd241c782cd06bd 0xa6c0e181948813 0xb2414081c3853a) (w 0x116e086832a881f 0x6a600d82110351 0x83c0d581db04f5 0x83400d82c30396)) (q (w 0x12c09141db8142 0x133606281208997 0x3b2267c21f06bd 0xa9a268c01b0586) (w 0x4fc09044d38646 0xebc09981da89ab 0xf341f583c907b2 0x135e09f836483b7))) (q (q (w 0x136614082c90535 0x5fa0fbc26f03ed 0x4cc08780a103b6 0xfc031807282ff) (w 0x2c406d81250252 0x612039c0ed01d6 0x93c25983ad073a 0x2d424c40eb808a)) (q (w 0x9be0fa8128830b 0xdfa1d6c17306f9 0xb5a259c367060a 0x87c1b2418d831a) (w 0x76c0c0421f85b2 0x76e08781330142 0x1c216bc0d3023d 0xdfa04ac099012a)))) (q (q (q (w 0x12c0044099862e 0x136e1c984348097 0x6f226ec09f02f5 0xc2c1bc44df8636) (w 0x6405e80ec89c3 0x77400c8188817b 0x12a00cc20f00ee 0x135409180d3018a)) (q (w 0x1192271c13f0097 0x4fc0924465821e 0x1a40ea819a89cb 0x7561a684d68337) (w 0x83a10fc34b043d 0x83e09980450136 0x39a226c34d0899 0x12a06dc0db0162))) (q (q (w 0xebc1f4404b82de 0x135e19881e881cf 0x4a214ec18f053a 0x4c0cb44e7827a) (w 0xf02275c1e709d3 0xf2a1e0c34b0436 0x13be19584ed87e6 0x20403f80a300c1)) (q (w 0x20610284b880c3 0x602102c36b09c1 0x43c26843cf879e 0x12ac03a44f18266) (w 0x1d615f801b01da 0x1342255c3c902ed 0xd2c267439f873e 0x119e05084668697))))) (q (q (q (q (w 0x12ee1a4822b0975 0xca2193c2f9064d 0xd82267c1cb0586 0x652279c34905a6) (w 0x10c2504195802a 0xd2e16f834a89eb 0x792143c2870665 0x5cc09144f7839a)) (q (w 0x13640ca829889f3 0x32e065848a832b 0xebc03b811701d9 0xfa41d08181076e) (w 0x72c13c40ed87de 0xfa60a584a8822f 0xd92156c2d30559 0x1366171848b8456))) (q (q (w 0x13ee159831f0651 0xd8227ec2d506c1 0x13fe1a6814305b6 0x1142244c22b0911) (w 0x9ac0164451869a 0xb241b2402d84da 0xb6c1b2426b8692 0x140602981ec84db)) (q (w 0x140e05083870301 0x14160e6821b03cd 0xdfa283c21b06c9 0x1242188c2650622) (w 0x50424642c7858e 0xd4c10e846a891b 0x5bc22a446b80ce 0x6c10880768a13)))) (q (q (q (w 0x143619e84408a17 0x3440b3850f8872 0x4a401d84e50246 0x6b40ce451181be) (w 0x144e0608008835b 0x1ac03d84490919 0x37c09482d306ca 0x44c00f82ce80f7)) (q (w 0xaac14483e10012 0x4a4288807b03ea 0x1ee169836501be 0xaac144801f0011) (w 0x9bc00fc0df05a6 0x7d6169836501be 0xf8606f826f0559 0x37c22c826f0555))) (q (q (w 0x37c0fa80f3065a 0xb4c1b283e109e6 0xc8a0fac0df095a 0x4a401e845905de) (w 0x274097817a807b 0x10c03783af0792 0x108c2088157013a 0x10cc1a0841e80df)) (q (w 0xb3c00b841300de 0xf41ca838f0226 0xd940ff84f30702 0x194031807b05a6) (w 0x36200bc0df0252 0xa0407880f30222 0x5c15682a9035a 0xd9406f8003000e))))))) (q (q (q (q (q (q (w 0xe0fa807b05a6 0x5e0ce823500d5 0x3ca01ec0df055a 0xa9422c801f065a) (w 0x7e27980df05a6 0x37c00f80170555 0xc1698365007a 0xcc078400383ea)) (q (w 0x384094401781de 0x14c11681ec803f 0x284099850a8067 0x1be0b7811e807b) (w 0xd941b08231072d 0x366097842280f7 0x22077c411089a 0xcf421040f1809e))) (q (q (w 0x43420d40f38682 0x10f41c784408223 0x136419f842e8227 0x1134089812b069a) (w 0x33c263411385c6 0x7d61a18438835b 0x59c26a826f81a2 0xb8c095834d00f6)) (q (w 0x48a03dc113064a 0x1364217411382ca 0x1ee095807b069a 0x112202cc0590359) (w 0x1ec21141ad88d2 0x65a03dc411025e 0x7060f481e70382 0xaa60e884490249)))) (q (q (q (w 0x1392077c2e101dd 0xd92156c0cf00be 0x5a167c34d07c2 0x110200bc0c101ba) (w 0xc8e1c782ef867e 0x4ac283842f01de 0xcca196c34d05c2 0x53e0dc828b029e)) (q (w 0x6ec1b7828b08ad 0x99e0a782668517 0x99c0f5814f032d 0xc00481d10516) (w 0x48c0688165069a 0xe541c780f109ca 0x5c11c82ad0256 0xb8403d812b03aa))) (q (q (w 0x36419680ef072a 0xbb40ca40178822 0xa0415384d30372 0x3c6182837a81df) (w 0x220a7c13308c9 0x166265848700b2 0x10e20acc1590881 0xac40d2419585aa)) (q (w 0xe0c1b941b98396 0x154067812484cf 0xab61c784848517 0xb1a196c30909bd) (w 0xc340c642c78616 0xc3614084b4831b 0x13ea001c1430005 0x50c1674107820e))))) (q (q (q (q (w 0x7de1a981f6859f 0x5fa0edc38d03b5 0xd44001417f871a 0xb3e16982ce8007) (w 0xde2077c34901dd 0x135a1f0c36b04aa 0x107e24d818f045a 0xa62210c34d06bd)) (q (w 0x21c12242998662 0x101e15f8406848b 0x10ce06280d30011 0x122a22bc3b70955) (w 0x144089445985be 0x97c1b5837c8227 0x1216115844288cb 0x5a4043836f092d))) (q (q (w 0x234017808e891b 0xdec0e2837c805f 0x88c11a819c811b 0x10c04d8498838b) (w 0x10dc15f8428892f 0xaec1618424857f 0xc640de42bf857e 0x109606285088633)) (q (w 0x10a6131832d06fd 0x10de246816906d6 0xc62255c33d0871 0x72c2154319860e) (w 0x12d61a08440895b 0xc6408044c78846 0x10dc2634319818e 0xd042114437884a)))) (q (q (q (w 0x11ce1b5847289af 0x110226fc33b0845 0x3e40148101065a 0x1072080c169091a) (w 0xa418c8101018a 0x10dc0b4848d01f2 0x4061a1842e818b 0x12aa196c3850879)) (q (w 0x3e4062848d0632 0xdf2062c1690052 0x49207cc39104be 0x424281416980ae) (w 0xc660b3812284bf 0x4621c2c13d0245 0x744004441d816a 0x123606480d7086f))) (q (q (w 0x52c2378125052a 0x3b408b429580ae 0x43c09882c30036 0x1441c240ed8142) (w 0xa76115829c88df 0xdfa279c17308dd 0xe441b144fb82d6 0x86610c84428a07)) (q (w 0x7940f3848f09d1 0x79400981e6891f 0x13a60b684728027 0x141e026805b0011) (w 0x862284c1cf0379 0x4242034219839a 0x63c14c84848a23 0x7b414983788533)))))) (q (q (q (q (q (w 0x2841c681808a2b 0x5ea28cc10d0a2f 0x12c42204387870e 0x12be1c684ae8a37) (w 0xb8e21582e30831 0xf9608782c107c9 0xcca28ec2850665 0x5d420d451f839a)) (q (w 0x96612c81bc8a43 0x602041c0a30105 0xfe40c840a387da 0x124e06e849287f3) (w 0x1402070c0e10555 0x5ac1bd42ab84c6 0x148e16a84208a03 0xa7a24ac21d0929))) (q (q (w 0xf0c004429f860e 0xb341c7844c860f 0x38614480e0859b 0x612143c367050d) (w 0x73c12241858212 0xf0e1c78360848b 0x10ba077c2c901dd 0x149e1178525868e)) (q (w 0x11ba294c43f0846 0x7d4217416582ca 0x71411780ef08df 0xbbc217452b846a) (w 0x10fc29582cd045e 0xd4400f42cd8a52 0x14a626f82cc803f 0x104a0bcc10902f1)))) (q (q (q (w 0xce421744dd89ba 0x5ae0b580988a57 0x1102296c17508e5 0x14a4279852f866a) (w 0x1540044531859a 0x59c1c28533808e 0x4d408481808a6b 0x4f400f85348a6f)) (q (w 0x5c429b841a8a73 0x14e403c838502a6 0x14bc209809f0716 0x10ba1c2c4050742) (w 0xb1419c842b045a 0x106409a838506ae 0x14a416681ff0716 0x492166c4350a62))) (q (q (w 0x37c2738079027a 0x139c032844906a2 0xd4429482cd01be 0x5e60aa817881bf) (w 0x962166c36b0a01 0x149c21f42598606 0x38c094438589be 0xe161c284228a03)) (q (w 0x1e427380a90a69 0x4f40b381230242 0x38e07184e68a53 0x1372273c339087d) (w 0x15c09181530226 0x10141d084e7085e 0xe2c09a82b506ae 0xe1409e81ff087e))))) (q (q (q (q (w 0x37c21d8419086a 0xbbc1a6852881bf 0x37c117842f0227 0x14cc09240df870a) (w 0x10b416e80d10926 0x940a08339066e 0x874295843e85bb 0xcec21f42238446)) (q (w 0xe1619b843886af 0x8dc02b812501a2 0x8b416e4237887e 0x10fc1ab8423046e) (w 0x88e06f82230282 0x139211bc2e10785 0x108c117842f04de 0x1e4183426f8a4e))) (q (q (w 0x108c137804700aa 0x504111834d0a4e 0xdac199407981be 0x1fc018807c81bf) (w 0x48203ec0670063 0x8c030822382ce 0x67c00380050152 0x19c0e985010252)) (q (w 0x55420e406186a6 0x19c00f800884df 0x2d423e8178803f 0x75a0bcc12d02aa) (w 0x54619981510486 0x1414480ab003e 0x59c1b58121000e 0x1609e83510a6a)))) (q (q (q (w 0x7e1a6806703a5 0x98c155829306fd 0x5420e9c36b02da 0x1c26a80ad0156) (w 0x14d40b3836b00c2 0x161a68145000a 0xc62030c20104e9 0x2b60a280ab80ae)) (q (w 0x1fa0a8c4030a29 0x2ba03fc04700ca 0x2be06e8285029a 0x15c092828b0a25) (w 0x34421b81c081bb 0x8402b81250182 0x1fc06e4021804a 0x108a010c1410042))) (q (q (w 0x306217807f868e 0xe5a06ec38106c5 0x7540028343032a 0x5141a680c106c6) (w 0x16217807909ce 0xd34002826d03e9 0x1e421784e7028a 0x7cc0fe81b8800b)) (q (w 0x5140298082829b 0xb92041c00500f2 0x11b4228838f03a6 0x1425a834d028a) (w 0x656211835700f2 0x65426281af0555 0x51423680790106 0x108c1ab834d000a)))))))) (q (q (q (q (q (q (q (w 0x111c173802c8107 0x133c1958107022e 0xf2c1e683f307d6 0x27c08781cb0302) (w 0xe3c28741078406 0x10c4083843d05aa 0x4b4215819f003e 0xabc03c80dd08a2)) (q (w 0xd34002814508da 0x104c0ab84350876 0x3761a28438803f 0x1064041801f05b2) (w 0xd34002814508da 0x37200fc42306ae 0xd5c0a2801f04d6 0x106a00fc0790846))) (q (q (w 0x12e4084808382c6 0x7a2083c13502a6 0x63c0c683010a12 0x10ec21c841f0502) (w 0xb1415a82bd0856 0xf9421e8107055e 0xfec0b28413013e 0x1f421a838b026a)) (q (w 0x4f402b812302a6 0xa54056850e820f 0x10fc056c34d08a2 0x1e420c801f020e) (w 0xd5c211401f800a 0x1e4002801f0042 0x108c13680dc820f 0x41c1a681410042)))) (q (q (q (w 0x1603c8005003e 0x13e200fc2d107d1 0xdea010c0510296 0xdf4046807984b2) (w 0x41e0a58362811b 0xb5a0a0c38f08e9 0x82c257416580aa 0x65616c849a831b)) (q (w 0xa6a06fc28901bd 0x116a0d7c283060a 0x6e615c82f90396 0x4920e9c4eb09ed) (w 0x12340f44047808e 0x49e0c7812703ab 0x7560c781d507bd 0x1ba0ebc0b10521))) (q (q (w 0x120c219405180a2 0xdfa028c16f00a2 0x9ea037c2650636 0x2320e4c24b0392) (w 0x6ba046c36b02da 0xc541bf41af85b6 0x48e09f812283d3 0x7ce16d83170991)) (q (w 0x7a2065c13b0195 0x35409041e984ca 0x120c231412182c6 0x220fec1670446) (w 0xedc03940118022 0x5141b14073875e 0xd3409f85028403 0x3e60b980f88417))))) (q (q (q (q (w 0x13fa121c3130599 0x114038424b8722 0xd4407040718136 0x96616c829881c3) (w 0x125a037c17500dd 0x5540c2426582ae 0x3b61c680ec830b 0x612097c12f04c9)) (q (w 0x8440764185825a 0x2be06180ae81db 0x27c0be83ed0319 0x35c09240c3849e) (w 0x8cc002405580aa 0xdbc0c881e481af 0x220bec32f06da 0xdac0b54015802a))) (q (q (w 0x9961b584fa82d7 0x7dc0db823f03a5 0x74e10d81cd0782 0x7de009804d0011) (w 0x79a048c05b0121 0xacc20a41f783ee 0xb0c213428b8562 0x462145c28b082e)) (q (w 0x10c0c242998752 0xa6602182988537 0xace0848457080d 0x7840c8836909c1) (w 0xd2420482c70642 0xd7a163c38f05aa 0x1222166c34905a6 0xd40d842d1871e)))) (q (q (q (w 0x8ac16c818f0366 0xd34265806a806b 0xa6014808e80d7 0x7d2047c13304bd) (w 0x6c609f839509fa 0x3a2044c24f0111 0x1192074c2bb0172 0x5c424041b382e6)) (q (w 0x5dc24f820e84bf 0x6c2107c09b021e 0x90413841b1869a 0x6c60d8807e84e3) (w 0xd340a1823705dd 0x12c20d4237887e 0x6c07582b30826 0xd2c27e842b0872))) (q (q (w 0x6c421a80a1069a 0x106403f8323027e 0x8e2025c43f046e 0xc8c226847b05be) (w 0x1fc0d881d900da 0x146a025c43f0096 0x92c0fa40eb867e 0x6c621f833f0882)) (q (w 0x83c21582310415 0x110428d81b30826 0x10fc0d88419067e 0x1fc139804b087a) (w 0x99c17b84008363 0xd1c12683970846 0x10d421e834d06e2 0x5240b980588367)))))) (q (q (q (q (q (w 0x3d418e82ea80b3 0xf54013818905ea 0xe8c1d283a707a2 0x77411e800b003a) (w 0x9d403b8095031a 0x11412780890116 0xf1c1ce83b5078a 0xfac0e483c9075e)) (q (w 0x2841c6817b079a 0x16403f400b841a 0x6cc220800b0826 0xf1c205843f01ca) (w 0x12c21e838d02f6 0x2e0d884350142 0x7609f821f03e9 0x48c03580a90021))) (q (q (w 0x4fc0b984cb09aa 0xf4c1d980848023 0x24c01c83430032 0x2240308071088a) (w 0x442098045049e 0xcfc220801d0862 0xe741da843f00da 0x7241e483af078e)) (q (w 0xe340bd83cd07d6 0x76c215820d0142 0x12c21e800b0832 0xce403f81b1086a) (w 0x10d41c080c28017 0x104c215824b09fe 0x106c08681f500b2 0x1ec21e82ef0196)))) (q (q (q (w 0x36420c843f002e 0x1b40058133026e 0x574271841a8017 0x10fc00581530882) (w 0xc4403c83ac8033 0x740084027871e 0x9c21e817f0856 0x16407c8419086a)) (q (w 0x1b421f801906d6 0x4619c800b02a6 0x106c09f812103e9 0x44209800b02b6) (w 0x13ba005c07f09ce 0x72c08685190562 0x6605083868023 0x1200ec0cd035d))) (q (q (w 0x13640e04027814a 0x42c0744039845e 0x12e10d84f6808b 0x8ac01a81a10949) (w 0x10bc0058410806b 0x27c0ad818080b3 0x1ae0a183aa80c3 0xdca038c34f0a3d)) (q (w 0x7a03bc2fb02c2 0xa140e1401f8692 0x1ee142845280f3 0x1062042c2d50541) (w 0x10bc218843f00d6 0x6fc148406b8016 0xa2044c2ff01fe 0x2dc0004029810e))))) (q (q (q (q (w 0x27414c40018166 0x24e16c829c8117 0x1204ac49d0379 0x98c01940a58722) (w 0xac0484033831e 0x27c0ab81808057 0x1c03280e28123 0x19602f811e800f)) (q (w 0x2a614a814b089d 0xa62017c087005d 0x145a043c2110036 0x8841f340b3821e) (w 0x2460878090816f 0x12ba065c1750851 0xe5a051c38d0146 0x12a414540cd84e6))) (q (q (w 0xa0c14f40e3855e 0x11c421d40e981aa 0x3e6151819e81eb 0x10ea07fc2810875) (w 0xb2c21d411f854e 0x4de164843a8243 0x10ea0a4c2890875 0x11e421d4161854a)) (q (w 0x5ee204843a82eb 0x10ea0bfc19b0875 0x12ec21d418984d6 0x66e186843a831b) (w 0x10ea0cfc4d30875 0x103c21d40038006 0x6be167843a8343 0x10ea070c0e10875)))) (q (q (q (w 0xa1c21d41b18922 0x3be077843a8367 0x10ea06fc0df0875 0xb1c21d41bf83aa) (w 0x756166843a8393 0x10ea038c0710875 0xa8c003401f803e 0x38e15180e2800f)) (q (w 0x6520edc15f0839 0x6f20cac3050506 0xa618485070052 0xba0eec16d08b9) (w 0x1124032420b84aa 0x56c1c440658012 0x1f610e807c841b 0x1e2107c13d00a9))) (q (q (w 0x52c25e40798192 0x87e11a847e843b 0x4920dfc22d037d 0x7140c442218276) (w 0x13a428640ef81de 0x2ec087812f0826 0x12941c682e30872 0x1224115843d0842)) (q (w 0x71621f834d0346 0x55c0ac84730825 0xe34008422d82a6 0x8141bc843d05e2) (w 0xdac29682630836 0x61427f84188023 0x10c050843f071a 0x7841cd81bc8463))))))) (q (q (q (q (q (q (w 0x81416a826104aa 0x10620a0c34d0282 0x28c0de810f003a 0xf841bc824704c2) (w 0x10f4118841b062e 0xdac00884130282 0x12d4108843f0142 0x10ac1a28439045a)) (q (w 0x104408a80d9038a 0x10d419d800500b2 0x64412a816a8023 0xd1421c801d03e6) (w 0x10fc02c810f0832 0xcac1788264803b 0x60412383cb07e6 0x28420d801d0146))) (q (q (w 0x72c20882110702 0xe3c21e82b1086a 0x10c200ec43f0882 0xb613483c1005a) (w 0x45c17e82f3063e 0xfcc1f5832b0652 0x43428c83cb079a 0x10f40e582b1003a)) (q (w 0x3e41a08441071e 0x45406c81a30422 0x10440508059087e 0xe0421a80050676) (w 0xf8c12c401d8022 0x14242424117832a 0x65408b8375062a 0xc941cb80dd022f)))) (q (q (q (w 0x16400e842b0022 0x4619d843f000a 0x10f40a0c2d10969 0x1402c834d0022) (w 0xcec21f801d0856 0x1bc06280288023 0x104c1b581dd04c6 0x5540ab81590836)) (q (w 0x164008801d82a6 0x7402c4011800a 0xd3406f401d800a 0x130c21c4029887e) (w 0x126420c80b1017e 0x32c20d8111030a 0x52401481cf03be 0xdac02d804d0012))) (q (q (w 0x28408a80d9007e 0x10fc1c7843d0702 0x674070404d8882 0x37402dc117026e) (w 0x110413185050882 0x65c07f819e80df 0x37205fc1b70376 0xd6c0ce80bf07f2)) (q (w 0x7440f581e70456 0xe3c1a6806f0012 0x1104131850506d6 0x6c2037c059087e) (w 0x67408f819f05da 0x45c09b80ff0326 0x1bc06e80bf871e 0x10d4131804d0a0a))))) (q (q (q (q (w 0xd3400280590822 0x110421f801d0022 0x2ec253404d8676 0x104c02180030832) (w 0x240e883328007 0xd3402c805b017e 0x10e41b580ff087e 0xe0420880a10006)) (q (w 0xe21f838f087a 0x1641b580ff00e1 0x9540d981bc80b7 0x5fa009c01304c2) (w 0x6bc20c406f8436 0xec0fc826901da 0x10ac0e981c102c2 0x4c004833300de))) (q (q (w 0x86c1b5802900b6 0x10f40268003039a 0x104408a80d9071e 0xd340028059086a) (w 0x110400e8011087e 0x2ec1e740038676 0x10e41c6810f0027 0x5d415f801b087a)) (q (w 0x7bc10d806b02f6 0x10fc0c6842b0142 0x43c00d80128053 0xabc20c8439071a) (w 0x10840ea8175087a 0x6c2009c0a102f6 0x67c182837903c2 0xd1421c813701fe)))) (q (q (q (w 0x4c1b5834d064a 0x372009c18d0856 0x674009843d0392 0x1104001818d0052) (w 0x10d4208811501b2 0xcec21f800500b2 0xd04001c01d0022 0xd841c88002800b)) (q (w 0x161c980048007 0x10d2008c2250869 0x8cc21a4013844e 0xa612d8434803b) (w 0x10d201dc2290869 0x97421a404d872a 0x1ae10b843480b7 0x10d2037c2530869))) (q (q (w 0x9fc21a407184fa 0x3161398398817f 0xa06cc2570489 0xe340dc400386e2) (w 0x23e0ae808e81bf 0x2ca070c13109e9 0x4b404840b38266 0xbe12b802e8123)) (q (w 0x21a061c38d0185 0xa41be40878262 0x2fc01b807081ff 0x8fc12081e4806f) (w 0x4560688046817f 0x41618f81050651 0x42c05a839f03b5 0xe7c08c411f8262)))))) (q (q (q (q (q (w 0xe340098420826f 0x12c41af41498702 0xff41d085170026 0xb6c0aa81490656) (w 0xd3421784190836 0x10aa0b0c1110016 0x134400984b1094a 0xd341d083bb0a2e)) (q (w 0x4da0b5c00b085e 0x4c0a8842b007e 0xe340a480350052 0x5ac1fe832b0702) (w 0x10bc20d8155016a 0x4ac0b081110016 0xa4c05f81bc826f 0xde42108315060a))) (q (q (w 0x72c014801300e2 0x71c1b580350856 0x12c408b84ac806b 0x4dc217803500e3) (w 0x2c21740358016 0xa41188412817f 0x1c409bc37904c6 0xd541b580bf0836)) (q (w 0xdac09b407185e2 0x4140168278826f 0xf3410883f307d6 0x145c21580f90796) (w 0xe0425881170142 0x55417e82f3026e 0xbc41aa81110836 0xb6095803500e2)))) (q (q (q (w 0x3ba01ac38d07ad 0x7c0a580f50646 0x1c21f842f00b2 0x2a41aa804701a2) (w 0x1e4004401f869a 0x2a416a801f00aa 0xcf428d401f869a 0x75c09240478872)) (q (w 0x8bc1bb81ed0306 0xd0c217821d00ae 0x33406f83f507e2 0x10f415c82f9008e) (w 0x1432023c4390856 0x10e40238055871e 0x30a00fc01f008f 0x334010841302b6))) (q (q (w 0x4341a680a9085e 0x3ac0834021887a 0xd3400e80a9085e 0x24206841a80e3) (w 0xb5400380cd0042 0xd34083836504da 0x10bc0388113041e 0x1e215834d0152)) (q (w 0x3d406a801f0835 0x83c00381a101de 0x47a003c34d0152 0x54c059401f8086) (w 0xbc41b5852508ba 0xedc1e483f70656 0xb0c0e584d10826 0x2d4098801f0216))))) (q (q (q (q (w 0xc0c01781bc803f 0x1741b5831108ba 0x2c217843d02e6 0x8621f833b0846) (w 0xbe0e7806f0885 0xde2037c36b04bd 0x51c08a40718052 0x3c006811880f3)) (q (w 0x3e0a38168801b 0x1102012c0250925 0x10fc0a3833503fa 0x940e140a985b6) (w 0x3441078009050a 0x51c05481d900f2 0x940b4842e804b 0xe14012c14701a2))) (q (q (w 0x10fc1a6803880f3 0xaa400780cf00f2 0x3e012814700ae 0x3e007802508dd) (w 0x88a012c027016d 0x192013c167035a 0x10e201cc469090e 0x13c004833d015e)) (q (w 0x10bc01c822100be 0x4ec00784110016 0xe406884aa8073 0xe401384408073) (w 0x104409d800b085e 0x13cc208400f801e 0xe3c00284230042 0x4a2002c325011a)))) (q (q (q (w 0x4fc010c4e501b6 0xedc01e803f004f 0xee41e48063075e 0x6c1a6815b00c2) (w 0x3c20c81090266 0x9a01cc0a10422 0xee41e48063076e 0x1064099834d0302)) (q (w 0x54c0914027801e 0xe4209805d004e 0x42400d82110142 0x12da013c00f0832) (w 0xdfc1f180e903c6 0xe61b5831702e2 0x1094015843703ed 0x142015c16f0026))) (q (q (w 0x27c20884130296 0x1334004403d8142 0x58c027c48302ca 0x16c01540518296) (w 0x104402c809b0826 0xae04b803d00a2 0x16201ec38307ad 0x9c401b401d803a)) (q (w 0x4c014848f039a 0xa3428d836b0202 0x16201bc4410346 0x364065405f814a) (w 0x7c13484130836 0x2ec08780ed025e 0x7c0528410803f 0x17c1c7843d0702))))))))) (q (q (q (q (q (q (q (w 0x52c023401f86d6 0xd0c21780270822 0x68c14681710836 0x9e00f84230702) (w 0x8741dd84f10821 0x37c05c842f07fa 0xe8423340478686 0x19608783fd00bf)) (q (w 0x10c202fc10f00bd 0x91c025807503e2 0x130413c8183051e 0xf741f781a90356) (w 0x4cc032832b00be 0x874208801b0422 0xac08781cb0572 0xae21180470836))) (q (q (w 0xac02c814b009d 0x9c21180470836 0xe3c21e8381003e 0xd6c1ae8002803f) (w 0xae1a28422804f 0x146c00f8419001e 0xa4024401f8882 0x87c00340478076)) (q (w 0x106a003c34d027a 0x1c0fa404980a2 0x92003c0ad085e 0x1c27340238046) (w 0x143409e80aa804b 0x15c09280c90872 0x6fc215404b827a 0xaf416282b50872)))) (q (q (q (w 0x540f6404f80ae 0x20401d80470052 0x5c4209841b0212 0x13c19a844109e6) (w 0x4940a984310096 0x10bc02b84bd00fa 0x1c21f8135004a 0x3e200ac13d0832)) (q (w 0x532011c46b0046 0x46c245402580c6 0xb641158093024e 0xdb418281dc8077) (w 0x46008802e808f 0xbe0e6806b03cd 0x12e0c781210361 0x252013c359004d))) (q (q (w 0x1152027c2630966 0x7a402e804f052e 0x3c2027c36b08ba 0x8ec13c405186ce) (w 0x59c07f405784f6 0x1960da818a80bf 0xd8a035c02b0871 0x21420d40758026)) (q (w 0x28408780a280f3 0x106a03ec2110266 0x8ac1ab4081818e 0x236187841a810b) (w 0xc9a049c0990835 0xdc40ac40958216 0x266069841a812f 0x106a054c3170835))))) (q (q (q (q (w 0x114c20d40ab855a 0x1ee03d841a815b 0x106a057c4cd0835 0x90c20d40398072) (w 0x1be037841a8167 0x79a016c0fb0059 0x16e02d805d0026 0xd3403a801d06c5)) (q (w 0x11a404c8008803b 0x20c09f84d5015e 0x1304073850a80eb 0x1d402480588107) (w 0x1d6040807a8093 0x1ee0a981550155 0x1540fa8451085d 0x35c1b240558872))) (q (q (w 0x15416a834d028a 0x142c01f802080ab 0xf2403183af076e 0x6c04781090772) (w 0xd3400784190266 0x10ac26b815d0142 0x7fc02c838108b2 0xb541e1844106ca)) (q (w 0x10441a684fd009a 0x124263402180aa 0xd3416a83c30042 0x3c079801e8043) (w 0x16422c842b07fe 0x8421c834d00aa 0x110400f80b280c7 0x144402484230682)))) (q (q (q (w 0x18c20c81330036 0x10ac20883c9076e 0xd3402a805908b2 0x22a031c0210872) (w 0x104409980bb00f6 0x1ee002841300aa 0x124084815b02ed 0x844209807b0846)) (q (w 0xdc1b580050142 0x104400d81330882 0x116421580210872 0x1ee1a6805500b2) (w 0x62040c04d0039 0x12400cc423012e 0x204099807b011e 0x1ee03180550822))) (q (q (w 0xffc0078019003d 0x18c03d8419002e 0x104404080210872 0x15402c84590856) (w 0x57c0434017869a 0x148a00cc0b5013a 0x13402a80590026 0x10aa010c4ab003f)) (q (w 0x1641a680370912 0x15400f80210872 0x14263401f809a 0x5a010c017027e) (w 0xe042444037827e 0x16400c81850856 0x10c00f80a1069a 0x15420880370846)))))) (q (q (q (q (q (w 0x16200cc0210826 0xdc211834d0282 0x1a40fd404d80aa 0x69c0cc84310436) (w 0x2419880f9056e 0x2b40cd81830326 0x10e4046807500f2 0xec405880bb07b6)) (q (w 0x844070801b010e 0x55c00c804d0856 0x1641a680370846 0x7c02a84110142) (w 0x5c25180210826 0x17a00bc3570013 0x2fc26d801986d6 0x10fc29780170846))) (q (q (w 0xcdc21f401f8012 0x12c21540218012 0x42425c82b5058a 0xc2c209842f02b6) (w 0x106409c80050016 0x10fc00f8213001e 0x108c01084390012 0x104000401f802e)) (q (w 0x10fc00f852e8003 0xe41c2401f8012 0x5c211801f0882 0x10bc19a8009087e) (w 0x5e0058009087e 0xd4c017851d08c1 0x3da00fc17d039a 0x29c17483d3077a)))) (q (q (q (w 0x25407e81870206 0x2f40448291008a 0x2e415d82f901be 0xfc41df815b0016) (w 0xfcc1e483b7078e 0x4cc1c680610796 0x47423b40218216 0xec0c7848b08c2)) (q (w 0xbcc000402f85b2 0x1284278805704a2 0x72c03e8211006a 0x10e4017842b0586) (w 0xedc1f983eb0042 0xf241e583cd075e 0x42c1a6815b00c2 0x2421e838d0092))) (q (q (w 0x4cc0368059087e 0x6050800f0832 0xf2010c173009d 0x110417d808f09da) (w 0xec21582c30042 0x2421e810b069a 0x174024800f0832 0x11040b98122806f)) (q (w 0x17401b8439067a 0x10fc02c80010826 0x12c400c400180da 0x403680590a1a) (w 0x118c2724019887e 0xde02e805b03a2 0x81c123801f0861 0xf24205807300ee))))) (q (q (q (q (w 0xe0428d814f078e 0xb0c00d813f08f6 0x10f4085834d0856 0x3c20c81330012) (w 0x104c024815b0026 0x10e402c802f006e 0xd3403680010032 0x1c2084001887e)) (q (w 0x52000c43f0002 0xcdc0004007801e 0x440de40158872 0x83418a8305042a) (w 0x104c25f809b00e2 0x1bc005842f0042 0x10f4160801506d6 0x3c20c8411002e))) (q (q (w 0x86421840118002 0x26c10682150412 0xe401480210826 0xd54062800b085e) (w 0x5c21e82c1002a 0x400784190822 0x429780070022 0xaa003c4df0003)) (q (w 0x4035400f8002 0x5600080c08023 0xf8a00bc09f0309 0x661b5837d00a2) (w 0x9a4218806708bd 0x12bc20882770406 0x65421580e10396 0xebc04f824707c6)))) (q (q (q (w 0x2441e683eb0792 0x42118009087a 0x24c14d84108037 0x146c04f801b014a) (w 0x441b580150032 0x10fc000842306e2 0x660008423096a 0xb200fc00109ad)) (q (w 0x5d40548411055e 0x1c422883630842 0xd3400084230962 0x861b58009087a) (w 0xa621580a904b1 0x4b402184a104de 0x192015c0010846 0xd40d282e7001a))) (q (q (w 0x66410180e30396 0x8c2158431099e 0x10440a28189043e 0xebc1ec83f30056) (w 0xf1c1e483cb0896 0x8404882510492 0x4b41a680e503b2 0x10f408780010846)) (q (w 0x5414682470012 0x3621f801902a6 0x104405480b5025d 0x3401380d706f2) (w 0x43c000842306d6 0x91c21f8009087a 0x4211844101ba 0x28c1018430801b))))))) (q (q (q (q (w 0x54215809f0046 0x8040c4821f0a36 0x108c096834d028a 0x2421e810f0002) (w 0x54c0078439001a 0xa200ac43f0032 0x8400b801b0106 0x104402c80430136)) (q (w 0x1104004843d002a 0x340008423025a 0x5621f800f0872 0x4c04280a30855) (w 0x35c20880590136 0x43c006801503fe 0x10f40008423025a 0x640a9843f0012))) (q (q (w 0xd8a006c007003e 0xd340a280d7014a 0x403f4015887e 0x5619b8014802f) (w 0x80c0c180250061 0x62401082ab0332 0x1421e814501ae 0x10ac24a843100a6)) (q (w 0x5421c83570066 0x5c21780010846 0x108c25a800d0826 0x1c21f40058002) (w 0x5600f8440800f 0x14841b582630125 0x108c005842f096a 0x108c06e84130002)))) (q (q (w 0xfc0bc40178002 0x5b418a81bd0416 0x10bc1b5804703ba 0x421184110016) (w 0x5c0078439096a 0x3420980050822 0x1aa002c0010846 0x51402c80130042)) (q (w 0xcb41c68441003a 0xcec21f8009087a 0x141c080010846 0xe16d8002800b) (w 0x4211834d06ad 0x1c0a180028013 0x106400084230012 0xa8011000a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1798843 : (runProg 5 (evenMask 217) (s1798843,get4 s1798843 0) p1798843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h91 h93 h95
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have good : Claims4 f s1798843 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2224,Z3860,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z597,(R u121 Z2516 121),Z597,Z597⟩,⟨Z1127,Z2780,Z1127,Z1127⟩,⟨(R u32 Z1632 32),Z3264,(R u32 Z1632 32),(R u32 Z1632 32)⟩⟩,⟨⟨Z181,Z2258,Z4028,Z181⟩,⟨(R u32 Z777 32),(R Z2593 u122 122),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2833,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3339,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z441,(R u101 Z2313 101),(R (R Z4167 u63 63) u127 127),Z441⟩,⟨Z892,Z2665,Z892,Z892⟩,⟨(R u91 Z1428 91),(R u58 (R u57 Z2953 57) 58),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z1936 101),Z3564,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z491,Z2372,Z491,Z491⟩,⟨(R u91 Z958 91),Z2691,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1520,(R Z3100 u122 122),Z1520,Z1520⟩,⟨Z2154,Z3663,Z2154,Z2154⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2233,Z3868,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z675,(R u121 Z2529 121),Z675,Z675⟩,⟨(R u32 Z1193 32),Z2788,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1735 u33 33),(R u32 Z3282 32),(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨(R u72 Z287 72),Z2262,Z4110,(R u72 Z287 72)⟩,⟨(R u65 Z840 65),Z2642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z2884,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z1843,Z3382,Z1843,Z1843⟩⟩,⟨⟨Z470,Z2333,Z470,Z470⟩,⟨Z899,Z2675,Z899,Z899⟩,⟨Z1435,(R u121 Z3027 121),Z1435,Z1435⟩,⟨Z2025,Z3616,Z2025,Z2025⟩⟩,⟨⟨(R u91 Z535 91),Z2382,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z992,(R u37 Z2716 37),Z992,Z992⟩,⟨(R u93 Z1534 93),(R u121 Z3137 121),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2167 u122 122),Z3760,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2241,(R (R Z3959 u63 63) u127 127),(R u65 Z69 65)⟩,⟨Z704,(R Z2564 u49 49),Z704,Z704⟩,⟨(R u72 Z1220 72),Z2793,(R u72 Z1220 72),(R u72 Z1220 72)⟩,⟨Z1755,Z3302,Z1755,Z1755⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z2266,(R (R Z4146 u63 63) u127 127),(R u72 (R u71 Z365 71) 72)⟩,⟨Z864,Z2653,Z864,Z864⟩,⟨Z1408,(R u121 Z2942 121),Z1408,Z1408⟩,⟨Z1865,Z3436,Z1865,Z1865⟩⟩,⟨⟨Z478,Z2344,Z478,Z478⟩,⟨Z905,Z2681,Z905,Z905⟩,⟨(R u93 (R Z1498 u89 89) 93),(R u121 (R u91 Z3040 91) 121),(R u93 (R Z1498 u89 89) 93),(R u93 (R Z1498 u89 89) 93)⟩,⟨(R u121 Z2100 121),Z3620,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z569,(R (R (R Z2434 u79 79) u103 103) u127 127),Z569,Z569⟩,⟨Z1020,Z2753,Z1020,Z1020⟩,⟨Z1544,Z3158,Z1544,Z1544⟩,⟨Z2188,Z3776,Z2188,Z2188⟩⟩⟩,⟨⟨⟨Z155,Z2251,(R (R Z3998 u63 63) u127 127),Z155⟩,⟨(R u32 Z764 32),(R Z2588 u122 122),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1309 u25 25),Z2798,(R Z1309 u25 25),(R Z1309 u25 25)⟩,⟨Z1773,(R (R Z3315 u96 96) u127 127),Z1773,Z1773⟩⟩,⟨⟨(R u1 Z398 1),Z2271,(R (R Z4157 u63 63) u127 127),(R u1 Z398 1)⟩,⟨Z877,Z2659,Z877,Z877⟩,⟨Z1414,(R u58 (R u57 Z2949 57) 58),Z1414,Z1414⟩,⟨(R u101 Z1892 101),Z3512,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z483,Z2365,Z483,Z483⟩,⟨Z915,Z2687,Z915,Z915⟩,⟨(R u32 Z1513 32),Z3084,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2117,Z3654,Z2117,Z2117⟩⟩,⟨⟨Z576,Z2460,Z576,Z576⟩,⟨(R u93 Z1054 93),Z2766,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z3205 u122 122),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2219,Z3829,Z2219,Z2219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2228,Z3861,(R u65 Z21 65)⟩,⟨Z598,(R u121 Z2519 121),Z598,Z598⟩,⟨(R u7 Z1148 7),Z2781,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1712,Z3278,Z1712,Z1712⟩⟩,⟨⟨(R u72 Z185 72),Z2259,(R (R Z4033 u63 63) u127 127),(R u72 Z185 72)⟩,⟨(R u72 Z795 72),Z2594,(R u72 Z795 72),(R u72 Z795 72)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z2856 u87 87) u103 103) u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1818,Z3351,Z1818,Z1818⟩⟩,⟨⟨Z452,(R u101 Z2320 101),Z452,Z452⟩,⟨Z894,Z2666,Z894,Z894⟩,⟨(R u91 Z1429 91),(R u58 (R u57 Z2954 57) 58),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z1937 101),Z3568,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z493,Z2374,Z493,Z493⟩,⟨(R (R Z966 u67 67) u87 87),Z2693,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u93 Z1531 93),(R Z3101 u122 122),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2161,Z3665,Z2161,Z2161⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2234,Z3874,(R u1 Z36 1)⟩,⟨Z678,(R Z2537 u97 97),Z678,Z678⟩,⟨Z1195,Z2790,Z1195,Z1195⟩,⟨(R Z1737 u33 33),(R u32 Z3283 32),(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩,⟨⟨Z290,Z2263,(R (R Z4113 u63 63) u127 127),Z290⟩,⟨(R u65 Z843 65),Z2644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1394,Z2885,Z1394,Z1394⟩,⟨Z1844,Z3384,Z1844,Z1844⟩⟩,⟨⟨Z472,Z2340,Z472,Z472⟩,⟨Z901,Z2676,Z901,Z901⟩,⟨Z1436,(R u121 Z3028 121),Z1436,Z1436⟩,⟨Z2028,Z3617,Z2028,Z2028⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z2383,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z995,(R (R Z2722 u49 49) u61 61),Z995,Z995⟩,⟨(R u93 Z1535 93),(R u121 (R u93 Z3138 93) 121),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2168 u122 122),Z3762,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2242,(R (R Z3979 u63 63) u127 127),(R u65 Z70 65)⟩,⟨(R u7 Z720 7),Z2579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u72 Z1227 72),Z2794,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨Z1758,Z3304,Z1758,Z1758⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z2268,Z4151,(R u72 (R u71 Z366 71) 72)⟩,⟨Z865,Z2654,Z865,Z865⟩,⟨(R u32 Z1411 32),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z1868,Z3441,Z1868,Z1868⟩⟩,⟨⟨Z479,Z2356,Z479,Z479⟩,⟨Z907,Z2682,Z907,Z907⟩,⟨Z1500,(R u121 (R u91 Z3041 91) 121),Z1500,Z1500⟩,⟨(R u121 Z2102 121),Z3632,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z570,Z2435,Z570,Z570⟩,⟨Z1021,Z2757,Z1021,Z1021⟩,⟨Z1545,(R Z3182 u61 61),Z1545,Z1545⟩,⟨(R (R Z2194 u41 41) u59 59),Z3801,(R (R Z2194 u41 41) u59 59),(R (R Z2194 u41 41) u59 59)⟩⟩⟩,⟨⟨⟨Z161,Z2252,(R (R Z4016 u63 63) u127 127),Z161⟩,⟨(R u32 Z770 32),(R Z2589 u122 122),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1325,Z2799,Z1325,Z1325⟩,⟨Z1799,Z3318,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z415 65),(R u37 Z2278 37),(R (R Z4161 u63 63) u127 127),(R u65 Z415 65)⟩,⟨Z879,Z2660,Z879,Z879⟩,⟨(R u91 Z1422 91),(R u58 (R u57 Z2950 57) 58),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z1901 101),Z3515,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z484,Z2367,Z484,Z484⟩,⟨Z917,Z2688,Z917,Z917⟩,⟨(R u32 Z1514 32),Z3095,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2135,Z3656,Z2135,Z2135⟩⟩,⟨⟨Z581,Z2461,Z581,Z581⟩,⟨Z1076,Z2768,Z1076,Z1076⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z3206 u122 122),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2220,Z3830,Z2220,Z2220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2229,Z3864,(R u65 Z22 65)⟩,⟨(R (R Z625 u5 5) u29 29),(R u121 Z2523 121),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1186,Z2784,Z1186,Z1186⟩,⟨Z1726,(R u32 Z3279 32),Z1726,Z1726⟩⟩,⟨⟨Z187,Z2260,Z4108,Z187⟩,⟨(R u72 Z802 72),Z2632,(R u72 Z802 72),(R u72 Z802 72)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2859,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1839,Z3352,Z1839,Z1839⟩⟩,⟨⟨Z453,Z2325,Z453,Z453⟩,⟨Z895,Z2667,Z895,Z895⟩,⟨(R u91 Z1430 91),(R u58 (R u57 Z2955 57) 58),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z1939 101),Z3614,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u91 Z522 91),Z2375,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z970,Z2696,Z970,Z970⟩,⟨(R u93 Z1532 93),(R Z3102 u122 122),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2164 u122 122),Z3708,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2236,Z3875,(R u1 Z44 1)⟩,⟨Z701,Z2541,Z701,Z701⟩,⟨(R u32 Z1197 32),Z2791,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1750,(R u32 Z3284 32),Z1750,Z1750⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),Z2264,Z4134,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨(R u65 Z847 65),Z2645,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u32 Z1405 32),Z2894,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z1853,Z3433,Z1853,Z1853⟩⟩,⟨⟨Z473,Z2341,Z473,Z473⟩,⟨Z903,Z2678,Z903,Z903⟩,⟨(R u95 (R u93 Z1475 93) 95),(R u121 (R u91 Z3029 91) 121),(R u95 (R u93 Z1475 93) 95),(R u95 (R u93 Z1475 93) 95)⟩,⟨(R u121 Z2093 121),Z3618,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z546,Z2389,Z546,Z546⟩,⟨Z996,(R u101 Z2729 101),Z996,Z996⟩,⟨(R u93 Z1536 93),(R u121 (R u93 Z3149 93) 121),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2169 u122 122),Z3763,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2243,Z3987,(R u65 Z71 65)⟩,⟨(R u7 Z723 7),Z2583,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1288,Z2796,Z1288,Z1288⟩,⟨(R Z1760 u97 97),Z3307,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z2269,(R (R Z4152 u63 63) u127 127),(R u72 (R u71 Z367 71) 72)⟩,⟨Z875,Z2656,Z875,Z875⟩,⟨(R u32 Z1412 32),(R u58 (R u57 Z2947 57) 58),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3452,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z480,Z2361,Z480,Z480⟩,⟨Z908,Z2684,Z908,Z908⟩,⟨(R u32 Z1511 32),Z3052,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 Z2106 121),Z3633,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z571,Z2458,Z571,Z571⟩,⟨Z1027,Z2760,Z1027,Z1027⟩,⟨Z1546,Z3198,Z1546,Z1546⟩,⟨Z2205,Z3827,Z2205,Z2205⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z2253,Z4025,(R (R Z164 u3 3) u8 8)⟩,⟨Z771,(R Z2591 u122 122),Z771,Z771⟩,⟨Z1328,Z2810,Z1328,Z1328⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3321,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z428 65),(R u37 Z2291 37),(R (R Z4164 u63 63) u127 127),(R u65 Z428 65)⟩,⟨Z880,Z2662,Z880,Z880⟩,⟨(R u91 Z1423 91),(R u58 (R u57 Z2951 57) 58),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3517,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z485,Z2368,Z485,Z485⟩,⟨(R u91 Z945 91),Z2689,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u32 Z1515 32),Z3097,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2139 u41 41),Z3660,(R Z2139 u41 41),(R Z2139 u41 41)⟩⟩,⟨⟨Z595,Z2482,Z595,Z595⟩,⟨Z1098,Z2769,Z1098,Z1098⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z3207 u122 122),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2221,Z3832,Z2221,Z2221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2232,Z3866,(R u65 Z31 65)⟩,⟨(R u93 Z635 93),(R u121 Z2525 121),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1189,Z2786,Z1189,Z1189⟩,⟨(R Z1734 u33 33),(R u32 Z3280 32),(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z2261,Z4109,(R (R Z270 u5 5) u8 8)⟩,⟨(R u1 Z823 1),Z2641,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2881,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1842,Z3373,Z1842,Z1842⟩⟩,⟨⟨Z469,Z2329,Z469,Z469⟩,⟨Z897,Z2674,Z897,Z897⟩,⟨Z1434,(R u58 (R u57 Z2956 57) 58),Z1434,Z1434⟩,⟨Z2011,Z3615,Z2011,Z2011⟩⟩,⟨⟨(R u91 Z529 91),Z2379,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z991,(R u37 Z2703 37),Z991,Z991⟩,⟨(R u93 Z1533 93),(R u121 Z3136 121),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2166 u122 122),Z3716,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2238,Z3881,(R u1 Z45 1)⟩,⟨Z703,Z2560,Z703,Z703⟩,⟨(R u32 Z1200 32),Z2792,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1752,Z3301,Z1752,Z1752⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z2265,(R (R Z4139 u63 63) u127 127),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z859 u89 89),Z2647,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u32 Z1406 32),(R u121 Z2940 121),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z1860,Z3434,Z1860,Z1860⟩⟩,⟨⟨Z476,Z2342,Z476,Z476⟩,⟨Z904,Z2680,Z904,Z904⟩,⟨(R u95 (R u93 Z1477 93) 95),(R u121 Z3039 121),(R u95 (R u93 Z1477 93) 95),(R u95 (R u93 Z1477 93) 95)⟩,⟨(R u121 Z2096 121),Z3619,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z568,(R (R (R Z2432 u79 79) u103 103) u127 127),Z568,Z568⟩,⟨Z1018,(R u101 Z2740 101),Z1018,Z1018⟩,⟨Z1543,(R u121 (R u93 Z3150 93) 121),Z1543,Z1543⟩,⟨Z2170,Z3764,Z2170,Z2170⟩⟩⟩,⟨⟨⟨Z141,Z2250,Z3994,Z141⟩,⟨Z758,Z2586,Z758,Z758⟩,⟨Z1305,Z2797,Z1305,Z1305⟩,⟨(R Z1761 u97 97),(R (R Z3314 u96 96) u127 127),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z2270,Z4154,(R u72 (R u71 Z369 71) 72)⟩,⟨Z876,Z2657,Z876,Z876⟩,⟨(R u32 Z1413 32),(R u58 (R u57 Z2948 57) 58),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u101 Z1891 101),Z3510,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z482,Z2362,Z482,Z482⟩,⟨Z910,Z2685,Z910,Z910⟩,⟨(R u32 Z1512 32),(R Z3077 u59 59),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2112 u97 97),Z3652,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩,⟨⟨Z572,Z2459,Z572,Z572⟩,⟨(R (R Z1049 u5 5) u29 29),Z2764,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z3200,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2217,Z3828,Z2217,Z2217⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z2257,Z4027,(R u72 Z179 72)⟩,⟨(R u32 Z774 32),(R Z2592 u122 122),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1335 u89 89),Z2813,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3335,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z440,(R u101 Z2304 101),(R (R Z4166 u63 63) u127 127),Z440⟩,⟨Z882,Z2663,Z882,Z882⟩,⟨(R u91 Z1424 91),(R u58 (R u57 Z2952 57) 58),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z1912 37),Z3528,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z486,Z2371,Z486,Z486⟩,⟨(R u91 Z952 91),Z2690,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1517,(R Z3099 u122 122),Z1517,Z1517⟩,⟨Z2152,Z3661,Z2152,Z2152⟩⟩,⟨⟨Z596,Z2484,Z596,Z596⟩,⟨Z1102,Z2772,Z1102,Z1102⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z3209 u122 122),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2223,Z3854,Z2223,Z2223⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1798843 ok1798843)
