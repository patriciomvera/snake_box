import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (lf 141300197728417) (lf 139103322218715)) (node (node (lf 647175) (lf 3342661) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 1677910035) (lf 3441003) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 7449731143) (lf 7449960491)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 1116998273120665752) (lf 122609976533143) (lf 138554170359994))) (node (node (node (lf 1597587) (lf 3522851) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 9298154428528259072156)) (node (node (lf 270353) (lf 3227987) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 128657491050586) (lf 4094009387) (lf 4094009387)) (lf 12101532530700077023240) (lf 1876069)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 12396644407632502292496) (lf 1639378441197944876)) (node (node (lf 2214846487) (lf 13422878792) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 123709622493385) (lf 17249050849))) (node (node (node (lf 581639) (lf 3260715) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 12886425658) (lf 6912598055) (lf 6912598055)) (lf 55531042086981) (lf 105784551419033653416149022)) (node (node (lf 5570256915) (lf 3391835) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 58829979607107) (lf 1892455)) (node (node (lf 101715631349897) (lf 57349) (lf 101715631349897) (lf 101715631349897)) (lf 3422871575) (lf 5839151123) (lf 131407411994799)) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 52233044189267) (lf 3350935))) (node (node (node (lf 630801) (lf 3473719) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 15302393956) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412670172895966150788) (lf 1585320401457348640)) (node (node (lf 86321931657363) (lf 3260771) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 630853) (lf 130857387475110)) (node (node (lf 102814874558611) (lf 13422862408) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 120960776315076) (lf 206716307046456)) (node (node (lf 123708011454617) (lf 14630469649) (lf 123708011454617) (lf 123708011454617)) (lf 516127) (lf 51133398294605) (lf 3162383)))) (node (node (node (node (lf 548871) (lf 3162395) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 128653061865496) (lf 55528088969251) (lf 55528088969251)) (lf 9445602264933595545776) (lf 121510733455517)) (node (node (lf 9961593105864873607174) (lf 3375433) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 136353669906516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 9445746397715736690848)) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (lf 417827) (lf 14966989007) (lf 61030076801067)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 999917878962077846) (lf 17249050845))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 1319057) (lf 3391829) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 6778806309)) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (lf 101716973625493) (lf 15101206735) (lf 61030076833839)) (node (node (lf 4228112411) (lf 14362402902) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 119311307448473) (lf 17249018049))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 981897982156300482) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 1089553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674166186006) (lf 1744981) (lf 17181819088)) (node (node (lf 1318945) (lf 10201735192) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 12765570287955625001034) (lf 3514795))) (node (node (node (lf 9887797121271134814212) (lf 3391803) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 16913006716) (lf 101716168335525) (lf 101716168335525)) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 14027432133) (lf 66527500755017)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 8265006124671490523280) (lf 15301640209) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015844126878) (lf 68725718605853) (lf 3293455)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (lf 9445602263833815416992) (lf 139103322218709)) (node (node (lf 1302663) (lf 3539273) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 125358687682646) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 6778806339)) (node (node (lf 84023517438318590189256710) (lf 3342703) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 16040714443) (lf 8389484645)) (node (node (lf 12684894365) (lf 11275395112) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 136903762043093) (lf 901214))) (node (node (node (lf 1122437) (lf 3375401) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336097181763) (lf 6510338079)) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 126459138850916) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 57731139018789)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101167217803412) (lf 15101206729) (lf 7449927727)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 136904298930329) (lf 3162371))) (node (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 46730922074131) (lf 3277151) (lf 46730922074131) (lf 46730922074131)) (lf 91277957943850287122169894) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 50031738724379) (lf 11275378728) (lf 50031738724379) (lf 50031738724379)) (lf 3825639465) (lf 1531274456545771588) (lf 140753461969072)) (node (node (lf 10625756950164884652048) (lf 12482723857) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298023808193998979228) (lf 12765570287405265141786) (lf 3211529))) (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (node (lf 828759099802173604) (lf 123158724870216) (lf 828759099802173604) (lf 828759099802173604)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 1695823) (lf 66527500738601)) (node (node (lf 1286173) (lf 15033475168) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 47834326425623) (lf 16711876792)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 106115691389089) (lf 68725987057741) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 117659019165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077023300) (lf 6913024035)) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (lf 33538661720085) (lf 1712209) (lf 8389484589)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 123709622509721) (lf 7382745150))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (lf 55531042021443) (lf 6376087631)) (node (node (lf 1812127763) (lf 3473751) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 972891882211803272) (lf 1876132)) (node (node (lf 88520954929289) (lf 3416479) (lf 88520954929289) (lf 88520954929289)) (lf 4228325415) (lf 5704933443) (lf 16040943791)) (node (node (lf 14966595743) (lf 15436144742) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 9150562459341049888920) (lf 3227907))) (node (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 14228652116) (lf 31338833158153) (lf 31338833158153)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 5436448837) (lf 15973802150)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 1531274456545656852) (lf 679987)) (node (node (lf 123708011454623) (lf 13422362641) (lf 123708011454623) (lf 123708011454623)) (lf 516155) (lf 53332555817045) (lf 3244301))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 828759099802157192) (lf 136352864600136) (lf 828759099802157192) (lf 828759099802157192)) (lf 113812943986883) (lf 141302345474265)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460909) (lf 5302214727) (lf 13282128667113555558440)) (node (node (lf 6241361947) (lf 15436128358) (lf 6241361947) (lf 6241361947)) (lf 864792845361676440) (lf 1540282755446259734) (lf 2072763)) (node (node (lf 6644129827) (lf 12886147096) (lf 6644129827) (lf 6644129827)) (lf 106115557171361) (lf 105180088500219139439820828) (lf 3211543))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 123155503644696) (lf 93469629776035) (lf 93469629776035)) (lf 106115288670369) (lf 123709890977949)) (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 47830433718291) (lf 3178861) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 7449862223) (lf 7181459531)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 122060287959238) (lf 2072701))) (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 128654135607336) (lf 125906229436579) (lf 125906229436579)) (lf 5570650179) (lf 1826911)) (node (node (lf 401425) (lf 3277139) (lf 401425) (lf 401425)) (node (lf 368683) (lf 136354072559706) (lf 368683) (lf 368683)) (lf 12101532530700077006856) (lf 7047258211)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608667668) (lf 114912858317001) (lf 1957999)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 136904298930389) (lf 17249050817))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 109963645616186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 138555109113976) (lf 7449485359) (lf 7449485359)) (lf 12175256455500821782594) (lf 57731273482279)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228177943) (lf 6107586627) (lf 1076488969238724782)) (node (node (lf 14966579351) (lf 16912449543) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 52233044189211) (lf 3416479))) (node (node (node (lf 237573) (lf 3506487) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582280) (lf 15436611686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 99516071190675) (lf 3309923) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 761933) (lf 66527500755045)) (node (node (lf 120407060603027) (lf 14227767301) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 120960776315028) (lf 25233924152)) (node (node (lf 7084274890716363292816) (lf 14630920282) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405487) (lf 68725718605909) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 136349643374616) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595545760) (lf 139103053766861)) (node (node (lf 1302673) (lf 3408201) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 9445746396616225063072)) (node (node (lf 2080563219) (lf 3211631) (lf 2080563219) (lf 2080563219)) (lf 417811) (lf 16040730831) (lf 58830516477995)) (node (node (lf 12684861595) (lf 10200743943) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 122060220711062) (lf 16980353213))) (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 12886376500) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 6510338135)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (node (lf 368677) (lf 128657893703776) (lf 368677) (lf 368677)) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 10330428900450345598996) (lf 3473785) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996881045) (lf 123709085556937) (lf 7449960527)) (node (node (lf 6375596059) (lf 14630469639) (lf 6375596059) (lf 6375596059)) (lf 11658900734477227884572) (lf 136903762026649) (lf 141303956119745))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 3342685) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 1053955576194228418) (lf 13208364209916567371846)) (node (node (lf 7969822190145161576584) (lf 10200743941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103722518) (lf 51132995624981) (lf 17181819056)) (node (node (lf 53328528793625) (lf 11274616849) (lf 53328528793625) (lf 53328528793625)) (lf 7084401006900703232156) (lf 12765570287955625000986) (lf 3547567))) (node (node (node (lf 1286289) (lf 3440955) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 116561655005256) (lf 101716705222821) (lf 101716705222821)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (lf 1369121227842879504) (lf 14832771277) (lf 66527500754985)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 1761367) (lf 17181909208)) (node (node (lf 1335331) (lf 15435874321) (lf 1335331) (lf 1335331)) (lf 106115691421857) (lf 53332555767885) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 12886278184) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 123709890928797)) (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 126458199326806) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453701) (lf 6778806307)) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834773) (lf 14966972615) (lf 7181475917)) (node (node (lf 14832378013) (lf 12080021511) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 119311441764505) (lf 901182))) (node (node (node (lf 1220741) (lf 3408169) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 52232909938767)) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 128658162139236) (lf 12684992683) (lf 12684992683)) (lf 936859236700815496) (lf 6778560549)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 8265082710607389065360) (lf 13503516619794991923246)) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 136903761928345) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 136351925076026) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 1008928926440472734)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 12080021509) (lf 50031738740763) (lf 50031738740763)) (lf 3825639449) (lf 1531274456545771540) (lf 17181573296)) (node (node (lf 106113677910173) (lf 12483436602) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 14967087323) (lf 3227913))) (node (node (node (lf 1679533) (lf 3195197) (lf 1679533) (lf 1679533)) (node (lf 792726454291169416) (lf 125357748158536) (lf 792726454291169416) (lf 792726454291169416)) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 5436465223) (lf 57731139051561)) (node (node (lf 2214830107) (lf 15301640197) (lf 2214830107) (lf 2214830107)) (lf 136902151184553) (lf 1540282755446358086) (lf 140754200232120)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 141300197744825) (lf 68725987057693) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3391779) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 1695919) (lf 3244369) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 123159932829786) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101424440460528091144) (lf 7181459523)) (node (node (lf 711652314142883974) (lf 3473779) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464596172608782372) (lf 53331750412361) (lf 8389435469)) (node (node (lf 8117414157133615939732) (lf 1572871) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 136903762043081) (lf 17249050873))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 6376087583)) (node (node (lf 3422740499) (lf 3490135) (lf 3422740499) (lf 3422740499)) (node (lf 846773498580123812) (lf 136354877866086) (lf 846773498580123812) (lf 846773498580123812)) (lf 1663051) (lf 15369535652)) (node (node (lf 119307817394327) (lf 3441021) (lf 119307817394327) (lf 119307817394327)) (lf 4228325399) (lf 5704933395) (lf 16040911055)) (node (node (lf 10671579287) (lf 15704342535) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 9150593986187843141784) (lf 3260675))) (node (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 14362869846) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 6241787981) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 1572869) (lf 87421711769747) (lf 87421711769747)) (lf 8120639513) (lf 121510599237829) (lf 203416228479026)) (node (node (lf 106113677893785) (lf 14227767313) (lf 106113677893785) (lf 106113677893785)) (lf 4228341807) (lf 53332555817037) (lf 3260685))) (node (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 141302345474257)) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953460905) (lf 6375989323) (lf 1925227)) (node (node (lf 2214830101) (lf 15704342533) (lf 2214830101) (lf 2214830101)) (lf 1116998273120764072) (lf 12617996332616565440534) (lf 1925339)) (node (node (lf 87650737709102135901454371) (lf 109961363914776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 141300197728441) (lf 105181121531399715726917660) (lf 3227927))))) (node (node (node (node (node (lf 155655) (lf 3490073) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 141300197695665) (lf 121510733455565)) (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 9445746397716005191840)) (node (node (lf 2080579607) (lf 3195245) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 14027448523) (lf 7181459499)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 34638710399003) (lf 122060287959190) (lf 8389369917))) (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 663569) (lf 3342675) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 57731139264549)) (node (node (lf 13745439023113) (lf 3408249) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447589) (lf 14027448525) (lf 7449960551)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 123709622493337) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 3457327) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 12175328513094859710530) (lf 61029942616103)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973103820838) (lf 6107586579) (lf 17248936145)) (node (node (lf 14966841503) (lf 16912539772) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 51133398278171) (lf 3449251))) (node (node (node (lf 368669) (lf 3522871) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 15705047146) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47833655337027) (lf 1585320401323032608)) (node (node (lf 117108257235091) (lf 3375461) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 14027432139) (lf 57731273498697)) (node (node (lf 102815008776339) (lf 14228168788) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 118761551593620) (lf 206716307046456)) (node (node (lf 8264866511433774596240) (lf 15033171985) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 51133398294557) (lf 3244303)))) (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595480224) (lf 139103053766813)) (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 8486430125394151096454) (lf 6913040483)) (node (node (lf 5838659603) (lf 3285391) (lf 5838659603) (lf 5838659603)) (lf 3959840803) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 123709622509781) (lf 140754468700348))) (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 109963242962996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 111063963566275) (lf 53332690001951)) (node (node (lf 1712273) (lf 3473749) (lf 1712273) (lf 1712273)) (node (lf 499757) (lf 136354475212896) (lf 499757) (lf 499757)) (lf 119311039013061) (lf 7047258181)) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366442524836) (lf 14027432137) (lf 7449960495)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 136904298930377) (lf 17248821441))) (node (node (node (lf 40134926082057) (lf 3309873) (lf 40134926082057) (lf 40134926082057)) (node (lf 783718705347707014) (lf 125356808634426) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 1220629) (lf 3162463) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1053962173398221003) (lf 13208364209916567371814)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149972701069334) (lf 46734814781461) (lf 15973613744)) (node (node (lf 53328528777241) (lf 12080021521) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 12765570287955624935450) (lf 3383707))) (node (node (node (lf 1679505) (lf 3506491) (lf 1679505) (lf 1679505)) (node (lf 101716705222793) (lf 117661166649416) (lf 101716705222793) (lf 101716705222793)) (lf 56630687899719) (lf 123710025179345)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 14832738501) (lf 57731273269289)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 52232641470535) (lf 17181909176)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 141300197744829) (lf 68725987057749) (lf 3391763)))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 1695879) (lf 3342667) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 40136939708425) (lf 7181492323)) (node (node (lf 118207768879251) (lf 3359091) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 16040714439) (lf 7181475885)) (node (node (lf 12684861589) (lf 12080701492) (lf 12684861589) (lf 12684861589)) (lf 12819341499) (lf 123709622509769) (lf 770110))) (node (node (node (lf 1351813) (lf 3457321) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 123157382692916) (lf 2751782947) (lf 2751782947)) (lf 55530236715075) (lf 6376087639)) (node (node (lf 3422724115) (lf 3408215) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 136354743648356) (lf 11879686309) (lf 11879686309)) (lf 972888033719779464) (lf 13134550210374361710628)) (node (node (lf 84122774184073) (lf 3375485) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 5839167571) (lf 16040943847)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 8265118743802991411352) (lf 3195139))) (node (node (node (lf 110512261243017) (lf 3473717) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 138550948364346) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 5167996997) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 8120639541) (lf 1531270608053633044) (lf 811091)) (node (node (lf 106113677910169) (lf 1572881) (lf 106113677910169) (lf 106113677910169)) (lf 4228341807) (lf 999920078253801626) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828755251310133384) (lf 126457259802696) (lf 828755251310133384) (lf 828755251310133384)) (lf 98531217785703672605851654) (lf 141302345490593)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 6376005711) (lf 66527500509225)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 1540282755446358038) (lf 2072811)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 141300197744817) (lf 68725718556749) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3424547) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 123156577386536) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 99135754491495030974873608) (lf 7181459491)) (node (node (lf 963857191877664902) (lf 3506547) (lf 963857191877664902) (lf 963857191877664902)) (lf 11363464596172608782356) (lf 53331750395977) (lf 8389435437)) (node (node (lf 1302559) (lf 1572999) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 119311441666201) (lf 141304224751841))) (node (node (node (lf 188423) (lf 3195179) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 136351522422836) (lf 6912548903) (lf 6912548903)) (lf 55530505183301) (lf 6376054863)) (node (node (lf 5570224147) (lf 3539287) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 58829979623499) (lf 15369535652)) (node (node (lf 88520954912905) (lf 3506557) (lf 88520954912905) (lf 88520954912905)) (lf 4228276263) (lf 6107619411) (lf 16040911023)) (node (node (lf 12819095707) (lf 15704580202) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 9150593986187708924056) (lf 3293443))) (node (node (node (lf 237585) (lf 3408183) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 14631305306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7822338331541218279556) (lf 53332555735073)) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 663629) (lf 15503769766)) (node (node (lf 102815008792731) (lf 1572997) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 119311307415701) (lf 2039929)) (node (node (lf 123705863938201) (lf 14228267092) (lf 123705863938201) (lf 123705863938201)) (lf 4228341791) (lf 68725987057755) (lf 3293453))) (node (node (node (lf 253959) (lf 3195205) (lf 253959) (lf 253959)) (node (lf 58827026571307) (lf 117661971955796) (lf 58827026571307) (lf 58827026571307)) (lf 127007083520195) (lf 123709890896033)) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 7449731147) (lf 7449960547)) (node (node (lf 4093911069) (lf 15704563818) (lf 4093911069) (lf 4093911069)) (lf 1116998273120764056) (lf 122610110881991) (lf 1925307)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 106115557105825) (lf 123709890978005) (lf 3277079))))) (node (node (node (node (node (lf 286727) (lf 3522841) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 126454038577176) (lf 29139809902627) (lf 29139809902627)) (lf 7121298999747529801888) (lf 139103053766869)) (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 9445746397716005126304)) (node (node (lf 47830836387863) (lf 3309933) (lf 47830836387863) (lf 47830836387863)) (lf 483379) (lf 14027448519) (lf 61030076801099)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 118761685827734) (lf 208915598639164))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 6510338139)) (node (node (lf 1187977) (lf 3375445) (lf 1187977) (lf 1187977)) (node (lf 401453) (lf 125359358771296) (lf 401453) (lf 401453)) (lf 119310502125765) (lf 6778806341)) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (lf 103916265447573) (lf 14027448521) (lf 61030076833871)) (node (node (lf 2080595991) (lf 14362001415) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 136903762026697) (lf 17249018081))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 97926681115943859833552900) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 7969822190145161576596) (lf 139269) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973103820822) (lf 102157552558725185994768402) (lf 16040730801)) (node (node (lf 8191210140627843104918) (lf 10200743953) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 52232909905947) (lf 3482023))) (node (node (node (lf 630813) (lf 3359035) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 16644571256) (lf 97318121824421) (lf 97318121824421)) (lf 56629748359235) (lf 123710025212113)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 13758980293) (lf 57731273498665)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 120960574849172) (lf 206716307046456)) (node (node (lf 8265006124671624773776) (lf 15033573472) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105565935485086) (lf 68725718605901) (lf 3260687)))) (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933327044768) (lf 123709890928845)) (node (node (lf 1695889) (lf 3490121) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 123159664394326) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 7181475939)) (node (node (lf 5838725143) (lf 3309935) (lf 5838725143) (lf 5838725143)) (lf 3959840787) (lf 14966972619) (lf 130857655943338)) (node (node (lf 10805813397) (lf 11274616839) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 119311441764553) (lf 7449862207))) (node (node (node (lf 565253) (lf 3309863) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 116560312827956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613893) (lf 6510338127)) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 138553498501216) (lf 11879686315) (lf 11879686315)) (lf 972891882211819716) (lf 7047258149)) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366442524820) (lf 15101206733) (lf 7449927759)) (node (node (lf 6375596055) (lf 15033171975) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 123709622395033) (lf 1157563659344150720))) (node (node (node (lf 79790579942186610048679940) (lf 3375413) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3244383) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 1053962173398212802) (lf 13208337187768711561254)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 51132995510293) (lf 140753461969072)) (node (node (lf 10625473221738958618640) (lf 12080783412) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298010295745849426076) (lf 12765561280206010400794) (lf 3178761))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 119860189937736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 990906280989769924) (lf 66527500738633)) (node (node (lf 981886983952629915) (lf 15033171973) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 52232641470487) (lf 140754200232120)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 106115691389105) (lf 53332555767837) (lf 3490067)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453641) (lf 6913024067)) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286613) (lf 16040845519) (lf 8389484621)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 136904298930391) (lf 7382745150))) (node (node (node (lf 1613957) (lf 3506473) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 125356405981236) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3424599) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 138553766936676) (lf 12685025453) (lf 12685025453)) (lf 972891882211819656) (lf 1876164)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 4228325427) (lf 6107603027) (lf 16040943823)) (node (node (lf 12819112095) (lf 15435874311) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 9150593986187843240088) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 13423345736) (lf 31338833174537) (lf 31338833174537)) (lf 125907840344261) (lf 1843297)) (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 630859) (lf 15973802182)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825541145) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 123705863954585) (lf 1573009) (lf 123705863954585) (lf 123705863954585)) (lf 4228341791) (lf 1810525) (lf 3195149))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 828759099802173576) (lf 128656283091016) (lf 828759099802173576) (lf 828759099802173576)) (lf 98531217821735768159698950) (lf 123709890961617)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 7449747535) (lf 13282196222757368004680)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 1540278906820018198) (lf 2072795)) (node (node (lf 6644097059) (lf 102264782405656) (lf 6644097059) (lf 6644097059)) (lf 106115557171377) (lf 68725718556701) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (lf 5570617411) (lf 9298167940976811278492)) (node (node (lf 139273) (lf 3162451) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 126458467762266) (lf 3020251173) (lf 3020251173)) (lf 12101532526851584983048) (lf 106993846205060452603936802)) (node (node (lf 963857191810515078) (lf 3539315) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363446580124630417428) (lf 12396576851988690042896) (lf 1639368545190641708)) (node (node (lf 2214846491) (lf 13422362631) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 136903762043033) (lf 141304224751809))) (node (node (node (lf 319495) (lf 3244331) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 138550545711156) (lf 6912532515) (lf 6912532515)) (lf 55531042054213) (lf 6376054815)) (node (node (lf 3422773267) (lf 3359067) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 58829979639883) (lf 15369535652)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (lf 4228276247) (lf 5839151171) (lf 131407411994831)) (node (node (lf 14966579355) (lf 16643981319) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 1794139) (lf 3326211))) (node (node (node (lf 368657) (lf 3424567) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 15033958496) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8412634141899923931268) (lf 1585320401457348688)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 6241755205) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 13422362629) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 121510330671253) (lf 25233924200)) (node (node (lf 123708011454621) (lf 14362001425) (lf 123708011454621) (lf 123708011454621)) (lf 516143) (lf 53332555816989) (lf 3326221))) (node (node (node (lf 385031) (lf 3227973) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 123709622460577)) (node (node (lf 17044108140563) (lf 3391851) (lf 17044108140563) (lf 17044108140563)) (lf 434227) (lf 6375989319) (lf 7449960523)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 1116994424494424216) (lf 119311441649815) (lf 1794235)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 141300197728433) (lf 123709890977997) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316e276846098b31cf43a84c57806a00dc4b086f318ab1aec4ba4c5386ba31460268130989f313453a86f31441313637286e71429312e3bb8c498c4e2a8a306c1b503821032305c60d0c15311e1b881e1029531162d7868898870f041974c4189021b5a61fc5930b0d30f63248680959311642d48ac896231cf45884c3b8906161a61cc2fb081130de585875e986b1d4c16c87489867087435c4c31848a09d2617c1fd065930b65e3875e9857244c4464c298e761b5a613cc1b1771309631286609847114c35b4c2184461ae260fc3d917812fb65f6897a983b2d7c4924c1b915e30663b087c91259305e2318c1584661b7a609c2330db1300622c856497c30dbc3b74bdd92fe2f745f08c0697df2d7c2ac4bdd92fe2f84031894b17ba254c6008967005a00ac17f831f10ae1f24457876b0b562fba600c06312962fae2cf876a97c330044bf48b7925222da5eecc0100c6252c5ddc36f0ed92e1e5788572970b24fc4594b7786de2cd62cf8770928f251c4bb40638212018a4a3cb4512e521ce4998872919b11b4365406380c62cd44bf8361115300b401582ff16ed20d627a8be08f8f0d945de406392a62e1c03147c386ca2e02031c02900562cd44bf835b12ce03f4082895b17ba04c40e48063128e1d8c492892b0f861f1c4548835111a2eec3c987950a062fac4b781d110221ecc466864116522e125ddc02d00520f4c1a183d912ae0eb4206840b05d20d945dd4c118c221e325c3cb8712cd2ebe017802b175d30361d6832c970f254c4ad8b870f5a25ba5c3c02900562cd44bf835b0ec624b43e488050262072449587c7111a20d449287c3115203f45f587950f220f4c1a183d90e46255c1d68c0f129e2e1c60686d712ed303e1b282fb080d30360168029170e09844bb86f50906257a5f5c02f005600a4311865b0cb215644b185850b16163c2318bea981723543e0c0890f821faa59ac109166930261cf838c966b2cd46008c07869e1db259ac96718022cd46034b918eb2155259ac59112c6165c4b7895b005e00ac5c88559115e1f2442b876d166a0da417f8952980f30043b54c05884e1232601c72f0f2130063d4895a97ff0bfc18f4bfd81fa2e0a41cc92f04c21f2e3e5883897f72b4c3c34bf996d22c5a5a2c02f005a2d12569cad310a52fde56988aa97eb1a343654bf388da2fc634686ce97df2ee44b14bed8e2225ca5f5c49b12bd2fa624186d697cf0b8404e47c58f8a236a5f2c6390e561e625eec8050f922f725f1c62f0cc62f8627b879097bf0da43b74bdd925a1d8a5edc93910a12cd6016802b16692f66374876497af14c43a94bd59116239e49c88e697a72b8c4184bd1925a2f3e46f8804979b120c2c44bcb8e4a1b4a5e4c4550ac12f1e3e28926901324c44044bc58f2a140c3c94bc3811205643f1880b9266202a5e0c62b0f292efe2b985010f212ef617d840e9777096c4a74bb9805e00ac5da4bb788b601d25dac5350aa92ece42a826117631f1c41a444f889e15825d7c5ed0ab12eb61b9876c9757188c3c84ba7974e1d8a5d4c765174f1e1c5d2c925174724e449b4ba18b2e2e7e3d5876a973b16443b84b9b8b221dba594c02f00562ca25ccc5910ed52e5e1b4876c972b166c3b54b9395c6213a5c8c5d90bda25ac3bb8982971f1f0c4784b8d8c4e1e525c5c6230b092e1e3758b8697131c8c3c94b87805a00a4592cb2504c12d065a08834970b258c2c68b838b0a188c3ca4b3f967e216a5c0c2fb08212dfe39186d896fb2dd418d48598f9621625bdc37316f30bec13b4b7396e622a25bbc31f16eb21445b9c7c316e324943b14b6f878601d25b6c765124a24e4428831e96d71f244574b698aaa23ae475891311592d9e18f8b65915e2d8e46f885696c3222c5afc93911512d761b6877096b72bf442a4b5988b21afa5abc2290d712d561b28b53875a2d425a5c68d16952d46114832c969f1b2c5a6c8ef12452d2e017802d0d6a2c2c3b24b498bba1e1a5a3c46b0d952d1634686b4968722345a0c91312552cfe3e689230ec520b6490882c966b2cd43b64b3d8716219e3e6886696770c0459cc02d00560c7a59bc483164d2c965928834966b0da418f8952911f1f244474b338b4e1daa598c4710ae6140c3654b2f86d22cb63d4876c910b24844424b2b8d2a1d6a319c53d0c6611c42b94b298a6e1552593c58f0b0d2c963e3892b0ec92c8e3e689230ec92c863b28b099612214258fc597163b1e9c3b54b1b89061b72420c90d10812c66180839f063523be49f88ee962f10fc35a4b15877a01d2589c5910b092c3e28a8b0e96231cec04e4b0f85ca0272586c5750212280a585c8e7161324e44924b07821e043456c4b059406036451a4b0390c22c0648988f495ff03342a94afd8f8e23aa57dc109068d2be621f855095ef08f41a24af195e222ca57ac7c310a20c72579c0d30aa52bc63e688a695df1f34459857295d300441098ae88c17182c03a4aed8fc61ede03487b70fad1ec63d8801095d70044574c0690f6224c43ea4ae7868a2b964918ae3927e216a570c7c111392b7e1ec879295bb120c2c14adb887e29c256cc23f04822b5e00880890f6a24cc3f14ad58fc60222569c7c512752b4648a893f12452b3e10286bc959b114c35e4acb88b21ada564c0f10ac92b1e5628ac706b208a45094ac7869e0cb4562c3551455) (q (ReplayFast.packedGroup 6 0xbec3f54db9894e1ada6dbc4630dad364602a85b302951b7e36f8a848fd731a43f58399075a100451782ff0f522a246ba875f124a248c49c893f10a2216c18d8d91040a08cc13c834900aa2b8608489fc8fd731a424889db1346101c0e487a915121d7c493892911b61e8c3d68a8b150232bc3158be31ada2f0416786630cc202242f887eb15c2147a6dac04b00aa27f4084835b025d36c62d987709b531c946cc4cf1995e2a02634ca7d1b522a142418c6916a633c436e86d7145e2a24119872305fe0d543b08923127e216c1a480fd1b5f2eac2c54c6994fa36a4542848318d2324e649858a98d329f463489dd134a36a4542896505f6120c204840f1b5e0eb41d883af036a046c0f2801f0b2a08c42c182710c92092404e4c9399262eaa634c2fb150629f46d48a85134a27746d88779151631a42008db498d3120c2038c690372162a6d8c9dd134a29f46d48a8509061de45458db11b6b35ec39a8db38e222a1a6d8c1b518d136be241859d00aa09dc25b82490b0e160c08b8509013936b611f86990d9936ae22b86be9b5327744b28da305f610246d3c3b1075e01d46d2c52d0ea5368e3d68da19502367e3bf877d14fe2a1c6cec6271b371c943c84d998efa2a1a6cbc3991b2b081418d4d93889a1ada6c8c39907fe0c6c10282709b1f1de45454d8d846609ba6c5c4010ea5061e0d9818703c936263d6874a9b0f07243314d819b021b2a6c2c2fb0e95360e29e8a7e9b031d542bb4d7f8f5a35f629887509af727744b2840707620ebc03a8d798a5a1d326bbc4570d6d35d61a78355145e0eb42034d73860e0f641c64d71838207145894d6f8dd211b43af8cd30af134ae49d88db0be634ac3c34d6d87c235ae31f87949ad3122c28385150e99359e1cb877d05be0a5a6b2cb090635186e30d861900e9358e30a861700e90f2e0388073079535863718761169a1b3a6afc0370d75357648b875a9ab710fc5374d598aa22d8424f4bd597aa127a5f3c04717cd355e01980370ac9355629b8af89aa7084421f88ea9aa30b5c3a74d4f8b22158a6a6c1c10b15337e346868f1571325e64b8cdf1975352e49887e09a9310a42654d479546169c5374d458eb6337c2b94d43806600dc2b34c87990e22ca6a0c72319d534fe180831a91d7154447586b49a7b34242b94d3b8e4632ba3e4c0d90f9224f269cc3430f2534de49f88b30aed34d639a874c915724a445548e9925223a2401c929100534ce3d4876a9a631ea45ef4d2f8b1e2b72035c06b13a602b40558d2d992a2b7a695c17d0cc134a634a872519d5274e3bf89d290cb21e44324d2781fa162a692c0d90ab1348e21f85589a430dc42034d1f88da34762b986cb1a132c0445c47899a12161233cc2470db1174e5d2876080db24ac0268913111a127a035c06b00da1e2430f85d3015a19e405486890f5a275a664c53d18e11e263c48cc899f3121c2c14cc9999233e268dc75f1a3330742a84cc98e4619e44f185d3015a02a466487a10d1133264f38c7d8c4e1e4233cccc90cf231f25b1c2290d7522be4578b630639345e49287649a2b33841a34d1386861b42688c347160e0d123f2c7e50111343e2368576969f2d3c3af4cc99992278a686c53d0c4a32ea664c9e70c4e3322685c7a30e9d2c8e591885a91bb237c46e4d0981fa0d1a683c53d19752fee5fd831a9a0b0e7c3c345d38ba6188c05680ab0f22340e39187508ba7023c04586690ba61942680c3d30f2933fe5d188d899fb1a543654cfb819a33ea1bdc37b01e20e0267dc42f0ac933e605680ab0e9d33de2cf8be099eb08a413c4cf38e461e42678c59b0ee133be1028ced81b20c7a675c23d0d991f363e6891505fe1d6a5c7c23d0eb61b345c7891690bf24a442f48f3925223ca674c21106362d6c58b4ce787b21e62672c3550ec5338e06c8b7396e6154a670c8bb11be218a66fc8b51272245a578c53508da10fc2b98af10aa133761ad87628f8b1f144934cdb863e215c3e4c7c9115e32da5c3cb87196d3366108832299af14d46664cd586c63342669cb851245334637a8764999f14d465d4c19983222ea666c0d9196e332e45381090f9a22cc2ba4cbd997a0c72664c0ad0156331e64a8790998b0e6418d4cc38bae1a1a660c5350aa132fe5c98346997b2e144274cbb821215d261bc6ef186e2c5a65cc36d0ed932de29a8552996b072c3314cb38dc62b463ad8ad10ec932c639286ca995f18ac3c84cad860e0d1a655c6e30ebd32a6378875e994f14fc3d84ca58f461e32651c5390a762baa650c765193f2b941a34c9d8f361db264dc12f1933216c49f87fe992f0c1c3ad4c958e461d32649c7230dad12562bb849502591ed649987b495db2bb40444c91821215da647c1090691323617f834699171c3426b84c299131c943664c878f9a3216491875e9907035418e4bb581b22ed2640c7d500d131fe311868698fb02b4055875298f72e943b14c798a6a31de06c85528f670d843b147b18f661ec263ac3d318e70e642064c7188da15ca637c75f01b224b45b5855298db036418e4c6b81121ccc3f488d3121d09fe13f82830b9617240a88155098212f45754c6996221b5a633c52f0ea52dbe1e28b6e98cb13a435b4c638e7a092c36c4c29891230a2630c4ed08b9317e01184870dae1b7439e824c98bb3174538859714d931762cd85ad151d) (ReplayFast.packedGroup 6 0x2014241858a99e330e4364c7e10d82124449383fb07f21e8c3d6873515162a0454387930f220f7c31786c8900b2a24248825113b6258c4d18a7d02121d8c496879111be18fc4028cf116fb0f7c3c94b53978e1d8a49bc05502991f863f08a8505f62f5c6d047e1950a0fe44ee89650f522a243718a8311ea24dc1cc83ad07620ebc51787e100e924de54283f90f522a243718a83124e26944ee89650d6e1ae42268457044e0874012807502c2359a493c87d1b0923fe31a879091f72a046578a7c91eb0d3c1aa8dc490a724a4429487d87f61eb46e18a8090b7089c35c47e3927223fa3f0c2ff08ae1afc1028b7c87f70bec1fd47d78c5622ca1fdc3fb0dbf1c8c3a543fb8e460fe44ee896505f61ea454486df07320eb41d883fb08020ebc5178d7500ea0bfc3eb8a6b0dde2a0c3b189250e9a24e427488511b291f5e3918d7a8dbf1e8c54587a915121eb454089db12c6268c36f834f06ca1d8c517892512460bfc49c893f126e216c6ed8ddd1b321be66f0872b01121f8c49987d70df11b7e1fc87a915121b7c3778a830f5a2a0437487a315160bec4ed89631346101c5a981c9145e0bfc1aa8763124a249c4918939125224fc49b88db10b637846ed8be31bba02243f187e91266234c3eb890f0e661be638c871700d11b7e3d68a810f462a2c1fc877d150e1c94396872b0d9309444ed89a31bb602243f0893111f61c4437c44f78a7a29f21fccd8f1b2e0bec3f58a890dbe29ac43e837113fa0d9451787b3124a24e449b834f0d9227744b287910c4613dc54088f507320ec41fc83af0f0e01d42eb8da98a5e1a1a47ac6df14d61fac544887d069e0dc44fe8365145e0bec6cb84f715021ecc3c983e1125a237c402892b122623d44928939122e1b2420681c903b21d2c17f89a513b6258c4d189dd1b522a1c5888a850d2a2cac36686cb083e0d0c2358ad9019e04aa6d4c7390e6e02726cbc72305f61b243a54d819b522a1243ec6c90fd62a2436f89a513ba259443e8a8105f6102420783ad03c228bc02c82ff06aa1d84492893910a2365a6a5c1830f0d21f63f58a890d921b7c53589db12c6268c4ee89650ebe24944938939125224dc42888db05f610242078399075a0ecc1d883af039228bc545807505fe0d5443e831b09a20aac6ed8de10f262f8c6e84cfd9a960222446c46d1b011f562368cfc8d931fac54486df14d60bec3d187ad15162a043ea834f06e20d944fe8a2f09ef1d7c4928939126e378417f89271252376c491893f10b6236c4958913111a214412889db12c6268c27b87930f220f7c31780890fc624cc3eb88251bc637943c383a500d2137427086650946049c0948349063e07b410b44f785fe1d7c49389291bb6248c49f885b11b624ac489888d124a24e4428893710fa1b2431784f70a02197c250878502520c72364c2ff1bba1c8c6f089db12c6268c04487e30fd224cc46987d7121e37943c383a50e9a01a428c84e10e2e197c24c87330f1e1b241a247d58f5a2a043ea8dc29bcb17c43c280691baf0aac18d47d58fd62a243d68a810f462a2c36f8a6b0ebe376c491893f10b624ac489888d124a24e4428893705f6276c4b189a31bae28bc17f83551bba378443e81c9080e0e643c3831d063617c432e82ab00d21f543ed8931121a1f8440b8089039e140409484a090fb1d7c4928939126e3784491893f10b60bfc1aa8ddd0e46249c4948ddb11b624ac489888d10a209444ed896313462f8c04487e30fc224cc49887d710fa1f3c6f1874d0a32198c332878f0be21e142238347063a049402744478942128c20a84469bc71c6c38e80689bc317cc6efc3a70f0d377616782cd0689376e1f08dd98c621e526ebcb53150637563888d989ba703541d3831c9ba30f7c5764d959b2a1afa6e7c18306391f7603488d30fb9373631a853d0ae5372e2ee8a7e9b9319fc3a94dc596a628ba6e0c6b7085e12626cfc1b9081d22ce17f810906a60d2467085788fd70dcc59646df8fd60dcc544837113fa0d9451782ff04a212441a786df02121d94491893f1166216c1a389a312c6276c49688df100a0f7c1f08cf1197614f46e04cf18c5618f404487e70fc2243449888170f9e014c096812f01aa074236fca7d0dbe2a142418dc50efe1e4453f86230c4e160c2ca8a808dbf29f46e282510fd60d3c1b98a8906e20d9451786df05f627f417f84910eca24ac48988f51b5a24b446f8805124624fc42d89251272245c4ed89631346369c20681c90efa1e4c6788a8706861a545958d9f083e1b2a6d3c9dd12ca369a6e3c1df0819371636f8daf8e4636126cfc12f0256014c06787d10f6b1ed40084cf186921b4407e84631b5d1b7e3f5834f06e62a241b28a2f0ec2248c49f88b310b60bfc1b889fd1b3e04241a483470dbe1eb467846df84660424391878f0af2118c36486de9b3f29f43d68a811b3e370e63e8dc18efe29fa6cfc7231b3e370243fc92110fd37065f48a849b7f0b0415f83449b6b033418e4d978812365c13c4d8d926621f23f5c2fb0fd531a636c8a848fd731a46df89fd02121fac204840f07320eb40e48a2f05fe0d4c3b68a890eca2494491892d127224fc46f885110b6201418d83491b6a08146c64dbf85f601543f5840907320eb451782ff1b622a241aa875f124a24e4428831b040a09e26dec1ff046136ee02a81428fd7))) (q (q (ReplayFast.packedGroup 6 0x38661ec89b8959f10bc5674e178dba0b8c70ac24d1c2707f435c4e1181b2383e2ec85529c1b081435c4e0b87b22bda704c15901be1fd44064e0787b20d1a702c5150915380e2318cf30dad380628c8dff8e461d226fec453085937ee28385329bf32b5438987b69bef1e543c8872b0e261c541ce8df587ba37ce1ed8aec9be30d7c3b14def8eea2a826f6c3990f1937ae0aa8aea9bd316ac6d34de78fea1f626f2c0a50142198a6f1c2ff117d37465538a910c4a2a726e2c9e3003a006400d88de9b87111400888809b7b0c0445f4da786ea1dba6afcd5f02ad368e3fd87e49b431a3c6ccc7751555365e0e787bf102d36561808b5f17b622fc18f8d3f0d221a4c06d80d307361ec46408d918bd6363e22085509b031a3445f4d7b950229fc3128a7c99b7036466d4d75938a26226b4c811039d357e4058ad49abb14f42ba4c898cc22f8c2f58aec98b7284c1af8a2a98971d8c5a5c35906aa283a4e2c9c1153618d454749c18c4e18ac54649bd98962ab24dcc307068926d62b284270b0d26c655685dd154514262848513096d26b6256874c935303cc1df832e934b04242bc49a186b60d644f9499d86c601341324999809201142c3450f8a1e133a4cac695191126464c48a40931b00d46af498987b21e52053c03500660cc202dc0a700b526160848a0092fb25e430f856092f315940cb85609287012402386e08ae315c41a4493383fe24ca49fc211163124e62d3877092670ac411649318dc62d2a012c969004924a64b2892892432574490491f930a247a48ec9711239246e4c0891a923325f448c491592c22452489c955122524364a6890c920b25e448248fd92ea23f2471c95111c523864ac88e091bf25b446f48d39292234a021c031008500e64a2803890ef009c43b409d806a316a02dc03100b5015e018805680b300c402c4051813e0142027c09f009d014e04f805280a300ec028404f8076013a029c03b00a5007600e809c8037006c04e401980320272012c9a9004924a64d2802492432674012491f938a009248ec9b10049246e4e08024923326f4012491593420092489c995004924364c68024920b26e401248fd936a0092471c991004923864cc802491bf26b401248d393120092049c093004902460488024809301240124047808e0092021c043004900e601c802490ef250c0124095812a0092022c045004901a643b8068802321dc008408991a602223dec8d30f791a7e486869e8fb724343ed47bf921a1efa3ddc90d0f75206649088188f7324843dc48c5924223f2413c921104d1fee49087fa8feb24843fa47d392421f4a460c9331209224e4998892907b24cc41e4825926620923f9c9330fe52076498881c907724c441d489f9252227a3f6c9290fd922fe49c8d5c8fdf24e43f740c39272030a45dc939118121a649c8868908b24fc42247e7927e1f9a43cc93f117d1fa643c87e890df21e4437480790f2201a3efc8df0fbd229646f88c49147237c45d42d192260b420fdc91303f51d6e48f875a914324743ad489f92321d6a422c9150eb5208648d875a8d3f238434f481f91c61a7a2a3c8a30a8d207644f8546903722942a348199142151a168c84505a107ee40f81fa8fdf206c0fd47ed903a07ea3f4c82103f51f9e40c81fa81871fb406147df8fde030a044c7e901111f6e3f3808880d31f7c03447d98fb201a23dfc7db00d100463df80108f7b1ef400847bb8f7600423dcc7b9002133a63798ce898bf007462f4b07807a2c1a56cc03f15b135863b18aac9a9301246b44cf18d1a35825e5c695179531861bb8d9091530d544544111807a0442175c0a305d5073e05081ce83a302840e840df8056037a10cc02d043108560168214842f00b410b4243807e090a239c04108e511de020847688eb010423a4445805e1112221c02f088501460148050809f00a40274521814a148228fc0a50a3d014e014805281bb00ac06e4c5b856236f2616c369181930160248c04962300dc6304b0f806e316a247c049091d122e024848a891b0124246405b8086016a299c0ad0a6503d601980f481ef00cc07b40f9806603e217ec0ab05f9078e05481e280af010c02b41e9815207a202cc04300b1079605481e493bb0124587411b808a046a08ec04502390936023824c823f011408f445d806e117207dc03301f5079e05481e6849f011c1274461806e118222fc03708bd08c601a8230845f00d4117422d806a08b20c3c0a9030d23d62738d488d9301540a543f987f226944ee83e307ca027436488f505f62c443a88b2b8a0e1b5a493c4890dc1245e343868103c216e247dc939122e2caa47ac3f907a636043c9487d8a2e14243a848518e96142c3a9480587a61e4a364c3f90f5a2a0436489dd134a0f941f1809d07a630a45e08a7c8fc31bbc61646c99b462a121fdc35315f50fe617d86c914d61f84542892707f226944ee896510fa201454486ef15061cec58888f507f60d9451782ff0ec6249449c885111f60e641d883af063601d4102875309d21afa47dc9dd081a07643a98c650a650fee49386c914d61f84542880513ba2694588887d07f6103c0ec81b9036a075447d85bd0b09201643e8bac8fc30fe437487eb15111b2617d87e10d92369a3f0c2fb124e1f84364840d175a0fec678834f06e227f41b28a2f134a2774588860d0372) (ReplayFast.packedGroup 6 0x1ee440787e502b23a4616483929d1f1d8c4928bdb1cd62d7c3c887930c6218bc1ed8e8d99fa1f9456a8c811cc210dc3dc8e8b8a76034c5b944378a7210dc2a84da3868e37746d181109d1310bc35e4e879022204c67e8e611d0b20d432f4e838d1e2a52740c9691c9a253273fc5b30ed539f629c869b113d39ee29a85749cf314d444f4e6b86020e7406d831c9c13135470487771cd539de0dc840c9ceb007400c80469cd72b0c5138a8b1312188c3158125953239ac5138ac30c5618bc318862306be1d8c4928bdb1cbe248c571892b185621a41808adf0f1e04941ce87f3863a05d41c641258e462a645ed8a2715860d7c4c189f113862a2c73b831f068e0d146ee80b1046608f456a8abd0fe61edc69786e101be29ec23181251ce939de3918a2715860d7c4c189f113860d146ee8233047a095456a8abd0f6e34bc3708a7b08c639d628e84a09ce7013413141298252098a738c4d70e1939be02684a29cd71bac37a8abd1a5e29ea723c2110d1a1cc47234df98e5a37e2724c2110de22c865908d3e9c1313543bb8a8b131218ac5cc8a989b430b245e14d958166382226ac4d5103b392451a44d5903a36545578a1d1b422ab41af8b7509a9399e3918baa89ab2a0450e8a9b06be14dc73384d516e62a6c31d8639150228741af853701a639aa736c6970d322b5a6f9c63b0c7238ec6f94e6b93ca25bc4d783010ec624945af88bf0aa2106c6cc8df38d3a1ed47328ad489ab2a0454d8a1d1cce397c1af89e512de26bc1808df3063a0e7426a4df395022a6c50e8e671cbe0d7c4f2896f135e036c26ac5370ec624945af88bb0aa2172c2e487950f22054c26a84fd1be5399e50e8e5f13ca25bc4d785e10bca1edc73586390c76399a735c9e5135e1e543c8877507ba0f6c555872b15a939a62f08d8e9cb31cd436b4da1903a36545408a9b0a6e28745578d751cb236845538beb14060364734885716d6389c2aa4e698602383418f4e678eea2b545558e6587b61cb43c94da1943a0c04732884f1b422112732c2111cb20c0418f8e6381b2396e52f8e4d140539661a7835d0ede167c5014d95903a35d47208d9506be262431386310c5e29fc4b589ab13c22a943b18925125624b45af8bdb0fc62ec446e8e5915aa1f9467e8811108e396c72f8e6118ee15442a980db0f6e136471b4e618bde17ac3db4e5f86be38861808e209cb71f4c53f89e1135625ac1af83010eaa14e429d87b9040e0c7c69f80db01b2152c1cd81cf0f6e199428c851d09a60144175825b0eea1d240f98aa10e461c3272bc31f0a9b1d542a686b49b2b365470e8aa49b2b0c042b589890c4e18c43178a7f12d626ac4f08aa31b2a396456a87e519fa36344428beb14020d7406c8e571cb6394463b820d114e22b445888451856216418e839d19021dac2cd8a6f009a10ec28e84a309361bb421084769cb703641ae83010cb217bc2f58c8107360834191884f10ae21145b58bcf0aaa314c20d84449caf18c431383010a7214ec72b89ab12d61ed4103880b13c20c041ae80d9063e1dac42788570b36219c5b58bcf14de1564629843b039a1edc0ac839b1ae539661ed87930e5a37ba72bc9e1135625ac32c854b0bde17ac72a8e591cbd3956103820d194536563138301042239546ca8e511cbd365672a86270cb2397c10889e1135625ac1ae80d91b2a200472b4e558c4e0c0472d8e5f04220d7406c831f10ae2dac2ac843f1ca9396e32c854b1cb6397e5f58a009cbb2d6c18f4e5b842239661ae831f10ae2f3c72bcc531cab2e5453747078e0e1722729c5d90a6e0c041ae80d918ee229c458887910b2172c1c2831c9ca30d745b3c0d916ce31da727c5390a761ec2726c59f1b4d38f63798b169bef14dc2ec8af893c703644f9481d9aea278c40e89af155e25bc4f28a1d15362a9c51a821106022e64556835f0de21d84492892b17b62ec469f839d07361dd4555868f1bee33ec31c863b0b26163c3898a0314e21f64640899d1c7a0afc67e4e4b8c4603f4589481d903a392670e8a329c8715143dc481d903a390a723c6b515aa13843db4e458e4201a44844e439312189c6f78aa4903b2074720ce1d143538f63478301117e38ec2a287b904160a0c3f7481d93c620746ba4df784220d7c3b0892517b637dc69f481d903a26243138b99154538d64f589b715d9207618085490ad60d7c4c48627153a25ac4f0868f04221bc43b0892511ce2f6c45f86b506360c7c05b87130e2a10641ce881d190138a61088cfa9c3f1bd45394cfb91ce2f6c35a8cfb063d278e6ba8e1f1312188c4f189af155e25bc4f28a1d15362ab451a877506be18e431d8aab1c5234bc71e8aa89c532ab41af89e713ca25bc4d78a710dea1d84492892b1c6a2aa47148a5e93c726243118d750c4e2a943ba8aa113c634bc71f8a9e93c7278c3ba8aa11c7e2a7c7148a5c9c7f1c9456f4e3d8dd61d844928e35125538ee34d8e398a8622fa71bc1cf0cc938d658083010d2a22fc2a285431c661b3439487e50f720a0c10381fa9c6708ec11b8ad69c63164c2b04e2f9b362aa2716c6f5159629c22edc5db1c57147432f4e29931a30a435b8e2508b61d4c5b782f90c361e32713c42f0d6d389663285329c470d7c3b04e218736083418d4e1f973235d270ec62713112bbe577892284ff21ac461827f0715386e45d87030b91)) (q (ReplayFast.packedGroup 6 0x219c59c8d3f1c420c741c6838b17821e4c3ca820701660b243188159101a203c3fa884101be0a1c384889f103200247748b9913bd241e3ca8d050bae1d74180839f0c5632fc48389df0b22353c5fe80cd15e932fe5ee8cbf1671241e318839f167a34142f887f30602241c3df8005007a203c1a3815910ba21a41c647f386020e7c3f94ed98b7e0c041cf8ed9127624d44298bc710ce2ce469f8e21063a0e341c58bc10f261e5410380b3059218c40ac880d101e1fd442080df050e1c2444f881900123ba43d989ee9db316fc68285d71db21e5477988a912fd3bce76189071de31d8c4df4eef9dce3a9e1a88301073e3a9c3f9cde1127624d442988670fe53a9e3ca89a313b6258c2df83010c56241c7748a7d17463a9c4fe4eed809a29aa775cde115a6374a774c62f0c620c041cf8907127624d44298867063a0e341c58793019e3682483c62f0c620e7c68285f1167a1edc3ee8ad5120e1e4c180839f0e5a0b241c5871f10d6214c49f4b3d86022cf26f3cde701bd3b9e4ed89630b7e2a241af87631d870c041cf892517462f6c4348d051bc20e343ca85f10c623b0a715c5f11c553b7e3db8edf15a93b9617c87529dc71c9455d4ee183aa050a76fc62f1c1220d42f88d970cc53b7638282869db700ac014806302593b66180839f13de276c72489e9013e02943b1892512562f6c615831d019a159c217845913b21bd42514ed790ae2f3c0964ed590d634142f88de107b60f74180839f1a7e388476182070f6e1f741c88ad5108618bc14386f90f213b4e22c85609da334fc7108ecf840e2baa766c4530ac13b0e1808e21063a1efc059880f02b1151e005800f0a8d3a165ba8e5e9cc7068c3304d6b89aa0f647428a1d1d8a3b0c731835d14be280c7268d6b151d398e3ca8301073e06ac31f838d151e21ac4298e6306393b0e50e8ec306a21e4c765c301073e0b241c5886b10a634fc49f82051d931ae45534ec3943a16fc4d7896f13ca0d447614ec7860224ec49a8853113e219c1c6838b03f21c241438065041a056406983209d872f14180839f0fb633f44078ec31a0a17d42fb8c81167b38841518b3d109d3b0e180893b126a214c4338ec307193b1650e8301073e2ab41af8d61124a21a41c587930e021dec5554e8586020e7c2f68d05126a219c1c6838b0f261e541648e8518953aee38482869d0b17b468289350f2a18bc3188793073e0c04433838b05920e3449e88dd1276214c4558ba30b7e2ebc5798e851396263c3ed8ad5101e056406d83210aa607bc7554e8586a23a1275cc0db06413a164558af30f2a18c43c982c91782214c1808d3f1cd6388418e820701b23ae47538eba989718bc31885ed1a0a24ec5e38e8518962892742c5bf1d093b0e1808e6b063a034c0ac4e858bda341449d885311560c041cf8baf1d0a0d7c4df89ef15aa202c579815901b60c842a982071d552bce29d8af29d0b17b4682893b11562ebc49e88dd178e214c180839f0ec634fc7358e21063a26fc4f7820701a63a12760cb0110412efe31e8bbe9d7f14042b94ebd8c7a300a75dc9a713be3a1275cc9c713163a12758c35f06020e7c492892317462f6c4348d051cbe34fc735831d09c6081c069854b19021f643dc8845101220ec34d8159050e0e42742c4371c1318bc742443799fa10dc56a44d589aa38247584eb78d1e28ea75ac2cd13713ace21f849e995b16742c280fd19593ac63bb8a3e9d5f33f456a8e611d5e3aac5b94eaf81ae034421bcc81086e1ed2756c89315a93a8e34986910f69382626a8e091d431ddc5574e518e4a2aaa704c4d51c123a845138ea3141a03641ae898313e2270c1808ead063a213c42b886716d63944103820d131218c43178eaf15aa0f6c1c582c90f253abe7308c771d5714e429d87b49ca30364180835d0b7e3aac5618ead063a215c5e7884f10ce27c44e183d9071a0e2c5e087950f2606ac1648a990c4618bc56a880b1ca2314c0958a7b01fa166c2c24e518356073432c81590a76394232ec857179e2dac42a8c2b15fa0364026843f1d36314c32e84a29d5b3ab41088e0d156d3a2674485549d5b0d7406c8301063e215c5b5884f15c60e6c1ce898313e2270c1ec87950f2618c43178347068a3774080823519fa2b543f287b91902398421b4eab81b20d744f889c3060216fc3d9892517b60c7c1ec8e929d53080414a4ea3944e0d447518a689d4f167c5fe4ea38b7e289c7518ea715852ff642e8bfd068d2e2e07e8b8a9d4f3934752cc1f15313a8e4c189f11386048474783d91d3d3a3e3b1892517b63884735892d11ba081c7498e8f07ba0f6c3c78c889d431ddc26a4c3b8b3a30ea743c43f0aa9322674381cf19113a7e1808763124a2f6c18f80d901a638847358b39125a23744958bb110d21e4c3ca86310c5e3a7c7468cfd15aa1f3c40888471902202c73081cf02b219941c9851d03e60144175825a9d3f0b0c16482cd04b60e4c12e81590dea20343e980509d3b027c05182649d3710fc37985510eaa2c5a74cc2c3059a097274bc2c915d9207e45f85550836207a746c763124a2d7c7464e938ec61e5431786310f2624945ed8e6b10d22d7c103802d06023a4c4348b5f041a081c108802d060217ac7308e550fba2b5445f872d0e620b2440f841b07160c642aa4e939d163a4c29c85511d2b106c45f4e938f76) (ReplayFast.packedGroup 6 0x2abc5568989150228744f2896f135e0c043bb8a9b0c7218ec40e88191be2322449285e10b8621a43db878915aa3a443c94c898a6e28741af89e512de26bc1808df11d16249445f8df31b31207e180831d071a0e2c06981ab1b4107b609481ed1cc2207c51387a31425207e6448ef30f2a394c7658aa30bde17ac40f4c899de63b246f88c891d0b24b446e8de49cc3189c55286598f4629720f6c12903da19644c4481f81b20d743ca83db07ba1e4418087b3103224944968b5f17b6237459d831f1bca08441038e8f0fba0204601872b1caa207a6e7c39d1b9d196632c8777144d1f161c9838d05420b247308ad48cb31f14742835d0cb20364749809f13de04c45e88df09d2716fc7498ef98eee2b0a3e2c7c51d0b1ddc54547c58b7e3a144f887a313a907b60948989060218c4317862b0f8a272c4a7898f144a285c5a5876307b22b7c745892512462d7c5ed8ae31b4626e46ee80d918ee2b5418f81ed1d551f163e28ef306ba16fc06c8e9f1d923a4e31786311d1e0f6c74947c58f8a3bce54587a314b11f163e285bf1d0b3b241808df112462b8c1ec8e851ddf00f401f834c9d0b0d7c6f8892517b62cec7424ecb8f2a0f6c1ee8ecb1d933b245614ed5840e0c7a765c35d01b23a7c3d98e8f125a23747044c8386020e746414ec98f46299a75ac77b157d3a4e06c835d0c5e18c418087b31d1e249403f8bdb1d260c7a74fc0a50142027c33281311006236a747c0d906ba0c043d98819124a24b45af8bdb179e2cec18f82071d5e00f401d812c99131e541ed83dd06be206440e8df1124a24b45ed88dd167632244e187a313351f1605280a113de19943e28df09d0b0d7c7478e9e903b0d7c3b18b091cd520661af8e8482532064094881c9cb70e84151838a8f130f741ed8ad489ab146c23484a08253206426a8129145e1e2451a89890c562e645184e07860e381a6b5c3630ec51e2640c8a3d09aa04a45178a350f1235ac4c44e378f2a0f6c1ee87870cbe38241d084dd15d935ae50783630ec624ac5d8892510d216fc4e6899312a6188c318862f0c5628c46b585f10be60f643c98e3715aa202c3db83a105460e2c1c7830f02b138de1b187311cb628e437a8d2f145935ae3158a310c5e18c43118a0f06c61d8c4958bb1124a2e8c4e6899312a61e1c1d083a31c6e0f643c98d6b1cb70b0c39882cd1472098c697804d14591e264fa8a3d025228bc51a89890c4618ac518859316960c1c1ec876312462b8c3c44e4181fa161271bc6f10dea28dc5658a2c95cf1bac11e8ae70ec104a640e8a0f02520d5c51a8e3714560f644fa8a3d178239345184e37969604a25f5c4e50a6504a651a85ed139a264c4a98a0f025228f41ec8beb12762e8c455885f17821e4c3ca8bc5146218c471b89f5060e0d1c4dc8bfd1bba040411a859b15aa1f9475587b9145a10cc2a84e378b3e0c1c5fe4beb87b22fac3ca49cf939e006400e801b12252fae51a85ed0f0e0e8c1d083d90f2628d43178631139a264c4a98beb1ad504a651a85ed139a264c4a98763124a24b45d188dd0f0e38241d083a31c821e4c3ca86311c6e04a45f5c72d17d504a63b1892d11ba24ac5d8892516be17b456a8cfd01123abc3db8847121e002c007871709ba138417587330cca15643758e33025138de3b18923124a24b446e85ed174638243c383a1074639043ca86310f262b8c4e6899312a63ad47048cfd1dbe204426e8e369c8327344c9895307ba0f6c6b5cad50f6e1c5c5f5c77b1475206640c8d6b06a22faa6e5c5ed1b952fae40c8beb1ad7390450e4beb903213545f583d91ad6396c54087951732271272dca9b06020e7c2f18d051276214c18e879501b2396c4e24d6b95362ab4764893b178e1d843c987950dd61bd43918d6b13893b261cf83011a0a1d8c716c92510d20e342e187949ad729c45f48aa89ad32a6c1cf8aad1c922a9c6b48d6b10b224bc71687609ad70e7c69f8205155a39247644d699502178c682893b178e35825f5c81909aa0f645c6896b13c23b0c3b18aa3171a27844d5896b0fe62fac5008ee90f292fae5c68bc117d62a320bdcde51c12198467e817b1ad1134e77580cf0c4e382432f8ad50f6e1ed426985430b912dd60c9814c96a72a8c63d89e1135625ac5ba8b531da931262f68d0512762f1c3b18c490f29261e262889500d2261c008442589fa109456b41a7834e02e40ac4bc398f6341259ec1ad034604ba464c68d0dce1ad240ccd6b0b7e135440c8a1d07b20d44463c9e512de26bc180839f118e24ec49a885310ce0c741c687930f2a2f140ba80b31d9606ac5e148c786020e7c68284e3167a17e40bc8183071a0c74429886a8bf317e43df88c88d3f31ec1cf8e4913ca25bc1808d0516a621ac34f818316ea0c7234fc4e306020e7c2fc88c71196232440480691c420a8c38c884f10b20e4449781590ec2002c00680c10dd61a7c42248199ad616fc26a83d91032285c7778ef30f293bde1a989f29deb006c4714ef3869e18ac50c8b4b17362892777c7950fe6263c4e58301073e18c43178eef127624d44298867063a0e341c5879301663682777c62b143218bc31887f3131e253c4e5839f1a0a17c474b87631732289274bc301124a2f6c4348d3f07161e4c1558e9690330d4440c4cbf8036246a40cceef0b7e0c041cf87f31db2241c49d893510a6)))) (q (q (ReplayFast.packedGroup 6 0x1ddc46f4f858b1a158a747c23d0d2e3a3c1a44f8381e20cba684c5771a121b3a7c0c46f08e22b5a1e4c3c7079201d27bfc8650eb5384629b8e109efb14d406c8f7b915e15527bcc531096d3dde213848e8c5318a44d246df85d21b7a7bac34715eb2bd442e4f73858a07cc1424f718eae0c6a48ec9e70036006448e4ae984162ba27b7c693060622fa7b5c0411ed53db62c885829ed71edc7b04f6995c621141a383450d2e04040828ad89ecf0e7c2f18b65863a2d942a94f6586ce30327b1c1bb02353d8627f81b115a93d7e1a382cb06913d7629f84650aed3d6e067830506392ede2b1856503322eda58ac9a916293d6602a84b49eaf1bc43b04cff88aa33fa7aac01b003a01127a9c1e102993d4631c8c029c930d7c7244f4f8e6a1b627a6c2f9045930f62948c3c9e97161c2898c049e9314546024f47856a1ae27a2c45b0d6d3d0e052809f094627627a0c6390f213cfe297868a9e7b14dc2e54f3b818a03d279cc2f90e9d30463d08c109e6f1bf445f4f3581b21ecc584cb0906393cce0f7829f050d11d623a85769e6307c410b4f2f8a6a15d466987629e5b383458c4f2b81b204b2794c7ab1bd13c964358f2497bb00ac0148bdd16723b5c4a54f27825e201c45e4f2587161c043c94f2390f21722790c15502a2037a78fc5551e3b2dac4504f1b83c21a1278cc535142d3c5678a8ad49e2f17f42b14e8781b23a1a605cc0b0c813c5675188449e272d942aa4f118f563c3e2d6876a9e1b168c3b74f0b95fa2082784c03b007e26cc10882609e0f03646294f058c6a25b2781c43b09313c06019803712ca18442b447df8a6e0c0406981550fbd25b63bb896c9dff18442b14efd808200f42bb4efb8f9e0142779c26504c20afc1754eef80d22272775c5d10b9205540a885e115d523463ed8ad511a2190429b87b7087617842a84ee987062642773c83509fe128276cca631a5e296a765c2e9080d2b762d085fd1da508662ca8adc825304a409282190f5228aa75cc6cb0eaa15ca757c5f3195b0e8c3c342199d7204944e6899312a628d45078a3d07b2262431186310c5e18ac5188cad145a1bd43af89251256248c4348bb118562b8c3c98b4b060e0d1c4dc8ddd1cb603f411a8ad519fa211c76c85850b16118c10c89f50f8a164c5174219904a1bd4026899d0202127c10c84350f6932b651e89cd1326254c51a8a0f1dce3b2c492892316be21a4571879316960c1c4dc8ddd195a396c11e823513ea28e47578d2f145d3b9e50786eb14723b765c48be89db30a9c1754ecb8ebe28f2764c26304c20a9417547c5860e0d1c6d1853b016202e43e28b72995b1e545e08623195a28c2763c23d13713ae60928eb9147d3b1634c82370d993ae60928a351d722622761c42909ce117a75cc7770c4e28ca758c69b0e3d3a9e3e987d89d43312424c4e9f885e3a5e29b85509d2711946b44e9188b233fa747c10d0f7133fe2c78560920f164c2b147f38582098a092c129024a134c3d48a5e83f307e476e44d389a6049409487a91425134e26981250fe60f645c6839f0602241c3ca86310c5e18ac74785ed1a0a24ec5d1885f0f263bbc67f89c713be167c1a88bfc99ff0c0449a886707160b241c6893b10a633fc04487db15aa210c4078ec70a763aac0ac82071d713a3e5c68ea714fd241e1cf83010f2a241c2f68d9515a72b4c682490786ba241c1808eeb171a258c4d18ee89b2b0d746364d6195a60c72483c9db0bda036474f47f389a60e7c09283010a9235844c486270c620f6474783510fe6241c49d893510a6219c18e8d9507193a3e313835d120e0c041ae8eeb0c4e0e7c49d885319fe27544cd8ee89ad314fc2b94d61824a1ea40944cff805600b41904ca19a0a33fc32f4c4b8ef627b2624cb8511112f0e3aa86b495cb1c7464044d3824a04a43cd84d2918f14d42b94477809a11da210c42108e911de73784a1086611da40cc59b15b91a7e1ae8c831c421eda269c7a914d105ee2d38ed2824b049434f8a2506a22ab41cf830102f60f645448c490bda341449a8867071a0e2c3c98bc30f2905ee4f789bf12fe2ab4512839f0602206455189b10c4e2e3468283dd07b624ec49a893d10a621e446e8b19063a388410384d302f51a7e0928ae5135e25bc4f28a1d06be35a42df869f1502358476283dd07b63ac234fc54906be16fc46383dd0d3d2f0e1648c4a95cb2d2c0928ae5131e253c4e583d90f2a2f1431887630fe60e7c4928ba31a0a17c474b4ae5824a2d4c57283d9171a3b9c53f4b538bda2f0a572c1251312189c40c8b530ec625ac4f08ec290330f643f9854907b23b62218cabf0d1e2ad20f6c3d915f5049618081ed024a2abc50e8aad06be2624311843114063a844e2859307b22064697858514e203f437a8ca08863188c556835f0eee2a6c4e286390c760f6456f843110332b945544431955a0d7c4f2896f135e0c046978a710dea01343d98819124a24ac4918bdb18562b8c6418ddd068e0d1456a80fd020208d43db858b0f6a118c218849e824b04944c44e85809a127a730c1bf019537e63958df89ca7073c3ed88169be7198c26d86609b9f062406380f49b432b2c5304c899d0a1d8a092c125137a2b0a32cc58f0b090496315862303da152432c8125144d2b96375823d0ec22b944dc46598c4e04a43bb8658903b0c046e741ed83da) (q (ReplayFast.packedGroup 6 0x24a048c013012101160098044812b004c04a40478026011a4ccc0131331012600980489287004c4a1461b8026186a6b1c0131ac52dbe0098b6e8c17004c3054075802601d27f8c4e709910a5615882949fdf10fc68d4fed87820fc40c7832e9fd7063c2064fe98ef20fa27f3c19303c93f9627686b69acb0d5417f8d650ec13f8e0f9824295d318ac32f4441888210e45744fe18e6a1b6a7efc57709fe15d27eec23b1d321b3262bc57518ae04aa7edc20b06060c7a7ecc10902553f5e3b28fd5983a15527e9c5351fa303645b44fcf8b5a2522569cad316313f3644c8fcb809a39bc6a1849e96d31bcc21f8b6912353f2629e86250ae53f1e49288e7162d3d4e0268f529f8b17a43c34fc38c761e527dcc3a701aa0c8a7dac5e31a353e2629e8f889237084448d8757162d3ec639287929f5310d434886b49f1318d42ba4f878a521d227bec7cf009d3d4e233849e9e2717b46604f058f3e1db2780c5350aed06960d181a50f293b3e06c898c9d031c041c54d57861614ec45f4d4389e61482665c66509ea147a64cc43315d531d6119834a98af072463f4c558bc61e1a61cc79b0ed5263629b85e30aa525d62f68d0492e3164c2b2496d904e085a4b4c4ff0d95258631a879492bb083476748af8c7a11a42b9449588721ee2053c795178a302a009c01312b9009e06c85351efa0c744278857170a2f3c24a401781b222bc63c40158ef22382009c017002a004c01380a7006d256629b8c790c6a332a32ec0d90cb925562cb858492a304b464c8348929b08f423688b2928b07241748c74814f251405349498f521dca4a2c0150026005c01387110efa246248dc2110de63c4a489c72b19f91f161f08347035e1e52358c7850635181e1f08105068d134e3b1842599a615da162c5950971029e4c68974806f1de448f403591421d6c45f8b6b10b224942aa831f0d621d92019c3ab0f7e21d2018c7a31871009e4ac80a7058a00d44a68017002a004c48d891f1f72244c1aa8037084a25c459f81e1002a004c00b8fb912260d541ec8307129225140198031004e0d1c1a280fd02863ec40a2837112c21664471896918ae08d411c8535021e04343b28923170a3c143cc85730a02119456b442587b225244a280270ec62494491886915c62f046ec8793178a1f1201bc0150026005c7dc891306aa0f641838033006224a401b897109a60dc459f834701fa05242c98bc112d100de0098017002a24a42d28f00806b005c00a8013123e00d4494842512e218446a140358026005400b891f12360d6c7dc891307b20c1c01b803501b22cfc1a28c55006200d41198607063e2f6c49287650de22542303c233006200d41088950884b00dc0198017002a004c4c486270c0d0b160098015002e029c48f89591f72244c162897112da3a041a98955004a109449485911aad10961a9862707b20c1c4a48945004e176429b8c7716ce229c5718879108a1e641a385c903e23774082810108493a060098015002e029c48f879f129a26061ba876c92db004c00a8017014e25b448f49658d1a35124aac95907b20c1c3158f88858b005400980171f72244c7408955058a3e1a4aac79f0ed50b164ac83d9060e005c00a80130b2e16c44b4890d0c6a3e22053c959058a25944aa80a71f6a2602053c96512aa029c1ec8307129225143b1892512462f1c4348ae30f2626245e28347068a37740d7808910860c1c1ec8e5b0066005c00a8013006a0cc419983650732238c1c582351e4a0a1a4b2c657002e00540098e8112ca246c1cf83d9060e25244a280270ec624945d18bdb10d2341472d879313122f14716881d09c6207c2fc49659d020e7c1ec8307002e00540098b9f0b2e168c2d8896912ca243408480d91ee93a060198031069e0d4c1aa894d13022d4e2d88f52858b25641ec83071292251400b8015002625c41628913171a0e7c7d48d0515be24ec49a885310be219c6ed8bc1178a0e341c582c915aa202c5a989811f860d4c3d48e809f870c741a38175034d2d4e0538b52858b25641ec8307129225140198017002a009c00980351f6a0cc4199891b069e0e643b1892512462e8c4348ae30f0e3abc72d838b1bb62f141a285f119020b1467e4fc190ca0d2268ac1091a2a32ea303c60711bd3d9e29b8f6696a7195c63d8b529cc718b47314fbf821e15d25a9c971002e00540098b531a0a24a42eb8d429f7b1efc43a83a892a3254417d82729ecf03647b34fb5806600d47da4fbb908a248a7dcc033006a3ede1e08332814f0d3c1aa80a712a93ed61b483309bb30f746ec4fb38a6e154a7d8c033006207842d7814489b7136426d8cc09f5f06140c08cb69f5b092417782e69f570f7c6ee87929f53005c00a80130bae17b46a189288c0f181c2b3454f8a9e0c7a7d3c73517d11a9e5af88bf0d4e15427d2c31f0d6615627d1c51f039a19927d0c1c102853e7e2cb8f9d8f562f7a411ce4f104608527cdc6d70dba1cf41264f998d1a08f44dc8861176230ac580826309461b3417485191a053e5e34886930f611976108865d063d3c4e21f8b17063e1d547894f95915e15627c9c3770edd3e4638e86910d262baa76bced7063d32f629a80d9197a32ea0f3c14d029206d40f34f8f888210e45754f8d908a24d27c5c5d9039219827c4c017002a004c084834710c6228c65d853d1f0f) (ReplayFast.packedGroup 6 0x449e41387d8a24b1c445585123890e122400c8048804b007400c801b004944863e780529a87127c6a184a2a23f01d422d8560a23b1c4453b4bd186c601343b38bd10259446e1b1804d16494466283848aa22f0bf46a451158b4a431c2b1511384460cc2888c22b0d79443e23f8588a21b0bc43a6510b99ae33b465e85ed0bde17ac1098032a2131b8c1aa8764a20f14d46a249138e5a244a781c4db1e05109629a84250ebd4416076832ea207178c2e75101877e0ef403a50ff8a6e17645b950fd81de01d287dc7a917290ace1ad89f885330acc14c438f87260e3c186830f07460e845754e058db2381436e50f984461af2716c92517460e7c1808e2d1a0943de3888a9085230a4400d50f58e4a2a4a879c3b1075e01d21ddc2ff11f50ee61dd83b900e943c625e8aec86f70cb41bd8332a1df1c4454a4c6b8f262f1463550eda1da287c3758ab0a1db1b8c3788a20a01f2adc3788a2680d701ac80743c980d60f225dbc06b176d006e035801a803301ac00c401d80d6007230dc06b0c35358e0358d6296df01ac5b7460b80d6182a02bc06b00ad0166035805893bb01ac4ee407580d601d2875c2ad1f7943a629a90e79f761d8a872c5390a762b62871c213055a0c6a870c73b09021b6a86fc06b0c12181403a401381e2004a86ec2b9046132fe035801d197d436e4778ae3218643663ab8348a1af08f455450d58f4e2e52806c06b2019004e0358f830662004c869c2b903320f32868c367065d3bd6035801d1de9433e2c290cd818a046a865c3d914d230b452a4ea19d4215da864c021003e11840398230a18f01ac307861300e94316035801b0032007447050c3847a1bb436750c186e6252285fc50d085613220b5c1bb02d542f6377843f093142ee027849ea1731b8c51c50b78e4a28ea85ac7ad1b0942ce11e823f042942c60f0868895a31a3c56850af85f21042856c30715a142ae035874b0e920be42978d6316de1e32854c1190121429e4558cc097d73ddc136c06b04da015a282c50517d542961ec83070699428e0898090a14304a451442af855e0bf284fc6730e9d02fe05f8156a13b091c13a509b8b2e160a84cc51317cd425e31f8795035a15ea84ac8790f2a1e442e482cf09fa31aa849c06b0a6216b44a4868106ea0dcc02b84b9096e109c58750918e2228ea847c307145142365268211142105ae064816a9eab01ac00c8f549b97372c54085e31535422e08b85849a2314d46a2875b08e211bc4328d10a1130bfc29a810901b20d4c57d885d10c62d7c5e788a30aa6175c62b4af595ea2bea843c06b0036007400c891ea10b123c841c4b5096e13a4230508180aa09e283fc05504ed41f61718e7580d639d24e4c307139119761ae865c9e6b0d8479a41258622049265ec2ff197941ee035818900e93bae29b8eea9ff31d5c7fc491b8de6246a32ec6f30cb9110601684409f0301047c04e55805a3952719c03f1c653d9e1808f66997b0d4c65e4e538142394a71ac9771c69267637a899c99631a5465850798e7a40127b0c0411ec13bfe2c68efe83f30a8c0fc4ea985b63aa214ac1ff05293d8e0648f62a0ef10bc257490580d6006c00c801d12092486035801b003200744904c419882250e0358019003a006c4a14be780d62f9a73ac01b1ce941d611686bca0e7201c45850718bda2d9a837c5ed20db389c66049e7849a1b724e9ceaf1be902b631385dd0cbd02ae5af8cc0811f0d5418e408d819e0c7a045c2051ac901ae03589e7015a02ac046808b011e1d343918c7d1b8a2b7c4e9506b83fa1b72834c01f01e92ece0268bb319d9419e06c8353063941963178c02a0c703c4830c36b0661417e2b88cbaa0bb08cc5bf505b9f8223e282cc7a91b4d415e00f80f8a0ab0dac2d480f1126d18a62388628a0a71acc191505185fe0d22827c105025d4136011848aa09722fc45a50498e621e4c165904097a70d245e9826087f70bfc1fd5047804203d2822c5ab0ee1410e27184dd0cc9410634686cca07f07f4117503d8c562bec67089a4a077188c4c450398a7a18d46385037803e05aa81ac1ad0ae940ce29a8d1aa06317dc3c3502f8bea10ec2a8502d819a03f40a2502b8d4e111275fc1070c7e15d25dfc5031d7d275e5c28bbe8153088c199406b93ae01ac05680ab01521eb43438623198d2e461b08f3501b22e42814c1cb0cc12c2e3af8b0b0d69307660e875e9a972f6c5d183a71a960c8a813c9251176172437f87909ddf3bbc28f50259132147a68fc5351a3d408e0668130a04322fc80fc85d15f5407619486b89dab0c0c76a501b9c4e154280cc14b029a031408f501781e2158a80ac6b50eae0c7a7bbc4b71eee12e22b8c7590ae1404e6948a50a023065c588802101ed403e196900d876a0edc03a4eb991de2e1475c500b8b221582721c5431c85357e16a874c8ba317442e481a902f2357a804c53715a1401e29885a10d01401612486d8a00738ac32f86610a3605f457650019a5e2cdc0e1811a9fff1e8c7fec2fb0ea53fee29887ad0d153fe66ab83090f713fde03489090e3d3fd63548f7093930f6456f83450e463052486c9c90036007400c890c92cb0bfc4b24ff39d8e0d141a3823d0212281a763ca931d8e291a6b4c0cd1fb12c5620a8d688027004c58a43c980260f227aac0131ea92ede0098bb69ceb004c73a40938026))) (q (q (ReplayFast.packedGroup 6 0x32d2146c28d23394b4e4c48a4aa5a304a45264ef580323bd2967c52d09dd4b361048264a597198c44b851ea5931ce417983e3213e1032460c8c10e410b0674c879305820b2c12e4fa3912e3e8a963c51f0cc908ee11d873120814b1611e8262a587010401f86cea5831cc45be5031874e40c295fc5f71f5e1e1a738c7771579130e738841d08e6130c4498882a57b13fc2b6841f08e54aee3d692b983c2311295bc5310b2a1a0295ac5fd200d391e3978e46a56733ac50f52b181fa04ba957c47b00914ab62978074a557293c3928a50a5530d6c4fa4d138d2e1b2a446c46d1a262232953c35514594a961aa8a2ea5470c1c57352a181fa381a94cc7c1113a4a6227ac4f509414a7e8f38af6a53b0e7c180838a9d1f1a64747529b86be0d8c4fa47f384761fca94cc49f09421364290529786b22842173c2f305cd4a5653d846d15314a4e04c83e6a52311ac56c528f8d021004341515186ce454265fc019197d4a3629a8d0ea39f17fc8e7528b8b3242c2935c3e324d54a261d28786a50f33f442382ea9a3b1c9468e5285840e0c0c11b87e6a50728746948aaaa5030d4417f823d176547964eb8e3487e314a41f84b89a3ca2e2293fca1915262a5411e9188a4fb19f4206527b847a285a93cc68d119949c69388aa6a4ef1a543675275809201142c4520da41a1d7a939d16d24e31c44555526f947e29ec5458a27156e2abc32e8a0ca4db44745395247a48e2aaa7e9ca7714462a5451d8a871fa62822935c2f3081949a63888a4ca4cf27b42fc52658f221c94532526394ca29843888a68991f323c4fe522da45a1e42930ca2f0422285a92fc10920a1497652d8a59199e27e292dc53518e1424651b9091147d49661ac8a12a4af1c448b55255952a32f45045253a12228da928ca210e4a288a927c5130a2e1b828f0d1e1144d309e6138962a49b1eb448b524b819a4632924c3ad22f1491e2f68a86a48b1dec8f78a6513221c948b8524399d6283a0b5c16b0b0949062d88f9ca47f47fc542523da40a2a628ffd1ff157948ee2c18463196148e63c39237a386290291ac72315bd48ce0848e06a463169480b522f95822a545558f13150d48b6532872514c548ae289848ca4531d7c5a18e6ea44f2b7c5205225819a0cca911c623132103260648044a44345c48fd521f94aa292c2f68a44a43b070c0dd85d4a43704a45205219949618ac52343cf856e0f3a90bd1150701485652c8a6914be3c4c52d5213952632ec503521187220e341638286a41f2ce44a9520d92562c04861520b88da1a541838d449fd706547f5520981b24632903cde513c9481654785ed14f908568938214a4073eec3af4b0996121d82900c0c5008947fe2f68aa8a3fb2b7c52651fb9312293a5daca99151628fc5da8a0c82cf059c04851f9844a0cb28fbc40d08120d9c7f351f583b23fea8f9c39f072147c62c380c5133147be52d8caf14bd423e17f908ea3db1cf41799198a3d70d6451151e9952243bc54c51e787b229528f2c3d92329478e5298a97183e2ab28f0c211147d477e2fe8b0ea3bb29848edc71114c947661aa8a369d073a0c54851d7953228fc1fd8a0ca3ab07047aa51d3825243128e8ca531a0a28f2573c35915cd473e3018074a39b2a2c29a8a98a39742dc56f51c9948e04244fb515ba202456a1f8c3f107e61a228e3cc1b198147167528aaea3870e7c51551c1a2020cba6a8c2e51aa146fe18390e8a37b403419951bb86b628128dccac1157a34a45135013949e404c50851b789ce10a422e416b82d61752763cec7143146d68808332a367294c51e8301071946c676d894aa35f46145238cbb13ed2cee59d8956a35b29947d88a62a357423451450b7a16e28e28d4c68f14a144968928ab8a34f109c24551a595821c9455e51a386d60cba8d0cac514cd467e0e283e898133024437875a879b01c403983cca33b087c15d519b85661d828ccc7ad0e9d465e0e281bd0ba9465652691938e2229428c8c12914a9463e1808c08a31b3f543af518b8292052c0c780f8a3131a543665187950e1a5454250d7a1ae28728c2ca470a6a29128c1cac11b362af28c0c09b01320fa28b5d16b150545ee66f917aa2ff2acc5488ab114e645f62368cb0a2f71ad43888a3b0422288a8bcc3671f0545de55f8ab50e222b0a771cee3157d45d6559872515611e5e3928796a2e72a643158aaea2db45b45485171955218ac5494cdf99be2acc34a8ab0a2df2a5c3158aaca2db18ac553516b8bda2a9a8b4c68f1615459e2568f6989d21172736cf69108a0f7c736516595b20d128b1c2ad15d945860dd80c9023d457e23685350932223c450515d80e201cc1e750b18f5a42c28a6c6e3229a41028adc22906ca0cd28acc36117b11ca611d87290d993cfe3d68f3ea2af13a4276868aa0bf22d442e905ea2ab33042a885371519454e22484b309ca10b28a8c075220244128a7c21b213945365a68764a29713b48804c458a6231128a4c30f1089451e2178b62a28b164c80b51438b2625c4078856309da186c1e49141844a0cd289fc1171ea925c607889709bd705446f5513d85c2093287bd0f7152944ee4048156a27315944bc80f4a26f2a2c6d9cdb3150544d6177826ea267121c02451318c361e32897c73b0e7a3d52896c52f07921e32895cbb11856098c25082e90a321d42894c71114c1) (ReplayFast.packedGroup 6 0x38fc53250778f562e5a653c541194d3fce2319076804f009c5978ff28f9348fc50387c91a0944868ef8a089fe7009c2df908f2386195c6228ff314aa260c4f88a8b153228fc50683530212479c7038af510ba0e6c1ce8b5f18f22ed426f85fa9fe731143d5908f0ef63fcc53e8a47146227fc1ec839f01b20d4c18e884f15c62eb47634ff3988a423c7f989d1149e29144cb9185145229444fb88fb01b20d4c084880110ba22d409686071ebe41442bb8fdf19fa08f423691209fe7311484793391fe628e4503839f07b22bd27f9cc450f564ce429a908f1fe628ec4fa83d911f6042442e88b5068e15dc1a7846d0ee616b45164ff3873e14d462287ab07b22bd4504869511f621744788ff30b5a27ec2368bad218627ca7f9c77321820d3c7f989f295eb03641a98af4a673423c542896313b6268c5179337150e4cc44fe839f07f60d4c42e8bdb10d223ec7ad8b19253a14fc3cc81ef050218f431f8ad6a3871dec8e19220a48b307c54051c3a386292c5238a5123bf18ac6cd51c3804e1fac0944027804e29a2849c5b11f25009e013924521261e9c8308be114822d5c1ec8a6314b2296c4fc8a572692284a5f0c5b117c1424e8499244a2bf1c949a65093a0c2296c84787a70eda1dac1a785b1148229644fc8a571456470c9a550618f4e3c3a6d8c20506693136114906086ef0ddc3b64beb8ef64ce20a0c36f1b61009e6268b1f004e2adc5458abd14aa313454c81410f562fac760c7ab212505060138a8b14aa313454c8ab7157a1e9c0a08beb94f60c1c29a868d1d8105063d385ad0ee605045f54da786de1dc2622c7ab166316c46d34027989a1e9c9ab834f26f23114849836906e60dd45d0908f166229345488a37140a29cc084839f004d2cc684791df166246145148a1113ee4dd45214b318d1a2cc45368a31269e2862598c68d189e14d442288bf26c223944278889116a23c49bd871b168a4b9c77e8b3122be1e2450a869f1459477e5498a391442281c9bb8a74988b31343d38c450b2e1daa622ca4114c62984626935726fe296c34693790f4e14d49b9836f211e22fc478814122be295a0a0c7a70a6231143408141097212dc21391dea6e70d3c3d38beb26fa4dca5f5c7a70a621a24340819303c602645f58752a6ff31349ab937914b61e9c2d685b126e60d3c9bec3d9060e4dee29a868d20414de63bd8db2a6ef14d49bac35d1fa1372617d827704f207f486e8dc908214bde23692f6a6e70c1c9b053718d1a217443088bf160214fc2a08cb517e235b456c53618d1a27ec4ff85351d833b048af5357a6ae31329acc35313f14d5e3d3876ca64f4d8452f4c4d989a49be3bd92629a234dbc1978331079a4c9a626c7a9165e2cb41a7837306ea4d4c6268aaf154e292c51a8a1d21ae24fc1ec8b93137131368478d110ed64d5c2cd926f0bda3132688d3571a2217b49ac515f8d1a10fc37292791c02457a9b7c0c7031203da9b6c59f26d70ddc3b84aff8eb22bfc19753698e224d9e3bd8a64a6c34d8452053658e224d8e3bd8a50a6c3307c52d535f8d1a4d7621f9350a6b713ac3a9534f873e33a2626c129149a31349a75359a11e4d5c0949185145246ac5b389f69a232a648f3908f1306270c4f88ab7144e45cc51f868d06a234429abc12914894d563768a1ea6a704a452753519e3a15429a7c68d025242845228a11148646ac52589f7087e19743ac88eaa69b3b04466534b8212009a98ed31d14194d26236853525ef08f497b5347856a0adc199531580324c529a2d16d13114bde648810906ae4bdc45e534391e2430a9a0c211108a239458b533f887e3e625fcc43f065e0cb4066820517f14cf60fe80469e333c6450c533b983e286299cca650e4a47ba7ccc04d07b20d5c7cc533787b2291299ac72515294cce3928a76a6631c94543532f856a0ae42064c1b983632da996c52f22014cae1a88a3c9eeb04340698f749cf339e454b5329952a2bec50453278572062c03a5325946e1a3451c532393a23ef2990c1b70382052a98fc2f5080d4c765458a9918f228fa98dca4524f626e2862c9cf073e431298cc5410c5a2b6298bc35f127d4b9e4f592e713b14c5600d801d11f94c3e9878a72a6271b3c1a08844a623491c560530f95622a0c92d8a90a61b293c5238a43230a31c2985c1df0d0d4c261b8840ea60f045402252bd8c620b2c3e08887257a4c1619e88bea6070b6c100824ea2972b7c523513592e24bf48a591789197091489a45fb80d2232c2fd4c8d95be1dfc52a419186aa32320c7c18f03220cba980c5ff0a561a0297fc0b701bd4bf62d49016a293393c8a487b0a5f71c8c8cc4e77838a39da97cc3011089427e1798739213d4bde432834aa5eb0f0c3c6491d803a2472979d0f307c6103272bc8e717b6395c45f4befa2b203645f7892484df0d94112826ea5e320f44498f7319150c5618a918ca5df292c1808a34a5db02940508664a5d71ad42708720a5d30f649554b07916e23cc5f88e93160e15e2973c0a5013e277c23684a0a5cb11b44d252e3862a15524e9c71d13a532b62fb8caca5c30bec1b287ad22021022651c5590aa2036c65152df85fe2ff296ec7191ee54b6e1da91f895cb33f457252d98f5a1f0a96bc37103c2104296ac7ad03b21f0a8cec2ff113d147e03487b7113a147a65ac72f08e21b2a28fcad50a3e)) (q (ReplayFast.packedGroup 6 0x293493c8a46a7e71acc24c53f1951e49e455353818d2e4e029f7ce250e993c6e2d28f1aa7db0bdc1128278992b146464a53eb85f24a7a9f4c6e30dd229ca5a1cb4309450f3e20583cf081d4f9e11086b8a7cb0acc3b153e385ea101c13482baa7c3316c58453df85ee1d32690c1d51a414f7637786f114294f6e299874ca7b311f425753d784921b6a9b5c5ab26d54f560f58aea9b4f16ac6d3505ba00a11b43aa8c90a00b11b411e83570212416c86147418e8240129e9c48b21254f4635c86b7045a01cc22e5391a7221db29e7cc6300354f3628985170dad0b5616c82d50db14f2e16d82df0db14f2662287ab0b5a12dc99c8056991f323c53e53c78daa1d32949c09b252527768498be713ba1b629e2c73d0e954f0e02380490db91e7e3cf8baca78335dc03a5355a0ce280a999c01d00364ed292ac2ff146d45b65418a9122da231a849c6dd20fa1b5a286c5110a1a1b5a75ac6d90a2a1b724b2c46d12c931869998a7489271e9c8494027986a124c321877f004d19be3d585ad267231146304493986a1d743bf84931d6a19bc92a4c4f989e4d545394fd39fa62aca5f5c7a717d6424c02c5355a6aa2ac29c1c2d50e954dde4868ef5262a009448a938326ee273a9dfc10913f1495692a8a2885db0bb4979501986ea40629d6c05904f1419e17f90669cab0bcc3a54c35a75a30d487d8c35275a1ea472687eb0eee1dfc597876d069e39529ded33115094eee5428d9b150d4ee64bd89bb13da2bb29dbc973136627a457653b5809201142c553b3947e0bfc51f8a0d27630d4c67653af849e09da9d2cabd156e1a349d253ad8efe3ad29d5c7530e920b6417e5283955228743769282a7530bfc32e53a78eb24dd292bc78724ae4c429d2c6e5162d4e8e504871114094e86119820504e54e7e7038a40a73b0db46cf40fb832e03ea9cdc2270d7d4e66026939781b225429cac4270d6d35866b08786a7273c7463b510b85fe14d465d88b517b6442a9c8c3750b691256455889f0aa20c2c1848494a71f0c2c3dc538d821e39ea5c3c535170d4e2e11586b8a7134034035832f045603b403a4c358eba1dfc61a4d1388de344a9c3c42f093d4d9e53b86ed14454d8e0e68660a3c716cc9b5466f804e19141b487ab0ee61dec337866d23c60bcc986c40f05ca1d428f1c743261930d661a91e2a0df2d7c8374d9f8452308413ac27904ea0b541274c35986a3ad45978d9ea61b1ea43a45255a076009a6cfc0271b3e28a275ad223004d37d6133874c997b2a645e08aae986b37d42498a891576294c61a86470c8a32fc65e8eb50d2a2afc77cc7ad05e61ce43a54eb5952e2aec3238645197e188c29a8dbd116a496c53c87ad1b930bcc5eb4cbd8926299a61ac49315763ad477c84939bea124c6e48c35149e1a549b14c358c464c343bb8c35157a0e7c5498a850c4632f261ac77706221a5461a8c450ef6495299cc3730ee540660f085b120314c36531869526cd39c62d687a70ee614c43e487530d72006c15a826b045937266fa84930c4637245318e71150a2a4c527839f197b311465e8a069b9337d424986450c464c345208a45148e0c446e48a4308da423c883530da07637d26e4cc451b913e3608489fa9b9316b429890c118c3015c7bb4c35951629f43bd8c4526712fae1b98dc921811f263d385311869124e6fa8f8d0eee2fac5498a851552293c3aa8623062247fc55e93530f9232846828c61127629d445588b71e26124c2b94beb8d2a4d8c5f583111b3f367c094525595820e7c92a4d9f8f520dcc17d887d0ca607146cf4f8da61a2a4c5428a4f15523e34738530d9bea2fac3bb86232076291c8c28a45243e335c4fb9385261a378c45a538586ea16cc4a44f8d8a6a3e329c1c019003a4e0a630c5b300aa142432981c30372318248ac019003a006c48a5383803624a21bbc79b06ed4e0629f846f1a8937d60138abb1d6a1ddc0138df515854dfe17a8227210137d63bd80271512294c1808a970a6a211449a8abb137e27bc4bf8abf20623ec475e87190e2e37d29bec45700e93ad634a8eb49df32a2477c8a52a6f7036c2f78552a6f3036c2a94ef9955a2a5c29a8f8d1df1391e3738e468df31cb437c488d8dd2223257ac2ff15e9446e37a911aa6e7195c09252798dca49e28a1c36b2285440e29b9102a2cb0d1c087810d22c938de6f28e36903f140c40f451f9bca147a885c3532215400e6f290029b931eb46e4517b8d4245ea5d9c35d17654c8e4ab9322a50f028c9434823805a208a5e8c6f517a1436e11e90daa13f1b8c8244f538dda3d4a33ac675213d08ee373823a8e531a5439450ab8f5a42aa137c2f504dd4a1634c9284a3e70c048f953618dc61d9276ac35f1da94bd63d192f4a6af0c448d050118abe40427f8c4291fe13e3618085ed1f1a3412840c37121014d3e2708444833f067c0ac4fbb8d1a3eec655534b81664842013c777004d4a7e3a988510a65477e18e92f9109d2b865708a7c804f009c58f91df1a664d2c8ef802706ea0dcc1b4834f0b3639569a9908f0ef639545138ac114f61bb494f8b031a5139569a9908f214204a44e88a45132e292c90f89f714a2290c9558a1101b21a5411e86ed176633ac4788b5f174623ec2ac8de1087639528e1ca412386298a9a5cb2d23bd4d26610822904f209d4177824ea3bf2904531877b2387) (ReplayFast.packedGroup 6 0x28ac18e839f14813ac62c3858303863ac28a9d0852199443e42f939ea19347e403a4f4b8b223d2c58950858132070c82acc051ed93ac6866811b0ac6008430c845e9b771e6c5cc4d798aca44e40628021162648ac2c34c478f360b6494f878d0eda0ad413583f705f930c60118c2583fa38124d6c46708d62b5a3ebc5df26c5194e5418a9d0bb22a9a291cdcb154a2abc2ec8a8a8a1b192488744cb86aa0bfc377900889533e5c75844799ede0c0c38f842b8d3a22fa158ca47149628a43eb89f684df10ac09dc50d0995044e23e844d0965038602a837128be011c17d8b79210239d40ea80e100de0ac415c822727c6104499081c10b52050c07c90c902261b5425493de822712cc3a286d681c3015402382fb06e22de48408247022601d411880e11b264cf2070c37101c25152089c0730a5a08c422b93c70965011e1b88055022611e409d945f229e148c03a82fb16f242041378e7503aa050c071804708fa4cf2137c52d0e761d3209dc267078211e409d85a90b5e1ddc6528fff09d61872133c37104de033417d826720fd0bbe5458a99154a17646124267865e09bc06682ef04ce044c1b88dbb080209d4171874a85df044c1b88dbb066a0ff4840426f827616742d485af0b660dc402a826f08c64d2417d907f04660bbc54b8a93091e2a42177c2ef15122b0c556916f0bda2e1a177c2ef15062a14247c6e3089332ac5a68bf085df14d41778449286214d424788b516be154c91f85ed0dc62ada247c62b118d1126492892316be2e142a9916d0dc648fa177c75f124a24ac4918b5f16022e142a9916d17e248fa137c479089209bc04d82ee88f3044c1b880ed03b636ea224c09705df0bec13ac37100aa50cc13b426f86e2015413780e300324504177827720fa35e2137c05506e2123c023c37100aa4fb403a837100aa0bec296907f09661124023413b82260dc402a814902761b2407181d504de11e4247865304ea26b413a847902261b240ea805506e205240788b5728be007484149ad9eee12d427493ed00e909d608986c900aa0dc40a480e3027609bc23c81d5091e194c024847d1eee09d411288cb8a5a01d2329c58908f649d2291c22505ea420223cc11300aa0dc40a480e306e2015417d852704ee420425b81fd08f2011a137c0550a12044c36481d500aa0dc40a480e3188e194c24792af00aa044c36481d5188e09ba247c21b1196006a137c5870ca504ee1b880ed03b624da09bc26f00e9047e29b85351519044e089813706e2015408f8099022e07549a490550276008c842413b823e04dc1b881d5126e0154089827503820cac607411f822604dc1b880550276515c2478f5508fe047c00f824f16f1123e09b945702260dc402a82ef210209dc10d848f022a11ec2c093b48277044c09b837100aa03c407180ed02661184900813b096a11ec08f44618046086c6108c310036047c23f908282774804224910100ea0bd49d74113826e0dc402a945f02263d542409457096e038c2858be9023d044e1b88055229e04dc08981c103aa024449b847d01da12dc25a84e922024c7c03a413786e20154a2d914f026e026409d9153220104de02a837128b6517c09b859d0b523d54291945f1eaa12048ad811f0042118429384b28a47516c02a89ad0a45517e12482ef04ed454e0899153012104ee09b945b06e201548a7813b066a51647aa811303820244203847d28bb099c36e45238902148c25949ad826e516c1b88055229e1124022945505f644bc4d6515ba2b6115c5b1545b82760dc402a82fb20fe42040fe93af22020dc402a852d04360bec3a6827705c6093a9d7d3af28b3026c04b82ef04ee2f9c203545786e2015449b84b7096a076c2749141a202450403a448f849e026c04b848f0042047aa2ac11303aa36ea8a9c47d22a502361b083050119514e28585170d11513e16a874c85b3514435b809b05b2513c3a454518d6e21443a9944f895a3892a26c11522661b82999c585022e4ccaa25c7a1200d512666e8a06a84f509c544543b94c227e4183943aa88f0564908544596ae2982a21c9f720ce28a2a20c7170e321f6248cc01d0032006c48c543f98260d12a1ec68f14c14c260ea9308a877296c5328afb0d1e3dfaa1cc8a30aed4cce00c9332959f2b3c676543782b207bc1c84fbb860e3eeaa1ac201049950ce84081fd049d50b61aa942c9fbf1f6464087b91fbe04347af5431955232ac553542f85620a5a1a0c3410aed50b617f90e89e03010401e8f01134d3f7e67e87b1021a3f7aa15c041007a10944d35429887e4632a13ca79087e2ad256dca8115b62a9a6cfc0551b3d509618386a6a8471ae4a10c22700e90d061a086ce8c5b18b47df541f8d1e3512279c5ed0a6a2494491892d178e2d7c5c288dd1a5632dc4638e7b1dfa197c33084f30342048c729541d8bda48e2a0dcaa90dd229c2a0cd3e914ea505e3778ab0895712ac3a65415992e282aa09d1a70d6d504617c874a827f103409f8408a81f3f9c206540da1da1d82a05c2b50e99502617b82baa80f149c3a4540599561ecc50254038b523d62a00cab71192289a9ffcab717ea2af292fca99141a28fc1b0925ea5530d5495453fd844e09c2364c3710d91137e26f84d90cbd4fee560868f156d4fe623e842ca7ef015c25942d385a60a525f9ca7b15322fcc55b53f59486))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc52b4bbb8aa214dc61c432794aa1dfc5524141993a2cbc5348b2f023a05ac56d83270282477472c846314ae298452c88c7087e02ae05588b4864f327407b8b2f06220c9c52f4adb81ee2cbc52f87710b222cbc56d8b778c56296a56dcb2f193a1dc4822859114b60c44193c991064e47e22dac8c3127617242e58e37221d0c9e29e8a6913f23c7465d416b81ee04740b5836d16ba327419385910b6a45ac291877b0e224c422dac16b06da327488e4327965e03dc0b5836d193a297c19385b4890b1dfc2914327a45629a20b5c5d715b60c9c5978a69090a4abc59785dd14ba1214957816b165e04743bd877f14c20ed45e090ee82d7175c56d8485255e17743b8836f165e0c9c08e8c5f1a9e402c07580f3133240046318ec308be30a403984e9279e0bf43a687351cc21dfc327816a890b2cbc07b85d715b60c9c2c884851776297c2ee859114b629743158b76890b2b6c2c885a7165e03dc08e8ea100463e6c117848500e614cc8ad87230b2247ba750ce05207e07f415a8d491f3531760118e04987329745bbc77f13210f262138f9a864f2cbc64e879b16ee0f1c19383c9275613a42b34b778f361e3256dcb2f15b646f43bb8a590bb2297256dc0f7023a2a9c5408a1d13ca25bc75091bd0ad62ddc3bb8c390ef21dd45018a9b0b3631745258aab0a6e17842f28adb009a1bcc183868f11421c544478069113a350a6accea1237a30e42cd811d0ef21ddc5bb8b2f13f229845098a5914ba290452b8537060e10fc6ac93511cb21a3c53251bd9d422cbc8de8a6901ee148c08e8b77165e27e45308a1314b2297429b8d591cb2476a6acc4630906295c02686f3087e35628decb2f22ab047493751398ef6495a88ecb2f14d141ae5408adb0aa13a8607b8b2f14be3a842da877f023a1de407b8b2f138a0c4453489f914c2296452d8a5d0282295c21f8f13115644e2750c5b50efe1de407b8b2f138a0c440908ea114d2296c52e925d1e3b22dc89c4ea181ee2cbc52f4cbd9aea29024c2ca8f0a6a2a022dac0f7165e4c9a07bcb2f0f4e2f8465c876b0eda168c07b80210b6a32f44c24c498d1e3c724c2c7a7197203dc01189850e6a31224c2c7a7165e32e407b8023130a1dfc8658c48930b04743d38be1163e32e43b585ad0b4603dc0118f9b08c62cbc4c24c498db209344f3c2d50e95261608f898514b2298488e89e7116a296c64888c70c6a28024f3c43f16be45542f18e60930b29ec5068a2715162a6455b8d11009a32443798c49093d16d607b87a71972008c7cd846317c22c7c3b6876b0b4616b408e8b2f040a0c94194822f268e1d2c3a987230e6a146433b878d244e1dfc08f89e70b6a29ec5068a2715162a6455b8d1102123a822dac11f14b229848358a8d14de286c4c285b49d431bcc750506b8bc6447421f915511d6229c3798b8513e6324450c49e7a87a29922dac6f3087e3a8207bc7a70ed616b458f85b501ee41ac3d38cb9163e1dac2d68f9b0b6b122c88c89e681ef1e9c65c80f71f35047e2da811f14f9432e391922681ef396459786d70dba1c8c10080f7100b1dfc91343b587b2290207bc7a70ed6168c5978be119721db400f8cbd0f020ed49b780f7100a0eda730ca9d154a1c445504db9930a2a326c1c98d0aaa344653d843f156d0ed619991bd076a344265eccbd06660f1c1e48d118a5e4eaa65ec32701ee065c3c6411d984204725ddd0cb1979279e39d8748823b04744f393950dad279e4f3811c8b6b047c6c141e994d2178c52c411d96ae07a408e876b1f362eec2d385ad0b692eee88c848b18b2093475a45b596ae04747cd876b177607a46dc85b498b30b5462c411d8f4e07a45ab8b2f023a025c12686d90e4647ba08ec1e927862d5c9c58b2f0316398408e80750d6e115c68891a6a22f026c17e4e618db23ad439e801883171b5c39d9092823b4f0c07380710f3607a45ab86d503160dbc126811d01364f2c065816102c6132438787808317039c5ab938b165e0cbc0c580cb1cc2050408e4e618916344604d911683d34f0c61481e91a22424c00c907d09060b5473043b7876e0e5a730c74d0e961e9c7124d1196ae025c126495597d24fba0f4d3c30db21b74391873d224604642be880503d115f6325895483d31adc2418c2916ee2d5c9c58b2f1c4a4eac3cd81e91cc21dc20f4c1190b221da42be845d00e207a40e381651a214b7e839813093cf1adc39e8b57084e279a957c76b0f4e1dc41b48a5e9cc31ae4614822306524f0c73090930032120c39e82d527dd398608c8e610b09456e36c874d05aa093289cc93b118626244ad89d50bba14f42e585c9221f1e1c26b89b582ee43aa07ac9910c462c4c07e80f52472175c6a780cd273e2e4c8ad40f5a21e24ea062c591018a158c2b284ed08be008421389b50236070c2c140c58b224abc3118f6d1626031489c80f5084e01c422f52af8b221dc41b98dbb14d24abc429893b10ae23744278ae317b616443b88373132216443b88373069e28ac96f83df14c21c744cd895b14ae297c17f87c52456400c3c352af9b7616443b8834f06e603344c88a2b13aa266c4ad8a6913f2298452f82ff1fb60c7c18e8dd3055248ac95788db0e361aa43ec889f0efe390c52e52af8b221dc41b98a571b7629a44ad899b0cc2072c91fc79507be400a915c5dd23f31dfc52e515ba11e) (q (ReplayFast.packedGroup 6 0x1bac00e801b00321d7c4918ae3004a238401cc359047a3862012c0490036007400c8025125223f465f80371dea1bac3af892315c624ac580892516be234c43b803900861e4c3ca8bc50e620d6411e8ae7069624743ab830b06123fe498981af082a3e043e0855111aa178c4864043922a366c02149158092006c00e8019004a24a447e8cbf006e3bd4375875f12462b8c4958b01124a2d7c469887700721e3c0d88ec507be0d6411e891d19d6223471987570d2e1f041a487b911aa02c44c68b73121b17b4320404991fa32fc01b8ef50dd61d7c4958b010036007400c88d3007201243c987951f622f1439889190fca18ec92e4049806e3bd447e8cbf0dd6007400d801911a600e411e83df07c238cc3f2402591fa32fc01b8ef50dd61d7c4918ae312562c0400e801b0032234c43b803906b208f47198cb30eae0bfc183830b061233ac4e788e10e62492448680250f721f941f081050695009600e8019003632cc47e8cbf006e3bd411e86eb0ebe24ac58087570d9e01247aa846708de245459380249c67300c39784ff0da132ce01b8ef511fa32fc375875f12562c046948919003a006400d8ae707b21df447049438eae0c0c18287b91c661f9439886cc923b1d643aa86eb19d61e3c57349058b423de2471c6eb1a5122364918ae3047a0d644958b010dd61b343ab8349068a06b434b86d11d8a2e145d8888d021204347c087b11df61fca46fc68d1965010e3be8918806f248400c801d003600dc1b280431cea2de201bc8fd197e273c1aa89cf11c6247447e8cbf003a006c00c8763124a248c5d18ae3006e237c17f89050c0e250a738c7230e1d250e00e801b0032234c43b80390eee1dfc3bd908711c2246437c8ade920b273c471891d11fa32fc3b1892305fe006400d801d006e237c571877f0f8a24141ec88e0920b23f465f876312462b8c1a28347124a007400d801911a600e43c98bc1178a1c8c6d18943017a241436388be806f238c48e88fd197e1d8c4918ae3003a006c00c80390b7e189c5c686510f220b3c17f87c51312238473880370c4e24b446e8925174617746f093239c124c8672986609ce323f465f876312462e1400d801d003234349da80249333176429b8b6691c7238c0129321122a23f465f9323120a1ba417d801d003600640218e7504ee0d3c3b2892517b639c4494858d13313f568ac80d91fa94c8600d801d0032012402185951ef14c566b1878ca4eb1e943c6518b85f635fa471c8e320330bec3d68bd691c7006c00e8019009239d436e891511fa32fc48290191b8a40e4451892d11c5406647e8915120a11b465f86e90ebe24ac5808cb10ef62462738c01d003600640218e7504ee09cc1a7836506e208144e7890d05fe33b269ecd3d0da12536990890491fb248473a801d003600640218b7b11fa2cbc4e748fd8622006c00e8e71129a1dfc6e2927511fa009431a901927a24c5280cc025122a006c00e8019125214dc17f83110092010c350843f26ee406448e85d926a22bc434789051cb2246247ed275122a006c00e8019129a24a4738877f1b8a14dc77a831100863d5499e88fd26ea24341ba859f23154cf600d801d27a149d6738894d0efe371400d801d003224a40248043263e4e1448e8651121a17644ac80250b3649d28e9c23d06a20bfc084905b218b3384828494d8f52253448e85a30ed525367a689150f5237a448680190036007499e80251dea0124315894d1f3624127a6c5a71a6539c677a835105fe0c443d4801b003a006447083d91ce24cf46f48025121a0fec084885d10c62f6c4518f8911be1ddc84390c5063a033478b91d29ce3006c00e801911c24c8c00d801d003224a41ec8ef506a20bfc18887a9120a009c11e8dc5068a14dc42e8dbd0d1a4c543b593d10d7239c47a69450a67b16444cc53238036007400c9321809239d436e531f8b5a3de296dc0ef03ba0512957c5310961238e3b18921069e007400d8019008639d4471526f8a7e1a6c45f525d8ef6237a471c35916f2238a92bc36d028148ee3f58a68979b16545e6522b89d213b434344618b4a3b3208ac59d00aa0dac08b811508c201226cfca630dc61ba45308d9f14ad47e66888e97154947be2438585008b045c08a93cf008947a616a93c4a3b716040e19092a37b0e6462a515b82d635628aac7610f2224ac3118b01247530ee61d8be9022e44ba881c75906c20c720f1cf770132142434086890326078a815c7ab0b5a4ce2254c36525b511e65d18b5f0a6e31542a882ad0302138464087bf00d21fdc4408909220640ac06e831308f212a445f502b801a02d4815510396be14dc2a884e1117610fc219871f08f2037405a80b3117e1c0c881447996be15442708af308f21ec227dc00d0166440c79e84fb098943be6a7856508b6187a81fc6d7090e2fa435c81fd04d24f4278bc5a31e2d30e63c18db3173247a25ddcb2f023a2eec61c8b2f01ee297c800d03f1321050607b8b2f0282297c800903f8c4e2972800cb2f193a455278ec28107153a8656f8a5498c70c1c9a84c398ef62cbc08e91dc95b7189c552414195b62cbc52c80f7165e297c597816b193a29a4188814116be22ac46c893b1a56197c3c384dd055a30e44cd895b1c6e4c8a61ccb2f023a32745348bbb8efa47720a0cb2f0282296c597811d02d61dc42cd8bbb14c2) (ReplayFast.packedGroup 6 0x291a08cc5610ac61154079807480870cdc5628a5b008629743bd87770efe29945348a41076a3ec45318edd14ae2b1c70c823316fe489a021c04314d21de41da8775235a010c5348779148248d419b8763008629a43bc8a41066e248c57188de80870cdc3c1891914ca1df4520811914ae010c563873511bf304c70c4119923229945628a5b02323e9c5314119923229943be8a41060e0ed408c833715ce284c5c588df14c12e2e48c8a650efa0ed45208b8b16ae38b45154919866e31d463d891898eb1e0c5628a5b0bae07a42ee8a5f0b1a31d452b8ed3225131d637d87830b7e175c0f485dd14be1e0419b804322522b1452d8f85019a16346148c7523b6192c2c3801513ba4f3c83c93cb2266284c07580c70dea28ac1cb82ff07324f8263acac514b616347668f85019a161448f80fd240227e45e88c3314252466388878714c21c5c37d87830b7e04645628a5b13aa256c3c083831232295c5658a590d6e10bc5c58925204e2d7c31186270aae297c0c0821921d60eec5314bbd94c61bac509491f985247bc2c14919866e1e0c02186b7085e1c5c38c8119158a296c4ea899b12b61d8c4928923125a2d7c57188dd0aa229647a287e914be163481386230c7218ec2c280fd12321e4c1ef8ad50f6e05c41d38075271628aa48cc7230f1e31d436c47e98c4e376c91f4119958a296c19b899b12b6247c520877d0ef21dfc5328a6914ba14dc52c891914ae04642c6876314be249449686270bba2e8c46e878711a6376c5de4119866e247c52087790efe2974562877d14ca29a448c8a570086296c614899b12b604642c286230fd21bd45099079002a06743258a5f0bba1d8c492892d174623743c388d3177b1c6480147e9958a296c19b8755123e29043be8a650ef229a43bf8a5d1232295c02181190b0a188c3ac89d51336256c3b08791124624bc391872b0e5a2b8c36c87c504661f94721871114c21c0435c82050fd1046619b891f14821de43bf8a5d158a1df4532891914ae010c52d89d51336256c61491db0b062ef437786f514c2284c83c8015023230cc8994bbd81fa1d643b0892315c61f147af834904661b64391912f0f22046431c91330fca07ac72149198a6e296452d8919177a298c76c8b37279a476a5dec72522aa1b8c6d04ac7866e21744328bdb125e2b1c3b0491f8eb22b1452d833713aa266c1ec8b8b12462b8c56f8989178a386470387c50e46188c11980fd017a368c2c28121177a295c36c891f0eea46b25dec91917d229743bd91ac97170cdc3b14ac7866e1bbc37a8a6114262b1c7968a2a8adf2b8c4c4856f1c0d2b165628a5d0efe290418383b50ef6299419b8fb114c61d8c4918ae315be2c9e391943e958b14f456288bb13aa266c4ad8635164e0e0c3be8a6512c235b447f88d30e561f9479b830906161ee426085d0958b0cdc5b8494d9716381a494c5af00aa3de219ec1fd04990cde92c8ac505660cdc0789063044a445419e8a690ef21ddc8a18cbc867b2b14159833701e249648318225222a297c1148a61069e3e0c1cc892914ba0cf42ee8a570f0e2e944864929958a24a492c4337a4b22b1452c894d14d20cdc494c77b14ca1c44a22433794b22534534833714ba0cf429b81e914ae1d7c68d8925087e2e8c494494da4b22b143ba87790eee29945208a5d067a2534183853714ae2114491875f158f1bbca22433d94ba0cf45348779076a1de4520877512c2296c4c486230c4e46b410c8a5e867b2b1492c82b316ae298452e83370e2229943be83b512c20cf461d8a5a866f496456282b3069e367c5ab8a610dde295c61d8a5b177a2b1c183833714821dfc4b08a5c977b1a3c532877b0efa2974593c3b512c12b1e61d8a5b158e1dfc52e853d12c2228419d8b0391463e22563cc3b14b62d5c53083b512c24da452e49cfa1be4bf24a6c68f288924a662a8a6107322b1a19eca4114c627544cd895b1ea21e4c5c6879512c21cc452f86230c76296c3f285990b0a03f419e8c84822b11ec08a4013a02e25c42768012867b0c1c57190a50d8e08fc72188448087247c53186e90ec2248c5718043235a2e343ca89610efa297c3118a5b148216647208e068087298c374876112562c041da877d14ca48b44ca8627067a010c52f491f94d2298c37489d512b627e4159919b129a2494495892314ba21a45808ae31252298438d909f139e0ed43be8a65123e0cf44ca49cf94c63d444ea899b12b646b47d887950efa18ec5208cfd15aa0c1c70c871d190220f411f83a302a248424a6c77b0efe470a494c6e9125229943be877514820ed453483070ec22b9c7168a1316ae28aa494c6e90e4a1d8463e892b14be2c044ca8793067a010e3748761124a1c9434a804314b623ec8aa85370b1a2962490cd29160600e248fc6e90d2a4d84492892b124622fc71d8b0115c615144ca8cb10c0e4a4248ec20b00163f6c18d81811bcd10563da8eab082a155248cc53d0a6e296c2c78a58922b21e449a490d8dde1d7a470c5dd0eaa386a46ac03d007e4142469c791059e1e5243bc3670782102a024c3711779010e29e934c803b18d468f401b8c6a347200cc43f13f5005600c801b003a00544a64033863e0c6c0c082ad0065009626f8550802b248400d801d0032009448f80150032007400d8025123e1dd471f8918804b00dc77a88fd197e))) (q (q (ReplayFast.packedGroup 6 0xd3c1e587750ef21ddc4e2837706de4b421bbc129148e14f4524436f8252291c50889f71486459c026922d0f221c8c9cf40198f361dac3b68779003216c41b7837506ee486a00cc79b0ed61db41a787750ef21ddc1e58e2111be165c00c8cb906d229648ad8653148214dc66f83b5124e0c1c86b85d910ad194e6278a9d14de286c5008a4914fe4cfc54f40198f361dac46f85971c421db43ba87790eee0f2c5b380190eb231243298a9d153629bc50d8a010cba29fa329c34f0a6e2a045418a1714d627f431386f3009a4cdc3cc87590e464cc454286d90dae08cc23183452256218200cc34f211e3adc00c933715022a0c5438a450c4e1a3c3cc89270e464cc41198c6880333adc32989f5140a27cc5048a0313f60064108868f0bb21bcc47546539fa20f647e98aa7146e2acc3298da11c224e4c45388790e0e1e627e9d3411fa628d464e91af14594d065118a1d142a1a3c8d7c5d926b93f4e5ad8211133229c275bca9d14de286c5198a0116b629fa5b3cbad211e29845b389fd1402282450180190a6e1a3c2ec935096cf2d9c52c853714b931265198537145d2d9e5308b67146628d470e8a2896cf423c52f8a6514b229746248e1091bf1ddc08f879b0eda0d3c3ba87790796237c5d68eb691bf46bc3bb811f1c421e6c3b6834f0eea1de41e58fd311be27d44fe8a0513e627ec5b3868f0de64d0246fc3cb1c421ddc08f91af11be1e6c3b6834f0eea3f4c3bc8fd1211e07b4084885d10c622fc451868f1f122a7246fc8df14614e7e36c86d70466118c2b9912b11713f465148a45149a28447e88a42a35f1ddc08f879b0eda0d3c3ba8779079646ba8afc9f713fe28244fd8a07060e457a710c79b0ed61db41a787750ef21ddc1e5859b023e38848d7c3691d6f0ed475b4e218f363c3c3b5859b0eda1dd43bc877707963884787876b0b3632f65d68cbc9c43271408f834f211e4ebc4508b6b114646bc9cf8e21146229f45468a8f1c2227fa710d08f11422f3c8d88845109e228c5b593951dfa325c4fa89fd13e6271c5018e211cd618b41ec8d911902244c3cc539f946e2a0c9cf8a90a75f047c7418c9d272a1a3c541939f940a194c66b539594a2288c7098a08a653026404b8742a2fb28441808a0ea2cf28443798a42a25b288c50a917d1431032e065809098bb1d6c450892710ca228c119932918ba1e5c909506ba886291275bd43b1481327675b8a3698cb14dc9a84b67860229149ba89f690af337c1da88a10eb62dac432906b1322189c64e8a9e8f2f0f643cb44ad952618d454f43cb8f361dac25683cb0d720ad410286b7085e1e6c3bb87750ef244b43b6834f04d608b416c802306ea0fdc847878d0bae156c588859b094e271408f885718ca4d445b38a3b0d2a28e2632ca4514fa461c64b485793fa2824503869526a112b61e586b9056a1adc3cd85a31ac61e34896876d04d60fdc11693ab0046459a1e5c79b0eea1d4c3a583cb0e7a1ddc35b86b918ca10bc1028779225a1db43b5834f28a22c7c2d185b10cee047c3c6839916de423c515831b109e215c4228b6b230e155406c89f887971e6c428874b0ea61dd435b912d0ed61d0c25694510b4619dc1e5538385c64e0a16cd45105b21ae240cc59b0906206428b8f36a72307843d6841087ff1d341ff8748a6ef288c9b7c711143d42be6b183c3215d4da60f087a306ce0f0420882f926c7358c99e534d83c216bc34553498d3222fc0fa86ce803300644fe523f872648fc2e752918c5628c2709c10906ae32ec6708e0684d309a435c4b7581da2dd264ecaf71435311e1b48f04894f1ae435b876b1e1e129ca2886dd28ba0ad4709822c87974a443cd876d0ed61adc35c87790f1a0f2c623845d193a109c13486dca5231e6c3b6876b0d6e4a445d68f7f28a2317c1fb8b110f190b6616c82b505f944b65ab8b2f0f361dac9c5912d28a20b6417e512d8f42358c89693aa81cf039c048533d878249d2985cc6527553da62528f68a5231ae43cd87eb21562c7c787873d067a3ad264ecb7f01ee0de464e525d84663ad291fc8a510d947e6a1c88a09fe3168c58e42d38e921d2c2948ff105a61c3a75aceb528261b7239cc7370e7200527bfd3910ed5249e1838f7f13711cfe39f8926a3df071400a51c381de06642b1519b89124f347b651558b564162899c635192d26d629b88db11b222ac5d188bb23f23554594902f18aa172c4f489b4999b28d45478ccd140544be0c68074a253168c77d85631d9a03a60748090a23f0bfc9d8418f831e079286fcadf1495326629b898d0aa240bc06b80d11931432639883db0f25421e3d6930a9c731dec85f870e8d2f1a5c71c4ff988fa3e0e22584ae9ef3121c7aac5830c923cde2c391db0b053bee863911e9deb1ae435b822b08b601d276ec0f30c26158a769d3cd2125386e3138a809bcf189c5384da1954e189c54e4d9f87ca00526a6c0750c3a0bd496b45bd8b16161424185bc9a3f07146a64d1da3761d8a049c2fb04e102460488092997f20440e8409586ca26a488090c881270254049801499671cd4039874d09ca1df45c5870e990b14bc3a44c758e6a3612609d0f307ca10325c5cea91e9d2d6e06c821106a20bfc6768b5b12352dfe2d88b1c958f1cf439d8014958b1a1c34285310b71246611e8cf091bf27fc50c8a6d14fa4dd45484337860e) (ReplayFast.packedGroup 6 0x16d639485b4892b29045218e4b148a009c5248537092a293c00c8a550bc64ad45d08c45148e47242368577116a2d7c83652b5892a392c0138a49148a1ea4525944b13ee2cbc3b68a29211e0d3c7068998a447081488f4e4b9c96430e5148f6d965e2902725ca4f1c96284452087a91732291c8aa89f723a62ccc5214e4b9c960dcc5204e4b8eda2b963d48a408c673d2c2b245b588da14f444588b50aee18cc0839298892b12545728a4b0b4616d48608a408b6b28447258a4f149a16d4523801914aa1a34521846d218623dc451903926ca2922725cae514961e9c24a85a30b6a291c5268a4f1c960ed44c889612569392e3d38773069e14c411e86e7148e255c4e8938527923e748e484631452423c9b8905095cb12542da8ae51486291c3158f4d13212c1e9c2899095cb16d4523862b149e29344ab89d10dca11b46018b07149e006452a8a4d0b6a291c65787310c56300c4ab89d1132e236c6958e2b1bb62b922daca4d0032295424a8a4f01ea284437385b481eb16449b68b5d0fd6386c07a45b5949e293424a823d0b221dc43b5834f0f520ed42da8bf108c6488c7b645b591f221941a58e4b1321125652780271492515c5268a4513ee12542da9443148116d652785370d1a51442da5455a356447aa21cf9f06d2291c7e79455148516d6a2e8a28892b292c2ec86271322293c29b868d12ae27444cb8ddb1ea2234c3f28019092a295446d893b1a56510c2da945da11e4e4aa2bc027148a293ca2b8a40a8b718945785457949229341ba938514865154523859f1291515631a8af128a3178c00c8a54a8970dd459654458eee29229f7c20b27de3dba866c4890b0513ee28182c319f906d60da90cc810b14dc2e585c909f6055c04284c4a1ab189c52590d50c6a291aa21c5e30a6e0c444ab89d10f0e1c6c875818102ee154c45388791e7a18d43138a471f3e292aa1fcc6716de1ae43c682271ac550f62fb80d716e550ee2fa84e11a314ad65248623256950e638d909f15d950ce0d281cea86318c40d28660a05318c4814447996be11e44c64ff5855a3fd29fcc30501a60c7a9f7c7550eb2395a417c82f04854fae0d581b123654f8e22693f8a7c307643434f1d860e1ee43da87e50f123c729efcc211f354f6624185951ea94f1e0ad80caa5bf16942b18ecd01c90bb630790c70cd219ac176515ba5be154a575c02b15d5207e735881e9f331b947cc4f8d8ad63e321e4c0230791356692b8d589eeb0bfc7ba49218dd624820b2c611289503ae92b915a812303ac048416182c202420adc15b012103e60b2809081cb039404840e381c60242063c0c7012102be05780908043008407c416d804205b200fc01f02d9046e00f811aa78b27f45008c55141907a60f48a5ca78723ec3758d16a71b14dc2f0843b1a3518de31b938ca76b2a94557862515314ec69d98a8aa75f178c4ac4f8da42615d46388f8ca253184c894539f93f20d5c50942038446080a97bca6314b627e450992f714ad4e5631a8a5aa6bb295454c8a271c2628329acc5ed18ed30764b18c1d1771058e0b18090a6873084073832ea68316142c5859509192bbe29a8aef0ec54cfe29a89d69a3314d468c8762a1b711349ec4ad18de22b4258ac31f0aaa2c544ae44f391a613ca747c2ad1b2d2efe1ac892b124622345808ae3170a436c861810f0eaa1d5c7478bbf1bba1f92998c17d030a19826ebc3a51bad0d063ab846d0a6e22d44788340a643016c5a952d181fa4142959c46d0a7a1a5447d9342803714f434a801a9c530bfc34683510dce38a211dc6e7047a20cc42e88f104ba1f1411d8e33250d2bae2e585c902ea105c575528181fa3e2290dc083010a1cca8d7c62b114e2d7c45589d711b234ac6b688d32641079e07881e69ca33944554515f8f523612895c59116b943c656386da846308c4039929ea11b149c25b481990322fa282ec7eb0eee498a7f3c411081206dc7f34fd3890e1b5a758ca1d26ea2a9a743ca0d18ee2a2a710ca01153e29fc5378a332502286a70dd3591455351e5348a59283a297a65ec4bf21e1325e31a8a1a98d340145184c5da2ea4aca624ce8713e5237e55888df14e92d9e30a8b6e92cb0bcc68548df947228849ba8a0690af386c53f479b953a14dc5414707943614dc50b465d80e601bc30e92f487972a4c6cd8a9486ef160c2c38eb1038643342b2436f8ef229320f6c53d12c900663cd87770ef21dac00c85910b4632f43bb879b0ed600642c885a3138a16ac3b6877903da0da452e8a5b1426290429e8e1313f107b63bb879b0ed600642c885a3138a16ac3bc83cb06ee07b450f8a4d152228141b78a9c86ef283c5198a31145227d41b7c53d1c2507b61e587790eea1e6c3b580190b2216ac3bb85a3138a07b43aa8e830d1e4e520f6c3cb0f361dac00c85910b561ddc2d1876d06de1de42d3834f0eea1d7484781ed211a291c5258a4913ee459c32e88b51a1907b684789c507b207b44ff8a6d14321bcc02682110cba21741bb8ec68cbb239c5ed86b5063e10bc06685670c3618649f543779066098482e879883db0f648478bdd138a07b450089f3141227ec29e941f0de631742318f9b22bd07b61ec8c9703da042429e885d10c62a8454d8d47143626ac4f08bdb179e013438a8c83025e1e640e58df886df1e6c3b580190b56168c2d385910eda)) (q (ReplayFast.packedGroup 6 0x22d445c80b516be22ec5808f130b922bac37f81f50da53e86558878322ee4114013879b1cc2337c9bb8db322ea29843d4938524da313c00e8ceb152223c467b9255117d21fe01380eb0efe417409482b08afb0be486344478afa1e0c72a88d122ee14c4936852f0a321eb4559871713d225cc6c2874b04a64ddc02d82f90dea01d43b2817112565104615887f1f4236cc2238613009a4e8c2d292db03863c6a7d0cab30e2e05c487b853124da1e0c12993770dea1d944918b8515c6016c29781d9033a1eb429a909b27463e1c92988af05fe3eac7df4f8786ce44040768fa1081539563d68ac71f0e395284dc35b21ee14d455987170e3227a44b989b30ec650f44918c81170a4cfc1a08fbf12262df2468c57d0f5a311457293a311a23c3c93648d19b6603dc92990f70f0612445f588d105621dfc9d78e6091a34ddc3c1825321ee14d455987170e3227a44b989b3073e0c046ca8017109e214c2fb87b713ae1e24792457d8f5a1e0ca22909b091239542be857f11a21dac8bb48d18f5a426c2448e5503b25114241926d0afa15fc344852f0d0a045ca2190c705f21d2c609872323f915f63c1848324da15ac32b85850afa16642c6917727460d6c6d9819d15661c644f4897313661d8c4928923178e2d7ca198ae30efe29348fe830707b23c944c485031bba0e8c468509b8f06511484d91770b1608642c1926d0b321634a2154458f5a19243258e54a887510c9d14e55958e395400a544381fa0d6c3b18925124650cc571877f1c0e2932a19cdb316be2acc38c89e912e626cc3c18e610f36178c64c842b861210aa9eac21b01253b4e2c38583022e3b4a9b8c4eb0a6536869d18045090e1e0c1a7936d22ee476453080e303aa032c0a3816701f216645268da11311011624384890089324e9d18c93022e2b1c7e986db048e4c1a939d32d0ea5498e563874c9cc72acc38b871913d225cc4d9927104b21f842f98791190235b4489434d84660d323f0c78324e6094c12c92710f2a234c3c887230fc2498c715865f1cc614647df8d2b178e2434530930f85f61d32931d27104b21e443f0879511a61e0c939825311b623644558bc7174624343c38ab314c2498c7578de11f5e293492983f924923472931c71724c51f863958e0915661f8446d527384b249c43b1892d178e23746958e2b261e3824939530f84b21d8c271892d11ba481c4918791170a24ac61585f324e61cac5f1846912f62acc2bc871d0dde1efc26a8817024e50ca939c8d30f2a498e1f08fbf9ba22acc38e93b89ba31c6438893b684b315ac315927284a7094c9bb825906b245da5f9c5af1ff52f56388871d13da50e455c43418c7e3efa12cc25904a6498c9b8834f270a1ea40a08e4d24da337c6278da71b66009c73085e317c20504013811f111e0c1c15883ad17f22bfc5488ab116be0d02447c11f26a2228421f88a304ad0966129937706a2494a12bcdd1261d094e513825306a228fa129ca2724c64dc41a7835922ee4e146d387a90282313c5458cf7157a29ec54c846d156e344412c8bf304a6095c5ea93a484b323c447b88e7111e232412c849ea79333dc5f08a9528b62aaa9b8d371144e0d5c5065371a6ee0d5c9d153658f5a4404205840903be4ad617c807483770c1c1ac8ad082db05b40dd801e82db03240dd816ca19b1634866445f89da117a4b4cc030e5e25a292ec4e30ab1128e21f86ef0eaa2c2c10882130416393c3e78c8109c613742ac84a301b2013a911c1a503a12e963af8ba52061464e1aa82ff0f89459e3978b46a1ab0bec6c2874d0f5a1412861c1e10f5a0122772cee51ac52c1e3d687488f3b1eb47fe454f8a9e29020fdc28903f5153e1588a5306aa0d6c94b8a29008e27da253cee5218d1256355854e88cb1e7478742b1948234cc24a82b1160e166c8c284650b6627dc5228a41165e28a463b88b110b21faca2a4495960e12545208b2f0f52129a583c2b1160e16c42cf8a41207f1ea47bf4b0793ee2c1c5214f6da07e1b62583ca410562291424a8b2f145203643d4801914aa2c1c45688b115fa21647b68a4d0e22294439a8d8514220d7448d4f6d965e28a41588a45173f488c35c4b078562291423285591a4610bc35b8a4c8563290400c82b095cb168c5cf42b1892a2c1c52a8ae513ee3db451487a91e9a1fac3b5876d1732423c5218eb51422168c1a78a47239201341198a4b12a2414406a886311ba0ac43158e2a960f3db452a8ae513ee125452687a91e9a1fac3b68b991486459c50891ab069e423c02691c917a608cc7a7919295cb45545204465960e29147f88b07148a1254525801902d629542f985f108ca1644158446595ca1daa158c01914aa12542d585a714821fac1588a511cb2430c7a742b193ee290c508804d14520d4c8e48a47211e12544ab89d1132e49a475a82330562254423184650e32033c9ea8f9aa187118c11982b09fa307f41164b078a922c1c32b85d9288a487a583c495149603dc5834e4b8aaa41cc0964b0794962c1c5238ba114812c1e5838e4b0b6229043d58a2913ee036429a856b0a92423c0848a2906a6290c24a8bad14223f44836c04d24ba2542725cb9f14812c1e7888a40892b12547258027149243545838e4b004e292424a90d520da43ec4c8506d9c9629144fb80271492006452a85e3092a43545238cd72185) (ReplayFast.packedGroup 6 0x2d48768aeb0092361428582e50e8502d6189862303c204843d68783136a398405a8423126a248c62a876107320d3c5c08252884714dc2f18e630f0621e43c8879511a63cf42e48723035213f48c58fbf04a6108a4dac6230f5a191c322801505e633cc3a5431383c21eb410092b9062601cc17c87e90e964bcc5c44313824202d4936820110fe1d7c4918b8512562c045f691cf0d0e1a14297859900ea43dca15917f02e214d499f834117a902d69368783040221fc3af892517462d7c66f8bed1cc231542f18537131a480c68d8181016a0c4c21f80dd156627a43fa94408fc3431c78d45b3a4a60da47cf8fcf1f4243da223cab90dca10fc9c283750a6e124c02d8b53019a155c4568afd279245ea100c5b30f06111c391820122ee2b7c337c77f056116ce3c18447158e0674391820122ee398c73091dd165e1ea4929866f274616cc49d87910f2623fc31c83df21ee3efc5cc90311b6516ce3c1820122ee1ea445b85b31fe22e649388d0d21ed16ce42988ab0f0608048bb8b2f24a60d4c17f8db30b6603642f1853719da1acc2ab466f8f0608048bb8e6123ba1ea422387231c9a23fc87b44478f0608048bb84470f524772223c783040245dc3a485190cde0ac44da84470f0608048bb876d06ea4772223c783040245dc3f093a324e21e0c2238783040245dc05688db115622dc7088d0d187126d63c1820122ee19bc1588ff101ee36cc3bf92531cc20bfc29b89b527460d4c06c898d114e22c4422885919da1aa40fa91dc936b1e0c1008b7f22ed19be3c1820122ee0f643379271136a2dfc9d149b58f0608048bb80f724a60e7c7f88db315ea2c7c87b466f8f0608048bb866f0fc32eec929420184024772223c77f1cc1080622392710f06080439189b50132274c3b187e104a60d6c93680e12745274e3c18ca11cc22b7c84d47e18f0608044da890d0ec61d7c8ec89d3069e094c1ad90f71926368436a93d4888f08044da87ad03b2111c3f082fb0ea614bc3b1834f06aa104488092528fc31e0c4da8201088e094c3b1444783b21eb4391819d1cc61e0c4928b5f17462b7c3c88793232a188c1ef82c30d0e1d4c2eb82f90f0e431c8e78db31cc2263431c81811f7d0b0e0ec87ad0e8e14bc6094201936a067404b87830d821f8493887ad1b0a1d243a5937704a614c4223852f05f249b438886ef00ea26ec4f687611256248c5d88ae3058631ac1e983d9232a43cc0ae8397052e080436c47e18cae26d43c18ead1cc21f842eb85ed1b661dfc8ca924b21ee193c7e98d2f24da4b5486a92690ba91f863c18ead1cc2195c3f0877f20891f864da80990f06094c1ad82fb27461d340ea80e10a0a14cc93684eb0fc248748cb90f70c9e3f4c0e392698cf2059a756c657136a02643c185dd19421d8c129835b06aa0bec9d192530e9a038428c853324da02b427487e1121a236487b89b312e627a44b884791b65328631385dd125a2f1c46e8d2b1c1232824dac783158e395493892691cc2177498f9195136a0054a0b90f71d5a1f84929926d0a4e501c870874d261e101419e8c0ca82f26d46148014936b2b1c72a92710f064c7c8ca92691cc2189c2ee82f30e9a146405688db178e1d8c1a7825306b60d5412493a324a641fc924926d136a36ca98fc7831caa49c49348e1d1cc149a672a877f232a492c87b926924da4b5456386d7091241e400a5045a32a0c1c1ec92710d8241143b152d58f06465418383d924e21b049bb825319a24116492892317462b8c7d59044a4d339543bf9195249643dc5638be8a497307c9384ead86aa49c47318259195e22a43b18925124624b45e38ba315c62e146ed88dd1a56234c46a8de51f7e1be42808ab3134a1c7476f442380ba17a45d481770b9a172c21184fd0dfe13144dd8eac85873eac1ef83070f26465439682c2a3f334ac650ce631bb632828afc5371f6b10fc7da42c3956649b47d5823905820b0c3ac82ff04c608143599253009a0eb49d1836724920cd49258db2a08b2f143ca8e630c623efc02e8eaf24d2411284dc77f232941164dd8c6a9cc71c6c38b8ab29943234c7df49d38dea287c3b191d923ba398c17d92d50f5a49ca468c7110e3626ec4f6897b13a6294243fd3e9282d1fa63a588510e8519be33793728f37195c094466fa3ba1e0c33790f705f61ea43a98b990a3236cc82e85ed1cc2189c650466f8cae09643c8872322be47722d9c66f27460dd42d9466f83ea49c46d987830cde49b459792550f3645ac9298ab30e3225cc4d980d906a631dc4588b5f10b2236418e839f05621dfc3f48e608f3721fc3cd466f83ea45ac6d98b2f24a649c43d49385172a4e8c87b862b19ad07d6468878319be07d49d1866f1b66009c730879b208a494c06c9255108a229c4c650458cde009c3cd87831cc236cc0fa93a31562337c559871913d225cc4d98f9f06d243dc7e7926d08da178c0848c9123f222d41848b5f193119be2d18f9d0cdd3e86084926d200a11b43ac8d088cdf07d42d190c100ae4ddc9d18ab10f52494c5cc90f723a649b4298931f0cde14543a44aeb9ffa43b2447c04d22b516ce5968a6083eb1d740fa85b3218229822d9c78322ee3e841ba8a6084af178c23c41f59562337c55987170e3227a44d987830b62167c2d585b324e245ac87b8db3004e49b4315853508da398412b888f170e)))) (q (q (ReplayFast.packedGroup 6 0x29fa24bc93b1bb61be223cc04d11e216d2223c7a71e1909b6313922c83c709b40f141e786d6079a166c5f317510b1e23d8f8284b314543a141f58d9e0b3436541a181764772062d12b26da031205dcb53058e49b43c1808b22ee07d405d859121ee11b42d580592746096492981a123a622cc9bb823316f502ee3c1808b22ee07d43d480bb0f06022c8bb81f50f5243049bb82c724da09649298b5323a637a49d142c78f06022c8bb8f4d03e909660fa8783011645dc1b4825924da169c4a4425996a61e0c045917703ea080487b836903421ea47318259116e1dcc2d18d6d1d7a234c9388d2b1f7d09663c1808b22ee07d412c9155274509665a98783011645dc0fa820121ee11b40d089a48403164469841f58f06022c8bb8b2f24a607d49388b530f06022c8bb8201004e39846d981a10f522fb43c887230e4a1d244dd89ed0a32178c05688db11b222ac708847883eb494c3c1808b22ee07d412c8267a0562faa0fac783011645dc0fa87111b6608040138e610bc61ea49c2844724d909669bb8783011645dc0fa8db30402009c73085370f524e8c02b937524da14c43e485ad1d821d24284874283431e0c04591770f52080431181a11b66009c73086270c6a178c29b927121ee07d47608f9f0e2249b49298beb088e4ddc9ba93a283431e0c04591770f522d4c1008cdf034249c40fa85a30e221c746f490c113764e8c9bb82530dce08f42d982ff042238a411d41a18f06022c8bb87a90c5602ee5cc90f68117099c0d0850304b24e8c5a980bb27d2022c938926d0ebe24ac580892517462d7c1008e6322ea427c3188fbf0be63784757878724a646540c092491a4636ca0d0c26704b24e8c1008cdf16a602ec9f4808b24e249b43af892b160224945d18e630d9a1b2c23581a1213e18c43c987110e3a3efc46889ed1bc23d8492988252166492461b8db284cf2d4c05d93e924da1d7c4958b010402337c8b38b5301764fa4045927124da1d7c5e38d2b0342080466f892b16024b0c5f68bd50116376c938425996a602ec9f4808b24e249b43af892b16022f1c13391f916a602ec9f48783011649c4936875f12562c0412c892d11ba099c1008cdf25862f3c4928ba317da18c45ea85f3039a1e1c33281810a320b1c391874d05f64ddc1298c50858f1b2c24b835b0261099e5a9820119be459a12ccb5301764fa4045927124da0686559871913d21d7c4958b01124a1f8c5d18b530402337c5f68e6322ce45d44ca8cb11b363ec463e82cb08ce3dac7b08eaf25e102ee045927116a6080466f8491034209643718ab3136627a48ba80bb124a24ac49687e3160223748328d9b1f62189c31882672746142c16582c71796130c386450b9cc63efc67e85f31f45099e04592710f062d4c12c86e3156602ec4918d9b0c6241945718925174608048768e6304ce494c8ec92551bc23eac6e840bb84022d4c12c86e321da1e0c05d8762870f11ec225940284b31d7c248808b24e22d4c1008cdf124a24ac4968bc716022374961906504b22acc4f48d9b132a3ec495e8cb084b3022c9388b5320ca2e8c2488bed1cc61c4438e89ed04b20694a1c85f302fa1e1a12cd09f20ca0964318943919fa17cc44b92c684b334ac1c341a18922022c9388b530402337c5f68e6304b206843af892b125a2f1c58088dd1a5632d44698caf1bca3efc8ba81a50e3a0e1e77786628343022c12c8b530dc6366c55940bb9a3a099c8ec40b58c4a17744928923125a2e8c5c288dd0f0e0ab445d853d0aea4cc433092ed117e172c0d080bb19020e1c89d408b8f5a02d4298808b0c46328205ad26d10fe0bec045862324da1e541e987910e4621fc3d691990a5e19cc970840d081e494c1a7850a81171eb45a9820119be1e0c045937704a643b43b0892b160221fc9368531016a350479c40b5811621fc9368531040243b43c182530ec224ac5808cdf16a625a44928b5f26ee02d49d187ad15d62e246498ca19bfe1e42649c1b11bfe1e4a61cc7191b363ec47b58cb09713080466f8b5325862fb47318fbf17aa1ca45594aeb95d636cc3c1817100ea035ca1e8535131a43dc730859526012bae863900690ff0804876878304a61d844958b5317624ddc05a93a3009a21fc17492c490ff1d844958b010402337c5a987ad1a821d2a045c42305f602d49d187ad01160d3c1b0840924e6494a045caeb03be076405a87ad0cae2d4c1008cdf17da398c3ce852f0a6214a403a92e124da016400a829d24a621fc3b382bd124a24ac4918ba316022b8c961896917122acc04583a723262f52045c2fb2706022c1394b898e22366c3928fb1196227a446681b11ed6302c5c0c5e91bbd2d4e100912495d70bec3d682010846103420787c707320d3c929850b15d61a1c4e9c5d71751142e05a93a307320bfc79a865704022fb4731852f0a6243cc936919510fe1d9c1ec8e2d175235945848bc71e4a0aac0c1926688470f4c3d683139b5e1e4a05ac7ad0402078405a8db308464ae43f08f1b24da01cc17c85d710fe142c96b839922020c4c5d4450b840249b443f878304a62ea43a587e907320b9420644238f5a078431180b51b66169421187910e46142c34589b59e72431a285c5a50f5a14bc298852900b61d2c17c82f300ea00540e192da88471eb40f086231a020122189c35524a502d60f087ad0402) (q (ReplayFast.packedGroup 6 0x1afc17c845b218e421c03a479d8a521e7274ac5170e9120360a181470b5e016a0fcc5c50bf1037e0478ba3073e1e1c2718bdb06020c8401581f90d42060c4068ff701be21a474a4f9190d20c0474ac8bf07b21c1494e480d860221a46a340df97b60c041cf832117461e1c0c18d3f011e21a42a580b71d2a0a8c72d8391035217140ac880d0fea037a74ac0b70a96060c271802b0f7e1fdc06f41f997b60c041cf832117461e1c0c1802b1a7e07e42a580b71d2a037a369c8f30da53a565d1839f0f0e138c047886906021fc43fb88090f7e0a8c72d839107ba17140ac41f997b60c041cf832117461e1c0c184e3005634fc0cf808f117e07e41b080cf137e3e4455a41f98602068437d8bdb073e0c8469f819f062207e48ec8ab483f32e8c1cf87870306138c015808f10d20c0438e8f6f0f7e1f7440787f71086350490885e303f125d632b85f883f32e8c818839f0f0e21a4180854b01a622fc0ac81a9253a463c4ba81f89bcb2e8c1cf87870bd2138c047886906023a546f24f319e664a726f2c1e9117d2ce60478ba3073e1e1c2f48de528811e6e5d185490e320e7c38887870bae138c32b808f17b60c0459c8b19063a20742fc80cd288238ec2b188270b4a3794003803b13161e6c10b4de589c6023c434839f0602379474a88be9bcb1a7438c8de49e5b16648454ad7937e25fc56b4ef78e921d2c36c86d70a5214c416a904d049937964348e3b0e0a379274ac5c51c8607bc8f94de59bd60e420f4c2ab224e3a520cfc19f1fe207a2133c3110c4a3bda0cfc26714be1ea44b789af03d221a45ed839f166645545cc8a7114062a3c6b983d902120d4c94e83fb1632320c7ad81ef10c608145e788a31e623e247ae8a1d0f720134406819f025d099e1338e0d04ce2e8c1cf87870bae07a45ed83011a7e0c84066834f12720c442b3856308b616ac70d87a9253e0bec092426797460e7c3c384e31bc2023c434830103421bec13389731fee351e1ec8e5a84cf2e8c0d086fb073e1e1c2718de1169207a4047871d18da25ac52e87dd0f7e210c3fb8267040a08447988a1a84cf15244348bdb073e0c0469f8267064131b63bd81a092eb020c0ac426786a635020f4cbdb17460e7c636826703d225d43d4876d06ea4d520f4c26718da07a45d1839f0f06351c35091389a8f0e7c5ed8a830d72081469f834f1659037e1a980de84cf31b40f480270f56351c1338a831e222eb45d0850a84cf351c6368bdb06221a84622826713c727f44f1835d142d351e6368bdb224a0e7c180834f06e60dd458c831d13c6081406c86b9140931b65d1878306220e0c6a38a5917b60e7c18087a70eda2dfc1a78c6d13f107a65d187831bca07a46824de5974637945ed839f1e5a3114892834f06e62c6410289e30d72444a4f1c39f06020c7458c8311127e278c93051258f561db2889cba318aa2a0a796c7ab17b631141cf83010986301c18e4de58f06148c6824db58ee2158c1a78db490831ae40d0408f93aa21044ed808f13de2f6c6f28f2d16313cc6860837305f616ac2d393ac9e5b08143f589cb04223a2635c89e89bcb1ea46f48353138d023e5ed839f06023794066808e9bcb018402e807900f6017c03b8e89276e21044ed8bdb17460e7c3c385d70ac6159c217835516321d8c6f286af1256279461585a11e85379658c87630d5e24ac4968c2b11ba3d0c6f2858f0c56277a744c35517b63cb26d9c92b18563d0a420cba31a0a2f6c2f689e5108227bc6d989c7188a2752420cbdb073e0c04420854b011d21064208301073e178c5ed8b5f117e3cc40698321040a1aa474489e89e630c0445f807900ee01744348f31101a20fc0ac81f923e53cc618088bf00be2f6c1cf88271d2a0d5469f4e958d523cc2420c5e300f201dc02e886917b60e7c180835f07b20c7494e918f01a6152c0ac88bf101e21040fc479b86ba0e7c1808b19040a36547ad893f19060944188869f1da2204c4d189b30f363a5466a8b59133d3a5603e803d06ba24b45e781d1025d106620c8e94a1ef17a45d450d585e61eb40f0930ca16701cc03786209937326c828509b873a484283ac23506914176889930689ff2e8c81844f989f213fc2e450458d260c361868844a04320a410b4fed82fa06040984c398e2e30e27d1c2b9032a01d2402c8051f461e427dfc79507b20ac27cec5ad1f393e8e9ca8a5c9f4314ac22b84b8999b33345404f83a1524f1a793c2fd00e638e2792c0f1176d2d865b08e6e9ddf16446994ec18efa0682756c7592009398e0ec8c129c531eac5d64107820e040c56b41e5836e3fb40f24e159b1a1112055c0ab118d37fe4538b851f1137d631a8e129bbf3c9c7c44dd18b463e726d9c39f20cd30d62c885970b3636cc6e58c3502d62d4a6d9cdcb0efe0ac461a877b20ba30a471292350ef6417436c8df50d7136861d282ab1ee12ede198822b176e0cba6a0c0df00164d2a157d3cb055e1d32650ce170dad0f1e30d83c70c3608ac199861b0456157c35e4c998bba4a22649c07320e931a6119873e97db04247c44bd58ef2423a5c4ce1914512d4e094866e95d7411c83491f093db17a43ec494985ca4752468c53d204121fe51689f518d2283a412c1d900291f260d08ab68c4b0d441ab89f48a1716d404d80970a1516d670a8eb48b67178c64c450ba826424a261ca0101b2) (ReplayFast.packedGroup 6 0xd6474e4b418906277c23e884104a22d044f79061023a27945658d3b0db21adc0fe8f69281608b25a0cacb13b6120c4ef8535108235dc23e8463040a028c04f8b41139a08ac111807501ce31643b1892b12462ec45c2825b0aee08cc07e8c4098b30d3c19783bf13a9310623e86d9278e2b1a5a0c48313be14d42318841040a028c04f835f1be224ac4918bb1170a096c2bb82330db21c8c69c497598b23102420c841139a2d044f7835f00be01ec030807900ba01dc35c93b704221bc44ba4b419682316e00c89f0811f027c0508c451fe2271c4ed80d9026220045af808f131a2d264e8877f13c1210642089ef00322d22420c25f18b621044f843c7878e1e3262dcd4118b6033402f807b00c201e402e8077013e028435c93b7195224b45e78131138e332c196836713a935061a7832d19970f044ea4c5b968227c47db89d49683097c02f807b00c201e402e807727721c44744425f8eea27c412f8b41177627bc051809f0ebe24ac5d887350db208cc61ac35904c5245e4f2875f125a237448b92ec9793279490392ed0c5630d44ef4b4197922d044f74bc993aa097c04f80a10de21bd44f489d91aee3e9c9c5915113be271c1b18d6b125a2f3c5c8c109025d2d265dd89f0922f177448b4b418eea27c45dd825f84be094459ccf4f279650d24f6c35f1ead097e02f806100ee01e403d805d13624edc4e6877513e23d3c119825f1066023c3be89d084bf0844051809f04b6097c1af835d0de627544f789c7270a27624d8c6b709cf1cd43bd870f09ce42fc72c49758ec22d0474e49178ef627823e6c7930f2206c43e6882715aa278447f89de904f26ac47f89a68f9b18f431c8a8c8f3b46949ff479b8dd21d7a280c0c106be345a11bcec5046e2fc428084728d7f332c330462983b219f439c91988b8b0d9c9c8454b86ca3032288c075218e2f221e7c7cd124508c635b86b908b60874113912900e907e61b987a905f62dec65c827903fa08c20f4c46d02120d4c5718b8520a232447ae92e50c524c620acc5a11ff5030606083cf17460e7c0ac878717b60c449b98c5b024a07e43cd40c197460e7c0cf81590f0e2f6c12880c126ae2072060cba302b20e7c3c384e301be0aac016808f10d20c043df81e9101e22fc28883dd13361afc060800b286d14465d1839f0f0e037c434929d231e07bc2e280c0879f067c5338159833e05644df851101be00b4047886917460e7c3c382ab09c60f3c1ec929d03de152c12882111fee1c1406f802d17460e7c3c384e30556023c640830106222ce445f81291c9e25d22a5cba3073e1e1c27180df055600b404787d9033e26fc18081e91bca030445f43cf833e21a45ed839f0f060c04188838302e217cc0bc881d155a0e341a787ad03c20f4c1e7415997b62e8c1cf878702b20d5440e415997460e7c3c384e301be0aac016808f10d20c043df87d90fba203c41388430a96049412881e9117e1e7435f80c1001607bc1c5839107ba0562060c0df17460aac1cf878709c6023c01687dd10861f6441387bf101e21a418082170e2248440608159010606a4798479d800a01f400389af042e2d2438894468a97037c0168ba3073e1e1c27182ab011e1efc4078c810a2221a418083110cae1eb40f081f903d2152c45f8b4b00920f4c94e918f03de03042e285f902b201f4727451197460e7c288879d024a09444d88917169226bc35f491797460e7c3c187870a461524092825109c6037c155802d011e21a45ed830114022a6c1b08dd31eb61efc3ec8917101e209c38889ec9363037c10286b9136127b610b8dd9286d26c62df879d17460e7c288878701be2d7c0d086fb136245ac35989ed0bda2e4450149ed97b60e7c4fe83611eb6245a4d8cba30a22068437d85bf0f3a0494128839f0f0e138c06f82ab005a023c4348bdb060215241aa831d103a1efc3ee81e90fee210c45f8d41016e245e5d1839f0f0e138c06f82ab005a023c4348bdb06020d846e987bf0fba17e47fb880f1086082c9088dd902b11e765d1819f0a220e7c3c384e301be00b4047830113622ab42df8de10f3a07a445f80df005a2e8c1cf878709c60aac04787bf101e067c4348311070635cc060815927d626223cec31104a204a2288c0df033e1e742888205042227b2288c19f0f3a282c1a9879d033e282c5ed839f06023d6c6e9851101be023c4348d7307b24a740f7829f144a0bec4df87ad040a361480c805904e641f40ce89170e3627b635c8ab4922f00b43df87d903d2203c3dc88bf0a8605623cec65717b62e8c1cf878703f20d543cdc81d0a970c0404780df005a2e8c1cf878709c607a445f82ab0fba210c32b886917b60c742a585f90d7e171400389a30f3648420fcc0df17460aac1cf878709c600b4047886917b60c0498b83d906be463c18e881d1fee3e442a581f88d7f037c5d182ab073e1e1c271802d011e37944f645118a5202643d6865701be08140cf8ba3073e0e0c3ce87870bae21443a482f90e6e145c28885150342421c82686bf00ea114422b89171c5a175481b80c90b1538b606f8ba305560e7c3c384e3005a023c5ed878306024f141b08f350f660f646e98e2d0bf11e7629487ad033e2f6c1cf830114161e745448d951ff91e760cf879d01bd3ff67fe8a248f3b14a43d682050f3a28941088ab51d2a413629487ad10a2))) (q (q (ReplayFast.packedGroup 6 0x1043ba89bb0d2a3422223c425135614f44e54425807a010422389bf084a26bc3158579114624b43af8447137e10944d78041007a18ac2bc88a3125a32ac4d986eb131e123e5ab8ce51325109622389bf007a0104337899f091e268c21286eb131e274680c899a8cdf00fc01e80410dd21d7c495892316022e1436787551a1d123e22389bf007e010456e848f1365111e360866f088e31144cd4447804e111c1a78f17019a00fc01d803d0082262c4a8812d0eb234dc3ff466f93a222f4432803f007a429433749d58b5641644cd49d1935e2736315803d008215e24e5cc871df9271e184938e8cd7105c6c68893098a1c4422243858b960e143ca4659806e2e1473d810d267e1e54469833f1e290b1e5228a5518aa292213cd291146909de579810d1bfd029600c8aa2814309dc13c824721b9027e2918a99276a2a2c68880aa811f1fac52f407b8bea363a014c03700523a9c029405d806e00a401d8aec806f023c4e5803713de1fac4ea403793aa00dc3d6808f13960bec02e8d8510a21d4c391907d05862b7c4e8407996de304201bc9e500ba08cc01b87631912248c3138ae313c238643bf89d080ef4ff43f0405d80ee271c02e865913ca023c58d89ca80ef017416389d9006e023c4e5809f0142029403c89db00ee1d8a03cc2c713b2275402e89eb13be19644f28037013e0284052858d00f224ac4968c2b179e04c409780cd01fa161c5c1858508c6122432583d9093600544e8842f05da15a203cc0370f661d9c64d89cc80ef2d0c495892d13d230ac5e786dd0262118c06c849b228e2732030c0c117f9017e3078f3e80bb01dc03c805f00f601740308e35058e2764374865913ca023c4e589d50f5a19ac1e983128cd70b1c01b8767125630ac7a1842f13b2029404f84a108c624b45e789eb13be19644f2808f1396028486182fb0f5a271c02c813104e609dc066820506ca27346b280d90732276c206858d0b0619ac2b449eb858e276432c89e5006e023c4e5809f014a1d8c495892d18562f3c5c889c713e2128437489eb16371b64391879307a632a24f8c46308da1b744f54659994a0b1c4ec8037013e02943b18c89125630ac32c846309421ba44f586d90e462b7c3138b488cb30b1c4ec8c890c4600dc3b1892b185624b45e780a50142237433285d700f601e403b806100ba017c36e8e350dd23d0c217865913b617642f689e10eee27c232cc9df006e027c05085830b26159c81189c6858f19644f282c713d62c6c65289de922f2b1c88680148cb319643d689d48cb3023c4e582c713d600dc04f80a10a1a1c8c4ea8c59138e1d8c4968bcf0f222e44097862313be03f45e6450d8a621d22163c9d518962744163877913e10b1e01b8763011e272c62c89c70d8200dc04f80a1125a2f3c46e8917139a4ac404789cb18b2271c05080a5058e279433186651722188c2f689df0cb2276a163c08f1396462c2988723138e00dc04f80a1172204c44ef80d90b2a14344ed82c70f22188c9a04c5985f6332a48bc08f1396312c4e8807b00f201dc030805d00be2d549db86e30116406448b4c4b8142029462c892d1a7223743d689e50cc60f643138fb11896278269cc08f139648d46c24d0381822dc2665c37120fd32a686189d4972300dc04f80a1172132963158c89806e322262dc7ad10a1316601b8762968700dc04f80a5087e1bbc5a1876490831bbc3b2403793aa00dc1aa89cc806f00dc1ad89c6806f31644f2884113a2023c4e5804713b20d3c1ec8ca5220200dc4f88c9b18b500de17d87a3006210448c081d50a6600da652cc5913ca21044e883d9011e272c02389d905f60d3c64d8c5b13e20f043d18409082232948c081d509d600de6a880369937023c4e586ef16ae27a262dc0a1014a1d7c495892d185623747a18bc10cca10bc4ef85ed12e2276a420c08f1396011c4ec807b00f201dc030805d00be2d5492493b71082276a62cc08f13960d541ad89cd138e275417d87ad218617141e991010a5e2f22620cd5107d12f26681879296831eb417d879307a6319c9b24891844a4d8a420c6ef0ebe10fc6d9483781e2418c1129114814742bc7fd408f814627bc03b807900be01ec02e8061011e38d4375875f014627bc1ac892b176201dc03c805f00f60174030808f1c6a028c4f786eb106d028e62d89d50f5201dc03c805f00f60174030808f1c6a028442089cd1682276437680a325ce393477789c713b6009c06c89e118a641cc4c640a380ee01e402f807b00ba01840478e3513aa21044e68b4113b21bb444887cb00ee01e402f807b00ba01840478e350146027c1a892c4968301dc03c805f00f60174030808f1c6a027c050938521f6271c1a889df021208f464d4841965e275241bc0a3013e4b1212fc44b0ac1023e047825f13de2104102805f00c201dc03c807b00ba4edc3788c4084bf097c02f806100ee01e403d805d011e4edc02f807b00c201e402e807727721c4462d408f98b227bc00c811d13e227346548837011e275241bcc5913de32a44208205168220dc5e44ca9869e1db43d489d4979304744e6801913e22764051809f0142096c1198eb519522f242c8859f11b6276c4e388031e0d20de00c89f1106e23745e48ca99a66275262ccb4113b21bd4420820518812d065a0825110821b7436b873d067931063af892b1762) (ReplayFast.packedGroup 6 0xc5c4c58081131e1ecc3b944d985f650fa18bc3171336268c4958c2b000a26dc4918b851e0230ec4cf807f13661276571849c80ff01f44df803b008201fa24ec03d007e42944cb8081131e12745aa8008862f02044c7807d137e0c5c4cf87630ebe1bbc4d9849f80fa26fc1aa8772893b02044c7807d137e00fc01e90a506aa265c5aa8992862f02044c7807d137e1d8c4cd804705b30d544c940818102266a0b5c4830b2a12da040c08100fa26fc37a899f0de226cc16c825113460c5c4c5816b0ec5109617c8d6282d700144db8d77007600f4491892d170a2f3c780812d02d6120c5f480cd13261b7439e833d23690c5e040807d137e1bd44cf86f1136609ac4c982d911aa00144db807d137e020437a899f1346218c4518c3b1e010b6603e8359137d09ae6bb81e3a7164542040c07d137e0d6403e89bf01021d820b5c03b007a3caa040c03b007e24ac5d88261125a2f3c4918ae3007a42948288993040a265c4cd83ad007600f41998f65093901fe3778eb280fb01fc4d7807d170a0b644e689a680ff3fc416c807d170a3c044d1407d80fe267c01d803d0ffe266c03e902b1f3a2b94622898f1326268c4c583511e5501f64cd807d1326078c5cb407d85b2269c4d7862b1336010404089a3118e22f4432807d0dbe3c1203ec0371346229c16c89a70a6a4dec31588d7126a01f44a089c30bda3c4c9ac8ae90f0e198426c8e8e81030b644d389af0c5600fc02091551166262a03fc03705b2269c0b580051fe226bc00c89c3010201fc01e8941008218ac2bc88b711b638ac4ea8caf131609ac4d98d2b0e3a1edc48587110e6509ae16c89a7000a26dc01f8041023a22cc4c9416b82d6262ca25899a82d705ac1358353132509ae0b5834f000a05044db416b85b2269c4d18005136e05ac4d9826b0a6a00ec01e80d9025a1ffc5c28efc82d70b644d389a30a6a00144db803b007a10fc72580d9132605ac92b898e82d7268c21f82d9134e00144db803b00821bcc24f888b16be05ac66042d99336078c5d68317131600144db81e3172a267c16c89b3131e10942cb8591135e268c9d4899306d20502212c1e317be10944c9444781b2246a212c2d903c62e544cf89b30de60c5c4c5835d1e12111c418431783c62e544cf82d9136600fc01d803d0b3e33dc4c982ff1f26263c1a886f304222f4a16cc31713260bfc16c81e30ed50b6616c834f007e00ec01e85910b3e1da44d1898b12a203644c98b9713350b6600289b704d62e7416c89ab0efe265c59a898b13460364180803f007600f41a9895085b31dc42cb89af166a262c5ce89a3007600f416c88b1100e0c5c4c980d906a604b218bc005023a26da16cc005136e3844135c11d1325001600289a7084a0c5c1358b99134600fc01d803d172a1db43b5899f069e167c376898b131e32e44c982ff272d09ae00289a7084a0c5c01f8041130e1a5434689bb1366209c36887230d722c7c3a5876d0ed609ac16c8b2f172a2e6435b86b9236e24cc3874987a586209e47c88650f96109418b803f007600f441389931972263c4c38261040a0d2418382b1185a266a4c3c317000a269c2128cf7131632e41ab898e904f23e44328425062e301c46a46df869e2352212c425137d11261ac898e884b209c4c5835b08920d6c36f89b316ae1092413c03f0082209c1aa83591326266c4c7804716ae267c4d993e917e22d344864827904e1126224898e904f010401f8cf1136600f459f90510ee72d5c4c946df808200fc67844498dd60c5c01f803b00821d944958bb11602098c36f86d0884b264c1b0803f007600f40208cf10f6626cc495892d18562f3c09680d913462b2c4cf86b70dd24e1a18bc77303c626fc01f8041062e11244d9431783c626fc3b98425132600fc01d8b57131e209c4cf8317040a08ac4c386b7089a115c03a9343069e2c924c3c4251326209c4cf899b0b5b35dc8804317904e267c4cd8425132616b421289930ee60cb41a78316904f078c4df8773007601043af892b1856389c24f4773933610944c981e3137e1ba437586e3133e263c4d9866f84520d945a885ad9b56440218bc1e3137e00fc01e87611256248c58083168af7163c600449d819a04b44c5442583c626fc1aa84251246111e57188d4884b078c778431795c6436496141e38f52266a004c8d51325001e5ac82270c3500162238425135614f401f803d008218d42bd88b511722d7c5d18b01179626ec00289bf0dd21bac371899f131e26cc5ab8acb1326268c00387751385001e29e803d0082178c269898d062e1e1a002c041007e10944d5853d007a18d42bd88b916022f2c45a88bb174602040048007000a25040f189af0032270c2ee85c90b9612743c3871d0e3605dc4c3449d884a26ac29e803d008218d42bd88b91602078c4d78019138600fc5e588b511762e8c4a089ca83c710942b58827008200fc21289ab0a7a00f431a857b11722c045e589bb088e15ac36087230f4e0b4c4d986e50dce267c4c785ad0a62124c99c877303c61d42169c7a70d6e1ae43be82d2888f10944d5853d007e00ec01e89410082111c4df866f138618d42bd88b511722e8c45d8c2b16022fc436786d113661a5439186b7085e272c4d787a70e921464298849d133d272e01b85dd0f0e17242e582ad09ae05dc7fb466f884a26ac29e803f007a)) (q (ReplayFast.packedGroup 6 0xbbc29684b70272161a177c36722020cbc2ce81330b0d094e2ce858281471ddc1e080090b3a44d41b387a30cba0cbc8a8852d0f1a13b405188771aa23fa409ec1c52115028e2ce81d5027a04cc258858508fe194201ec0e3065d0026004803d139e0ef48bc403d806e0014004803d0076011c1b381210922028c3b18925124624b45af8ae311ba1dec129923d262235b41778fab24de0cfc5408a8b0c5632bc2f985f10e56244c72992ca867f00dc0028ae31f5635b45c290e9267e14d45dc869d0d2a1f043f2888708361ee2177d311247a2e143ac89d7062e2a041778aae862f1d643158bc1067e15d2177c037000a0c2c18487591ada04841888bb90bee0bbc1ef833f19fa2b542bb87f101ba1052177c037000a0c2c3ac812106221e4c39689130fe209ac06e84750aa9094e3b1892d11ba24945d18bc704a60bbc183831707320eb43c38a5488eb00dc002830b06121f9456a89c7082a10e48b6441b821a11d218bc763124a2d7c57f82ef800a00dc3b1892315c624945d18b5f0f8a3eac1778a8f155e25bc99f943b0f0e4afc8b142ef806e00143b1892315c63eac3e2892d11ba24947048cfd0fca2b5443d87fb05de259c50c83170a763aac0889074862f2d7c2a886a708324d3a177c037000a1d8c4918ae31f561f1449688dd1c1233f443d892516be43a4574853517723304315841b09b61964222425394fa2a045458ddb0c56022a051c777001300f401d8009138a048405187a30ec6262449688dd0f2a0f4c3bc8877149229147c58a4a8147001408f89c50a461d8c4928923125a2f1c45d88dd0f2a234c1f080a3154a2a645458aaf1e7a275c87f82ef02ea394a051c037000a022c5408a9b12de095a045c00511a634ac991403d8f5a00f2040c0371772022a01ec03d062e14ac2d781e10d12094c1b380a30102188c67983fe81470d9c051803d062e14ac0f085af0d120eb420583e51d2a005218bc5af220245e412981e11ff642cc8a8425384a64aea16cc38b072605dc0d3425386ce19143238015014714c486a408b9f5e43aa01ec5af007900ee1ac803a810316bc0f087ad2162102c03f9181038a195203fc5312162435403ec6490c96005201ec1e106ce1e94051403b808e00241b3803d00fe022c01d8a271886033403e875f124a2d7c3bb8047010101f60028367008e310c0668a1f0012285c4a790ed062e286478c93690eee020450e89c5114e376c32c403b8116011c03f803d00120b6412988b5124a1d7c01d848f143500ee0238a1700fa00ea247c04706ce0c5c50c84059f120cec4b04317890630bc36e403b808e287c50b81a10d5a1a8c01d877f1e32318c508425385b2011c50f8a170242094c18b81a11f4e1dfc78c942514210c5e03e8a1685b3011c50f8121144232ac4928c6d04a700dc0028a17129e095c50d408b807a0d9c19780e3019a011c03f803d00120d9c196822f056a022c510847d1f3502063838a1b142e02044c68553143a289c0e9c5d72679022e50f8cab124a2d7c2e28a1d01021ddc3bd82528103285c50d87071c1d01fe01e8367065a08ac6bb9150807b00242d680470782289c8808399142e4dbc511803d0ebe24945d1878700fb175c2f68a1d007f07845f9403da1da1cd429683fe80773e9c87640098b5203c48bc910108aa1592002c07d137e266c004800500760d641ad898f008e262a01dc00500fa0b644df40058076002404089a7007a270c4cd807d137e00144db8fa7011500ee01d89af062e074c491403b801201fc5658405131e0c5c4958bb100fa26fc01f803b13661bc413182e9001200f44e1899b00fa26fc00289b701161cd46bf440593a2002218bc07d1de1037e0ed8406808319248664009933e00244d9807d137e2434377803b008224ac61584a10a322ec406f803d138600144db87350e2226ea06fc99b00fa26fc01f803b0e9a0ba417d8c35131d00264cf8005136e00ec02086b90d6e10bc18b89af00122b1c3b480df0a32389424d8c291112269c0e9cb851399037e03f86b708a61ae47a2899b01be1d243a686df05f6101403a9343045900264cf8317001201fc35b84530d723d144cd80df0ed2123c4c981d31de9123e102899b00fe1da424e898f044e01d40e9c1d3093d037e03f86b9040a3d1401e89c3133601f44df910121e6264c4cb80df025224942474317800a26dc004807f0d6e114c35c82051e8a267c01e89c3133601f44df8e5503b20c5c03a876901d2127c88a910121e6262c4c989970f66037c4924769840a0874111898f093a264a24fc0e902b6066a24ec07d093a26fa18bc99b03b21eb403f807d05f20ae49c58227082239dc78d837e801301fc35b855f0ab60c5c35c82050012267a18bc07f00fa26fc1a78bb713260d7c24f898e801301f44df8763062e248c4c78ae316ae002236fc07d137e08149c582271326263c24ec35f062d112694f878d05f2186a01ec07d137e00f4224807d137e12744c582d900fe266c8a192490eee269c4cb89ab0da30f644b0449d80fa0d6c4df403d8da200fc01e8349060e1272368c07d167e26fa18bc07d137e00fc01d86f510723342040cacb00ff266c03e89bf062e262c66e8005136e02044d989a3007e00f4495892318562b8c5c2807f1e02267c7d389bb0e22270c852849d8ef2265a040c081093a248a040c07d137e) (ReplayFast.packedGroup 6 0x37f2617c0f1189930b69d5929f222e14ca5aecb5d14e1302e53686ed15252d763768aa886db3d1c3a6433184522d741b68b630aba0cc23fac7f50961301e079911100e92ff6950858697e703bc0cd4bf18ef229225efca990b1a2aba106c20d074a35925eec21b0a952f366558d1c977f31745584bb7957e0d5451d4b918e2600ca5c1ceaf16ef1c645acc717091d2d265a5932b14492d0e2448487169202445a190f8969312242438c2113ba42a40de80ca968702442ae8b43038207142c24b43802a2f9c16e8202967f4c1c2c24b3584463d922bbd3130aed272e52e8cbb116e298c52f895b13760bfc29e8d9b06a604846868b1b17ba22d43468ba31176272a045c8db01152c6e29e8961117e227c1f088b511b234340454b158e0e1ab257fc771101d2bb6518853d14652ba65188a2d13ca27d256ec26104c62b66152899295af05f406b915a9377230c49d85cb0b9226244dd4ad58df2123a4f8c71b091d27be50b89fd14fa29ac4f2c6ed13c9085658b82ab042927ae2d6848e93d308f42368d3c87f7286464b8a0f13e628541fd8ce125c9196632c8a2693cb11b411e810906ae324468488bd0eae3f0232cca9914f628348e98a3e83d304241ab834a800b001432c4037806e07a24f0c03715ad277e01b8ff693b700dc6cb44a3800a00dc2514257800a00dc12b4107800a00dc08349d9806e30e2053c005006e029a23cc005006e11e224bc005006e125a4eac005006e3c724e8c037000a32f227dc037000a13ea11dc0050475273e01b80052871273600291ae938f001401b8bbe9387001401b8b14923b00dc48e495d806e00144ae49ad800a00dc4d645b3800a00dc2d9488d800a00dc4464943806e00144a149bf800a00dc7c749bb806e443a019c0370065085601b8214936f001401b8fde936700dca2049af806e442a4d5c03722c9269e0028ca6934700146e1499f806e39124cdc005229117ee01b85fa932f00dc7de4993800a4a1a411c0051045147e002851e931f00dc0028c0a931700dc0029298930f00dc0028ca292a300dc0028c6a871f00dc002838e9283001401b8dea923300147cb4913800a00dc48948d5800a00dc73648c7806e43aa444c03721c921ee00280372129174600280370ba121de0028e42907300148014441800a00dc2204831806e3d82413c005006e3baa40fc0371f011fc601b8f6a8fcb001475547dd800a393a34fc0370d3d1f6e0028ea28fb300dc0028ed08f8300dc002881e8f7f00dc0028e468f7b001401b8e8c8f13001401b87888bf300dc2fc47bb800a00dc76f47b9800a394a21bc005006e10da3dbc0051c6d1ed600280371b451ec601b80051bf11dce00287bc802300140084771800a1eea3b4c0050f6909fe01b800504fd1c1e00287b88df300143d846df800a00dc56a46ad800a00dc3f245ad806e001467e4581800a00dc3e04509800a00dc3ed4089800a00dc04444e5806e1efa26dc0370fb901a601b8068896300dc3ec449d806e1eda247c037190111d601b80050df110b601b8ad888372ddc52f433f8a2e195219ad3dd1c3e287a177c711156e2a2c9fd8d110d690b1e44b8d4284a716bc9fb4119a18e168408c422fa18e3e1209cc53d1be904d61838a528147215c4c4403ba1be31f456f8a4880130d9c004803b00ff167403f403b826a4404023803b001244d40518139075a35dc1cc8c3b0a4643b43b0892517461e1c1638aa515162af455b83070a6e360209ac367065a094c03980090b3a011c1b38135045e115c01e847b085a1394258833f065d04d60049135027215ac01d80470242008c11181ff03fa0cd4868841b026a118c23f82ef0ca20f940df8396826b16742c381352105106e2ce84830b0e493c08b865087ff075408b8146866b07fc111825300e204e4004859d0ad600ec02381210b0a422c2c1816d08c6120c23f82ef002a0f8c1cb4253866a00242ce858704a6002409c859d022e1944284813521a1094e19a825300110cd600481390b3a00ec023836708c6120c23d847f07fe106c0ed80750b0a04cc983821f0669106e2b583670242106c61082ef0b0a045c00a83e305e6101a1ffc3670ca216040ea81c5028e101c07692b482730d9c09c83ff220200242ce8475093a136c00a877f0ad600ec023812118760bcc20383d30b5a1dec9c5858721da123c07e87610612327a2d6d10500e9136e2ce864d0b05127608b864f0b11123e876876112462b8c4958b01124a02e48094475801216742b5803b008e0d9c0908463090611ec20d8c210efe0bba1ffc13907fd106e0718415a60e051a1ffc77f001230ec29680090b3a15ac01d804706ce048420a814707fe12bc231847b20ba0bba1ffc52d0076011c1b3842f08ae1dec8768cdf065e1d8419883ff124a081439188e70d6a47f220ac52d0b3a15ac0908d7705de118c25b833f826a161a177c037000a43b43b0892512462b8c177830715be26241ec80b90f8a140c0058da285df293c5268919142102e601b800510d20c1c56f898907b2381c7d587c50a06368c04480bd0172210c45f8d7307260a8475d4139801200ec023836703b607543bf8139090611ec23f801505e60bbc0718c2121da1d844958b01067e14b43bd874d246a404a19fd10100ea087c19642ef86ce47040ea800908fe005417983670a5a362c19741398b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e53480d5087203ac51f809f1516047455b8983270a1ea45068b95153247348308aaf22e61fac513859b9c2626ba21cc09f20c210e488e8a3e88730354545859b1532009c5578adb0a46029429b811d156e2af4346809f062248ec51391e10dce23ac21c8bf91516260c5068e8701b24e4c4538b8711de2e142388ebf1285166e2cd80d5004e148c54580a50a6e047455b8abd0d1a027c32c939317f2283232cc2ff0b37027c2cd8a3f1a6229a22cfca8b0a46355204fc659115a16c42cf809f0efe4714158409f8cb222b42d8859f22e603548e68a99023a2adc53d923b144e1bcc5458523013e2bc42318abd01d628fc8f08e5905fe23b2456c11d156e29ec91d8a270cb203545458a0d16b628fc4568597153247344f280eb157922b608e8ab714f60354545923b144e28345ad8a3f115a03ac01348ad823a2adc53d80d5151648ec5138a0d16b628fc68880a514d2148c1b48d55115a2bf407587a9157a4e947cc8205181a295232cc65914d123b655b8ac127f63c2c1774659a0b228345348a7b01aa2a2c08e8ab7218234c45138b5b147d03564768a7b01aa3bbc53440d5823a2adc06a8abd0d1a19645068a992476289c75689e481ab047455b923b144e03543798a7b11db3d3453448079226123a240c9190d6903565348b2f147e047455b821105fe1964506835713061ea47a68b9914f62a64026810917a63b5c119823501aa3d3c56093fb100e23b43ad86b50e2a269c2404807941a2a6408482ff06220d5c40387cb10b221940978265063625148eb499980d2227232cd15514d1047608e8a6882f7312c2da411d823a05ec4cc8abd0fd61ea459786589333047454c817b14f61fac513899915ca41dc6228a8b147e3ad43128a0d05fe32324ccc7eb144e2664052811d153205ec5578b2f207e455451f8eb50c4a28341198c389333328c57289989947047454c817b14f62a2c013877f133238a43d59077188a289c3b68a3f1d6a28341a7908f191b08cc084939893332abc3bf82b11d4a047658f8aaf2476289c651811d147e32f4506835d14d234cc3d4859123d20bfc35c8a8b040a0cf44cc86d9154a1c8c6464ca3994632f62cf905914d1328e0bd8a7b2476289c55e86ed141a29a43d48b2f173228fc11e8a8b05fe2ece7068bb2890b18ec3cc417b82f6166c6998a6882f741840bd811d147e2b2c8e68a8b153245cc91d8a69270a28349ae848519ad05ee0bd8bf9a70a29a20bdca99141a29a478891731a66169c0138a8b02f6335c5978a3e82f7175c0bd8522975b0b6ca1a4b758efa295232cc76d06ea1962214c4290d6d2db603a9101032e0cba5a9c41b165e271420d87eb16a52cce06980db15a92c66174874a905f1dcc41749818dd622343b2465394e24fc45544481887a123a0a4c0e5260e0522190c35f0641079e02a836b16ea079a223c48121190c86378821116d907ae5f48a9e814b329454d8b3314ba02946528a9b03d62a744c08a7f064228cc7cf836901ee3e7408f8a9f14de1a345fc4321930229fc6528a9b175a286c0f58a9d197a4184622885514de280457e835d088d02960f58ca5153629741908dd11f3a1eac5f080a5175a03dc3294321994a2a6c52e87ab175a286c0f58a9d14660c8442a8afd188a28041ae898114fe111c7878a6e93033294651432193022a9405282b106022eb450d81eb153a084452e8399194a2a6c58c8321069e0d740668fcf26422802670c21105fe0d4418d8bdb0e3a08ea665d1990a5214bc7318014997b2eb450d81eb153a08448308ff114de29fc6228a0106ba4e9c6764b33975a286c0f58a9d0de62cca652c657175a02941588129194a2972654c5f313d5329605282b1194e29fc32b82011ae902963ae80a5154a32940f587111539329e4c08ca7151a195c4e28549023e2a9429181eb153a32a45198cd714ba28044e693851ab63c4a654cb2f14b9329e52e8657154a15242918bad03d643ec3d48e4d1d6e356476086529913402c6448d4e99473fc454d4bad8fd629725accc1f151907ae0f587a914b92cce8308a6e83d707ac52e49818eba02920f5c75d014a2cbc51981eb1e1e2cca0f5c76d06ea28045978a3303d62a7c5d68a1b0eba29bc4c091d317322a324c0c98119462a7a4c0caa313022cbc5ac4ca58efa2a825accaa3175a29bc50d86ed0d8238347104b33966639fc5ca8a7f0a462d645004ca3954607ae5d6876d172e0d3c1ba8a331402328c09482b10ef207ac5998b9514fe148c5acca8d138a335a0f5cbad172e1db41a783751946280451981eb17322a344e28eb50466380c45941eb954a2eb45cb876d069e0dd46518a9b14660bfc500896b14fe148c2618f7f1ac2317c1d383a50efa4f4435c8aa103d6081483887dd16b1328e51982ff1402286c7888ae5174229bc2618db920d905be0d9816e8aef1d644778b850aed327e0eb90a3028911265658448984b309435c4af786ae2bda64dc07108b6324c8348566992f2dbc93a4b3797d234bc59b873b23b511263d18f4516de01e42244c9184722c52644d1531e95321e28990ce849f026404b848d0046093a640c069110131ae0e29098912742147a544c591261312631c65120a931760488562989b308c7024c4b8136025c9e94c398212431468644558c321154967461b8f1a186c17c8fe69127224c36f4c35890e) (q (ReplayFast.packedGroup 6 0x2b1a477c6e90fa923b67d381a08f6f236c49d8d2b0cbe1e1c3db84dd118d23a65618cdd1419111614089ea80030034000844491bf13844ef45e791be179c2f189630939237e4b58a7f0bea127245ec77d149107c62fb85f517b62d7c2aa831f063a12540f883a512da12c2459c36101b233b4046832306061be41d2848e826f14a429787ad25c244043e181b703be2f9c09b480581820d545b847ff86c639ca3dfca0114920d6c91983d9060e1e9e30380a68d8f0be4609450f85fe3d7a22ac0891099059629885a10f42184434581650eea4bd42b181df208e01d428784548cbb0bfc20c4659897a17842e44649925a2374a1845978e4642ac3d187231b0a192432c87230b2e1e9c363836716da45e432e47a78c921c8c3d184eb0e911b1e09487792555196639183c116de0ecc85b84eb0c2a4aac6858e5105f64dca324c6490f461e341e083b3216e4aac9b9860b1ca119263d18dae8c4b3cfc64b460b8e4642aa2d8c2fb25ad16ae0f086110b4a017c97a90fd0ac5169e4918ae3124a386411a80b88b2f1e8ca08860a86f328846cd8a22806f00dc2d58a5b0b2e478c1bc459781ee296401b85a714c62b2c5308a130dce165a1bcc31101ee2964565893906f23b0407a45ab895a298c52f862b1dd20ac43be9264806f12b452b8a6301ee296401b859114b611b45a985ab13f24b944fc8a6312b60c4445e886518061e4470d82ff0f8a22cc9c086c7085a15046a24037806e298c52b8a130dda165e256812505621df45098a63047a0d442568a65245a34a43118b5311f2161443292d0806f295c07b8a5914c6256c2568a5f06224dac4fc8e1b05fe165c2eb85f10be632242b18b5314b603342368037021222cc81e884f0ffe09041f08db5025a0e94601805c8b2f12b452f8597194a03dc52c82ff095a297c52b936b13f2298c1888e1b12b616c45a98a5b132211b401b88b30efa40f449a88d7048229941f087870e3220e22d8c77f01e9165e2568adb14bd12b67f882d381ee29620d4ca3b01b2282207bc1a90a92067c07b8027014a16c458e8b2f0b2e201439182d3245a18d499a84ac8b6306a40cf87a7172e16c40cf81a901ee165c2a48027014a14dc3d38be119722e1c0d0877d076a4bda2d8cb1d033d124e3be899084d3005429486492515099e0109306841f2b1c4f380148353067c13487ab166209a40d48b87033e2fac107862504ce283a107c5b1014a178c29b8b870352067c1348beb092624ec49a88e91156214c42f87bf041e196463b8a048cb31d5c29b868f0d1a23b43e2821110f62c7488f86350cb1083e2f1853716a228dc51689f5141e1a4c1078e9a8f7f178c29b88ab16a223a444f925505fe0c2451689f5141e1bcc58b820f841e16ca249c1a904d22e1c0cf8beb0b6223bc1c180a50bc614dc3d581a118aa0ab45b084930f7e254c51b8a2d13ea283c38d804d15ae265a3dfc1a10df640c45ca82ff108a20843ad88e5114e2c0443287c511da313c46f8b450f7e33aa5cac97324aa277c270935096c3067c2d880a518aa0ab40d481a10df614dc1348b8717d61eac2499325189e237c818868d0d3225cc5398a05143e277c2d984e109ba2d82249cb1d0e6a124a477c0a50bc614dc5c382b1211e23bc682878712a628dc51689f5141e0e8c1d0871b087e013437984db26a21a9c42686a910663bca477d08f05622e1c49d8adf10be227c3918e1904661b1c36c88de8b6306a463644938b2e3bda134c19f16fe067c3d382690ed6165c5ca88ee84d306840d4c19f163e09a405285e30a6e2e1c0cf84930a162c742d88b9f0c6a3e3445a8ba3117606a462a4b9f833e2c742d88b8704d20294249850b146229b450c8a9313fe0bfc11e8c0b1765124e0cf8e2909262e52134c19f170e15240138269163e142a21ccba1087109a60cf8e290a92009c3d38b1f0eda09a4391880484d309a436c4b95945627e42f1895914b52e1e830819e96f7084488f4b638ee21fda5a8c02f0056155a222cc8108892c363798d52935f1cd40d048798e3a123a3e0ca2d01b227ea0cfc549033e21e4653877f0562009c2f680eb02521fac4c89239246e0f6420d893b126a1e4c9b6885310ce386c3e08a2a90f3067c29b89af0bda21e480d4175816605d40ab48798c4e14dc2f688a7115621e449d81a90f0d0e16499839683530ab42e581770b92135c3ca879111a60e140d486ff09fa0ac43be93b8935f067c63689ae960b202c36f4af181b2095a56dc6271322189c4e5c77d245926be0528627131226ba11dc8bf047526be76082b0928b2d4c4c4475d8c4e3efa0fccb5116c6115c880419f83f2067c87d8a5e833f07e40cf938514bd067e0cf8a8f0a92009c6e5898516a61d7450189cb130a2cbc666419f94be15240cf80a5130a2d4c54781f9270a2cbc582898d114e2e144a2419f8a9226145a98a8f03f21dfc07582b1146a067c45a8a5f128b4e1458648ef8ef602920fcca5f2896297c0fc8b2f146907e602c8a0314be29c40fc80a50efe0ac41cf819f1002217418880a50efe4bbc15880d906a6419c3038e0707b226e4427823310ce2dec6b98a1d18a605cc0d381d11016204a0fcca5f1406036429b898d03f223bc45841f980b2280c53881f91d6123be42c8b9e91db312450a48ad8ef2027a32cc59713fd10e6714850a823b18d467340d58032) (ReplayFast.packedGroup 6 0xa4c54f86eb16b1224685a8a1b21562a940528aa305262a7c3758b3105262a7c85a8a1b014a2a8c1c2c92b1602238a149c29311222d1485a8a1b21562a943d681eb146602945518e550e921d2c298852f05f229bc03a86f50a0229240ae83850d712d168558aa5034207ac51990ab154a2a745a28b59966222f649280c111792d160528aa30dde1bc4537918b143522468558aa503d628cc583852f21e62924060892511222cc60f380a50ec22a8a448c1eb146642ac5528b070a5e43cc52480c1124a14c45378293014a2a8c37a8a1b21861ecc500480584222c823dfc1eb0bcd185e0529193154518560f38b308527029455181eb14660d5414943c38f4a184430b8d630c2a0f0c6a6429383d628cc0528aa321562a94149852907c6340c5244293852646621fac10110350f8e1f18d9e85270fd4149454d900a29221fac2d703d628cc0528aa305f614a42988a1b002a29bc85583e50dea2a942808a4885270fd43a44255814a2a8c37a86f114de2b2c54e41eb8f5a0a4c39187910f262b7c31183d314920eb4339854d014a2a8c12a81e70ec224945d181ea8ce70bec1b284088a9b0eb43d682550f0602945518a1b0dea1bac3788a6f153e2a740048531158e1cd4565805703b235dc35c938b02261a1c31082230697058458e41eb85261c8c56f8a49075a029455182550f260f4c3d681e70ec224ac580834b143619cc0f581d914020d9c205434b86ca15320f5c0a5154609540f3876112562c046158bb1124a2d7c49182930e461e4c1ef87910c462b7c0f587ad0622195c1a58a6f0a6219cc0ec86870d12175c2ca85a10f0e2a3453f943b010119ce39c8ac716b10d2e0268ee7131e2244153899285271eb412a81e7014a2a8c32b82930ec224ac491892d18562f3c1a58b450b8a28043df91990a3214c45378059026e286c02684a108c6332c93581c90cfe19cc09780fd0b1236e25acca9f1a522a825a2d1010a5e46621a5c7ad06961d22448c0a5154604844ce81090f7e08145e883ad24490d2e17d82c700b629bc50d82f305f20ba40528aa304aa079c149876112562ec43d685290a5e005403a81d91f0e28043ff8233047a2242173c71b09390b1e2988b0685271eb40528aa31b120bec50d86f50a1a29ba0f5c0a5154635b41f08a8d0f261c8c1498d8905f6286c37a86eb03d629ba149c0a5154609541f08795035e1e4c391819d03ce1d844918ae31c0e0d2c5248233168a0b1c00a83e305260b9a5a2c7930e462a847d888918db22a7a163c25507c21e543118d6d151a14a49458a01013606bc0f38e0714920d2c3c987230f5a0b1c54f823d14360bec66542c79ada04145468c690695095655288910eea2a845a28a9d0d1e029455183c126d21de45008a49065a0d9450d8921153e2d641048779149202945518921153e1bc41ad865712d606ec7ab892b124630ac57192331c322a3412a8c1127b229fc53787dd0e2610fc1634b59814a2a8c3788a0106b61de45ac8a4891232a94102877515422d1454e868f0782029455193690ef22804524835b1122286c3788921153e2d665ac8ae324662a3460893d914fe29bc5b0cfc71ead2d664918f56968b195c5a2822b26c52d163bc83c1014a2a8c196834f06ca0d9c50d8a010f7e248c6b54b4196ae286a3dfca4915c6029455187bf060e3eaa166c763125a2f3c7f682cc889f113c62e432b8656158a40bc1e10b4a017c880917883cf079c2f380a515460d6c1ac8a5d1402286c0f092d9220214bc50d82fb03ce1eb42f3834f0e9e15363918b4083cf029455181e706b2286a0f3c5e703ce2d5c54e41e78bce029455181e70dde29bc0528aa306b629740238a0083cf297405281e714fe2a8c3af892517462d7c47387830a46179c1a787870732153421f8a6f008e205a2a6c5510ab203346d8854c83cf02942f38aa303ce29bc1ad8a5d140230bc0788a9d121a24945d18b450f0e0e648d14b45a492292454d85d7228a2d620f3c5e7014a2a8c0f3881786b628023fec68d12d2273a361c5d709dd079e02385a903ce4bf22f3c0a515460d54519443785f64e421a1c181132d07de3b8881683e32a7c4928bdb05fe375c0528aa312462b8c17f8fab232629744928ba320622d7c2a4896b0ffa08fc0f886df0bce3a2c21b41f194ba1ff41a1896b014a2a8c5a28a1b12462b8c17f8fab232624945d1903112562c044b49065178a1d540fb8a9b07a607c48618a00868708fc119896b014a2a8c5a28a1b12462b8c8c982ff14ba24945d19031125a2f3c2a486e90d8a1b0c5378793108a31641a188890fba130c500812b20ca32fa3fec96b014a2a8c5a28a1b12462b8c17f8fab232624945d1903112562c045af90510ffa38cc83286e91536406453747fd8a9216b436f8509091e179c3fe943b1d1613846928110968b248c57182ff1f56464c4928ba3206224ac58080c116be1524375820d047a34a471986df107a179c1448e8b250a10da598c0a50ec62a8a3dec7631246275ca1d89ea83ef0d0c0fb8795178a16b43de848f2876263a269c2ff0ec6248c5718fab124a2f6c5d188bf1b4240c41a4834703e227fca1d84d30fe23cba0f8c763125a2f3c4928bdb05fe036488f8b73025a09540f84b1d872e2b6e9e5829695af087484e49e7978e1924045496d85f632cc04a493985f610243e18d85036e))) (q (q (ReplayFast.packedGroup 6 0xee2448dc5033a059454d80a5154605bc23186fb06b21bd43b3892b185606e41b38a01009a3a14250842f0a3600ec87c8e60807700ec6108a9c8077029455186f502ca0d643b3892315c615ac21f84350ef200ec524872d1c0e06ec2c083f48373029455186fb03722a74125868f07820cb4102821f186e29fc3d191308373088c101832d181a0a620d9c48714de1bec0528aa321520a9450d805b06b206cc1b380e31dc106ce0528aa308c6121c37a876712562ec461581b32152280402684a10372032c07c8780837328040528aa3154a1bd40b28a9b0ece24b45e78bc7062225ac066809118a2148c32d87b68367029455186f521520f040dc836714023a143d181b31f6e1ae40488a9d087e29fa0d9c2050652267406582e9037a06cc20641b9878242a40b280a51546310c196809101c608142de8a01133a07140dc8eca854b0d945ab8a9d04961a3c152424b954a091e37d81a082df118c37d8b210912121c36a848314de05bc73a824b14360d941238b57153a1a3c73082a5814a2a8c1e08c43065a02441028c3714fd092e537823304a2093402d80a515461bd41ac876712562ec4615824b14021ffc02682e9094214643a6424b814a2a8c37a83590ece24ac615836703aa045c610814b153a164c53f8711217a2a9428c87a30e9105be0b28a9b014a2a8c5378233057a092416d824b05c2286c02d83590dea1d9c4958923176230ac5718b4114920c1c4dc834907ae03f41528a0106ce038c0a180cb03b605ba152c6f522361ffc02682a50942146c4c94b41814a2a8c1d68397018e0cbc1998367040a446c5004b218466118c54f88cd24ee2c044958b31154a38fc5f848cd814a2a8c54f86e30dd60a4a459c891153a2d5c01c8a1a91231c744e748058efa2a94524830707b2079c0528aa302ca2a6c4c487630c62248c3eacae30f7f3eac4a84671835a06c473d454d852a1ae20b2c16514b9130e3bc8aa48787163477d433f88da16b47be898a85971bd426e84e124510b167a2807484530ccc1978229242d0a4e5a08a9c84bf097c62e42558e9619c43a641eb8a8222fa095ce41025505963d681eb1466029455182cb14de406450d835f02ca175c16286eb04aa2a7c53f833f05264ae42618b728527399c149433f823e511410c42c582ca175c1658a6f203214c43d681eb14660cfc4928b5f0786129c16243c3859629bc149872317564aea162ca7f014a2a8c2988a0100ae130c6378559023e10bc162433f814a2a8c0f58a33059629bc80c8e23143505960528aa303d628cc1658a6f2032286c1af854d0ec20f0c54f854d059629bc29887ad269a0594552901914360a4c3ea87bf02b2401c0ec833e8f7f28040f58a3309861efa3eac2cb14de14c43d682930e4616545d586808f7f02945518a7f125a2f3c4918b8512562c044928bdb03d628cc1af82930e4625ac546811f1a26306c62b85f50bee040c4ae88b287870b2c53785310f5a0a4c39183c28a9b0b2c53785310f5a406450d82930e46029455186eb153e0f0e56381d917561a1a0b2c0a5154607ac51982cb14de406450d835f0a621eb41e192f50f1a4d341cc83b3078a28040b28a4914fe0c046ca8bdb124a3d5c9e08a9c87870b2c53785310f5a3b92165c1eb1466029455182cb153a1bbc2a68aa5100a2a7c34687bf0786286c10887d50c222d8453f47d583d628cc1658a9d0786286c10880a50a9a2a943df8aa30dde1eb43c6839907662c8452443c38596153455287bf153a201454f868d014a2a8c37787ad05261c8c0f58a3307861e341cc83b314921f5418090c314024564492892b17b62c0418e88cd019a130c77f8a8c8fab0b2c2a68aa50f5a2a744028a9f07861e341d9829305ca1f548cf87cc878707ac51980a51546175c30883c314fe280421f8bee8fab0a4c165854d154a1efc54e87ad03d628cc0ec83eb0e721e343ea8aa0900b07ac51980a515460d54149873515420b2c2a68aa5014a2a8c54e86ef0f5a07ac51987d50f1a325c1cc83b30a5e29247ff880514351f560528aa30dde25ac2eb86111ac629fc14e843f0eca24945af93ef0e26261a3e6c7ad1b52325a2a6c0a515462a7437782930e46195c0f387610f2224ac580854d135e2a7a2a6c79303621bbc3469279213e25a44c742cb8f5a0a4c0528aa303d628cc16586f50dd2286c54f82fb09b22b1c3a98aa505861532165c89115421eb40528aa303d628cc1658aa50ef229243e68a9f0faa456450081e10eca0d3c1af90af1436325c5acc2fb18cd1f5634a82930e4607ac51980a5154624ac4918b0115c61f548c48cb122ce2a34231846706aa07ac519830112d62d645008b6d9c0e181c080842c96b316645fe47cd83d628cc3bc8a4909221eb40528aa309b21ae422486b7143608141af8cd1124a2f6c69f83990f1a0f2458842cb91222a843d682930e46029455181eb1466195c4b581e705962a7c72a819d03b21e443b08623124a248c4968ba301822b8c5e7871914920b0c34386890ea6175c17d82f90f0e286c8638717074e29fc24e881303a23c1c50085990f9a2d1617f8faa8597079c0528aa30ec21a5414987230cae24ac58087d523121b2c23587910f2606c4165898e91230a4c0528aa303d628cc3ba8735154a2a7c0f386e9117a1d82149c1eb1466029455190ab154a42d450d88911542) (ReplayFast.packedGroup 6 0x2cbc51d8a39145e283c34a8f4d1bd22ba43ac887e819303145a980bb1395031e0ff942e818b1df40628019062d0316062877f01761df458f8019013e067c42b93ba818b308c06393e7058a031c3bf80bb159603142c8806f12f23d2c449811b26d6470c077805b0ac608bc0c98c63029a0dd4949839703fe1ae2063c0c50b2202ec3be80c7240242a42bd85650ac6032403786090332184c631809b052e0e5c1f38b9907e62e72064c0c724021dfc2c88dbb163e43ba063c59101762c4c2c3851315961232062c5910176031406380c90af618ca062c1890efe05b400f81bf162502ee05d80c509860b841fa8acb0d6e1ae422d8453126605ec2c884d5072e0ee49f3907b225e158a1dcc2e1018a130c1fa80bb0d7224cc56586b708a605ec26a83970ef22e643bf8161077113568cd8d7113b90ee62c8816d018e2c4c87786690ac50b863be82e1034222b2170c4c3018a02ec56586b70d72116c2298fa3057208b487983b9184a0b846a744c38ef2106e5dd809e86631dfc01840eb95960682062c0bb0efa03143bc8331062d03163f5877901d6206405d8ff1017616440628f4518521dfc83c897d11fa114ca118c33046303a47c140eb817603ac11883f481d71dfc3bc809f0efa03ac0d043f58ef23b0404f40eb806202ec9b58779013e106c3be80eb0466297c70d8a2b05fe299452d85dd07ea21744708b1a81d72b2c62640bb817603dc45640bb94b202ec00c809f09861dfc42b80eb0efa2a1c3888a83165a33cc7b644c3974202ee3be8a870efe00c408f8a7d017603ac51782ff003241849c2809f150235ec4fe8ae119760f4447088b481770fe43be850b0176035225ec96114f912865d6913d072d0fd61a493bf14b50f4629e904b0ae90c8e3bb83178342027a170c19907a106260c4818d1a9d0b6e015802d06450b5e1588a52857b130425e8ad4854b127481241eb903e0c140f5400b978a0c1c05c800b0f690a662d48c008527385436f42478eaa1aac8c641e7850e0b6206ecb5f0aa2156429d80dd0fee0ab427241b981e2468a0b2c011103502961828706806329740dc8aa5006228cc0528aa303ce1d8c4918ae3168a059454d80a503722a9455181e70ec624945d180311466091c6f0896b15421c5c38c849d1bb6087c31786de849718c490d8790848f00c451981b9154a029455181e7117a1d8a10fc925174611d43c841b9837226245f841b9848e02945518031146606e43b1892315c624944348165153618bc31882ff0ef2292409283d91c32381c7d582510dbe1ab4405882d1fc60b620dcc1b9154a1de410f42478062179a10fca4903722a943ba8e3f154106e60188a330372292406089250c2906e60528165154600c45198a9b12d61854492892b17462c046f0906503722a7438e8ddb139d06e60b28a9b037218c430a9065006228cc4928ba31bc225ac96086df0efa2a84101c7170e3212720f8c7b90cc906e60dc8a7f02ca18544918acb14de2a6c8328031146624945d18de1125a23745718bdb03ce25ac4698e2b0c2e0bfc36f8dd7093906e60528aa303ce1d8c360803103e228ca0b7c10111a900ee1568871112e240c1d48067030205f40d9871e806305bc54f80311542059454d877d1492376c832816f153e00ec55280a51546079c3b1892315c624ac58089251746059454d896b1d5e22ca0d9c559087e1afa0b7c03115421b0401d8804816302c43b4403b9bde00c60b28031151a2a6c0b780a5154605940188aa503ce1d8c492803b151a2a6c0d981b904962b2c8378a7e80771bec01d8e6102ca00c45468a9b02df1de40b7403b82ca00c45468a9b007605be60f8a488077130c5ab8031007629bc0b78acb023d05be01880a5154600ec5378009140205945988923170a2a344e28cba8077286c0b28b3112462e1449281e700622a3454d8e0d007605bc18b81651662248c5c2803115362a340f3871715c624945d1896b24de080c524821f1402270465d421f875a079c3c18165014a2a8c1b39249065e29fc29180cd1835080e3168eaf0e3226da0b7c16515361c5c5988925174600c4546896b0eb2047c29f8541134e1da40b7924914923abc0fcc719091d05be0b28b31125a2f3c4918ae3125630ac0f38a8d153628046dc8afb009a3d7c26a8b3d0dbd00ee5718031061208d434e87e7069222fc1418db9023e4924524403180622a9437d803b048e05bc3c08b5527bd05be0b78031154a091c598892b16022a7c5ab8d29143507964898ade806305bc0528aa30ebe248c57186fb0ef2292401d803114360d6481d8d271c0d00c60b287790f460f041b280310f860f4c8c08d1f03ca1e4c00a90790b2d05be01d80a5154623340b78a1b0de2328454e416f836606e437d803b02de2a941b281f9034106e60528aa314de016437a86ef14362a741b282fb19e906ce0528aa3001229bc37a86ef052505be3bc8a49246a1b5c466403b83662a9401d861512562c040b78463040632c40dc8a9e840723340dcc73d0db106ce01d81b305ca0b5c3d1874a836700ec17987a302ca0f0404b91f70f1900ee23180a5154600ec2418009153e2334500835b03661d9a01dc0a51546118c537803b153e233434a920d14362d5c01d8a9f119a29bc23180a515462a7448681b392562c04658403b94de05bc2448dc5036600ec50d83650371)) (q (ReplayFast.packedGroup 6 0x41e12984ae80c7018c0834777805a25723b7c7a5215d1db601789be8ed700bc4d1476786ca45023aec5a525b51b563258f2c8d5730741fa4669a8360fea32dd2a706e918ce61383f48c5b47641694617a54a0d4230ad29705ad179e80783b88bab22a41fa45bd92620fd2213c4271ed1010e02183f28b772d2c20d45b9889a3d622dbc5d50061168e3a6874905e60f1a2c8c2ab133d161e5e694488aeb0d6c503401980323b8a2b9c01911d108a600c82288a5700645db45238032468228dc0191691142e00c916e826b006409a44d5803216f2261c01913c110c600c84308967006456244ad8032509a24bc0191cf111e600c924c88cb00648d9445f803247421bdc01906f510e600c89bc870300641c0441b803228921fdc01915590fd600c897e87e7006453343e7803216da1e5c019157d0df600c837c86ff00641bf43c780321eba1dcc01915850dd600c8a7886e700642dd436980322a5a1aec0190b710d4600c8a888647006451e43178032282a170c01915750b4e00c8ab4858b09cc1b8805885671dec01842b1805e25cc4bb896312ce1b8c81940bf8b92173c0d580be853328fc2ee8a34852f024462e845f0ac909860ab85cc84031bbc7f7406180c245120f6cabd1f762ada0dfc6910d2626da0dcc0550b5e3dda0c9c5ad0e3a0544247418980320acc533416d80322a5ca0a8a528283006454b8a79147a07b455a40f7803245da06ac52b0965032606c90fe818b00643af8ac281471604488409f80322b0c54c91730ae6334c655408f8aa2154c06b89be80c325c427681b920c6450c80690d2806f1b8c3748a37053228b2013c3c1078d0066064816d00c2031400c8369006e0ac40a0802701450186062801906d2018401b82b101aa3e7c92080f714fa27f40478a17266e0c1c5708357068e218c451905b02822a12047c7eb018900660c4808f00c2124406284390192006404f80f7018a023c62289fd00c2064c50b804d145e0d7401b82b1018220cc2488a8324c2278c379826110aa08cc57e8f4f05de2a1a0c9ce29018906260648019013e03dc06287a9145e1db4062803703260ac2064c0c9018a2b940c440f59fce1e32064ceef0189023e06287a90ed6031404780270fd600dc15885a30251023e01b808f0eba00c2047c16d011e2c7c54080c922aa0312064c03705620f642c892ef146a018424880c5140635e41a98f4b01fa0d1c860885d10c20304580809f0eea4a0a047c16d018a06fc04780f515ca28ba047c031037e03240b680c5150228d45548a8f155637a4501820100c200dc158808f0032287404f80c108f10806030849116ba023c50e41bf8f520312064c16d0062018424880c5006e0ac406480f5146228bc51c8aed188a18d42d189f521820f6470983fa81eb03540b6803100c2124406280370562030445a80f50a7a18d40df8a851bd23e320dfc03102da03d401b82b101aa030445a903900c103d601b82b101aa030442e80c514fa37a42d189ff0ede0f641a983731d8d03260188061006e0ac451a8aa9151e1dd429e809f16a6030445a8c7080c30184064816d14d5032606480f5013e418403080f714fa00dc92282b081eb031401b82b108ca1e7c6238128819343ec0624061819203d453680c5040203143d48037056228b403080f514da03145cd819386e60492030c0f514da16440628037056203547cf8f29211e28b44fd83d906a6018207ac0c5006e0ac40df80c914e203543d58f291ba2168c3b789fb211e28b41ec834f0182407a064cf4d018b00dc15880c5019204a400c809f01ee296401b8019013e03d41624189806e251415840c58032027c1698da701aa0624062819300b24e7417081a0818b06240c980c50589064e0c9801915960a5a0c9c19306460b863bd8192858b03245a980371321064e01b900103250a5e169809e837f18ac01b8fbe8327032452f41898032106a0b6c0f701a9047e3bb8030818b006404f80f714b2298c06280c9895a0352062c03705620314064939e818b00dc15880c50193369c09440c59912175c4fc803705620f641838a5f14ae284c376823d15ee01343c9886110c61cc43978bb111ba0984131902915b102ee0268ec8806f1df405d80c503122d4c1e5819302da1ea406281890ef2027c5a980c901ee00dc05d877d023e28845118a17129e3d346f48a1513e64b9445b8198823f064c0b687a9018a06243bc809f16a603dc06480bb0efa0d4408f8ab912ee2a147a68de914ea281c02681090332200c45b812d134a3a4c067846910be067e1a882ff20a2181c28782351629066624b8cae823f03241a88779013e03dc0b682ff017603143be823d03321dfc08f8031150e461c45f92b310ba29ac9c28c8e8333064c0b687a90efa37a4890816d1e9a03240c980bb0efa474c6308cae832705b43d48779013e03dc01b818901920bfc06280bb0efa2a3c5548aab1502287434a8f4d1bd229c48028a02806f032405d8779013e1fac01b418981aa12b407b87ab03120fe41b98f0c831303542568ae516fe035407b80bb018a1dfc08f8a8520c227ba064c0c902db02ec0628a5b0efa046e3bf80310c6a48b2064c0c9018a02ec3be8c45023628c451d8a391b3618d4198411b81aa03dc05d80c51ba21dfc1fc811f150a3e744f740c98032027c07b80bb018a1df406487eb0f52) (ReplayFast.packedGroup 6 0x1c3435e8901040a1fb22adc0e907e6182c4a245138e022b7a1e4c69d0cd50e3629b8e7d113e1a743828703128248fa0a8c86b071a0e2c0a981510e020a0424787990c7216b215ec6430b0901e637e8ade80ef0fcc1e486b707920af407483cb08b601e41dc87190e2e01dc2c685a506d20c5c28990f322020b5c19180c106a62174919451386ea1ae42d283170b1a0da42ad855d08b60fd428982fb05f2106c03a8357009a05c40ef819b093a204c0b881090cae157c72a819d02be07446ef451382121eb4428874b0ea623d4336867f081a10441f182e5069e0b5c00a9233037a218c58185b680ef0f2407482bd00ee144c1ba855f0d711d1e3d685b105f6361402c87e905c609ca2afc45b0f5a157c17d8d8528461fa41728dc68abf0814170845b08a61eb41e5841b0dda08f469488f90f96157c3a587e905ca103420481df03c23bd41bf455f85d20be412e8075069e4d0c28d451388b6114c3d686b91caa07642898613218e157ca118ef505f24f9c02d8411193e0dfa289ce5503b2025c3d686850d1639dca22874705f6446421cc33d0db501de07483c900ee116c2fe85631f461ae203bc45b00f20ee4880832321e60b5c060885d1312188c31a83691c820c8c3d690a51c0e08cc1a7851b06a60bec03b831687930af407480f7086218446088779023e0b5c09a83d907e616ac64b83c1062e14bc191835311a20da42c683770ac24a3c289807d180a1cf44b242bd81d2168456580f70f42184460885310ac6065428882b70ea504964288e2481d321fc16981250646308407441a387921ada074c87f057a0f2c0748351119a068c46b82d312aa1adc217843912fa142c4c0497d8d6e30a447a865118be3e6c241842716220d3432780310b6d10e616986b7085e235c21c811f0a6e25f42a8498186d214d4660897f114d235e1fd85ed0bb2047c1dc41a381d20d441fd88fd130221fc16986b7085e03a41a88551114e03a41a882bd07f60cc4313853712fe0f2a092c3cb057a03a409282d706a223f41fd81a30cc3189c19841a387f625fc46b88a706a21e443ca88d30e564dec4c08c770cc2068c3dc49818bda23a24bfc8450dfa1e424bed351114e1c0c791412592aa04924bcc4511925255643f82d3119a0fcc0748351057a0f2c4aa897906d2142c29a82d307f61adc217897f077217b44be935092ff33cc456497d8dfa32ba4bcc3d307f60f6416b86b712f235dc22690f3033125e661482fb066238943138cc6858b0bec162809292ab2554285879492ab0bec1698c290f261c8c4aa42f18e7a092417886db12d71d3421386b692bb00644a2cadf05ad23f629b8330919b24c446682d683ff106c1a783570a360c5c6bb938881d321fc16983f311fa03a416b81ff1263006456f41ff85ae0fec56581ff05f624c461489399c4a34b20ffc6b905ae07fc111812883ff0b5c1fd81ff1263307c1b441ff959630a47128c231f3604a41a682311de903a647e83b907e621fc16982bd07f623345658f450d7243cc61180e918520f8c712819912621ae49f381ff279e01d40ae839692633e6c1a6809701f2031c1cb434d958e168c891419990b6508c619834a81d3308c7a290f315960f2c1fa8369123a2d5442d82fb284630cc1918d4902c203a40cc8b1d0196217c1e983e501fa0d34878491d8d6e1ae4565891d234e30c47cd491d81361cec19e86d8919b0f2c4668330922b08fc5e548cd919a0b82488cc7d023d23f643f82d308920fca474c779077100f61d68b35007a4e2422886b691c30bfc19142bd826a0cc409a877910fe0b4c47083cb07720fec2ee87170e320bfc191830b06120c1c3ac83f50c4e3bd40b882bd118e172448a878691c321fc17f81350eb20b4c1fd83f506a21de41dc85ed0662189c3db88ab203522ce31387b690ff1a8407b88b310fd23565e286de919b36741fd48bd8f460ecc4568fff0f1a1cec9b848b38d4203dc21c89888c9b193c3268014915b1e8c6c248238d5e36b441148a99b0a106a449c877096121fe3bc82d690e3054c0a889ea8e4f1c8c5f442f78bb2080216fc6950e4e2d1a14dc2f727ce1d2c14d822728110a6e16f829a90af22ec21588fb06160af405f482d821a1da23b5c69d0d362d7c45d8cb71982196479e80b30ed5206e95490c30a3520661b88411032a051a402c30123bd200e37794288fff077430186828fd7296c52c853524051f6629a89c2837f1d540df459b8a6a166a11bc6e7046d0bbe37d82ee80070c0c00140bf8eb202fa2bbc7570aed13ce31584f2892b1d5c24a478188da271a32ac5371b0516fe2df86548c3f16fc30f46518b7e1e02310c5bf0ca118762df8620899f16fc30e401f8b7e007a266c5bf099913262df84c882cf16fc267403182ce00c20b1c1630061181630280308c131824018415f82be00c20b4c1690061193e32780308c8f191c01846458c8a00c2321c6430061180e30180308c03180401845ff8bfe00c22fec5fd006119363268030837f1d5c0df40858bc602123dac4eb1791166e315859a85b70b6c3ec4237801e08da177c6a105dd000e001891c83db07b41dc47af86aa2d123d5c36512711ea61ac89808b3f16fc2cf40138b26004a3cfc593123d1dfe92f83b885630ac41fa45118b42144232cc5370cb11dee1b18c508cd700ac59944af89c219aa129c6f52451)))) (q (q (ReplayFast.packedGroup 6 0xbd431686ef0c16196a17ac5a503c2308c61980e505ea158a1d9c44701c10ebe1aa8a3515be1e443308a2885330a64291879307a6206a14cc35515be28a414c8779147d0a661aa875f15be28a44928ba30f061e1c14c833085eb431c17a90c715be1e4c51483d3075e101a189c67f1b090b2630885a50ac2116c64b4173a67e35b436f414d8c2e146c1aa83530242148c1a782fb029a4e4451a8169147e17b43c3893b127a2f1c46e8e0902e628a416484071a42072433285190e9a19fc563865b0f3628e2164c51b06aa148c17d835307a60f8c1f287930cda1c8c32d874d0f36141c36b8a3882e71e1c49a8ddb127a237443383d9060e2b7c6b9838b0e460b243a685ad0a3220443328173039d05a617d9391146a1de40b4414d86aa148c2118a35029a28fc1d9816994520f643ca8627023d053630b8355084628d428d852305f60d4c1a785ed0f0e24f446e859d04f205a432d8c3b0cfe09d46c2809b080205320b4c51b06aa24ec5e3878306a6148c248890d0f3618b451c831308020fb461481688b3b1e4464a865e82d3188c313816886270bec1898d8507a64c2456344238a36148c211881a8af30f7c1f087ba88d311a42bc426780aa24dc3648ad7240211f42dc414d8b3a01543d087cb029a0054133819528b11f2e08b87a18b3a1b223a1cbc1183e0f4c51490f3080d11761e983d9080e43cc16b42f1802a2b1c17885a31e8a14ca0b4d079002a045c0e385850b1605a40af8593090e457403a845d27351c3677d80ef045d1c161d783b11df51c0e2cc8f788dff1e9496b82f526291bf631385dd13cd1bde3d68b6f07662d9c29791811aa247bc3e646d38b3216121e2c3c52781099e82b82668cff316417d82e304ea1cec070466d85f6026c293926304e9182e954851b0a46206c95d892918d63162300c31106be16ea1a9d2a906460d4c18b455d8e0e226a011c023267a25e464b45178bae3ecc3004515a0720da207cc03101f2194222bc63524b50c36186899a884b12346028acd0aca08ac82343c98bfe180c03a438d896e14547bb415d83b22b1a0abc7ad0d0e0ff43a941518f5a14c46bb8753084a325a07bc7ad16b103a6026835704c503563d688510ea60f8c93e40798a521914343407786fe102a00ec69b0791006603c833100f223a403b83510a6e01e41c180e907960fd40d087190bc603dc20d83f30f5a03545bb88090032077c0ec8e5505c208f442b88f1132a2f2c376846306ea14c43a9810705f24df200cc3cb00ee01e41c183510a6e068438c85e301ee03541fa8b7710120fcc00c80e9003a39540ce815116be22ec215815d062e0e341b486350b9617240ab87031aad0e3636a8e5482bb0d441fa815d0b660dd20a8c0e90cae03541f983cb0e2e0fd438c849d102601dc03c8351034203dc20d8b771012006400e8e55033a07441f28801106622d40a88375071a0da462f94450daa0c5c1ab804d1e0e04bc19180fd184203e40e3438d8a6e18d43cc88af03ff0f7c2d6415187e603a41e5807700f20d4429b81a10e32178c07b841b01aa0fd45bb88090032007472a819d0d8226cc46287d30f5a1c44248853103fe1bdc3a982e902ba0c5c028826b2576098c191862304720bfc4e881510b9105763d685310ea60be472a8121071a0f948798075081605741bf901d01522c7200ec3cb070614dc2f1841b0f5a0fd4170801d047a215c87988f124d626545e586ed06ea07fc28687430a2e514c95d8595062e0da431a905e81ab0fcc00c80e901ee106c03b83510bc60f2c38c81a10a6e01e40b8855d0c1601d406a801d8a5e0f2c17086950f5a106c29b83f50ea61d241799329002a145c28a922b020e0dd4376801d171e34a41b4830911e24a2c5af85b3062d035629787ad08360d440e481d903c20c5c02b835701ae19b422b850d0ea6035417985150029182e3d683510a6e01cc17c860b0392078418b835701ae2f5c336c31706a2223c1ba460b8f5a4bcc3f4455d82e203a41f987ad00f239540ec855d0d8e01d22aec3f301d2068407b838d9caa076404b87ad0d721adc6bb833d08a248aca228e04803303a43d683cb07ea1c8c00c8e550e961d240ce82f90a5e244c03a817116ed03de07b8369034201dc03c80e9071a0bc4614801507e6156e3d682fb03b2319c609438d834201e407483f30f5a0bec80c8c670fd243cc935874703be508207bc1a100ee03a431a80f70719144e1e990c2871b18d41a885e316ae0c8c4ac83170f320f4c86183f282a30d442f187170e3214dc46188ab1cfa227c34e866b0ab903de03b83510bc6068429b83cb0dfa1bfc5ab85c90646467446140798796156c1dc87170e3204d416b807706a20fd41ec80790bc60e340a883a315be26245e28b770e5a18ec2d640798ab60ee41f9813505ae03a41e580f712ba395403c85128abb0d4471385568a2706741fa875b10de144c1ec8393071605dc0a7c1e516ed03de2ad80f707e603a416b807706a214d41b48643029e1574498455fa20214bc945455d8f5a1adc9ec8e5503b248aca118c5f08b9053e074807706a214d41b486430eaa156c1dc80f707e61eb409a82d707960fd40b881df0c06421c5bb86850a621f742cc814f0d6e39548db828382be16da0a7c3cb05060f641708019047e15742db814f1ec60e4c2c5886b08c61b4a2aec4bb236e) (q (ReplayFast.packedGroup 6 0x21be2708d1a805b00bc015802d202a254a436c5d512a521ae5dc89668217042c2d6430d887610cc186848e90af0c143b692e30d6920fe10885370d1e1d94568892506060c144738b5f0e2a1ad43b6881b8a6e17949bc47fb81ae26623f6c52108ed1f9e391850d18c11f2e3b1892315c62c9c91347a1a17228da3a1c5e10cd51cde54986d1149d1c0e29b81ba8dff190c2c146f78d2219aa369c8e716be22fc9718b1681632e1429a8e931cf6200c82280b08d9314d4002467f8c8e0052336c5371cd1196e31f810f1e5d18f63ab82ff0612138c10a40a381461cca316c1b1131d186654a8cc914ed029618180a48b9b40e454745cb860221dc4a0883f213612c22c8c20b1615146e006841d0ba1141e871872089d7230436f44bb954e1bbc538430f861e1da2234c68f2405113e4fb8d0d148d105647f87910c4e2a3a202cb8d12c22a3a1d7c8770d590e562278074871318f4234435383c2169402f41bd836240d2038c6110f0600644bd87a50ef2325c3c68a5100e201cc26883990a2206f453b8a090a5e0d4c5ed892519aa3ffc51143539a7e320c2c842f5941206a41b08fd685bb0264643427b8eb20e242e5424f99ce0b5a124c6bd20220cca0eac0210ec506f630c87a503c20bd20c9c4831f35024e2ff83c922020be431484108093075417d8753253e012427581c5037a16da01bc9cd1e25008601080370139022e3d685ff22ba01e41f14021806e00841d783b88043008401b83530242024c16b819306d2022c45b840483270d4c28d8523069e10dc1ca90c281170da431a83fb0bba376c0454093806e008436883688043141c28d852305f600dc1a9834f04921dd41dc861705c2105421b90c3073200843168093233214bc29490f305660dd4372868d06460b5c06088f122ce21741e9856b05fe0fd4090824f04f621ac436889f114a1c6c29b83510326020c39882408327150c2b581210326104c0ce863b002a0b7438784bb1d8617342eb8e30882710b435690a50ff604420c9c153032509ee19182d7018223c48b3885d07ea119494e815304f60904387873109921ab420987fb085a0444852424f8a8a055460440938b32430c21b82fb0e721cdc4a4864b07ca0ffc2c4915d1f46093c13840218b32430c3d681e10c2e0bec6c280931df2316c39c894900fa0ffc2c488190042123220ac037082a0922032c68d20ca0ee417f83f50c4e387432d806517021e4449d89350e62227c2a285431bb6130c36f842d04161f9c41e82888cb7189c38d90650cb624ec64c8ddb11a627aa32dc71b0e3a0bfc346889f1c3a136c2588c7d108621dc3988289041608fc3f64415882a0fea30bc2fb0b72182e72c8cb31bf634d2244c4890dad16e617d90c3216a316c56389490c961b4a2d4c1e10dfe1bdc86143eb8f460fac8c083e90f1a4dc46a8452ba8a6332a283c523006e0d4c1a7807f08470fec00c84158efa0b5c203ce1d05650fb62f182b2876717bc2f583ab09ca21d21d7c03705e10bd62d291570ac10bc63ba8018848336b436686cb048226b213cc59907d9092601b801882d3166403e8703167d053616b80e58efa006206ec77d05ad027615980188127308c61980e5082900de21183af06aa03745148169029a00dc1cc851b06a6148c1a782fb04f20f8c6908ac7002a0bc41248fad013a024a13cc51b029a148c17d835508460ecc13c8a35006e0e641a9834f0e761d3428c85250a0e101c0e481db0cc601d446d8bc70ebe216c17a450786aa108c1d982791a010ece1aa80dd1452053429183b307ca0f8c244818a87670ebc1aa8423146a0374514851b02d228fc0a6803707320d4c09085230766348456385070ebe0bd461482f08a0f1bf419843b38a360bec29143af8a3605341a980e10a45099e0f085af04cd03761d78617006e0d540b48a3f0746146c0a6839912a60d4c0908523069e0bec9c88a350bda038432d83b30c5a10fc48689250e3603721d9c14d0a460d4c28d803707320d3c17d939101c224e439d8b2b0e99038607080990cd90ebe1ec803707320d3c1a985230a360bec9c8814d06aa1e54311879f04f105a628d83550a460d4c01b8399069e05a214cc77d145105361aa8a39006e0e641a9851b0a460d3c17d814d0dd21b8c32d862d00aa19fc9bf827528b21d340ed88ca829b0d5451c82990a5642dc3af892b160205348c443398b0224242d685ed055a00ec38f8eaf0f72410a14cc51b06aa00dc1cc834f06a6148c17d9391146a04843ba875f147e1bf4159414d86721e4a01bc35512a60a6401b83af0c5a141c51a814d147242dc398872f0eea1d7c51f892517461c6c3c38ddb0e3a32a20a6c3af0c5a0d542838a350a36148c1a9814d05320ecc32d890d125a237439182fb0e9a22b428c8a3f015a1c44159852a876701542d483b28a0f146c29182990e4642d2200c90d124a24ac5d18b010f0e376c38e85f3139d0fb603e9332875f0d4c0a68c230a3630cc072803705321c8c1aa8523069e0bec3a5874d0f5a1e8c28c8a35147e1d7c492892d174623743c385d70ace241c22d8a3104f2361c3a1403785321c8c0a6851b06aa0d4c29182f5184630cc072803714722b2c42d91150d6e116c17d874d1bf61b5a17ac35506a6146c291862d0dde1b8c17d874d0cb628e429380e0853305341aa83530a36148c1a78299075e) (ReplayFast.packedGroup 6 0x2a9c50e8aab151e28d4977835f0a1d032672f899e809305540a984c2800f0124099804300923ffc61987a30eea0bec4288d85023e049407a8da501922dbc266878d088a001c26780fb158e4f8c0c6860d0195032602187a3062501263bc82f5008640641968059025a0084024877505e2423c064896715222a545238e83146229b44ff86ef0eca24945ed88bf0e2a320c08f84f7027a3042096c0430f460f043e18673026e07646a88fe88193047c31a853d0eea010c17a901900920cb417d87a3211e0f140968d450192118c11986db21e21c8c0ec87991ffe0f4c2978b6f081904b68478021025a46a4526412d85ee1a3c0968a0485ef04b450440c9a11e008429e80c9117e0bdc8e443c599be412c7c6432d8b52010a17bc85d1c310bd63bc811f00920bd45478e1d148d0bd607a802105e2047c359908f0eea14f431a81b70d1e439a0dbc98914a103d602187a307820d943e186730ef206dc1f5804305f61e8c6d2831316de03d20c7c04307823042096c3d91a29032631a83d08093010c3d182fb025a01243ba8fff0266049418980c90889049602187a30249032609680490266010c7ff87a305f621446c28449158e216c71283c5019104ce02187a309b104b602187a307820d9433987c30ef206dc3c6832d044a358c0c7804707d5012602482f505ee04cc096413d80860e645b7831b09a2082c449413380860bec3d183710626010c2c98133027a047c3bc87a3230218841f58583082230143c58e308267010c3d18409081e2dbc3c58e31120e13a4099874f1e9230fa096c2f1023e1de43ba82f5009211140968c7d25d22e32096d41900421d944918ae3211e3944501860702590bde02182f70eea0bd4024859709aa244454044d585ea010c3d182f706260bc402487750086165c08f8c7d154e28d45548a710d1a132a17bc2f500920bdc3ba844580860bec3d18da516de36143f4878d26520b94a0742f7823e1dd417a804900860064413941900421d944928b5f0a6e0bdc45f92550cee28d46fb8a2c85ef4c944a2868d12810bd6024804320320bdc17a86110b1a3bfc2b0837705ba301217bc04303c20dc42cc876f0c490bd6024804320321dd400c941919be047c0108765124a248c4738ae3128e0bd401083f9150e4cdc54289fd148a423c71d834517ca2db217ac53717aa22fa024c04305f61e8c28b8049166e41e46148d85002a1c8c0ce82f50f3e071498442f58ef2047c4aa8019025b008484786b305ea04b417b8c7d14690bde63e896f149612ec50183d90eca24945ed8869117e1c546418be50f32171c3898445072504b634782f48093145c02182fb0f46012461d84831b4a2dbc0648ac70ea24f5c29380148193183473b84d48053036417f88a10eb64e4c5b58bcf10b217ac2f78555223e084c2208029020204b2024c517008600844ae804915020fe452289010ec5012628b895d00860bec01089550f4603247ff88bd115a14148478723158e012498483d305ee1ace5538e1d14990bde29b82f50d1e22fc3cc89251082379a17acc7d155503264aa811f00420bd45538a05019228da17ac53705ea19dc51a82f7145919de010853705fe132c3e080348a2f010c28b86111ffe14bc64b45179302010c80c802112aa1e8c4ae851712c628bc1fc8a83150e27f499b8a6b05fe291434786ef0eca249449188e717b62b8c38a8c830c0e381c70c80fd04660b1410286b50f621e6435986231ffe19dc2c24517930200844b28a05146e1de4526851720f201f24acc75b124e21644ac4517808641e4614801503b2145a4b2c95d1302010c80c895504a2259408f49818b72010a4bec3e30819145e06c8043203225e428b87cc92f3229c4588ae310b238644acd11f046625624b2c0210a6e0bd44b28979145a1f0417f803492f314dc01086ef108210fc49288e716be10ac3898b290aa2132c2f2821492cb28ec2658a7685eb32743478a770dde10fc17a495d92aa00624acc2050589255602187a318e925065538a83128228124a2caa9150a281c4a0c5d918dd24f62d084b89273114c0b14937846a2b52498c6ad10ee263a209c3070d1a43249018d570a72104a480c9890c6221fa47cc00b15bd23161058cfa800b14d46ed800490ff15ac4c48adf07b2188c43f482795020fe44624805952614f490945bba53616ea385c68f1bda2012061c3070a6e055408080d10185099e1b88266897f0c0431a8b5f17b621a445d8dbd24de206c72f86590d3a209c24e8941097e1c2c3c4839286ab0d5431a83d905fe24944918b5f10d222ec215926f15c62e1440d86590f3218dc08689b70e560e6c4ea48f58362223a474c2ff1b01236e0c285fa91af28bc29a8a308d671acc662878c89ef14dc27b410d821a3e223f7ca2f146218d400241f7809a1dec09681d1020607da352d33d00850b261648042804f009c021450f8a7a2b420bacb5f02ea2bcc57f44c58ff21b7c088850e851308fc14487ee848f19ac18f86a5048d105e2ec80258c4e14dc4928923125a19245af88bb10f6237401285510b92234c7a884170989233634686e30ec6249483293ef24061f9436f40258bd600920bac53716be05d2465ca81118b387452248c196ae284a452c3850ec505d645d855302ea3cf244dce2f1555223e444930490ff24944918ae31c0e002c07e812109a9))) (q (q (ReplayFast.packedGroup 6 0x3bb2092c921150903fe7ab8925124624b45af9045179e46c40dd8a871412030c04740f580da009c0219369000e03fc4d080f481ff009c036811f09ee010c9b487750ef2001c5118a1113e62864347913281eb009c036804326d21de408f87751eae248c5c280f501f727dc5f68a4681eb13dc1838ad1152a18d417b4071804e1a94036c2f10086009c07a86110ef21dd400385ab00e2287c5598a4d140a03ec07f858d0ac210bc4908ab1166e29cc1bb8cd508c601b207fc02701ea03ec00380430b5616ec07f876481f7010c30887a5000e0cd407d85a123e903fe00380f50086009c2d585bb00e228dc3088779149a0c043ba811f152214f431a8a051566287c4b9892512462f6c71d8dbd170a397c641869d1aba040c38384b109a2325a038c00701ea010c01385ab0b76047c3ba87a50c221de409280ff1f0a16340668561211e10bc0388a23129e28444f981330e16345c5ed8715190604f43c64133a1da4f6419a407180861dd43788211063e215457e86b50d1e01c207fc125000e03d402180270b5616ec02b811f0eea1de407f8a19144645f429e86350d1e22fc492941f0eca118c482833481ff001c02180270b5616ec10886f10086009c3d286110ef21dd407f8a510d1e3d5c49288e717b61ad421785670f1a03341cc8cd881ff009c1808211008618443d2878d073203fc18d4125800e03d402180270b5616ec08f87750ef2254c5078c9d147628a44fa86f1211e0bd41ec88d114622cdc516804d19aa041456840f58eea006407a811e81f743b419a8ac70a6225d207ac027000e008407a8a1f1446283c50b868f05fe14dc2658a15006a064c4f9403581b200d207ac02101ea28dc5599255150603ec1b7410b87c600540ec840a81f725cc013800707b2248455880fb03260cd453990090d3a1a6c1ec8765124a248c5af8bdb024a2b8c40d8e5f08762f9470c8e070962123c11c810b0e0d03ee4b98043004e1e9432b800700ae281400083350a6242240b58a9081eb1de4010908f01ea2a1c51d8a51042214dc3788f57124a2d7c5ed93ef1b7a19b472f86f7063d03d68478027008603d40f08021000e03ec0a98a45124204cc54241b784221a3c4738bdb0e2a1ad469f831f087a0e743fa92fe8327010c3d2803f0a623b92099c2111eae2b44492892309ee2f6c571859918760c7c703805b205903d6099877901e904ce0108a87147628245bd80ff97b624947ab40f5a11e001c02b8021004e195c34780fb02a6291499b89fd1242234407a8a8514fa14c40b540fb945e1c0c51440018602036429b8c6f0eca17942f08925125a2d7c5ed8e3b179e155472f831f0d3e1ddc40987df000203fc0e88f0681eb1bc400385bb1eae249449588e716be2f6c6158715005a03d45178a2d0a6e1c4c21f804d1a861fec2aa40f58de23d5c49288e70e2a24ac5d88bdb0d1e084441f80f50d6a29ac641843d01f503d63788f57124a239c38a892b17622f6c3478783107e084435a8a6b2236267421e8435057e0bac01980a51095009e3ba80f50326010c09987a3004d04ce08f8133003104161ec892b12462ec4571871517ca0412099c193008603d41e080070ef204cc8bc834f036d04162a18545060e0f441a28347047208d408283ae87a30f5c1ea878913264b343b441b787a2189c0db8989142106de313898907d615ac0db43eb8c4e255c5288a4d13ee291c7ab8c7d06be24b45c687230e5a4aac46e83e117d216b438a87d71486176c24743d1954e25bc50e8aab14960f14501868f060e0f644688a8f166e29c466a81bb12462b8c5f28e190c0e08e411a83ae83271dd40c98018836f29342278cd31ead064e3bc811f000e0fac1e880f50ef21dd408f8359036e010c3d183c10f1a175c3bc8775023e001c5408a4b078a14dc35c81a30d6e088c1158fe5085e2c448a885510326280c4538a8f088b2b8c91943d18ef21dd408f800707a20fae50e8e1d14210f461ac86b307a206de3138b8d131206dc99b895701650f465408aab0e06292a07ac77501ea006217aca3b141e28a44908a3881eb03d4021844905e90f1650e8aab1496248455442f58ef2001c17a90a08627294450893c3149d0bd617a8779023e1dd401080070c4e4dcc0db886d0166291217ac0f50eea1de4847811f0042001c50e8a3515022aac525853727862aa435b842f024a217445a89251c3233441198a710dba120c2318dcd151d049629b8b5f17b610ac71d85550aa2397c3a140f58ef2047c3ba80070d66049407a83132141049617a811f0ef21acc00390a100421de48478125023e1dd4189d08f0042001c3c1862726e606dc4368763142246ac492892d0de245a45ed88dd062504963bc8775000e2a9c50e8a351556292c7ab86f102490bd617a811e86bf18bc3958790865b337c5df42f585ea001c094877500421d8c1968417150d0cb60108763124a2f6c43680070f0602cc5178a8305fe49845c840b38c4e1d8c3c8872b11a6249445d85d90a6e43fc79e85c90c9210ac05984c116290c4e26f803285eb00840038aa7143a28d45408d9902a71bc441f413380860f043d191790c3504b634a86eb27861d942a2854312562c0476286cb0e520b7c3b489ad0f121212092c68f042225bc492892b17b633ec5d887151a7e163c2c98713073a29c450180fb89b601344268ef281eb) (ReplayFast.packedGroup 6 0x1cd41dc87ad03c20bec1b890c30b62321462d845d0ea20f8c050851905ae012c060885d11160d1424d823308c63f820b9c00106ea0d4429a82d307722da40b986930d2206fe38e81a38e3619aa0b9c00106ea0b4c1a8853507722c343c28ce8810b0544099832305a601b40b98021010a106a0b9c73523160fca042c00106d20d441dc83f507e6000410882ff0a6216bc24887350df604843d6803f25760acc6bf8c850bae188c13b82e90c3a05c40b586930d22246400887710f9e22544078051010a20cc45a825b182e3732042c53516be22ec060807b010a32da0b5c535220e3fcc9a84151803204ce0008133151628bc0108a8312c601b40a88763124a24ac4918bdb01822ec4571871d148a068c50b92610de21c6c6a582c1091e05ac53e85991876016c8c98bff1aca29642d680cd07321eb40f084f1028a49ac89f416b800228bc54580210ec624940608a450346248c5c2892b176204840b5817314d5068e1fc8a5882e700043778a8b145e1c745ed8963142e498438d8d4b0582000c24789a7115e0d042d6416b8e6a14c45838a58827b1bc410889ed124a239c5d18bdb27de1c74818871b27f2123c3b68480826704f4010806d02d630ec09981bb066a1d94492817300022f6c5af88e7156e29ec9f781a283771cd43a0867902d1068e0008a2723c2246c58b8e9b1f523dc427182ad0cd5064e3b18923170a0d043de416b82d60084099806d02e704840c782b282d7000409e802115322adc8e682ff02d629ec68886ef1082471c4928b5f17b63dbc45f85550d22138c7fa866a82d70004099813d00421cd40368121092205ac8c58a6882d7000417f8ab71306179c51391e10eca24944918bdb117e4fe448c87db0f9e0144592823902e504f60008a3f12a604cc036812102d60752099c00700da04cc0d0813c831f1d8c436817b84ae249209ec0010b322adc9fd8c3b1da629ec02284cb057904ce0d08001000e2a649fd942c80db01b409982d306460d4418b813d0e6a3e9c1ba8b5b07e642d420d413d803204ce000806d004204f40998963150627f454582ff02a23e9c53587630dde24944738bdb01821c746e98a4514b20fe450b92610e36023488d8fa9126d054600091368267000409e815102662adc50292551e6a0e7c0a9c77d149904ce03681511f4e04f401081530266252c4fd884102d724940abc2570565054e0008fa7141a29ec06c8841124a2d7c32a82b282a300043e4813d004201b40d080010cae260c56093fb141a0bfc06c80350a6e190c10c8a7b108224945af8bdb0e261c5469188db20cd04f6010811f8ec6248c57180071e9e08cc3be8b8881eb190c10c40238046123a036c02100da0b4c1918351062e0da41f987ad00321cd407a88a881ff0ec44be40f580020bfc1dc821107da336a036c02100da03d44fe8a7d02121d8c4918b851f120aca07ac00101fe008408f897301ea2ada08fc0ff00da1cd4010811f10da1d8c492892317462b8c5c290310e3a04f4099c0d9026504f64ff943b0cb606fca16413380421d8c4928b5f131a0aca08fc001239a29a40008a0d01b20bfc00083211006289c8c58a7a81ff01b40108953146e28bc51888d70ec6196c49187ef056501b60008007226e00840d0806c81eb281454885350212134a011c763124a2f6c5af80d91fb61f742aa8495004501b60008ab727f628348e682ff0069009e39a82c6804700d4a1e8303060a1db2003d0910003010c00083c1004e01b40a8933d1ac60be411585c50491000602180270002184464b802700da00041648611000e326a000c775003201b4013804302a2047c3bc8775000e00848478001148a14dc18981a302f6041407f40018002010c013806d0ef2423c0108151023e1dd40038023020a0bd407a8a23142e285451086e90d2a402207ac00700da010c0138151020a1e943bc81e116ce358c17c840d230203d413c82e5215504160d18b110d6d008e0138043000207840368779211e00840a8811f0eea001c0118c970f9a3cfc311859909ee05ec17a80f51446285450c920b144103d6021811f0eea03d44bd8a951572165c3d440f589ee4f0c0928a9312ee29d4038c35519a1000602180270f4a01b43bc908f0042054408f8775000e0dfc082878d192e01c407f8001148a14dc18940018086009c3d2806d000e0dfc082878d07321de48478021023e00045078a1713e614dc06c80f4820b010c01387a50ef22d9c6b1876f05f2076433e8c410811000602180270f4a01b43bc908f0042054408f87750d42195c003878d192e0e6403880ff05ea000454381a915720c745c980388003049429b93c3140e25dc53a86f5000103fe0138043192e14bc3d2878d23da1d4c03e83fd0f9903d67138f7a80e314bc1ae81571e7e07641fe887d0b7d01b63ba8019004e01b408f80430eea001c3bc9369031e01c45598a83149a281450f83630a6e25cc18383d91bea2a440998765124a248c21580c31c762b8c3838be51c32181c11c86ac80e3010c013806d0eea1de49b4811f000e03d409989a100e2288c50b8a110d1e14dc8564071804e01b402187750ef24da408f807114a229144ab89f70d1e14dc7ab892516be1c542158d5703a6023a038c007004e01b407a813300861dd49b4811f00e2175c6b1829d1eae03fc29b8963150e27f4092810527b2)) (q (ReplayFast.packedGroup 6 0x1b8c55491ff0e3619247048fa5054a03644ed8664826700043b18925174640c438e8b5f0eae1d64181830502661db437191ff0aa101a60008763125a23744958b01124a2f6c4c18abd155e1b8c34693ef20920bfc46688bf21c618c40d286490fba37cc2f7848e800b001c0298763124a2d7c5ed8069000a1c740c2806d8eaa1a4c0364185917e14dc03dc2b3034100160008069000e1d8c4928bdb241e24b446e892315c6014c55780051f4e30ec9fd8a0d276622fc79a87af0c0e082c10987e510fe1b7c1d98e08800b00045578763124645cc0028a9880db1a4403d824680d3001c17f8053946a1d8c0008a3f0bda24b446e8e09124a2e8c3c3892b16022d7c51b871d0e220684324895309e628c47d387a1147241244e785ad1d5e00ea003c00705a601b41a8832300a60dd425682ff0042000417086e50d1a0ee41fa865700d206140d6820b03a6084c0d141d3874e17dc7ca41ad9cba2c5a0c2c0010cae0fd41dc80690a6a14e429d86e501b7036406d871d0e36127433587f927de08fc42e9051068a06b408840698dca1a34369935f0306211478f888b11e217d4472871d01a6459c58b820b00d1014e010800700da0b4c1a8805305c21b9c20d901907e505ee181875900ce40c42fb80db02f606120dfd0190835014e170832305a6055c470805283471f744f8405380020ee438e800107720c8c098805307e504c61d385f701b63582029c0010f5a16542b5853109220ee41fa81a30a6e14ec29c864325761a2418b81c90e36036424e84b10fa2220c38393ef100223c4098823700a5068e000868d07720fd445f885d11e225a4824871b093a1f1436f417b874e17dc0bd8552830b2fdc4c34183874e17dc06d8b6482f722c442c905282af00041b4853505c21a341dc83f51d7a04cc45a88f1068241242d682ff092e24ec38e903113e104ce4738b5f17464fbc45f871d2062215a003c06d000e04cc541413d8a460fe43004133800228bc5458a850dc61d7c49280c11baa2912034c069091e227437c8521086a119c24c41039ede427c5d1871d0e36030445d86351702258424789cf0ba21be420e9096811714fc2a0804e80c70e9c5d481831611013e034848f11021be422185908047178c1588084800f00040368657000e008c4b98ab71562013ca0c875f124a24ac49180c116022b8c52680630ad6022c50280850b32190c01092c12326298405387ad03c24a2c0bd83d30d0a14bc19683c921e60a3c17c932f0575022e0008ab728321d7c49280c1149a2d7c06c86550661018ea0c8a730ebe24ac5808ab1152245fc37d8a61000225cc55b85351d7a1d7c492892b160211b49a48063140a248c5c28457018229343d681e10206430c2d8808b21e5040e0008973156e14d43af8925285a2d7c8178bdb174a18046d089de80c71d7c4928b5f0a6a40bc4918b85251a11b44958b0117b62e941b09209020610cc37c8063091e36840fa404f800201b40038023156e2ac44b9804f0242074c3b189250182095c01a404f80022adc502940501b224945af80c1131a00d61988a4c8047195c03680070046506402780350ebe1a34a0c892511ce251c099802127dd00d64bb8a75087e00d43aa86930d2206fc401404f8002506432b898314f6344455e868d006b1d7c61b892512560844105821316be1b4c615875909461f7403387cf112e261c6a181851e6a013a011c06d004600d409e86e30de2068a09ec06d000e008c01a813d02ad09263b0892517464fbc38d871d2062123c3ee8de2827b074c0368761124a24ac49188e717462c0457189470e3a40c409e81a304331a344b481d5a326273a0d1c5af0a62288402a8929097211ec587803f14c5055e0008abd00021a3437189830ad6074c0908761124a24ac49193ef16022b8c4b482ff117e14ec3f29193098900d6003802303a616bc298806d006a068c87686e302ad074e2918601257624a462c8c6b2185068e3b0892511ce4fbc4a3813d03461a3409941a38b5e14c4510815780aa0e348c58a62806b0004003803514d240643004035800201b455e868d239a001c1e793608047001c0368021004643b4371901914c5008e24880230002260c5068abd01b21b8c346910905fe249449680351cae2d7c5ed93ef1aae2f3c29c91030fba084410987070f9e014c7f684b108824972011c761124a239c4a3802282a3165429892b70d1619d403e40238ebe249438e8b5f174a4fbc09987550eae1a3403d86a70046281a099c71d174a1c6c24787dd24060c143b683151615001e000806d147e254c3d081330ebe001c49281510242055a0bdc7ad03c216c4342839913a505460008a39145a1e849928a3f0ebe24ac580916712462b8c4928b5f146e10fc61b82ab12a627d4010815104a205cc3ac8607139e17dc06b8d2282e71d7c49288e7040222fca1e863c82a327d45168a390f424c945158a0f24861eb470082528267001c0999019145504ce03687a100421d844918ae31472283c01c8298810b05ec3af406d82660d44191806d010a30ec256802105fe00042cc83b902a2106c76981bb008a10c415e85e318c905460008c3b06ea0c8c16983b90143006405085370565028638e821116d202843498691034502867858e3c810b04cc1b4832300da05440428375095a008417f817308360fcc000832305fe) (ReplayFast.packedGroup 6 0xce00087910e46260c01982b30e9a16741098ac10a32138c489866302fe123a070c17b02ad013e000877f0a260d12016c001016a00b4025c07b156d00b605a807b000200b43b1892517b604a405a811f23c200ce000898305662b0438982ff006500b605a811f000a17f4027833500f600043b0892511ce2f6c016892312562ec42fe804f144e478453d80e1035a012c50641ad80021eb42fe81e11e3601e431186471aca262400a839924d62952025c99d054e0b2c02540e19aca06045ff40b581c2298400080b501c22adc17d81ad154e189c0d18762835b00040bd8ab681c31d8c00080e1016a248c49688dd035a06f41e381a10e6a1d2428c80ad14bd06f600281bd0b1a06840e9cf790e6a39643a08679224601f48548584837b1b040028711037a072e52b802914b506f636081a10926188c31a8ed8835b038405a82fb02f61b040d688ed036f182c0d041ad92461054202878f03461c440c28a8e834724b446e85dd0b3906165c2853d0c6a23fc4eb834111a6028a0bdc1a10e6a42d2070c0b5023e04cc000898305f60bfc0ab8aaf0c4e05ec37786af14f6038450687b3131224944968bdb11ba00cc271859c82f700040ab8aaf0c4e0bfc17d89830ec231f44928923125a1c8c5ed8ae3170a23743a69193131214640bd8a7b0bb6197c01985df0426201c4cf417b80022abc00280e1141a343459b8a9882af000417d87ad216a1d4c3918ac705863a8205ac11f016a055a034cb850a7a01a40de896082af000455b86c1000a068437d8157066a3e9c0bd80ff14c105ee0008a910c6a14f455b8aa70bba1d8c324887b1245055e0008ab70342287c280815282631eb4964807c816b047c05a813102ae1bc450941578d821d8449288e717b600b43b0892315c6284c3d7813c8263000453480b5823e1b0400280b50ec2249449188e717b62b8c0168131034203043d7813d0efa284209ec71d0ec224945d18b810e36136c42682eb09621274388892315c624ac5d8821104ba35948c982350f0a1b7c43b863910f504c60008761124a239c5ed802d12462b8c36091e105fe464c0988129155e00cc313871309c2138c5e1887a826300043b0892517b62ffc6b28181055a248c57191930f5e289c4958bb10d82012c3898ac112a21df48f340b58002179c37883350d46068438d894f1f4e03fc50c80b5143903fe3d6804f0a62129a025c00117b6239c2a4899f09b612c4347884d0d6a3bcc217804b01fe29ec7d4804d014a00cc0db884481ff14c449e40db83be03fa05ac0b50ec502861ec87c50f7d01b63138d2a80d300a448988fe80a314c4157404f8b4200fc8fa8057158e111c6bf803785e60052014cb850a7a258447f8341115e0b3c051400795e22492002c021000a0fcc0008007000a0fec1a8802906ea0ee42f6832305a60fd401b82e10dca055c2b582ff26be14ec29c80db00d100de003800506a200a42568323009e00dc028861700310146000837507720d441fd85ed05a60c5c06c8d2312f204c201bc00107720fec2f6836900da14d401b404f80020d441dc82ff06ea0b4c050841a8053001400383510002013c170849107720fec2f6832305a60fd4028841b05f600a418b9081040a2b4c098cec105ad00a6169868d07f60364014806980020ee41fd85ed05fe35841d2839f02620b4c34683f50e364b0400c81a3091e1bec1058fdb047e20ec0fd885480a31a342f6871d04221b9c38d80690262395c258849d1066236447887d3109222647ee8e091de61afc36f81cb00a101a63ac8303060a05ec3b688ea809f0c8c027841b01c20c5c034806d80020ee41fd85ed0a16335c1b4404f80020ee41fd85ed05a6084417f813117f60e9402780699f4e0062027c00105fe0ee41fd85ed07ea142c1b485350b3627343538d9111b215e43ca4005800200140278a2f15062a2c535890d124a0304522813d009e2a0c0038a81000a29ac52c8001151628bc486892517461c746f089630e36127442484b10182291449688dd12562ec45ed88e70dde0fe450b92611de60b047d4804d0f7602943588648809f00840008007000a013c4b98ab722d62a9c51b8a730ec62494491892d16be2e8c27f8ae311ba06843c386fb074a277c21d90430c9238242ac80d90f5e1ee2027c001000e00140278763124a24ac4738b5f17b630ac580818500d2506421f802d00da2af4557868d20921b4c3ac84a3119a17bc3244185800e00143b1804f030a01b425d85ed0e22068401282b280db1d8c4928b5f17b61c7403688e7005a0922036c75700d906160008007000a1d8c491892516be29ec5578df71bb6014c43f832680a700045578ddb130645cc3648a98809f000451f8953146a28b42f687630dde10fc1008925124624b4324871d0e362ea43ac8b5f15c623742ac8e09030212747d586de800b0084002800715022a0c2488a5900022a2c5178763124a2e8c6f0871b12c61c7424e884909621f4c24780c1148a24ac5d88bdb11ce0fe450b92610de23bcc028808d12321ad432e804e800b00040038053000a25cc55b916b154e1d8c492892d16be2e8c27f88dd0f0e06841d286fb13be50ec27090430c92382454885591f4e036455892c10f7104ce0008a68800b001c0298491000a01a60008763124a24b45af8ba317b62374034871d206204cc907806d0492))))) (q (q (q (ReplayFast.packedGroup 6 0x43b417d87630066027e31381a280670174019408d8b1e0bec02a837118b20e1c09e40358002017455b802d156228dc4b98761124a24b45d188dd1bc200d464c8d9d13be137405640358002017455b8761006a28da045c2ff0d1a12c426d88771086082c144405d805a0174531805d011a00b43718761124a239c4a38a2b000229a404586e30ec224945d18de114bd022e37187610e3a248c571892b1602086202ec09f00ba022c3718761124a239c01689470dc61d844958b0112461c7457182ff00c60862045c08d146a0174371802d0ec2249447389471746027c0458eaf1d8228a2045c6e30ec21c744958b01146a1b8c6ed87fc80bb027c5b880050a9200b40468a3901162e8c38e897715521c6c6f080bf17b612c402e90ed05f602f40608331149d02f631388770006068c3d9405d8ad61d844918ae30f5e2e8c38e89770e36378424e890b00ba1c44125405d97461c744bb871b1bc2139445d80c1093a242c24788090192151c415884900ba090c3b0892d11ba248c57187f90eb238d41a480bd022238245f181230f0a2c22064c62718fa1c442a285dd11a61ccc27e921b04c101763b0892d11ba24ac5d882110e223bcc6b282c10496032402e40bf805a023451c8aa9017e2dc209ec275048a052205fc0bf05fe1a8c45f40bf92ee1d8449289231746030438d8de10e3a293c24e890b0662189c38885dd049621ea045c977155245c45498763124a248c4968bc717b62374695871b0e3a234c24780bf0eb2269c10580030636022c377851f01931e14704408b8eb21d8c4928bdb178e34ac38e871b091e269c105831b0eaa136c48788d3125a2374045871104961e1441c40bf970a0d048f2409f8002023401680050a9228fc55e8aaf0dc61a343b089251256248c5ed87e316022b8c4b49049013e15ac05f875921c604f41c180c90f8a14242c080890a8e2254421828503a61bec00086e30ec2248c346892b160225a48248ae30eb21f142c089090a12151c43a87f7124a2f6c871892d11ba260c390806709c613741d5831d016e4bfc0b2841f2086197c5fa81230f1e06420e9c001158246943ce841f1915032600086e30ec224944958b0120921a344b48aaf1b3a376c064413d80022af43718761124a2f6c05f875921c624ac580892320921a344b48ae310d22abc52a8dd90a120224407884323ce38647038fb1171a04ae11f81e68193150c09e40bf80022af4371876111d2249204fc0010dc61d844958b01124641243468969170a2b8c49289831532027c29f85411ada10b42b88cf0813f1a3445f8f6f060a00044c18a99013e0d0440f408d817e00b404680c90dc61d8449288e7128e1b8c3b08925025628ac0608331148104ae3718761124624ac580868d12d224945d1871d15c6075451540c9811a00b4531408d811a1b8c0e980c9017e00b40028761124a239c4a382b30dc61a343b0892517461c74491892b160225a4571812b03ab2e040ea412b84021b8c3b089230d1a24ac5808969125a2f3c5c29019145a28a481c81eb146227d40958213139d04ae2c685e917520e640c0817d026204aa109c63b07c21e52100c6e30ec224ac58081b1074643da0d8c71d0dc61a344b489cf02ff0f647e1408d83a603240d88925056602fc0168a3903a60324002817f0182293c0f58a0717462e0438e8bdb12ee1bec3b08923203229d40148a930b1a080438d86a9091e023448c420192ee1c6c258897705fe22fc462887683d71eb42d8835321e5074e0d080be836300b43b0817fa032506209ec00117b6239c34686e3130616043568909014a22fc871887704164baa081c58d0dfd02fe000802d147e032409980010cae2af4371868d0ec224ac58090490206000480c8a7b0566000437d8abd0d1a1b8c3b0892312562c044b4904915c624945ed88e7017e1ad47d484e1232600044c185810d5a24240528506817f000437d88bb157a1a344c1820b23261424356813d101e21dc03384e3117e36f426b80be827b084c275410380022af43b0892b160225a44928983234a1e743c8879303621ab4081898f05fe36b40bf41039b5a07aa064c0c903a60804016940d124a001408180c10efa2902081d40d124a43b4473894712562c043d68103027a1a344b480370b1a2e8c38e819d03b2192c4e78685170217f201bc7ad0e721d243a58529006d04f6a06892501821df45274103a81a2494876892b1762239c4a3813d0d1a2c044b480c102061df45234103924a239c876894712462e144958b0105661a3429e88bf060a040a09eca2104220b0409e82b28403074c14c802d21da28e43b08923141e07ee571803883eb504403a41bd8f5a06f20e9c1a1019106f629889b502a10326000802d144e43b4a0689251256239c5ed8b0103a6000437d8abd144e478446484e1147e2dd40008983037a03220e9c001157a1a348d28cea837b0e7472441ad95c60f644a6879482ff21dc45f4035924a030401a411f8ec6038649280b581822902025c58d03a500b601680b500f604ca016c0b5005a00ce000804a805b02d403d8763000202d4016811f01c200cc557892512462b8c0008ddb0ad6260c36083270f5e2f6c56f83d9178a254400585ad0e2a1c4c641848e8067000408f82fb155e45cc3b18989124a24b45ed8ddb11ba00ca0abc001153228343bf8c171349) (q (ReplayFast.packedGroup 6 0x2aa444d87930ec624944958ba3160240c438b8719091e0bfc96088fb0fe224543ee41ff8ad61d8c492892b12462c0457181ff03aa054c09190650efa074c34a8d9b1f6218c417f8fab111e22fc2c08995179614e444386e908e507fe17d809f066104ae4928ba30bda1e1c156892d11ba38243248b5f175e13fc09580dd175e17b44ef84e120864b042ac80d90f71018e03181f083f3291402e84f3148d07c651a81111a06292a031c06303e207ce51c8a291c7e28ea0f8c1f11a06048c0e982431f6107c602e895714a203743b1406385f600140f88a2f02a628e451487630bda027c49289230c9221a45719065219202242848843101e018a0f8c6fb03e6340c0f8813c83e71bec52281f18ec6105c1594005800a108a06ec9251746378406e41bf87f60b5c203801882832aa455588e3143904c64ab8a4f148e284456580ad8f02290a002c005025202b451c8a0f14521df43758a3b216e1d8434a8b4d248502b60028129015a094c09180650ec61bac4958b01016f1df469481d2815b000c05b8acb0efa02b45548669155628741c28760815b1d8c00180b70efa1a84492892d174623742ea812b20ca376c96085ad12060cc464c80ad1b3a137438f412b9bc22ae406ec7190e2e07fc24740b792ae293c5258a110dd61d84492892b125a2e8c5d888dd1bc241945658a43047a376c960820d0dbe12744c9851d0be203a40f8402d8246096c6cd81d2800b001451580050266001408f8a5f0efa09b41984005800a28e451a815305f600b451686e90f36027c492892b124621a43f18b0115c641949608ddb011216042848843112a203c0318383056628ec85b80af8d2a2654658846725ba322a031ca3902a628a484791cb07b2386470386fb1cb604aa006c23f050d001600281230222075400182ff00c60f6412183e107be2b2c081877d0dd21e6c0e9824b124a24ac34a835f18fa2f6c3f18b010d9a480c12080890b02003405b8843112a322c18e82a11ee5018e0888b8d1f6200d615981d2800b00b400180050efa00d43b185d508a6001417d8c33015e0cc44958b01013e2aa4728889b0cd22aac538863b0d2a090201ac6b7000500b65658002800b2b2c681800505fe255c5278a4b14a2290c95586e90f22419403187170c620b9c0fc40059596340c17d8a4f1496290c3cd809f0565000e06e8003005a0fcc01a802d05a60594002817b083603fc379837481bb00b41f9802d00060b8401a82d30dca0dd437381be8007000c17740d58e8a1a0a045d0c703c20d4c87980750eba45845f94033872e373c7c24003805a0064001802d006a0c8c04582b305a605941fa817b0065022e01682d305c21a341b4832302ca1c7404586350a7a035420d821105fe08ea06ac02d006a40640a0408b805a0594169871b0e3a1a3401a8657064600142a4833105ae0c0406088f1196a412406a841b042224fc1ec8ad3109e1e5404588450ada1b3a06ac02d05a605941918005006a0cc416b80c111e241243468cb511161c6c38e86570a920bec80c837524f211b439186cf2332146404593f315a5022e0b2832305ae0e7c18083f50bf220740bc884f10ce21148f984650a7e15040f983dd0985000e0168019000a00d4016832305a605941fa82b30006012c019c41b01ba08440608ad307b220cc2f487950f262f14019863b1d321b7a001c005006a00b40b282d305661c6c38e86fb06460fd42a482e10d1a0bc418182ff2582022c49d885310be23cc44f89690a8a150c3e285ad0986123c1058fb90005022e3d6838305c21bec169816507ea2e043c383990262022c18b8f1b0fc20be406a408b891e4b0417f868d05ee022c42e88f105e90c0e191816507ea0b5c22f830115a624ec49a820b113e219c2a185ca85e30b4c170868d02ca1c6c38e86fb07ea1e142f48033091e0bc416b82ff2582338420d81eb062e0bdc04585c110ba300c30386de85ef1d6c410886516020bd630389690b590bc634680c111e225a482483d91f861b7a177c02d07e500d601683f3005a00d4285898902990bae38883ca85cf244c5be85ac83ff376c23a87910f2618bc0ff42cf8182217456f82cb8d8a386201ac02d00321df401682d3006a0b847d3802d02ca0b5c169803505c204a417d81b6800300041a640f9800203e2164c0010ca10b1e000861e8587000430e42c18002168a0f6c00103d90afe0008572856300042cf42af80022f7a155c00125290a9e00082ee854b00049d840138002004a14cc0010ca90a3e0008d10851300048e6428580024fea13ac00128010986000918284bb000498e425b800245ca129c0012321092e00091a4818b00040624249800246e2123c001243d09160009214848700048f3423780022ed210cc001245d084e00083cc83cf00042f341d58002260a0e9c0011581068e00083c682cb00041dc4153800228fa0a4c001141904f60008a8a8247000455e411180022aba081c00114f503260008a98817f000455b40658002289a02ec00114a900d600c8323056600041fd86fb00c900ce38e82e6805b0174530800100ba2adc0d08033005a017455880bf0002017455b8a370ec200d449240bfa1da40649f440bd8bfa1eb42c681030c861a143408f1b200e077c2948c05091a411c2b4403380ba00cc53040358182054a019c00100ba2a9c55b802d006a) (ReplayFast.packedGroup 6 0x2dc2131cf55008a0af20a6c0030cae03d43d6825304c605342b58ba317b6030438b871920622cec521848f093a1d8c495892318562b8c8c982e70f5e244c05388350f220f4c418826d14221bd46e0426d8f5a03dc17d94232186077c639906a84c7018c5b842538c8617f478d858d1f0a3de415e86852402077c834414d8ad6000c120865703a60534528424193623be42a6423b870a2f620dcc531037104a6094912c843f285c4528a86800f0cc4003421192562c041244007800e02720a6c0c110ba0c041ec803595be1f146ee80a6800f001c0028035043e03841088153024604f408180c90512017415586e90eca2494495892316be2f6c6158b851e0639ac92d88af0c7e01740ea90c9029a1b7c0328e5f0939084632b8763124a24ac4918b5f174621a46158b01170a08444a98a2f147228a451888d7145a4afc864943b08da3af41a08d0f0dd2142436f858103264d24407889d0742069c2908499054610cc187839084231d8c1088924843f00d4003800501c2087c0a98123051201740ab81d30d2a4be449187650dd6406403241578f5a14c401b8bd703b2191c17c8156843f1eb42988b7116be2e8c1088953145e28e45148a3111ae1d8c95f8923170a0d0486487bd053a1c641e48a3b006e07643238686842303048c28a4f12ae291c1088a44841b40640cc415787921a1a01ac1571456055c01a41cf859e298a0abc56b000a195c15980ef02ae28e45148a2d216e28ec34a86e9169e11ac0e741578006001407782b3000e055c091813d0206017412581d30d2a1ba41808765124a24ac5ed8b010d9a08cc12481f381de1eb432182fb03b607842cc83710d0a4ff41e441db80b205246778272839f1e443c990c907ba263a0abc00501de0acc00381570ec60666492892b01822c045278a1111c629420abc2fb000a1eb46c287e905ca0b8c86180590ec609cc492820517b6018c060908f19da27da0a7c039141d05363d68d850e46090c3c940ef8f5a190c95b8bd705f20f22003c00707e60cc4077412b8dd604a63748a1481df001c070c7631456038409940bd98664b7a01ac11f0265001e00280bd0662001c16b816506460b841b480c110ba1eb42fe82b307961e5c91986231e360c5a003c003000a02f456580070246040c15586e90eca24ac5808cb10069001e00280bd00062b2c1598763066207cc492892b01822c045278a43148e4aac4778a50800b001400383fb1c3a053205ac0dd0031001e04e8005800a001c52f4005800e04cc00280b50d8204aa05ac0070266001c198806f8ec6249405a8a2a805b082c4924007805a000c002806f000e0374555896f022228d43b189251246037e5d18ae317022ddc3d7919312263d042d6400792de044451a80df1502178c29b8763000e2dca06fc96f022228d400186c1159629c43b182ff124a248c0608ae3170a292c3d7919301be2a3c014853d13ae0434937842b1629037e7a290f318521df426683e3186a0662037c02d022228d43b1892501820cc4525402d805a0754094806f027a17643b180b3004901be01681290c4e000c0028acb02061d8c495892318562b8c5c28b8d0f221c8c03780650dea037c0648db71f91037e565805b00ca040c7a28c290db21b5c712846306da01d47e886bb085e3a140a4859303b603bc022814480df0f4c7a282fb2846090c879806f02ae0dc406f406f9e8a508c0378fd30efa19e41a54129805a00140948763029e073a0f8c42b1059053e6ec887f183e0322094c02d000a1d8c4918ae3029e04a40e7414f80063d14a1182b30c12053c0648c1f039f0cc402e414f985241e4326801502be16dc198826f13920172016c0050d8200b4095c09f0ec500b6198802c824f2a1c2798a94813f177449688dd179e2f1c31386fd0f22234c3248e091db6028c10f87b6805b000c002809f01ba04a43b190a112ae00b206ec9b112661ae204fc76305f6027c15983310ec624945d1812714523abc06e4127924a2f6c59d802c81bb1d8c436802d145228ec6ec814e805b249406080dd14a100160168129029a00b409480051552292c50e86eb0ec224ac580877d028102de2f1853718de095a002c02d0ec624ac580800504a6048c03286eb016d0016002802d024e1d8c4928b5f178e000c35085ed175e073c09586610f6d04ae4928ba30bda1e1c1568b5f175e1a846f081f10d4204aa0d4c92b160203640d481ff91c627ca0e7c763124a2e8c2f68787055a24b446e8e090c922d7c5d7892b16022ec40948a1126a628a437588e31bc2277c27090430aa215643aa80d906323f743dc4127945e04f44b18a81150a285c3758761124a24ac491892d17462ec457188dd1bc2419493d92c12326083482885ad091e264c40882632086049c0e7402d800a00b41a880e507f605942f6832300060b5c7068ad283e31bec4ef84e111fa1542016c02d14be001401681f114b204cc3b18a2b124a2d7c5d7877d01ba29920f8c1f10ec624945d18a2b00c650740994063827a0304522402d800a018c1fc81ff0ec624945af886b005a2aa451a8111151e2614108c76312462e141a08925174640c45ed92c1285a36843de420b96be178c63c8256805b00140ff876300c60fe400186a1041600b4279812b1461082e3b186fb082e0cc20ffc063000a0fe40ff877d155639444b78111146a))) (q (q (ReplayFast.packedGroup 6 0x1eb432b85491596340c091810302be0324157864b00be1a1430990c705f2508c05c83990c1a161205cc10300ca055401c814910ca24bc8ac40b783b21eb402e8957017202dc522853101c2291c016c02d0ec5038632585950d1102e602e8a4f03b21eb404c80031596066408f87610c96163449286851746175c30990c70f0e0be41cc80e10c1a10942c4406f80de0fcc05c8004821f382c20d40d386a205947b38316817300dc00c406f800e001400180d300de043c05c815282ab0c040ea8121007221745ed88690d2e34fc18e8d73040e05545b18f20829f163486382f9006e1d4c3a588510fd2073c33e907d05ca0164207932f04e60dfa05cc1330246040c374876112462e1481c8ae3124a017418085d7029e018c29b900918de1a6405c414f8246040c374876112562c0402e90c7029e0e643d68037053609220a7c12302061ba43b0892517b6383469f410f80de034c2eb8005021e254c51c8a29145a1ba43b0811d124628ac51d8ae30f5a1ce46c2814e839f431c35b93e718461d4c42893070cce30142c4410f80de034c2eb8007000a043c63d92388333293c3748a42821f340c3d685d70006293c52180b70dd2183c30990c70ec22ea417c839901c2043c3149423025b0dfc208410f85360662070c7ad03c24b5c2068a1107a6423c573406f800e0014070806f02a6043c01b813280df001c0018acb01c2124406985d70d4201bc51c8a29146228bc31a943b12c2346457783db07ba3af4237829280df0384002800700de00dc08740e1800a038402e8133006e092c56f40e1800a034c0708a39145628a44a985d7006e28ec08e86eb2032283a08ec761175224ac1d18b0121922762070cd031482293c01b820d0ec21ecc37589f714220dc403f40d3800e034c070812d147228b408e8a30825b04b40cfc1230192040c0afc6e9183240e2096cd03023f293c5238a43023b40e4669879a81c3038451580e1026603840698007023e48dc00380051f0a033484783b5063a358442788671322170c8c78a4081c3034c003800500061a843d680e112a6054c51c8a29145a1ba43b0892512562e8c58090c9023a28bc9c68c5507420e8c4ec89de823b16347c285611d9a30f4602845b099204748e540e181a6001c002800301c2048c02e810306021ba4096813d20121a5401b81d2825b048c08186e9060207543d6858d1f0a15847668c3d019a301422d84c9002a0474179824b03a6057c02c814922b22494495812d17b62c04032831f274226520afc123017a248403240e1800a034c00380e1023f340c05bca4f12ae29145218bd90dd202dc49240e18f5a000c2c68f850ac230f4602801505e603843a5872305ca1e447f586231e76162208ec7390e1e0a448f840e18b1a1c349f392de81a703840698005000e00dc0878a31216e23fa087c10f1a060324125811c821f291c95588fe81a700140188a2b000a00c409980050062290406089250ec2073c018c5950a621eb43408dc900f9001e19880310006001c00283f304820062018c3310061021e3d680f721e616c2041c37f081100c600380050062020c5158a311452000c1208a3b010e27d4067c0cf0ec5021e518815312a6087451788d70ec61c64492892316be2e8c5c292bf068239943de40838cae15ac04189f50ec6248c5718a29211e0f647d587a6806300140038031026600140038031023d020e2cc82628063195c00182410062020c0ea80c900ba074c043813d0512057c08180d30292043c032824312f22bd412e8237073a0e6c21d85fa821f03641808cd50dea2494491892d18de2f6c9378b85179e207476a8ebf03ed034e041800300620324120805d010e04f40af810305120c040e981d50cae013c0328cd1124a248c5af8bdb24de36f45718b851cd6397c34e88af033e17ec21d855501a6381c70c8769021e08e436f419f996e330421d801c809f040c02e8301000609040e980c903aa1eb435082510b62090c1cc8f75033e217445a804f1c0e22bc119810f058a081469f884f10ce4be434d869d13a9067e1808bdb10d249bc2158d3f07161dcc14f902082bf1eb4298815f0292090c844415f8a621eb495d803f0c8e0f245638f38810f03243d680031e8a2b2c2fe8103010e05240cf8cd500ca508c0ef923300f2218c451815f0c46191c4d28ac7002a118c9eb415f8bfa1eb47a2942303be01e4a119079002a057c2db84290275067e001808702920324067c4451245021e2fe8acb0f5a078478d846125be01e432386b9091607f4878408396e2033c018800304822d7c5d180c100c621ac8188a51230a291c38b8719091e064c041808705cd033e5b88003043a17f4565803104822f6c0608b3b14862944523876312462b8c5c2908f24de07cc50889f723920e245e880cf033d08762fe87ad1e36191c72a41f39246291c6b68b851596290c1208a511e8a508c05e817123920e240a6c2e716ed00c6001824101ea190c0a6805d0206090c0f9884f17b62b8c4928e071c32334407e823300ca162c36c80f7058a121c1378ac7044e087401883c90b6d07ce00180f502061eb4129813d185207cc668806520f209e470682a483e70c0407a81030c86195c495892318562b8c7038e1901fa08cc15e858b0db207cc2cc84630e462b1c03281490f32067437a804d047213d44c5414d829a) (ReplayFast.packedGroup 6 0x424c16a896b000500ce6148f45159616347bc80a5012e192c13c858500b20df40e090a915ae037435c80c70442431c11780750592065401940a598522b1c00a89dd279e41e406e82c9014a4f2c16a90790db24e0c35c874d045a0ae433d8032814b30a400a82d5158e09543cf401b8006005c00380050036029405b80b906a20c5c0b283231ece0b5c2ad80b481730014003801700060294070801b0d4202e44a98153145a28bc2f185370ec62dcc5d38925124606045af82570aa240bc46382ad061a16cc34e89de8173000c052864b01c2076404b801b0f5a30a405c83e30ab604b462f80dd02ce0dfc085839921e614bc91586c3174e040c09e8065029214dc37a8c6e8173000c05280e10f5a006c0458103027a14dc02e83010482074c0ea86c1016e052406c80b910ba249466880651b0a0bec121872303220d144ac89790f320404119869b0d3a154c2e181db105e213c1408867072502e606c8b5f17b62b3c2aa408b9a061d8c4ab808b148902de32580e103b2025c3d6859902d21a146198104814b1eb4614820e80371eb4614820f0b1a1eb40ec864b0d0a161486386b903824cba00bc01700360392045c1551249020e52b8a130476299200dc01b008501be0aa8a588063063c52c402d8f021d9200dc017000e0014001801b147200b4518815f145a02e405b402d82a628e44a98383000a000c0188a2d0dd21d844928ba300de0f94060812d005901be0a98a39000600140188a2d0dd21d844928ba312a60e0c041810f005b28bc4fa853718aa4e34a1e88c68037005c0038005003600b40cf806f0ec624944918b85011603dc052903912be082c53540a592ce055453e408b833e156c3b1892517462e044968bcf12462e144958b0100b6053c0ec87ad06a61b1c045406f800e006c016819f002e02943b1892501ee01bc09080da81ef25dc542820b1525036e0cf876301b6063c4368a7d14d61e0450b40a5800e006c016819f002e001400180f7014a1d8c492892b124624b45d18b01170a2f3c5c0814fa3621df40948a9314ea2ae409fc06916ed04a609488e3152a18d430c40f78f5a03dc3be82fb21e6053c30981df25e604fa0a7c0f700ea089c3a3413f85f603dc3d68015284614a443e9086814b1eb42d281eb03c20d4c02d90f3011649ac17c852b002900b600d8017000e001432b80030d4200b40ce855b07ca192c060812d027e05240ea81230206019409e915901b21ba429b8925125a31bc7ea8bdb179e17942198ed5014a3c1a09fc0030ab607643d686a10ec62494495892d174630ac5e78b8123620554542821f0df6053c09f8cc282ab2d7c578898c829f29ac50b89fd0dd22ea41d289df09c21374737413f87ca07643d6852f00ef43cc03b412d8c9607643d68599022e4a2c34281c70a5e063416140c18c9607643d6858d00be1a142be8c12805b006c00b8007000a000c0968123020600b409e853717b2030449240a583a206640528814818300dc1dd81d280fb1df4124402d8246040c374856b0cae0abc016870501821df486382f900fa05241089158825b006c00b8007000a020c0878763124a2d7c0378a071d9e2a12037c0db0efa1d8c4928b5f00de06a44c6410f8f5a078413482f318ce4bca06dc3f90bc614dc3b18b73124a00ac5784083800a1eb4001858d0e0a00b406090c705f201f4096867d23321c8c3c983d3010501f63d681e1272249ac206801500fa0fc2060c58d0e0a1eb461e8563002a0f8c179813f010500b62c687ad03d60bec0a78c3d1d9a158c06d848d15d5006e00287ad002e0e0c00380030a622b2c01681d5024604f401880c90c6a006c01b90190a1a067403287230dd61d94492892b12462d7c5808eb91d8a344c2318175020e175c217803f046d006e0018031019218d4565813d0a6e048c0ea824b03a6406403286eb27861d9400d892b124611c42378b01170a250c338879880630384018402d800a000c00b8007005a02e600287ad0a1a1df4994402d959600c405b8977150a00b454940b7806200dc24887ad20321d8c4958b010fce23fc54a88e3143100c63d68031016e030402b807f017243cc1fb935a818300c42ca8acb0a621eb425b8fa108fe0b0c00a82f301b502e63d692bb03c249ac03e40b78062165456587ad01ee0bec8c582c303be514c06d406f87f2087a00bc0b707e602dc16b81650646030445a82e100de001c0028003002e0dd428a81d90f5a0594060885d06020b8432580b901a616649458117021e1a1429782fb10320b0a05cc64b03b21eb4170858d00be1a143098e0b2846106a00bc2d702ca0c8c060885d073e0c04170809900062b2c070835106d2178c00b83170372043a05bc0b7026602dc5158d03148202de0378007000a000c35080b712a6054c51c8a29017228bc2f186d11462038451686e9271a04745d483a10746277a070c1d90f5a14c407040b9947207643d68003159628b4374815f0ec228c4491864b0b1a2b8c02f86850c2600e4a118a0e816f01bc002819d000e195c00186a1016e0c0405c8d0303aa048c09e853702aa040c374815f17b2402406489250d322d7c40d81990daa05220cccbd9125a2f3c4928bdb01b23f54676831d08760aa424e84db102620a40e88f07042d055668187ad03b214c407080c90246075480c850d00ca1c8c3d440b983b2)) (q (ReplayFast.packedGroup 6 0x1b8c5d1871d128e2d7c05b8039148a355c05e80df80e231541a1898c817b000c03881a10dc61a3432b80bd148610fc61b80dd13ee016406f8a1102e60bec09b92fb1045037e1048f530aba3f2a06ec0030c861eb40f083670b32024c34240bd8006190c0d087ad0b2a14c407081510d1203542018092816f01c401c8763124a248c4968b5f17462b8c46e80b715622a9c526897323fa2a0c8b590c91bb641941838e191c0e1c943c38339111205ba05bc763125a23744918ae3124a2e8c01c80bd149e2aa4542871d0bda3abc6ed871b1c120c1c05b40bd8ec6248c571892b1602249401c856b0d1a1b8c2de909f0e3a25a403b80bd00364b4c18380db8f8a263a068c5370bc6263482280d1011d03560d087390e9d01de0388761125a23744958b01124a2d7c5278a451496091c526909f20ca2ea4388803b0c9216b201cc0770072048c02e806504864a8a01cc039018f01ec0638a40807301dc8768761124a239c4a3892315c600e42b5807b01aa05fc0058a2123f6169c1838adf1c32381c31c8fab014608d408080d98dbe38ec3b440d5800601ec4958b01176243b45278a11149a035440b909f1ea208f438e819d01c227dc4c980e9148503564958b01149e2844471803714a101de01c8077024602fc34686e300ba075432b856b0ec22494495892316022b8c8648969060e262470c87c5117e08fc49840d38006089410d90c70729023600182fb06ca163497086730f8e14bc307832b03b230f48cc907d04e101de00180390b1a01dc03d8edd011a50642888073012a031e4ad8a6304022982046c761124600e42c6808d00ed002e0bf82011ea247f418383d91c32002c34b8b6c811b16340d640778006293c5268a4105f601dc2b090c703420ef431492d880ef000c3718761124a239c17d83650d1a10bc35a81a1040a40641388ec304664c0c738914c807315ac0438077011a43b4a06892511ce251c4918ae312562c040638ab10072287a063cba30e3a031c55491fb0e363abc6ec83071f5618bc4f540c78e3a006c01c8a1c811b000c876940d124a239c4a3892d11ba2f3c4958b01149e28445258a4d25821c7438d8ddb20ca273c2d685f3112e2ea41cc817d030229048bc89f70ef61afa043c1d50246017405f811104861b8c346830725821d84492892310d22b8c5c68793178a3ec46ec8e191c0e0224284800b16da210c407841905b23ccc585407780da01dc03d80c72832023435986e312ee021c2c340c7818e387455340c78ec224944738947017b0804554862723f502e63028cfe816f3eac71a40b582f235ca04cc00301e2451430486050ecd01b652789571496293434686e30ec224ac5e38b010e3a25a46ed89cf034201b4159408b8bba22ca043c201013e2aa203bca6312b629845208a5f0dc632ac492892b16021c7400d40718622000a037c28b072d018e95f8192809f0694827403f9dce1e42019cbaf12c5008631f83dd0f29000e010800280631734538402d836200761d18fc480372e8c7578dd90ff9005e16a896a8023177454040078b1e15ec22c8e91032e12e429682c6800b2ae44bd8a9514ee4d9c0168a228007000c1f98003009e0e0c019801b002e1b040038133000a04840184003809e0e0c019801b002e1b040038003000b00140b28323062e0d449d78368800b13dc037876310da18d4492892311762e144eb8185068225844698f891b9a146c0f886de8007013c003801b0066005c0028003010e037400c84f700061b04350806303aa054c064813d00ca074c17f86350022040c37a8cd12012249449589230d361a745af8bdb11762b8c5c2881b0cb218dc08688af0fb200743b486df1bba08e41ef8dbf04fa0b42008c63505fe124429885af007e175c0b582770d361a743b58011116a221c6e6842108c613e408388c3085e429a031c1210ec621b40c78925124628bc06f8a86809f00cc00d80170d82001c0388121009e0ed4031896106d1018e031806880e302dc84784f70ec601bc491863512fe0612027c003000a005c1208007003600cc0278121211e13dc03b807102ca0fd4191837508360b5c1a8836907960e7c1ec85e30c6a09fc7ba81831156214c73e902f05b501c627b806303aa054c02e8103019204f4032807103a501de0908531257616bc01f86230bae006484784f700c607540a9805d019204f4032824303a612fc13b816b10ba22d434d869d1c3218dc5f28c9080c7063c0458a2e809f001400b8007003600cc00182410032000c133812109ee1d8c4928063031e013c0a9406f89ee0da40648a3113fe29f42f18ce280d32584064406380c628ba019c01b0006005c48e80330006005c5658f4500361b040038005284605c430980bd07e621b49f289230266295c0e58b7700d2296a019c01700063d1400d80050f5a00cc0ec806f0132156c1f280768133000c0038017003600cc05a80990e46029204cc09701322b2c61186b9091610e205ac01b000a1eb40038daf014b23fc8a5406f8f5a3d142d2806f0b62470ca11406f812e2b2c2da40338006005c00d891d002e001456390b48037006c1f98003000a005c003801b0066029405a8a2b0ec624944968bcf236201bc09940b78646034c16b40b58c96025c61d859903ae045c0b48c330d72016c0fe81450db2415c0cb80d50d0902966148ac7002a) (ReplayFast.packedGroup 6 0x3401084f70ec624944918b5f17462b8c01b817f01be178c6568c550aa2138406d403790d6258a010c00300160294391802103be0efc07986130152159c229849f006e0b22010c7ad0042116c0fa4021800643e435e822b218e01d42b3852f012213bc26382c8801b0f6420240058006002c5ab80a300da00140568491001a1eb40ab80b4801b1d8c4918ae315be0b2c91040058006002c5ab80a300da1d84492892317462b8c0068657006a034407080df0c6632b415985350042001456f87190e5a1ef2070c0c7000617f40ef83bf01e6066c2b380a91271031e77a8002816b1f9c56f400d8006028c0058b5700da2b7c9108725001a0acc002400d8006028c3b09221125a2f3c0058b5700da002400640a38006031c051806d00162d5c056800900ae02d406e80e6816b02d43b140c78006028c036800b16ae02b4063876281b70e8424781e513bd02b60958a750dea2882051c003014602b43b0892d179e248c571892b185624945d18b5f0ad601b400586a116ae02d432b80db00ae037c65685e318aa14dc1d080e116a2039c68d808509c2277c24e811d204e220c44c8a75144218e43f640e78f5a16542988bd70a1a12dc179825881c31a8437d91b111be346a06fca85266e4c6a06ec0e1006d036e3b0817f0ad6048406d40b580062d5c4968bcf12462b8c5e3856b01ba3b6c05a40dd82fe036a051c761124615ac03680a30cae00d2051c76112462b8c4928ba300da03744bb80a281bb000c005806d16ae1d844968bcf01ba00368d882b30ec243244928ba3001a0f1206ec003001601b45ab856b02420acc3b083c51bb2036e4918ae3124a0f6447c40a3955247ec7578dd90c5e0c1c56f8fab0dbe080c05140d1801601b43b080c79aee02e4001892315c61adc35c844d0446039c0b192a1019502e6001938b00e902b63b0806d015a02e42c68761035a248a05ec0030b1a3b749c58efa8173000c0058077125a2f3c4918ae3178e01b45ab91b1016b022c86b8e18811701c404540ad8ec2248c036800b00ee006c05a80ad155237644928ba31d5e2b8c43491fb0c5e0c1c1ec8adf1f56396c05187171c6902d62c686430bfa3b342b1858305ba1232056c00b00da01dc3b0892d179e46c4491856b006a1d848648925174600367578dd920ca1b7c405883d0406248c571892510d2381c0d3830707b238641c98e5b001901b6038800b016a1d840368925148e2d7c5d180b9148a50ec056808118a902b605a87610172000c52381f9149624ac5808957149e2d5c50888e314a2055c05640b980062d5c09840b58006293c3758b57142101b64ab8761124a2d7c5d1806d148a02d42f18c550a6e0ab443780de816b002c03680030ec202d44968bcf12562c045d88a4f16ae03bc5088a4311c6294406e89f7009a4b0405bc23d009e3b247198454816b291449688dd12562c044928b5f1496091c5d3864900e2000c527906516ae2844471803b258216b2036c0030ec224ac580800b00da292c2c68edd1df6000c03983bd04562d5c17c9013159a0a3404891b480db01c43b08bc712ae022c0018a4f0ec2419403b89f712562ec400d8a4300da1e4c3ca87310c622d5c2d68a11108e029e026823d1d9101b603b806d13ed01de00183670b263c92036c003149e1d84832892d179e24ac5d88b571422013402787f3047a2b7200dc00308b215ec05c8c068017002c09980c70017002c00d812300ba02fc064868d0dc600e2031cb23246500e61838761124a248c2b788be8037000c005801b156229345489345060e0f645738a1f05f61eb40678a05102e002496b91010da226242ff852f0c4611e200dc00b00361cdc00d806d00161b8c3b089251256239c5af8ba31602251c38e909f040200e200dc06d0016006c5278a93150a196c18383d90ec643a4491868f0fa9006e036800b0d1a1b8c3b089251256248c4738b5f174621a458089470e3a427c4b4801b0cae02d401cca47230a018c522401b8dc61d844958b01213e24944738ba30e3a251c5af800b00ee006c01c406d801601b439b8003001601b405386e30ec2249449188e7170a251c1008a47102e18d468389f6814f01c43b18bc7082a10143c791fb25a616f42ee87b680db000c005806d0bfa48c40538a4f1526033c50340a780da17f432b868d0dc61d84492892b124624b44738ba310d22c045e789470e3a25a405380b5806a00844e783a3016a1e1a053c0032462002c52389f72392029c2d081590ac607246b440a7948e2e145718a4327ea4b942368f5d0f1e15dc4d540878006168412f406d801601b4910876315be249438e892b16021b8c2de87250566006c5554039951e2a044c28062801700e40538a610072029c5318039014e29042b586e30ec22494495892311ce2c0457189470e3a002c00d8034807300e42b5812300ba02fc043813d0d1a1b8c32b83070ec2249449188bf0a6e00d2053c56b016e195c0538ab1149a25cc3b1892512462b8c005803587b20c1c5718034814f02dc32b80390ad6029c4bb8a4f150a1d8c492892316be02f438e80d104ad02f652783d9060e2b8c8fd8fab178a036a053c0b70dc61d84492892b0e3630ac58080bd0cae1b8c3b0892511ce251c10081a112562c0484f856b006e06741ec80a68127000c3d681a106ca0bec09b809327c2035205ec8e70d1a)))) (q (q (ReplayFast.packedGroup 6 0x1b41358065029235ac492892315c600d40bf853704860c1c02880c308562f147d580d8806b000c13580a50222307c56f8727019100960138133004e02fc02e80050d82012c09e802502061bbc420892315c600d429b830708d2014201ac0bf020621044918ae30dde1b040298657006a0144347803880a702fc09e81031082248c0888dd910fe044405f81d50192096c5e080b1267e1e22012c027009604f402e800500a6009412193d900d1009629b80bf0222189c2ec8763004a24945c6868f117609ec45f4053827a014c15980f5050a46fc0644053827a02fc08887631246376443f805280c714dc31385d90ec6409c012404b804e02fc02e804b02061bbc3b089230486018c5c6896101920abc0d640638006009c05f804b02061bbc3b0892300ba020432b88170292018c01a4081804e02fc02581030dde1d844918ae3124a21a402e80050d8204446ec8243060e2b7c0288e07178a3eac3808b0505b1012e013805d000a03dc4c486231a5e096a013c0030096009c0028c2101020ed400186b716ae1e4c3918f9b0db2109c6af824c8217068c9858c2c804f0014025810b000600140258027012e041c7a2807501e618242b384531842058c065813b0b6e4f348ed81c327a5040600183670b4a3c9206fca6b0dea285a040c005004e012c086810701020b240804081800a012c08686c10ec624945af80810022037c0504081804e0434002804b0ec6248c571892510d22d7c08386b7020a10bc10c80370e321c5c0878ba701020f647038adf13120e8c5e2872d035e27aa040c071148a0204523410f820e043c12341018d6e46dc080410580061adc8db8c2100da30a47cd8c5f020a389400080f90c9e16da087c6b7236e0404923878507b22b7c1838e8082031adc04b87ad1caa191c0ec8101245601d2086c005004e012c070810b820e0b22070c0031e8a440404b807501e602a45ab80e10c12159c197856308a60d9c0b18373019615fc7cd4107812e2e2c4d8404b8096068207dca570dde298203cc0030f5a0d9c2e281e105e60be403c840b002a0704323814308f203b495640eb80060d942c985b901e2247c1ff93cd0c41027e5218a4522be2932025c0430096001415986fb004e1b0404f84f7019e0cd43b28923030a00a45368fb5152100a6535802914f9033e39a82fb216a32cc3a68dfb1cb1027e0018027000a021c19a804b05661bec3b08923013e205c5c28ae3000a1b0402880fa813f1d8449182b30df6009c00286c1013e2a3c0148a70810f25b4001404b856600140258027010e0cd437d8761124a248c5af8ae3019e14dc2f180eb0ec2248c57186c100a103ae5218af91499033e00286c100a22912050c09f150100462f18010810f1cd417d8c29216a32cc9ed404b800a009c02583350ba6021a04dc0030136033c3079100810f0acc00280270096028419a86fb0f0e0e6404380cf80061cd43d6858d0136431c17c8f39051a199c67c8296810f1d8400286c1013e021a050c027000a012c19a82b30df6175c2ee809b010f1d844918ae3010d026e02587350b1a15847618b390e1d021e00286c100a2292a025c2fb009630a469a8cb30a65014618380a0804f00140758027019e01441648003004e001404380eb00ae033c0288531034235dc04b81131842264403a83c902c6188c09d85b6810f0014067802701d6014404381a1012f4e2c00140878006033c2d780051876009c0758051010e14c40d08d770d6e1ae486d8075085e088c08384f7012e175c3b1892516be154452c4097800607740718683012e0bf43a68ac72146056c0a383250335025e04d80970b7d041e3ff86470c8a2b1ca27801480a314c439a8d351cb2014416a8f2681d7000c5ab80eb0341015600185310b5e0dac02a8929229e111c23e891701c6327a075c027000a1b0437d8fa70ec6248c159818514b5021e00280cf004e021c07580030a6234d408c82b7056a0dea043c005019e2b2c0d080030a6216847fc87350cf2021a080c3c90c8e0a0a043c0870122431c9a38d34814b000c9c58d7700ea180c080402780060014067800927b214c4013866f00ae044c052410180064e2c6bb807503be4f643d680f7020201e4563801505e635f2052c003271635dc03a91012686077c3d6850d1caa1ae439182230652056c0cd80a50791009e00280cf004e0682080c7ad03b2191c25940ff8006462c0ae92d881ef406407f40cf819e03dc0838763124a2d7c08086b7085e0912083c0cf000a432c5f440f7819e03dc5658101876a101403d40f781ee0012067c003000a00243b18925124624b45d18ae3170a2f3c8d8810d0202041c085866f021e033c1838a8f152a2b7c30389131705043e39a89b10d721adc5d682950db61294160410d800600142418fa703422fa43378e168217033c3b1892315c624945d18a8f15220cdc38e8dd90e363abc1ec8fab093a2352083ca03183e27fa080c9f72432291c3c88cbb134a1c8c2318c150ae103de56588ec81cf2b2400140df8a6e406a068c0bd019102d60048002814702144fe401396520212005c00306ce004a002c00514c6000c00283b5001629041838ae7118101b65ab8002804331f40884005800a0174005800302462d5c03286eb018a07ec491400d800607841b385990295001600180a300da002c3508b57000a) (q (ReplayFast.packedGroup 6 0x682013c0090016068c9938003004e001492c813303122d5c4d780031fa619e407180290426468a014c749091214ca013c005031230ec99340098006002c002834f005200d44d08009004e205c0f0804b012e3084028873b158e01742978fe50d6e11e422881c301c6203202ec00303c24d9403a894901da2032028c7ad190a078c001404b800600a4002803513420024013881703c21eb402d803102420d3c19a801d00a1009e01a80050c2a00a40138359267500d6014800b000a0d3c01a804b006601b40bd404b80061eb417d8047102e430c21b91010a5e1d2c9ad8ac7038a11e201ac029001601b401a804b00b3033c0d0404b8486096c3ca40358006002c0368029000a0d3c0048033006a0f9c02c87350095016600281a10065012e02582fb09561b5a025c00305f632cc5bc93ed1d5238e427384b4806b000c036896d034100a60018005069e00a44d0800900b600d43d681e10b32012a01ac003000a00a44d08009001600d403b81070592041201ac003000a00a401380311342002419a875f006a01ea018c35900c900a6001800b05f600a401887ad27b2016409b8752806300140148033001601b417d8031036d011639d85250e9900c600280290066002c03688ec8053002c002834f006200a402e8117008a062a02ec003008e0484036825100c201740888243017e04f4081828f0dde24345c6879512560acc31186311856074c2c58adf1226118c3e790ba80c3000c03682fb008e06da014c0eb01310096492892316be2e149408024803b002c360809f0ebe24944918b5f174600dc00e825714fa29ac09f80288047095c0458a80801f01941b181488017000c002800b24b20ed4007932700462d5c5208a6314c21b8c34683070fd5008e0018189106e4962007c003000a49645ab8003000a008c92c81890266014c2cc825106b6256c5318a6114b21b8c042800f1252045415e4053906e000a011c56b0266008c0298003000a2d5c92c405394b200141ad8a4112b6298c5308a5f0dc632ac2f68795124a248c324862f15c6104a011c0050312008c92c400f94ae01c43af892b160224944348ba311ce29045308a590d1a2c5c38d871d195a1ff410a83d9001e07bc3ca81ab071d008e030800280170014005802300670d6c0a440238006002c02e8123000a0d3c05a810304860d640328b57017e008c40b8031051207b2011c6e902420754088879b20ca2e3449289230f2a2b8c12d862b0c620264209813c8017000c002800b0066008c02989a10242002440b80ad0ebe24944918b5f170a00dc0428a8514fa40e453540538006008c019800b0f5a00141a789a10012078402d8051805a4e44207910107a61ed42978c7f0f2900b6001881705e60be401683c900f24cb423c402d8c8a19fa011c0030066002c0028b5700a2008c2ba91bb20321b8c08f875f124a24ac4738ba31602251c0164023800601445ab8033001604840048817218650641e98795004618d453e405180062d5c005805300a1017e001910125c24b648c082e51049014600182fb0f5a406402c813700a2024a029c00316ae0bec019800b0f5a00141a78009102e10dc88085ff0a5e11e4028c64701a900ce001800b0f5a00141a78033134200242cc81e100b6012e0a5811704d20bcc208840f22020f4c3da8f3e8067000c0058005069e2d5c01980310072012c29b85e32032506468d802f06b6028a025c35b13f900e600182fb0f5a163476e80d3011a09c48c08be703b2017c04a40318006430c21b8031038a0fa4880852f21a900ce0018b57001600141a786430062406402c80928063000c2af84368017000c002800b0096268400480310006002c02580390d4200144d08009015a1d7c4928ba3004e24b446e81210c2a37647579221219241943dc9043069e0144159803280a3000c0788003065e0efc0634039800a26841ac80388097000c005825116ae012c01cc003001250643af892b160230ac090803915522a9c9698a8f14e2194c8248d6d0a060cfa025c00500960d6c4fb403980064884832892d11ba24944348ba311ce04840049419128e00e475790c91bb21ee482187bb060e351a01cc0052432291c5218795067635ba018c0ad0ebe248c5c2803500622aa201acbc70dfa022c1b1894e806724945af803717463abc6ec80330c56481401c403393ce1e442f693bc8017000c00280351342048400480ad0ebe009c37e800a804f0d6450e400b800600d400289a1001202b43af892516be2e8c0058033004e3abc03d86a11bb20acc02880390e2e47aa028d2470bda049450b403981b61e1a01ac003004e00145ab804b0242002401c94190ebe24944738947010a00d4465404b8b0e24944958b0100960d6c501404b86b637645d18eaf140e252c5029065112100e60018b5700f500d60018593012a405c2768970804f000c0388005149e255c525861516ae0d6c2a78a4d13ee290c65590652582249449686fd08022d7c46e80990342376c52282470df616b401d40258006205c0f0813d0286033414c4005800a009408382c9004e00140128035020e074c02e8243060e1f2c183810303aa01b40708065027a1bd43b08925124621a45718bc515be3eac3e28e191c0e142436f8235101e1f9416c8709108900d601381330006009c0128005159604f402e81d50d82) (ReplayFast.packedGroup 6 0x1904469403b8ec224b45e7892b16022ec4960803b009a02da01dc92b1602288c1bc8fb105be18b200fc0230006001402a876112562c040a080090006001402a800b0ec2008c00a802f125a2f3c8d885ed003e2ea424885ed000a24b446e83830c92382401d8ab90e2e0b9c0338897039a1afa01dc5ed125a23747048649000600144928b5f070635dc96080b90b5a05c45bb803a805f00243b0892d179e46c44928ba316be00141c185e30a6e31540428e97287a006e27080668017000c00280550ec2008c005801b06622b2c4918b8512562c040048129100a18d4549401b8ec2000c00280550046002c004805712562c0405e801b000e004c94180090ec224b45e791b1178e022a00dc003000a01543b0892b1602006c0099283003f000c00280550ec2004c00a80090ec224b45e791b10006001402a801f14422ae4026835f1bb60b340a6401f800a000c02a876112562ec41c190652582376c2d680890b02211c4218895014e24ac58089250fc6288c92880ae802b24ac5808009140e07fc5044003804a04cc012802303a6007c0048015027a02fc01780290a6e000c032800f1eae2b44492892b12462d7c6158b850e261c540128015027a14dc32b8009029202fc0ea830906162fb404780c90bca4f643b6849d1f9a040a001c7ad000500be01280bf002a04f401181d3018a2494389892d11ba2d7c0888009029207546ed835f05ce225c38a848f0bde073406b81b2803f0094091802303a6092c00f8015017e00240199361124a24ac4738b0120820924119801d05f609c41029019054d007e01280bf0d1a005409e81d502220314492892b160225a48208d9b1f6218c44474015804a04cc014801f004a008c0e9800902920114032800f005e03dc0818cd5124624b45c28bcf00a601343d68005006216340608041002a49ac0e4812f0ef603f4066858505da3e12017c025017e00240a481d5022201bc7ab8627171a24b446e87d70e2a0f843d8401f805e00140188029004a048c01180090292092c037865700b2019402b824911e223dc58088e7114624ac5f68cd501920abc08180950a22007c17c842f089609d4102803d05760a2c04840598cae0014004801d011a026402c851101a6040c019815f055d01be012802080a72fb40644003800a00c40014045800a00c400480a90126023417d804500060f8c3d680531639007e04a8511018200c4957856508f611fc04883e3003e01ba005c0090016087c5424053830e014a01dc0710075000e3d58002816b205c00140b180e226ea054cbdd000502965a18002814702a4001409fa686000a04cc54b000502460488002812b3b740014093812a000a046c4a9000502061db800280f34924001406ba202000a034d1510005019e03888c680c74034001406180d6000a02ecc21000501664d4800280ab2d540014053981e000a025c0f3000500f61998002806b0cbc0014031875a000a016c22b0005009e1118002803b0d94001401786ce000a004c02d00060074002803100da00240908027015a00d402592591842005c3b1892516be00dc01e8330804f00140188009024200a401a804b004e296200bcc290b3205a479b873d002d012e001938b01e23d148068228806b000c018938b003a01b4004810a803b000c0028031003a16bc298805316ae012c01a405380062d5c04b90db1aee403403a80ed0152058425090e100a21b644a480ca80a3000c8068d670db1012e0048bbc808f285c3758a84806b000c014803116ae002492c80e702421d844928b5f008e000c004803116ae496401480e7092230ec52c8761001201c44928ba318aa0ab429b85e316be2d4445d8bc7000a0e0c531803513764b047a880670c761b7c43983a8803b000c002800900620cc45ab925901ce048400e8763124a2d7c023c037007b095c52c401d800600740188b5701ce00f450b86eb18762a1201ec003003a0014004803106622d5c92c800316ae018c61d8a1d0dd62aa200ec03101ce001400483310022048400e8a58806b01c415680050706296453189970a6e4b047a889bb030205dc31d85570b9e12bc36f4031801200be0128132805b002409940278bc60072012c0230341007629b801c80471df40024009800600241b3803d0009004e4958b01142a29d44718a768013004c012803100060014012801306ce49241d68121016a016c19a802303c21eb42e2926b081600241f28269005a009c4b38084804b000c002924906ce0eb40238437004a02fc081890d124a2d7c0254025800600141d68367086e49240238121005e008e3af8925178e008a009c003000a49241b383ad002600d405f80b500b6040c420892516be01440f087ad0b8a49ac20583e504d20324012802c80a3040c025c2b1005100d60018005002649241b383ad024202d402d83350eca24945e38b5f004607843d685c524d6102c1e983e504d200dc01680850979008e5af802900462ca44b14013800600149248367075a0484023843700261d8c05f8103124a2d7c1588330802700141fc8013005f0164a0c40138ec624945af801300530cc400240278d56021200ecd1b005e0212005ca1706c627f2004c359142d00160018005001249645ab80050012002c013802924b20624099805300aa0d6c07d801d00f500a6001800524b2062409981bb16ae))) (q (q (ReplayFast.packedGroup 6 0xfcc001801500123d1404b807500262b2c03680e100d6106c05180010202007c86381df062e0da42b3819b0272114c0b082d68003000c00a80091596004c7a2806b0146025c03a806d08360384034831700020da41b981390ac6258416b818d07a61df458e4001802a002456580131e8a01ac051806d012e01d46148c5f1f36389411880008013000c072800307e6000c010841b05ae006c18b801106d204e4004401180221eb400d80230592005407b809a8047163432185fd057a3e140da86848043000c00883f305f61eb485a87530a5e017a00ec07b0009006e021800300f20b5c05a83fb1c3a002200ac00300321df400183f30006002401083690c6a0074036841b00360d4429b82d705c200543d68023004a0dd437689e8804b000c00e8009003600841b4863506a214dc16b8d771b26025c09a806b00ea0f6404f8069069e345418b4023800a000c31a85e30a6e1c8c39787310a1a0dd422b86ed08da22d445c80ab11762c042198f3d26920122010c0030032000c00e806d0836002400d835105ae0b8400880dd026a0dd402d8003000e001411e83d90a6e005c18b835715ee249c42e869916be21a472d85b2802f00143d6801703c2003407e8117214a09a442e82f3174646f420840158006001400383fb06a2178c35b842f002a3a5a00dc00307e6000c00e8acb00120b8401083690a7a006c0018acb06ea01b420d810113ca0c5a00dc003000a001c1b486350a7a0dd41fd801b18e1008600182d7003a02f403b83fb062e000c00e806d08360d5c170823d07b226e43c988610e5e1cc45d88dd9159602241ba884d0dda02ea00ec00307e6000c0728003000a001c00482e105a61a3416b801d06a2178c01083690c6a04d412784970e5e1cc4461871d0e3621c479e40218006008420d8009003a0d4429b82d7001e0b84169868d026a0f6411e88bf124e21741a78357214a0c5c07e807f00b60032010c0030012007400782e1000a000c1a885370bc60b4c09a901900060d449af8374803b000c004801d06d218d429e800f016a0b84169868d02d90076001800f016a0c5c16b87ad05c20b4c346813507b2007420d86e7047a2bdc4308bb1160234a467583cb0e4606f41ba8b1901d1007600e8038801f000c169800f0efa004200dc8b701150056455808a8023000c0df400f80060bac002400b8006001400382d3195a21e2004c0030139001e00183f4800b0594001c00b026600440018007012e002c002805500ca1bd40818d7700ea00c4004805700520754565800f027a1df40e980b3022214c4089809f0f5a077c93586b917ae009c19e83ef02c20142008c029001600140038031001205240ea800303ce02fc00a86ef06b604f408180ff02220afc05984168017002c00880090042268400283830ec624944968b5f17462f3c8d880290bc614dc12b898d0aa2315406b801a8023008c01080df0005002e0128007012e35dc03a8171005200449ec802309ee002401089a1000a0e0c3b1892512462d7c5d18b85006e002c2f1855100363152008c009004226840118007004a1b040088763124a028435b8b5f1d3d008e0128021000e00240028f450026018c01a802d070100860368024802b001c0438044800f001c001801502461bac0368064802b00540038003004202b40048005012e35dc6c9806300ea0e0404f402180da001a00ac0210006001c00280550052011c2f18537004600bc1c1876316e6249400a802b01ae2d7c5d18e9700361e1a010c007000601b456580ac8027012c0634007804a000c05f86e30245000e0048007002600cc3b28923170a24ac5d88003004204cc04b80090066052409e81d5000a00c402a877d00ca074c0148bed016603240888c2918be4f643d683e30d72040c02e8205163a267407c82e9158e1d2a010c0070266002400380330eca24ac5808003000a015403e40138006004c001802d000e000c014802304960984010863501a1001e0038003008600be002800900aa2682003c03b000e00a40178a588077001c0098002800f00ec0038005000601b4018802900461b043b08923170a00bc04b80a10016317c61483e300ba2c7407c8e548077000c003802d80460014036891d0062025c7a280750096028c0368f9b18be2b6c05281610101004e004800500da3d1404b838100c601d402580348017002453e8bed13f9001e003800b00461d844958b01124a298c4ad8a65235a1a544ca896907c2223a003c0070046002c3b0892b1602000c036801302360012009ca93266a49fa003c0230016000c004800514b201b401483810026001c00fc58d012a0f0a009c073005a0182003c009000601b402b80070106298a005c7610006001402a800b004600244968bcf002a46c400f8549005e00ec3d686570062248c5c2892517462d7c01e8a2115722a4c38b92bf267e196c0848ccf05ce188c408848f24460a747ec812f0792033402684b3006a004c2018bd6807b24ac5808925007a366c34a89951f6225a447a403d92462e145718a23152a08f4667888d0f1e07a201dc92b160205042a4892b1602049c27990f524fd007e002800b0ec2000c02a8023002a00bc2b5801f0cae03bc009802f0ec224b45e7892b185600ec5108ab9009a1c5c027803d0e5600fa01ec92b18560b9c44b852108ee221c4428581119e) (ReplayFast.packedGroup 2 0x1eb4286837502f6106c3798001095a1c6c1a8801d0bc614dc3be82d7026a002418b8357009a3a5c9a886a711561aa4419885d127602c4132860715be13ec0054009800a000c00c8015001e05ec39a877d05ae1eb4286805b003a00041a8800d002e045c11982690e7e1b84a2691ed052214bc71c40018006)) (q (ReplayFast.packedGroup 1 0xc1f98003000e0014000801500321cd400787ad0a1a12b41a8801d0bc614dc00483690c6a3a5c45580b08013000c003800505a6005400c8735001e) (ReplayFast.packedGroup 0 0x3002a000404b801913623d3c3be8ea88003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h54 h58 h59 h63 h64 h91 h116 h120 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z4023,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1629,Z2358⟩,⟨⟨(R u7 Z294 7),Z3641,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,Z1778,Z2482⟩,⟨⟨(R u27 Z477 27),Z3805,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1223 57),(R u7 Z1977 7),(R u54 Z2704 54)⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1426 u91 91),Z2214,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z4042,Z878,Z878⟩,(R u1 Z1656 1),Z2380⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3701,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4135,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1824 u44 44),Z2541⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,(R Z1294 u58 58),(R Z2035 u56 56),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u7 Z691 7),Z3956,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2260,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),(R Z4077 u32 32),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1710,Z2404⟩,⟨⟨(R u1 Z386 1),Z3735,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1869,Z2594⟩,⟨⟨Z570,Z3895,Z570,Z570⟩,(R u27 Z1336 27),(R u57 Z2080 57),Z2845⟩,⟨⟨(R u71 Z729 71),Z3974,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,Z2277,Z3328⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3577,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,(R Z4095 u32 32),Z975,Z975⟩,Z1744,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z448,Z3771,Z448,Z448⟩,(R u71 Z1153 71),(R u54 (R u6 Z1924 6) 54),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z612,Z3916,Z612,Z612⟩,Z1391,(R (R Z2164 u105 105) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z784,Z3997,Z784,Z784⟩,(R u63 (R u27 Z1553 27) 63),Z2334,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,Z4027,Z849,Z849⟩,Z1635,Z2362⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3652,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4120,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,Z2486⟩,⟨⟨(R u27 Z484 27),Z3817,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1993 71),Z2713⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,(R Z2221 u123 123),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z4049,Z886,Z886⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3708,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4141,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,(R u54 Z2548 54)⟩,⟨⟨Z538,Z3861,Z538,Z538⟩,Z1309,(R u120 Z2045 120),Z2819⟩,⟨⟨(R u7 Z700 7),Z3960,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1502 u32 32),Z2264,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4081,Z931,Z931⟩,Z1720,Z2413⟩,⟨⟨(R u65 Z405 65),Z3746,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R Z1900 u69 69),Z2613⟩,⟨⟨Z577,Z3901,Z577,Z577⟩,(R (R u27 Z1346 27) u59 59),Z2117,(R u120 (R (R Z2906 u116 116) u118 118) 120)⟩,⟨⟨Z739,Z3980,Z739,Z739⟩,Z1526,(R Z2297 u61 61),Z3337⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3591,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,(R Z4100 u32 32),Z979,Z979⟩,Z1751,Z2464⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,Z1163,(R u70 Z1944 70),Z2655⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,Z1414,(R Z2169 u122 122),Z3097⟩,⟨⟨Z791,Z4001,Z791,Z791⟩,(R (R Z1586 u91 91) u127 127),Z2339,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z4034,Z860,Z860⟩,Z1639,Z2367⟩,⟨⟨(R u71 Z308 71),Z3660,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4125,Z1043,Z1043⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z496,Z3825,Z496,Z496⟩,Z1269,(R u71 Z2000 71),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z673 70),Z3946,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),Z2252,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3508,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4053,Z896,Z896⟩,Z1694,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z370 1),Z3715,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4147,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2557⟩,⟨⟨(R Z553 u44 44),Z3866,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1319 u89 89) u122 122),(R u120 Z2054 120),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1510,Z2268,Z3317⟩⟩,⟨⟨⟨Z163,Z3564,Z163,Z163⟩,⟨Z951,Z4085,Z951,Z951⟩,Z1725,(R Z2432 u127 127)⟩,⟨⟨Z425,Z3754,Z425,Z425⟩,Z1132,Z1905,(R Z2619 u59 59)⟩,⟨⟨Z590,Z3906,Z590,Z590⟩,(R u27 Z1377 27),(R (R Z2138 u44 44) u58 58),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z763 u32 32),Z3987,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1533,(R Z2302 u61 61),Z3352⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z999 u116 116),Z4105,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1763,Z2469⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,(R u120 Z1196 120),Z1958,Z2662⟩,⟨⟨Z633,Z3924,Z633,Z633⟩,Z1418,Z2185,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1619,Z2343,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,Z4038,Z870,Z870⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4130,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1820 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z513,Z3837,Z513,Z513⟩,Z1286,Z2011,(R u54 Z2762 54)⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2256,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨(R u27 Z903 27),Z4057,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1701,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z379 1),Z3721,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1851 u116 116),(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨Z558,Z3875,Z558,Z558⟩,(R u27 Z1327 27),(R u57 Z2072 57),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z721 71),Z3968,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2273,Z3321⟩⟩,⟨⟨⟨Z189,Z3570,Z189,Z189⟩,⟨Z965,(R Z4091 u32 32),Z965,Z965⟩,Z1733,Z2439⟩,⟨⟨Z437,Z3759,Z437,Z437⟩,(R u71 Z1146 71),(R u6 Z1918 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1384 27),(R (R Z2143 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z775,Z3991,Z775,Z775⟩,(R u63 (R u27 Z1547 27) 63),Z2330,Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1003 u116 116),Z4110,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1773,Z2473⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,(R u120 Z1204 120),(R u7 Z1971 7),(R Z2670 u56 56)⟩,⟨⟨(R u6 Z642 6),Z3928,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1422 u91 91),(R (R Z2195 u44 44) u59 59),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z811 1),(R Z4019 u32 32),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1625,Z2351,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4024,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1630,Z2359⟩,⟨⟨(R u7 Z295 7),Z3644,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4116,Z1022,Z1022⟩,Z1780,Z2483⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,(R u57 Z1225 57),(R u7 Z1978 7),(R u54 Z2706 54)⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R (R Z2217 u105 105) u123 123),Z3158⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z4043,Z880,Z880⟩,(R u1 Z1658 1),Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3703,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4137,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1825 u44 44),(R u54 Z2542 54)⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,(R Z1295 u58 58),Z2038,Z2806⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2261,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4078,Z921,Z921⟩,Z1715,Z2409⟩,⟨⟨Z391,Z3737,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4165,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1874 u5 5),Z2598⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,(R u27 Z1339 27),(R u57 Z2081 57),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3975,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2280,Z3331⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3578,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z976,(R Z4096 u32 32),Z976,Z976⟩,Z1746,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z450,Z3773,Z450,Z450⟩,(R u71 Z1155 71),(R u54 (R u6 Z1925 6) 54),Z2649⟩,⟨⟨Z613,Z3917,Z613,Z613⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z786,Z3998,Z786,Z786⟩,Z1562,Z2335,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z4029,Z854,Z854⟩,Z1636,Z2363⟩,⟨⟨(R u71 Z301 71),Z3653,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4121,Z1035,Z1035⟩,Z1794,Z2487⟩,⟨⟨(R u27 Z486 27),Z3820,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1994 71),Z2719⟩,⟨⟨(R u70 Z667 70),Z3943,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,(R Z4050 u32 32),Z889,Z889⟩,(R u65 Z1679 65),(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4142,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1832,Z2551⟩,⟨⟨(R Z550 u44 44),Z3862,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1312,Z2048,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z701 7),Z3961,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1505 u32 32),Z2265,Z3309⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨Z937,Z4082,Z937,Z937⟩,Z1721,Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3749,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R Z1901 u69 69),(R Z2615 u59 59)⟩,⟨⟨Z578,Z3903,Z578,Z578⟩,(R (R u27 Z1347 27) u59 59),Z2124,(R u120 (R (R Z2907 u116 116) u118 118) 120)⟩,⟨⟨Z746,Z3981,Z746,Z746⟩,Z1528,(R Z2299 u61 61),Z3339⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3593,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z4102,Z988,Z988⟩,Z1752,Z2465⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,(R (R Z1187 u32 32) u56 56),(R u70 Z1946 70),Z2656⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,Z2170,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z792,Z4003,Z792,Z792⟩,Z1616,Z2340,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,(R Z4035 u32 32),Z863,Z863⟩,Z1640,Z2368⟩,⟨⟨(R u71 Z309 71),Z3663,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4126,Z1045,Z1045⟩,Z1800,(R u57 Z2497 57)⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,Z1275,(R u71 Z2002 71),(R u54 Z2759 54)⟩,⟨⟨(R u70 Z674 70),Z3947,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),Z2253,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3509,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4054,Z898,Z898⟩,Z1695,Z2393⟩,⟨⟨(R u1 Z373 1),Z3716,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4148,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1848 u116 116),(R u54 Z2560 54)⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),Z2059,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3965,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,Z2269,Z3318⟩⟩,⟨⟨⟨Z164,Z3566,Z164,Z164⟩,⟨Z953,Z4087,Z953,Z953⟩,Z1727,(R Z2433 u127 127)⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,(R u27 Z1378 27),(R (R Z2140 u44 44) u58 58),(R u120 (R (R Z2911 u116 116) u118 118) 120)⟩,⟨⟨Z768,Z3988,Z768,Z768⟩,Z1534,(R u125 Z2305 125),Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3599,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1000 u116 116),Z4106,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1768,Z2470⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,(R u120 Z1198 120),(R u7 Z1965 7),Z2663⟩,⟨⟨(R u6 Z635 6),Z3925,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1419,(R (R Z2191 u44 44) u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1620,Z2345,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4039,Z873,Z873⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨(R u71 Z313 71),Z3691,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z4132,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1821 u44 44),(R u57 Z2505 57)⟩,⟨⟨(R Z521 u91 91),Z3839,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1291 u58 58),Z2016,(R u54 Z2770 54)⟩,⟨⟨Z682,(R Z3953 u32 32),Z682,Z682⟩,Z1486,Z2257,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4058,Z905,Z905⟩,Z1704,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z382 1),Z3722,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1105 u118 118),Z4155,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1852,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z560,Z3876,Z560,Z560⟩,(R u27 Z1328 27),(R u57 Z2074 57),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z723 71),Z3969,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2274,Z3323⟩⟩,⟨⟨⟨Z190,Z3572,Z190,Z190⟩,⟨Z972,(R Z4092 u32 32),Z972,Z972⟩,Z1736,Z2444⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,(R u71 Z1148 71),(R u6 Z1920 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z607,(R Z3913 u32 32),Z607,Z607⟩,(R u27 Z1385 27),Z2154,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z777,Z3993,Z777,Z777⟩,(R u63 Z1549 63),Z2331,Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3632,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,Z1774,Z2475⟩,⟨⟨Z473,Z3793,Z473,Z473⟩,(R u120 Z1207 120),(R u7 Z1973 7),Z2700⟩,⟨⟨(R u6 Z644 6),Z3929,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1423 u91 91),(R Z2196 u59 59),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z814,Z4020,Z814,Z814⟩,Z1626,Z2353,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z4025,Z845,Z845⟩,Z1631,Z2360⟩,⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,Z2484⟩,⟨⟨(R u27 Z480 27),Z3811,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1226 57),(R u71 Z1988 71),(R u54 Z2707 54)⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1431,(R (R Z2219 u105 105) u123 123),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z4045,Z882,Z882⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3706,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,Z2545⟩,⟨⟨Z529,Z3859,Z529,Z529⟩,Z1306,(R u120 Z2040 120),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z695 7),Z3958,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2262,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3540,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4079,Z925,Z925⟩,Z1716,Z2410⟩,⟨⟨(R u65 Z396 65),Z3739,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R Z1875 u5 5),Z2601⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2083 57),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z732 71),Z3976,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,Z2283,Z3333⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3579,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,(R Z4097 u32 32),Z977,Z977⟩,Z1748,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z451,Z3775,Z451,Z451⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2650⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,Z1412,(R (R Z2167 u105 105) u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z787,Z3999,Z787,Z787⟩,Z1563,Z2336,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z4030,Z856,Z856⟩,Z1637,Z2365⟩,⟨⟨(R u71 Z302 71),Z3656,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,Z1795,(R u57 Z2490 57)⟩,⟨⟨(R u27 Z490 27),Z3823,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2250,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3501,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z4051,Z892,Z892⟩,(R (R Z1687 u105 105) u113 113),Z2389⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3712,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4144,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1836,(R u54 Z2553 54)⟩,⟨⟨(R Z551 u44 44),Z3863,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2049 120),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1508,Z2266,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z161,Z3550,Z161,Z161⟩,⟨(R Z945 u91 91),Z4083,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1722,Z2419⟩,⟨⟨Z421,Z3750,Z421,Z421⟩,(R u7 Z1129 7),(R Z1902 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,(R (R u27 Z1348 27) u59 59),Z2126,(R u120 (R (R Z2908 u116 116) u118 118) 120)⟩,⟨⟨Z752,Z3983,Z752,Z752⟩,Z1531,(R Z2300 u61 61),Z3341⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3595,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z994,Z4103,Z994,Z994⟩,Z1754,Z2466⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,Z1191,(R u70 Z1949 70),Z2657⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,Z2181,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1617,Z2341,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4036,Z866,Z866⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨(R u71 Z310 71),Z3670,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1803,(R u57 Z2499 57)⟩,⟨⟨Z504,Z3833,Z504,Z504⟩,Z1277,(R u71 Z2003 71),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z676 70),Z3948,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u125 Z1458 125),Z2254,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3512,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),Z4055,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1696,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z376 1),Z3718,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4150,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1849 u116 116),(R Z2565 u58 58)⟩,⟨⟨Z555,Z3873,Z555,Z555⟩,(R Z1321 u122 122),(R u57 Z2067 57),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2271,Z3319⟩⟩,⟨⟨⟨Z187,Z3568,Z187,Z187⟩,⟨Z954,Z4088,Z954,Z954⟩,Z1730,(R Z2434 u127 127)⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2639⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,(R u27 Z1379 27),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z771,(R Z3989 u32 32),Z771,Z771⟩,(R u27 Z1545 27),(R Z2324 u105 105),Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1001 u116 116),Z4107,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1769,Z2471⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,Z1200,(R u7 Z1967 7),Z2667⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,(R (R Z2193 u44 44) u59 59),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1622,Z2346,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3481,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z4040,Z875,Z875⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3696,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1822,(R u57 Z2506 57)⟩,⟨⟨(R Z525 u91 91),Z3840,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1292 u58 58),Z2022,(R u54 Z2771 54)⟩,⟨⟨Z686,(R Z3954 u32 32),Z686,Z686⟩,Z1487,Z2258,Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3519,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z4060,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1705,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z383 1),Z3724,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1860,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z564,Z3878,Z564,Z564⟩,(R u27 Z1333 27),(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z726 71),Z3970,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2275,Z3325⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3574,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,(R Z4093 u32 32),Z973,Z973⟩,Z1741,Z2450⟩,⟨⟨Z442,Z3762,Z442,Z442⟩,(R u71 Z1150 71),(R u54 (R u6 Z1921 6) 54),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z609,(R Z3914 u32 32),Z609,Z609⟩,Z1389,Z2158,Z3052⟩,⟨⟨Z778,Z3994,Z778,Z778⟩,(R u63 Z1550 63),Z2332,Z3378⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3633,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1008,Z4113,Z1008,Z1008⟩,Z1775,Z2476⟩,⟨⟨Z474,Z3795,Z474,Z474⟩,Z1210,(R u7 Z1974 7),(R u54 Z2701 54)⟩,⟨⟨(R u6 Z647 6),Z3930,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1424 u91 91),Z2201,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1627,Z2356,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4026,Z847,Z847⟩,Z1634,Z2361⟩,⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,Z2485⟩,⟨⟨Z481,Z3816,Z481,Z481⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1991 71),Z2712⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,(R (R Z2220 u105 105) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z884,Z4046,Z884,Z884⟩,(R u65 Z1670 65),(R u63 Z2385 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3707,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4140,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1827,(R u54 Z2547 54)⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,Z1307,(R u120 Z2043 120),Z2818⟩,⟨⟨(R u7 Z697 7),Z3959,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2263,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4080,Z928,Z928⟩,Z1718,Z2412⟩,⟨⟨(R u65 Z399 65),Z3742,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1884,Z2607⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,(R (R u27 Z1345 27) u59 59),Z2086,(R u120 Z2895 120)⟩,⟨⟨Z735,Z3979,Z735,Z735⟩,Z1525,Z2289,Z3335⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3589,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,(R Z4099 u32 32),Z978,Z978⟩,Z1749,Z2463⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,Z1158,(R u70 Z1938 70),Z2651⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,Z1413,(R (R Z2168 u105 105) u122 122),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z789,Z4000,Z789,Z789⟩,(R (R Z1585 u91 91) u127 127),Z2337,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z4032,Z858,Z858⟩,Z1638,Z2366⟩,⟨⟨(R u71 Z303 71),Z3658,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z4124,Z1039,Z1039⟩,Z1798,(R u57 Z2493 57)⟩,⟨⟨(R u27 Z493 27),Z3824,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1235 57),(R u71 Z1999 71),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u70 Z670 70),Z3945,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),Z2251,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3505,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z4052,Z894,Z894⟩,Z1693,(R u63 Z2390 63)⟩,⟨⟨Z368,Z3713,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4145,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1846 u116 116),(R u54 Z2554 54)⟩,⟨⟨(R Z552 u44 44),Z3864,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R u120 Z2051 120),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z704 7),Z3963,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,Z2267,(R Z3313 u127 127)⟩⟩,⟨⟨⟨Z162,Z3563,Z162,Z162⟩,⟨(R Z950 u91 91),Z4084,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1724,Z2421⟩,⟨⟨Z424,Z3753,Z424,Z424⟩,(R u7 Z1130 7),(R Z1904 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,Z1375,Z2135,(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨(R Z760 u32 32),Z3984,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1532,(R Z2301 u61 61),Z3351⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4104,Z998,Z998⟩,Z1760,Z2468⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,Z1194,(R Z1952 u118 118),Z2661⟩,⟨⟨(R Z630 u69 69),Z3923,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1417,Z2183,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1618,Z2342,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4037,Z868,Z868⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1806,(R u57 Z2502 57)⟩,⟨⟨Z507,Z3835,Z507,Z507⟩,Z1281,(R u71 Z2004 71),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1475 u89 89),Z2255,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3514,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z4056,Z902,Z902⟩,Z1698,Z2395⟩,⟨⟨(R u1 Z377 1),Z3719,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4151,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1850 u116 116),(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,(R u27 Z1323 27),(R u57 Z2070 57),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z720 71),Z3967,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2272,Z3320⟩⟩,⟨⟨⟨Z188,Z3569,Z188,Z188⟩,⟨Z959,(R Z4090 u32 32),Z959,Z959⟩,Z1731,Z2435⟩,⟨⟨Z434,Z3758,Z434,Z434⟩,(R u71 Z1144 71),(R u54 (R u6 Z1915 6) 54),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1383 27),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z772,(R Z3990 u32 32),Z772,Z772⟩,(R u27 Z1546 27),Z2329,Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1002 u116 116),Z4108,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1772,Z2472⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,(R u120 Z1202 120),(R u7 Z1968 7),(R Z2668 u56 56)⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z808 1),Z4018,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1624,Z2348,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z4041,Z876,Z876⟩,(R u1 Z1655 1),Z2379⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3697,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4134,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1823 u44 44),Z2511⟩,⟨⟨(R Z526 u91 91),Z3841,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1293 u58 58),(R Z2034 u56 56),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u7 Z688 7),Z3955,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2259,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3521,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z4061,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1707,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z385 1),Z3733,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1866,(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,(R u27 Z1334 27),(R u57 Z2078 57),Z2844⟩,⟨⟨(R u71 Z727 71),Z3973,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,Z2276,Z3327⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3575,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,(R Z4094 u32 32),Z974,Z974⟩,Z1742,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z443,Z3763,Z443,Z443⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z610,Z3915,Z610,Z610⟩,Z1390,Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z781,Z3995,Z781,Z781⟩,(R u63 (R u27 Z1552 27) 63),Z2333,Z3380⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3635,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1777,Z2479⟩,⟨⟨Z475,Z3803,Z475,Z475⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1976 7),(R u54 Z2703 54)⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1425 u91 91),Z2205,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1628,Z2357,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
