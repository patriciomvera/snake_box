import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2465810 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 5167996997) (lf 129207851638955)) (node (node (lf 1812111379) (lf 11274616849) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 1622166) (lf 141303419363561)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 9298167940976811278492) (lf 1157564759124345056)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (lf 1017924579749298371) (lf 7047258181) (lf 3547567))) (node (node (node (lf 565253) (lf 14227767301) (lf 565253) (lf 565253)) (lf 368683) (lf 5302214727) (lf 7584129101)) (node (node (lf 46732801187861) (lf 15435874321) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173668) (lf 104576584825608357357961242) (lf 2039929)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107741) (lf 15101321423) (lf 3195149)) (node (lf 125906229436579) (lf 1630279) (lf 128108608643271) (lf 3424597))) (node (node (node (lf 630813) (lf 1187975) (lf 630813) (lf 630813)) (lf 11879702695) (lf 1712209) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (lf 8120623157) (lf 68725987057755) (lf 141304224522429)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 8523341883) (lf 12986944728738600452128) (lf 3277083)) (node (lf 88858040197222780681601030) (lf 14027382921) (lf 62129454227497) (lf 3408231))) (node (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 5704933395) (lf 131407411994799)) (node (node (lf 720660063086346376) (lf 125355600674856) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 123709890977997) (lf 140754603065534)) (node (node (lf 123705863954585) (lf 128658162139236) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196298414) (lf 6913024067) (lf 3211569)) (node (lf 1384489) (lf 12175256455500821782594) (lf 15638241449) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 14027432139) (lf 129207784521898)) (node (node (lf 10134659219) (lf 12214255633) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 6510256153) (lf 1153054011731804368)) (node (node (lf 120407194820755) (lf 116560447045686) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 53332690034767) (lf 3187075)) (node (lf 15235113123) (lf 11953940561512599404548) (lf 128108474425541) (lf 3211591))) (node (node (node (lf 1613957) (lf 15301640197) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 7449862223) (lf 8389435469)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 122610379350219) (lf 8523849851)) (node (node (lf 14832345243) (lf 131953878499386) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 140202833862815) (lf 3326221)) (node (lf 125906229502117) (lf 1630403) (lf 1071984270166999238) (lf 3440987))) (node (node (node (lf 1679505) (lf 12080021511) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 12396716465226540220432) (lf 69826438291503)) (node (node (lf 10671562903) (lf 126454038577176) (lf 10671562903) (lf 10671562903)) (lf 8120623145) (lf 51133398294557) (lf 140754468700348)) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 141302345474257) (lf 3522851)) (node (lf 100617059377319) (lf 15637979273) (lf 128108608659625) (lf 3441003))) (node (node (node (lf 1433735) (lf 15704342535) (lf 1433735) (lf 1433735)) (lf 1080961228892078224) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 87971199090824) (lf 136350717116456) (lf 87971199090824) (lf 87971199090824)) (lf 94905178124558541550600218) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 1008894837687255184) (lf 139653278580836) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1441185969645944864) (lf 15504023779) (lf 3424565)) (node (lf 128104447402149) (lf 129206509478091) (lf 16712016041) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 14832771277) (lf 7584178253)) (node (node (lf 12013723795) (lf 14227767313) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 1794139) (lf 1153054011328954544)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 69825498701855) (lf 3260675)) (node (lf 55528894308389) (lf 117111747289283) (lf 127558718603428) (lf 3195211))) (node (node (node (lf 1237127) (lf 15704563818) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 16040730831) (lf 1957999)) (node (node (lf 117108525703317) (lf 16912449553) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 122060556427466) (lf 8523833451)) (node (node (lf 12684861589) (lf 119860995244116) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 140202699612367) (lf 3293455)) (node (lf 8412526040113757855876) (lf 1892551) (lf 1071983720075411622) (lf 3342687))) (node (node (node (lf 1679533) (lf 12482723847) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 12282159251) (lf 138548666662936) (lf 12282159251) (lf 12282159251)) (lf 991285) (lf 68725987057749) (lf 1720444884831944766)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 1153045214564843680) (lf 3211559)) (node (lf 127005338427555) (lf 127556637982856) (lf 16712016103) (lf 3309933))) (node (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 14765695172) (lf 9372026984762365821102)) (node (node (lf 32437539397651) (lf 102266661453876) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559963) (lf 123709890928845) (lf 141304358969569)) (node (node (lf 2886000675) (lf 138553901154406) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 15772475619) (lf 3391803)) (node (lf 1044928033423917192) (lf 120410416439491) (lf 7449960491) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 12080685108) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 5436465227) (lf 7181475885)) (node (node (lf 29138736029715) (lf 15033171985) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 51133398212635) (lf 679987)) (node (node (lf 1946378261) (lf 138550679928886) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 15101321435) (lf 3449251)) (node (lf 99517145063587) (lf 15369609413) (lf 13208364209916567371846) (lf 3211601))) (node (node (node (lf 6198790635083801870468) (lf 16912449541) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 14966972615) (lf 62129856897103)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 122060489179290) (lf 8255266875)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (lf 1135011022429847708) (lf 9371954918371161129118) (lf 3277077)) (node (lf 56628540153895) (lf 14027382981) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 647185) (lf 14630469639) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 16175079633) (lf 140203907735759)) (node (node (lf 204821) (lf 102265856147496) (lf 204821) (lf 204821)) (lf 335897) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 2214830105) (lf 136354475212896) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 7181475939) (lf 3195179)) (node (lf 8486285992611741450374) (lf 58829979623499) (lf 16175145189) (lf 3408241))) (node (node (node (lf 1187977) (lf 17046683655) (lf 1187977) (lf 1187977)) (lf 3691405331) (lf 120960574849172) (lf 7584211025)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276715) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 11208532131) (lf 138554169589866) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 15772442787) (lf 3522875)) (node (lf 58827831877675) (lf 981897982156300482) (lf 109412288176132714901618730) (lf 3441021))))) (node (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 630859) (lf 130857656139978)) (node (node (lf 5570207763) (lf 11275477032) (lf 5570207763) (lf 5570207763)) (lf 12550840499) (lf 14899789974) (lf 132507192074417)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221082) (lf 9298154428528259072156) (lf 1157564758855909600)) (node (node (lf 12013854883) (lf 138555109113976) (lf 12013854883) (lf 12013854883)) (lf 1613893) (lf 7047258149) (lf 3178821))) (node (node (node (lf 1122437) (lf 14228168788) (lf 1122437) (lf 1122437)) (lf 368677) (lf 6375989323) (lf 7584129069)) (node (node (lf 83418980732527781374738436) (lf 15436226662) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241173652) (lf 104576584825608357357895706) (lf 17181909224)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 17114603743) (lf 3244301)) (node (lf 99517413531813) (lf 56630151012419) (lf 131407277777095) (lf 3227993))) (node (node (node (lf 9887797121271134814212) (lf 10200743943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 62128917192783) (lf 69826438324303)) (node (node (lf 100615582834835) (lf 119856968712216) (lf 100615582834835) (lf 100615582834835)) (lf 450601) (lf 53332555816989) (lf 17181941980)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 8523341879) (lf 123710025212113) (lf 3490077)) (node (lf 88859811084653856798556166) (lf 15637995657) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 797232803100295312) (lf 6107586627) (lf 140203773485263)) (node (node (lf 87971199107220) (lf 126455112319016) (lf 87971199107220) (lf 87971199107220)) (lf 33539064422427) (lf 139103322218715) (lf 140754602934462)) (node (node (lf 725166411895472272) (lf 131956697071716) (lf 725166411895472272) (lf 725166411895472272)) (lf 1144019321196298398) (lf 6913024035) (lf 3309873)) (node (lf 2751782949) (lf 12175328513094859710530) (lf 16712081641) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 10403094675) (lf 12215001142) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 8120868889) (lf 1153054011731804336)) (node (node (lf 120409073901723) (lf 119858981978166) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 69825498701915) (lf 3195139)) (node (lf 8338730055520019054755) (lf 13758931139) (lf 128108474425509) (lf 3227975))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (lf 12684992683) (lf 14027448523) (lf 8389435437)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 122610379350171) (lf 8389615723)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 14967070927) (lf 3162383)) (node (lf 6641602578041397330052) (lf 15503777987) (lf 1071984270166999206) (lf 3490139))) (node (node (node (lf 1286277) (lf 12080701492) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 14027448525) (lf 132507192090855)) (node (node (lf 12282175639) (lf 128653061865496) (lf 12282175639) (lf 12282175639)) (lf 8120623129) (lf 68725718605901) (lf 2089087)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 1153045214564942032) (lf 3178789)) (node (lf 127005338443943) (lf 127557309087940) (lf 136905372803303) (lf 3457387))) (node (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (lf 1466419) (lf 6241820693) (lf 9372026984762366017742)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 94905178115550791936065562) (lf 121510733455517) (lf 141304359002353)) (node (node (lf 1335331) (lf 128658296356966) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 15772459235) (lf 3408183)) (node (lf 128104984289417) (lf 120410282221763) (lf 9150666052579048063144) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 11274616837) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 14832738501) (lf 7584178221)) (node (node (lf 12013756563) (lf 14228267092) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 52233044189211) (lf 1007667)) (node (node (lf 981886983952629915) (lf 128655075131446) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107771) (lf 69825364451407) (lf 3293443)) (node (lf 88253503491431971867082756) (lf 125907840311491) (lf 125909249589412) (lf 3244363))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 846773498580123812) (lf 13893198023) (lf 62129856929895)) (node (node (lf 117110136316053) (lf 16912621692) (lf 117110136316053) (lf 117110136316053)) (lf 104465887019174) (lf 122060556427418) (lf 8523833435)) (node (node (lf 14832345237) (lf 123159530176596) (lf 14832345237) (lf 14832345237)) (lf 851282596235411612) (lf 140202699612319) (lf 3326223)) (node (lf 1368103) (lf 13893165251) (lf 1908841) (lf 3375457))) (node (node (node (lf 918828892453732484) (lf 12483354682) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 15101206733) (lf 140203907735783)) (node (node (lf 12282224791) (lf 139648178307096) (lf 12282224791) (lf 12282224791)) (lf 3557105689) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 8191210140627843104918) (lf 126458870415456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 1153045214430625952) (lf 3227943)) (node (lf 127005875298467) (lf 127557309087880) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 14765695124) (lf 9372026984762097385646)) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (lf 103916399648939) (lf 139103322218709) (lf 141304358904033)) (node (node (lf 3422871587) (lf 139653412798566) (lf 3422871587) (lf 3422871587)) (lf 5570617411) (lf 15504007363) (lf 3440955)) (node (lf 1044931881915957384) (lf 129206509461699) (lf 7181459531) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 12214255621) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 5436465223) (lf 8389484621)) (node (node (lf 46732801122323) (lf 15033573472) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995749) (lf 52232909840411) (lf 1666398938913718322)) (node (node (lf 4093878299) (lf 139650191573046) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 123710025195727) (lf 3547567)) (node (lf 125905424130211) (lf 15369674949) (lf 13208364209916567371814) (lf 3244369))) (node (node (node (lf 237585) (lf 16912523388) (lf 237585) (lf 237585)) (lf 7449468967) (lf 16040714439) (lf 62129856897071)) (node (node (lf 7822230220957683957892) (lf 98966247473176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 1810525) (lf 8255135803)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (lf 1135011022027194524) (lf 1843297) (lf 3162395)) (node (lf 56628003266595) (lf 15637995717) (lf 66528037642343) (lf 3375461))) (node (node (node (lf 385055) (lf 14630838362) (lf 385055) (lf 385055)) (lf 97318524526761) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 88520954929301) (lf 116559507521576) (lf 88520954929301) (lf 88520954929301)) (lf 991273) (lf 68725718556701) (lf 141304358756543)) (node (node (lf 6509830173) (lf 138553498501216) (lf 6509830173) (lf 6509830173)) (lf 140200551833775) (lf 6778806339) (lf 3244331)) (node (lf 8486322021408760414342) (lf 58829174300739) (lf 132506789388457) (lf 3441009))) (node (node (node (lf 1319057) (lf 17046757502) (lf 1319057) (lf 1319057)) (lf 3959840803) (lf 14966907031) (lf 7584210993)) (node (node (lf 10404224882845128286226) (lf 126455917625396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276699) (lf 139103053717709) (lf 141303956250849)) (node (node (lf 11476967587) (lf 139653681234026) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 8634112179769926238370) (lf 3350935)) (node (lf 58827026554915) (lf 1053955576194228418) (lf 131407411962059) (lf 3473789))))) (node (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 663629) (lf 130857656139946)) (node (node (lf 3422773267) (lf 12080021521) (lf 3422773267) (lf 3422773267)) (lf 12148170915) (lf 14899789974) (lf 141303419363537)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 9298167940976408625308) (lf 1157563659344281824)) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (lf 55531042021443) (lf 6778560549) (lf 3342661))) (node (node (node (lf 1220741) (lf 14630821978) (lf 1220741) (lf 1220741)) (lf 499757) (lf 7449731147) (lf 8389533773)) (node (node (lf 99516071190675) (lf 15704342545) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 104576584816600607743361050) (lf 2097401)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 15101321375) (lf 3260685)) (node (lf 125905692598437) (lf 1468216364241534982) (lf 131407143526567) (lf 3359067))) (node (node (node (lf 1286289) (lf 11274616839) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 62128917192781) (lf 69826438324271)) (node (node (lf 10268893331) (lf 123155503644696) (lf 10268893331) (lf 10268893331)) (lf 450585) (lf 51133398294605) (lf 17181941948)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (lf 8523341871) (lf 141302345490653) (lf 3522845)) (node (lf 96218610196643) (lf 15638077637) (lf 136904835916005) (lf 3457383))) (node (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (lf 1080961229026328720) (lf 6107586579) (lf 140203773485231)) (node (node (lf 84122707067016) (lf 128654135607336) (lf 84122707067016) (lf 84122707067016)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 1153061708313116862)) (node (node (lf 1008894837821505680) (lf 136354743648356) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1144019321196232862) (lf 7181459523) (lf 3277107)) (node (lf 3288670247) (lf 113813212455107) (lf 136905372803241) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 14832738507) (lf 7584178277)) (node (node (lf 12013707411) (lf 12482723857) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 8120967193) (lf 1085498367650955440)) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 53332690034719) (lf 3219847)) (node (lf 1351717) (lf 14295802051) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 581639) (lf 15435874309) (lf 581639) (lf 581639)) (lf 11879686309) (lf 14027448519) (lf 13429734147099646853164)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579116744491030) (lf 121510733373595) (lf 8389615707)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 17114587355) (lf 3211535)) (node (lf 8412490009117514285188) (lf 1695943) (lf 1044962122311188646) (lf 3277149))) (node (node (node (lf 1417373) (lf 12214255623) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 15101206735) (lf 140203907735787)) (node (node (lf 100615985488019) (lf 131951596797976) (lf 100615985488019) (lf 100615985488019)) (lf 434217) (lf 68725718605853) (lf 1720444884832075870)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 1013431976714698912) (lf 3227941)) (node (lf 127005875314855) (lf 114362498449544) (lf 16175145191) (lf 3539307))) (node (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 12544200348022960848916) (lf 9372026984762366017710)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124557991190806554) (lf 139103053766861) (lf 141304359002337)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 15369789635) (lf 3424567)) (node (lf 792726454291169416) (lf 129206375243971) (lf 1925227) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 11275378728) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 990906280989769924) (lf 8389484645)) (node (node (lf 801725406134829203) (lf 14630469649) (lf 801725406134829203) (lf 801725406134829203)) (lf 1482805) (lf 51133398278219) (lf 811091)) (node (node (lf 981886983818403986) (lf 131953610063926) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 69825364451359) (lf 3326211)) (node (lf 88255274378863047984037892) (lf 125908377182403) (lf 127558718357668) (lf 3342667))) (node (node (node (lf 1630343) (lf 16643981317) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 14966972619) (lf 69826572574827)) (node (node (lf 117110136348821) (lf 17046683665) (lf 117110136348821) (lf 117110136348821)) (lf 104465887019158) (lf 999920078253801626) (lf 8523833403)) (node (node (lf 14832607389) (lf 125358553464916) (lf 14832607389) (lf 14832607389)) (lf 1135011022429913260) (lf 17114587343) (lf 3178773)) (node (lf 56627600613411) (lf 15503777987) (lf 62129454243941) (lf 3408225))) (node (node (node (lf 253969) (lf 14227767303) (lf 253969) (lf 253969)) (lf 7583703087) (lf 16174948557) (lf 132507192058063)) (node (node (lf 6715326495144419672198) (lf 98967321215016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8120606761) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 128657893703776) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 1859683) (lf 3309863)) (node (lf 127005875364007) (lf 127557309071496) (lf 15638257833) (lf 3285391))) (node (node (node (lf 401425) (lf 16912449543) (lf 401425) (lf 401425)) (lf 3959873587) (lf 14295793812) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 123709890928797) (lf 141304224751857)) (node (node (lf 6644129827) (lf 131957099724906) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 15504007331) (lf 3473723)) (node (lf 1044931881915941000) (lf 129207314800843) (lf 7181459499) (lf 3391869)))) (node (node (node (node (lf 172037) (lf 12214902838) (lf 172037) (lf 172037)) (lf 3288703019) (lf 6376005711) (lf 8389484589)) (node (node (lf 46731190542357) (lf 15301640209) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 50033349713947) (lf 1859763)) (node (node (lf 6241361947) (lf 116560715481146) (lf 6241361947) (lf 6241361947)) (lf 8389107765) (lf 140202833862875) (lf 3383707)) (node (lf 99517413499043) (lf 125908377247941) (lf 13208337187768711561254) (lf 3342673))) (node (node (node (lf 368657) (lf 17046741118) (lf 368657) (lf 368657)) (lf 7449600047) (lf 16040845519) (lf 69826572574799)) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 450613) (lf 53332555817045) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 136353669906516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 6510338129) (lf 3195163)) (node (lf 56628540137507) (lf 13356277897) (lf 62129454243881) (lf 3424613))) (node (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 6107603027) (lf 140203773485287)) (node (node (lf 84122774184073) (lf 119858042454056) (lf 84122774184073) (lf 84122774184073)) (lf 991257) (lf 105180088500219139439820828) (lf 140203773386943)) (node (node (lf 6509830169) (lf 139653010145376) (lf 6509830169) (lf 6509830169)) (lf 140200551833759) (lf 6778806307) (lf 3309867)) (node (lf 8486322024707362447494) (lf 58829979639883) (lf 16712016101) (lf 3457393))) (node (node (node (lf 1450129) (lf 10200743953) (lf 1450129) (lf 1450129)) (lf 3959840787) (lf 1818822) (lf 7584161841)) (node (node (lf 10404368998033204142098) (lf 128654940913716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 139103053717661) (lf 1157564759124410608)) (node (node (lf 12013838499) (lf 136355548954736) (lf 12013838499) (lf 12013838499)) (lf 15235342531) (lf 1876069) (lf 3375425)) (node (lf 58827831894059) (lf 1053962173398221003) (lf 131407411962027) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 761933) (lf 130857655943338)) (node (node (lf 5570256915) (lf 12080783412) (lf 5570256915) (lf 5570256915)) (lf 12148170899) (lf 8120967253) (lf 141303419314353)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 1826911) (lf 3162371)) (node (node (lf 12013887651) (lf 139654889193596) (lf 12013887651) (lf 12013887651)) (lf 55531042086981) (lf 13134550210374361710628) (lf 3162439))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 6375989319) (lf 8389533741)) (node (node (lf 117108257235091) (lf 15704662122) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 104576584825607806998102042) (lf 2040040)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 140202833862863) (lf 3293453)) (node (lf 125906229469349) (lf 13893165251) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 1417361) (lf 11275395112) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 125354526933016) (lf 100615985504407) (lf 100615985504407)) (lf 991287) (lf 68725718605909) (lf 16980345020)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 141302345490641) (lf 3522847)) (node (lf 100616656707747) (lf 14027366537) (lf 15638257893) (lf 3391851))) (node (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (lf 1080961229026295952) (lf 1744981) (lf 140203773452495)) (node (node (lf 87971199107208) (lf 131952670539816) (lf 87971199107208) (lf 87971199107208)) (lf 94905178124558541550665754) (lf 121510733455565) (lf 140203706269886)) (node (node (lf 1008894837821472912) (lf 138553766936676) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1144019320927797406) (lf 7181459491) (lf 3391797)) (node (lf 3288670245) (lf 120410416455883) (lf 16175145129) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 14027432133) (lf 8389533803)) (node (node (lf 10403111059) (lf 12483436602) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 189124053729304) (lf 1153054011731607728)) (node (node (lf 837756402579759250) (lf 125356540198966) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 69825498701903) (lf 3227907)) (node (lf 55528894275619) (lf 15369543875) (lf 127558718603460) (lf 3162443))) (node (node (node (lf 1122439) (lf 15436128358) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 14966989007) (lf 13429788193593710182444)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841239) (lf 122610245001371) (lf 8389615675)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 14967070879) (lf 3244303)) (node (lf 8412526037914533249156) (lf 15503843527) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 1679517) (lf 12214919222) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 16174948559) (lf 132507192090831)) (node (node (lf 10671546515) (lf 136349643374616) (lf 10671546515) (lf 10671546515)) (lf 434201) (lf 53332555767885) (lf 1720444884832075838)) (node (node (lf 14966579351) (lf 139652607492186) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 1153045214564941984) (lf 3309861)) (node (lf 100617059360931) (lf 1044949476048404616) (lf 132506789404841) (lf 3178861))) (node (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 50029859676187) (lf 100067638165556) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559979) (lf 139103053766813) (lf 141304358969585)) (node (node (lf 6644080675) (lf 136354877866086) (lf 6644080675) (lf 6644080675)) (lf 5033730115) (lf 15369789603) (lf 3359035)) (node (lf 1044931881915957412) (lf 129207314784459) (lf 7449960523) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 12080021509) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 1695823) (lf 7181475917)) (node (node (lf 1220629) (lf 14630920282) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 51133398278171) (lf 811059)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 12913153249393756454942) (lf 3350935)) (node (lf 95119098552483) (lf 14295867589) (lf 1892455) (lf 3178833))) (node (node (node (lf 11342651529) (lf 16644087928) (lf 11342651529) (lf 11342651529)) (lf 3154468903) (lf 16040714443) (lf 69826572574823)) (node (node (lf 6641530511650192507012) (lf 17046839422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 100617260679318) (lf 120960977551514) (lf 8255266907)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 1135011022429913244) (lf 17114587295) (lf 3227925)) (node (lf 56628003282983) (lf 15503843527) (lf 66527500755045) (lf 3490145))) (node (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (lf 7583703081) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 8120606745) (lf 68725987057693) (lf 141304358887647)) (node (node (lf 6509830175) (lf 131956428636256) (lf 6509830175) (lf 6509830175)) (lf 140200551866543) (lf 6913040483) (lf 3162411)) (node (lf 6715398561535624495238) (lf 1663051) (lf 136905372803301) (lf 3375473))) (node (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 3691405347) (lf 120960574849172) (lf 1974385)) (node (node (lf 50031738740763) (lf 123157382692916) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 87650737709102135901454371) (lf 136355146301546) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 15772442819) (lf 3506491)) (node (lf 1400875) (lf 129207314768067) (lf 7181262891) (lf 3416479)))) (node (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (lf 3020251173) (lf 7449747535) (lf 8389533797)) (node (node (lf 46732801155093) (lf 15302008932) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 104576584825608357357961290) (lf 1851570)) (node (node (lf 6241361941) (lf 119859250413626) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 123710025195679) (lf 3178765)) (node (lf 125905692565667) (lf 8412670172895966150788) (lf 13208364209366475784230) (lf 3375445))) (node (node (node (lf 630801) (lf 139271) (lf 630801) (lf 630801)) (lf 11879702699) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (lf 3691421737) (lf 53332555817037) (lf 1711436586065559612)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 4228341815) (lf 6510338081) (lf 3244315)) (node (lf 56628540203047) (lf 15638077639) (lf 66528037642341) (lf 3359079))) (node (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 5704933443) (lf 131407411994831)) (node (node (lf 720660063086346376) (lf 123156577386536) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120508441) (lf 123709890978005) (lf 140754603065566)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (lf 860289795624386718) (lf 7181492323) (lf 3178801)) (node (lf 8486322024707295297670) (lf 58829979607107) (lf 136904835899561) (lf 3482023))) (node (node (node (lf 1712273) (lf 10201735192) (lf 1712273) (lf 1712273)) (lf 92484965266054652776169490) (lf 1818774) (lf 13577312605488242360368)) (node (node (lf 102815008792731) (lf 131953475846196) (lf 102815008792731) (lf 102815008792731)) (lf 102816351084699) (lf 8265136760400524181660) (lf 1157564759124410592)) (node (node (lf 15235063971) (lf 138554572243056) (lf 15235063971) (lf 15235063971)) (lf 15235375299) (lf 6778806309) (lf 3522881)) (node (lf 58827831861283) (lf 1053962173398212802) (lf 131407411765419) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p2465810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a63578a28940301fc03c8a009623187c4554b0f8ce6180a586c28306052c2e05980e88e331c64584cad9115d2bee53b86be8e332bec38c86a70d4a1514583c5e30e012c1630788a6960722ac580c61f113d2bfe03d807915ad1c6638c806500c213a4279853895f7011402485230a5a140444d8af7115e2bec38c807f00f601e407380e908f611bc1e64afd8c66157c2cc4afb891a21fa4f3c57913cd2bde37486a495e70a241804aeb815a0a9a56cc07b00f20b1c16e8ad911152b6e16d888295a301fc03e868e8e33012402287190a4614b427f471995a2224c56d889b0e3222ac5798aea95eb17f41844af3890e178c4574aeb80fe01f434886f515e52b0e03f807d0d191c66024804515b613fc254889b11262bac4458af3116e19dc283807f00f201940318049101e2bbc45186730c6e2b0c4538af5113e16d42ab8af7073e0f341d0847b0b321f0c38c88070d9a1b4c35a833d111e2be614482b495ef018c02380190aee182c34f8289042d2b0e35385dd15852af63588abc95eb018c023856b0c121a7c144828b042d2bae45b88930a0e2bac24388af116e1ac44538677112601ec03c806500c62bbc339848910fe2bd423d80e695eb01fc03c8049101e0f341e985dd13360e7a575caeb15e7121c4574aeb95d62bc64518aef80fe01e41d885d107a52bae31b86cd100e1c643e18487115e2bac3534aed891221fa575c5b30bba17a444f88830aae2ba60dc859a95b7151456d8ae78d4a22ba3b6c7ed0ed92b964038ae38fda1f0a570c603114d2b7e2b8860295b7224c56d8add858e222a56dc07b00f2122c56cc87f15af032c0734ad5891621fa569c045101e032c06880b895a3012402285050a32140a567c047101e05f40d54acd802a005c2bd49e19082203c2b989e095970a04564c5690d3d2b1e03d807905ba039c43f4ac586161afa561c60d113d2b060c381890d3d2afe3188598957b18d43664abb83a616c255cc1d30b592ade1fd84b8956b1bac362477f8dd61b0a38dc71b0efd2ace3208598956319042cd4aaf86160a82556c4e90d8529e6318868c8e171fc4385472d8e5a017a4d0c5f908060f82390c6b10c8229e238fc71f00851c264d087208e0f1c243834aab863a1afa0fcc1f903fe128424f80f501f20f7c1ec89b28f1f1fbc3c7433786ee102c1cf4335866e013419a4aa98aae15644b7864b12ed2a9e35486bf0fe61c7440089a8954b024406a4aa3839a07ca550c40f0b1d2a7e4f583f8950b0edc5424a9d80320ed42d485ad0cae075a54dc413073d2a6625c84b1090a023c277810e937f13bc4df4a97875e16a254ac5cd0b552a4e3598a749523066c547c56f0b212a360e281f09517071c15b4a898a422a1e1d68482950b19542d44a83877611d2540c3950b1d29fe118805294fb039423a83bd090129ee01b80e494f30d0c3674a7794121fca53ac3430da128164168a051051283e0d38a0e94e70cbc3624a718ad61a7a537c1a70bb6107e2b58590883b107420f4a6d87620f4a399c4f30d851c5e02f87170e6529ae18b82e694d31a743024a67821a12e2532c3290d8d298e086830894c314b423f4a5f82a2092c1b24a5d873a164a502c021003e281252dc63714b3155c2cc4a578aae167252ac5570c6e16d42cd4a53839a16aa528c28906aa0c0a527c3ad0901293629a86670dbd292e1d885a894931b3450487b2948f092c039441f883e1b323b3c7f70ecd291628c847e948711642f386909483178c3514a3f8762120a51ec6410b3d28ee1cb84708e771fbc39d4a398bd21a9a51bc15106cd28d636884290d9d1cf63f8873c94670ca41814a31834e17842c84a2f8df21b0a516c39d00a528ae14082b494530c4c35f4a278dda1b0a512c52b07ea12e2511c519096528861c88470943f0ed42424a1d8fee1fd250dc5070da12866291847e942f0ca43624a15834e1642509c3f70971284626f84b2941f176c2c84a0d8dee1a92505c39b0b2928264018800940f14b42424a058aae161a501c28d0516006a3a9c7eb0ea51dbe38e876e94030e6c1ea49ff876216b23c5c7eb0f1527f62af869a93f715a44c749f985020ada4fbc6fb0d4527d61d8848093e7200c3df49f18826014a4f7c6f10d4927b63128627008527ae20686c293cb10ec4f249e98cd210ec03949e7842a182a4f2c24f00e5278e37786de93c315d400d49df8ab217e24eec2f50965276e16888f693b3081418249d7887611f24eac56f0d3d274e32c86eb0dbd1f163ef87c493a318344a849cf85fa12e24e6c3590a6e1b9a4e5c30302a212ca4e4c10d0965271e163890c938b0e8423e49c38ae21a7a4e0c5e90d4526fe2768052937b0a3c148801a8e5b1cb4386c0430e1a1c824ddc6330b3526e630689548e0f1c1c00349b78aee0fdc30449b58aee15e400d49b3800e010c38387ef0e3d26c619586c6935f0fd44d6c531096126ae34e899693530d2436749a7876211f21d3c3a707e20e024d2c1bd037e268e003805f0e161fc439649a18e1a267e396805e933b187c4ab499b86f20ddc3014999819612024cbc1cd0b5926561ca8592932702b423a499183420a1c14e801b072a11d24c7c39b0b1d2636059847493170b6c46b45bf858e0b4447745bb8b7625944b785b512f916ee2df895f0b76258a2dfc5b70b7e25b24c4c02501160494087806100a5) (ReplayFast.packedGroup 6 0x2d0e1898926968309ac34f4b3f8fc61a6a59ec14d08fd2cee3778a40948f00cc5234b378cb60d5c3704b2f804a00a423a4b2184861a2a585c2430d1d2bb61ae85370dc52b9e439807295bb05342424ac18aae15644b5472b8fde1caa4f0c37707f5262638286de8feb0d5415d47bd8dd21b7a3d0c2150c111a563f687a08b4b0fdc30145a18c1e22ca023c7ed0f79011656e88af0b4a2bdc34a85a509d2224c271889b008a2bfc5764045916e1c6434a8add115e169423e83a108fe13a403d807900c601840238045101e2104024888b06ce0d0c3fa86f511561a9c2d989890d3e15542d08b211622228c59788089313024455280e901760a0c142898900360dec25c47f595ba2b9a2d2c5a511162b043fa85a5161626f643f82c5111526d630084b88feb1c6456e88af0d2a169444588b300fe01ec0228049097614142a886fb0de222ac45b86a906860af444389b50d9e20143fb87f50c1e28a4453861f111e2c0444f49b59156018c023880f108218c431a8b111379169656e88af0d2a1c642d284df08fe11f457f80d115a621fc4078841059e221c14082a50d4e1a7c4f089b506fa162c0bf857a8b4b2b744578719008a203c024850508fe11f457f80d1166e22dc2d280b708ea0eec35345a58d2a1c6456e88af08fa0184022880f1082019402486a50502169434f810f136a0df455b4b398bae1a9a59bc6cb160f1a9458386a69407280c34f4add95ba1a5438c847f019621fc246848b1136137c4494abf87422afa59ac6810c052cce2af864115d126f64de88a6966315ac2c749bd8d3e180c30283f7030e26f2597c7c50b312cb600b808f156d2cae2b581a70b252ca635886ce96431a74407884116221b3c35a86b1111e229c4da810d09722c5e3008308962318dc31a88a30ae2229a578c093021d280e407884114052b1e144869e957f2afc30146958e3201fc03d8079008a012434a889309fe140c58b88af091621fc1638ac701d22b4c4454ad18dd6194c36f4ac385261a7a34acb090d4a2b0c279889b0d2a227c44b87190d821ba437a88b711561acc2858ad108fa0e845788b058b6a296c57286d095b72b943664ac38d2a227c38c807f00f6011402488b30a02154458886fb1611280644f88018df62c4234ac71900fe01ec02280490d2a14042a88801116e1bc458448018d2a011402485010a06225c45987190976200438c86cb00fe01ec2a886fd0bb22802536c2810d3d200603f807b0aa21bec45586ad1586223c58288ab0d5a1fcc401880115b60d0c5364adb9156222c144860f14e2229a561c34114521fcc401880114db1b3c31b88a31323171435347c38bba280234ac9910d2a22ac2ec8ac28d2b1f0c3608a6d115e225c38c84bb164222dc359869509e6224c22e8ad11652178456d4b2980fe01ec03c83d307aa0ec41c188a30c6e122c43f86cf100e1fb43d0846d012e03a234acb21116e264444b8045009212ec44d84ff140216cc2e3869511452c8638c807f00f601e4022880f1082012459084ff07360f341cd83a908fe11d4044801b0ade2754593c17d0b252b4619e8061008a0d0c1a0888b111e0a241818111011e11fa3e1c991112e1c6403f807b008a012425d855109fe2b444558a010b661f0c2e388a28f8701fc03d855111361b7c45b86958c6e01fc03c86b30a161b3440388050fda1fdc3e187a707360f341d085990aaa1a542af849f114e2c961eb860294db177453647dd8fbe1f7258bc6f70aa129b602280490d461bdc50084fe937b26f410b4991962e264403180650ad615a4337499180fe01e44c888a30b8e29b24c8cb170e3201fc03d8063008a019402485970ce6264427f8b218dda1542567c2870d3d2646407884107361a7c2c78593132217845674b178e3201fc03d804500922c5c2b58b2109fe2c8e2ec898e96431be42a84b1780fe01f40228049162e15a42e1858f0d221be41cd84fe962f01fc03e806300ca19d43758b16963f0d04367472f8e5e017a58ec5690b86163a58bc5d90d211ede3dc87b6960b183c55588a7110e2c062b589e385061a7a2d2c5a506aa222c4f1869f05062b0615e888693c716941aa888b0db21c6456089e30e392b0645988ab16022c123dfc017021a2ada2d2c719009201142d287bf0dd21bbc37888b311561b9c2808b050e3221044078b1715820c0258bc841101e17f434f8ac1963226f23dfc5a50e3222bc3df8ac10c9a1b9a560cac1163a0c02560c063008e2b0410c47bf8b4a1c640318061008e01143738b1f06020c0c3df8111002a2c5c34f47bf821a1efc34f4b1f915e2c76144828311160b044434b1b871a0e0258cc3f709720bfc4db45a5808e011436085a505060cea2d2c6c1008e011419d86c10b4a1bcc38c86e7116622ac03280630d3e2c64453866f0c1a15a444f4b19960222aa2d2c6c10e32019402480450a02169437786e70d3e1efc00b810d09720c242ff83fa8f7f01940318841101e27844da866e8b4b1694445871d858e22ba2d2c6c111660c2c38c84bb0dce1a7c31885a5115e1c1434086530c9a229c35586bf0fe61c743df88a30aaa01f403c806310820acc0d981850b3607642db81f5034e227a2d2c06500c6210440786ef14560acc2d2866f0bfa26d40478308962f17f410c4b0b80f601e45854b158d3a180a580c56b16012c4e35783170d7d)) (q (ReplayFast.packedGroup 6 0xca608c48d11a1303e20185f8981b15ac2c94c0b8ad2170c2c84c098c1a25f2603c2cd11d5301621a89e09807192c2d44c01859a237a5ffc48713092ff62438930899f134c267870c97f70a3434f4bf98912230a5fbc45f08c21c1a5facbf511aa1a9416d890088cb11943874bf5859a1a945f9cbcb11d12fc630688e697df032c4fa48a1914221943964bed8c1a26025f5c0cb08fd2fa60db81b513452f9e2b58b2297cb032c15a47a98ee61ea40fc82e497c704d427f4be18bba1a8a5efc55f0c822f763bc88050d992f6e2e3858e97b30e541c04bd78d3a0ad244bc0f913651dee44b8013001e00443bd4bd58712001c3c24bd38c1a25fa5e8c28b03b12f3e52d8bcd8ef220125e5c2db05a223525e4cbc905920b544774bc991aa0b0446b4bc78d6a1acc48f4bc58d6a29f25e1c2070c0d2f064ac84c112952efe29a85370025111622284430e592ef63d386150f710b2e16588d705be22f2165c2cb059222e25ddc9130c2a243a5dcc95d0982253a5dbc249049a062a5dac1d10b612ece30a8976976308543024baf886a180a5d6c6af0d56249a5d5c035006212025d4c15d0a812e9e35686ab128d2ac62af8ab0974b2554260894694fb29f45d1c3410da12cfe0a5810e953b25ec30a896894fb29d4483485b90b625d430a896294b70d243684027804e0094152487b8af221de142869e90e71abc354892e90df15dc34f486b871a0f32433c5730b51218e142869f02fe0a8242fc85f11ae0b1445c485f85b20b0c45e485b8c1e187c4b04857821e12da429c61f12c9213e4a8848d118d212e2bb85790035211e23a813308e1210606882b4907b1ab4357891e904b0054143882490770a4c0188033057120de027810e906700d401985b08fe305ec3f848318ad618142c881870fe120be2da88e2904b02b440fc2a5054608c40d6480f8ba21a9a401c6a701962d2453e47f787ee0e023f8c22903551fbe2b98a9c8fdb16d452d401b9066006a3f5c8230fd91fa640e87ea8fcf20ec3f447e5904e1f9a3f0c8370fc91f5641e87e08f7320c43ea47af90321ee23d5c82f0f5d1e9e41587aa8f4b20543d347a3903e1e923bdc8250f4501ce407877a805f008c0174039804600e2009c01300e500460088072801f003c039401b90de006a3f6c85700351fae427801a8fd321dc00d47e790be006a3f2c87300351f8643d801a8fab21ac00d47b99096006a3d7c86700351eae431801a8f4f211c00d47a590a6006a3d1c85b00351dee420801a80d301a400d406780ce006a01ac035003500ce019801a805f00bc00d406b80d6006a018c0310035010e3bd8042800f1dec003405f8f5e017a389c7af0e251c563ea87148e231f54388470f8fd61c3a3c8c7eb0f451d363f5874c8e6f1fac39b47818fe21e423acc7f10eb11d5e3f787568e871fb43a147798fee2cfa3b8c7f70f4d1d963fb87708e63200c398474990061e920bbc78102ed04f63c0813c82431e0409047478f021de2392c7b90e491d163dc87aa8d371fa434d47438fca1a6a398c7e10d351ca63f3869a84ff1d9413f41778e9205da09ec747027904863a281208e4b1d0c090405f8e62017a021c72900851c8e39180428e2b1c9402140078e2a001a389c713000d1c4638880068e1f1c3c00341f98d7207e254ec0131539269601589a4947b157c51e4b5185162d42519c283146527a601a89e884b301d412c40a3803a028a4d4c6b51351064e00f8192832b007c0ca41c38056070a0e0c02b03810e9601683a4871300841c4444780ee111a224c07708912a6e2ee86a6805300a454d4aa580622a9222dc07f08b502de01280b68173009405c40bb804a02ea131c07d04c5099e03e826684d301f4134416380f6058a0b3c07b02cd00e6017803882d301ec0b449e5806a279206ac03101a9077601981dc83af00cc0eb40bd804a02f2132c07d04c906c601381b082cb01ec0b241db8066076a0efc03303bd076601981d8873f00a41cf41ad804e06b20d7c027035d06ae01381aa93c3102c4f0433780520cda5d0c1350a0a2e7e028833a973b0fd42584b9b87ea18224fec52b09611f8e3fb87e313f92e661fa860288631a2c2188690972f0fd42b8865f0c052e5601b83d297270fd421f47df875a11f23e5c7df0f952d8e5b1893a972300dc07447698fda1da23e3c7f70f8d2e3e2d986a68e57052c181463d841a0c021a7c63d0c7e0d3a384c72b00bd0d3e354834f17161c225c6c5230dc52e2e26b83230d7d0d3e1a789ed8a221b42384c70913d91c9e02187af0e4d2e26260893096af2d5c49a4b878726163a5c2c5df0d4d2e0e307893e8e171c2c0034a6994d20c025c0c2130601037e01b80de96ff060c0c0830096fb08a41804b7b8c2a24e25bcc5d50d4d2dde0de85630b352dd61cc859496e719043664b71842a0c025b7c28306012db61c7858e96d70ea423e4b698a5a1b9a5b2cb6512752d9e306893896cb187c49f4b638c1e24e25b0c93b16b224fa5afc3b308f92d76227868c96b70e642c747878fde1e1a5acc61f12692d5e30f893a96ab07341594b5384ea0d241734b5183a60aea1b1c14d02a211fa1b0c36300da0d8255cc57515712d3e27e84fb00a513e627b84f900a52d36027805106652d260658b4901ce2d2e1e18480969304ac0b2814508fd2d1e0a88364968b0a9415081310171) (ReplayFast.packedGroup 6 0x208c004800b001a15743f386a50dee1224413455d801a002c00486a70bba178c415455b8c56156c2ae89b2995f03a4072814102c932b6306801a9957187c00d4ca9870e0e144d9482b8036187c4154ca78e621fca652c435096d328e0a28164994302cc1514c9f8bc60f5264ec32f0662014a4f8c6c50d860cbc19889f094ff1b143618591026a29fa64dc30304560c2264cc13f0a99325e11b8171040132561aa83009927226c008800f0fc9320e2ae82710e85300e2b88c0298ff1574138877898cf14d433386e698c7051c06a4a2d88e611d409a8a2c98b7178462ac03707a126ee2af89ba989f00440098030989717645054c458c9616aa620c22d0b212f6e37d8a4090631174250476b8df21cca31fc6f917d105d60f38bdb059a239c1a086b502ea18fc47488311026220418b826f100e20143b48a1d0eca2c4c31382e505ce131c26c84db0c3e183c38a872711c21dac472463f988a05d435a86d1100a287458984c711ba2f2416b8493899622e20bac8451026220435a853b0c7e23a40ba8493100a20c636786310c6a18dc472883111c52fce16780a2843f05b410f8202906315c430f883111c105d64098881062e1ad413786d1100e20143b48a1d0eca2c4c31382e505ce0474312861f18921c5439384970e721d3c3a18175032a0a6406c8bf28c7f204c44086b50a7618fc62286d08c7f0c5c1378807100a1da450e87651626189c17282e70c4a187c08e87150e4e312439c874f092e1d0c0ba819505320b5c5f944cb8a322faa0b7c16f0329124e18b86b504de28743b28b130c4e124c1738625023a3122249c5150a260c5c35a826f1626189c24984cb099a0b9c3868747133e203431f4c2b8c1e25da5f9c0f901ea028a5edc1e717e60b3450688ea8e33137c23940778a4a1484609407580ee01d433f463f8d6a0d2c31f86ce8aa72f6c03d807f0e32154a600c4f308e52fd62ac873097d3138c3614bdb80f601fc2a84b8f888e010c3ce488784de0c5461548178ad22f6a401c56918c5135e2798c2e89ab138c363436d89be30ba0f3cc01120a235447b836d18820d0435a81e705b222ec62a8c5683cf201450e8a2909a223cc26a84bb0d6a0c4c26b880d0e36201c5718047110a205c61788f908e218ac1c1870d03ce203c47d85b90aae312c0f1859a83cf0d044428849101e23ec32386491896267c0ab81e706d1135e26b831b0d7d11161458c6686db300448286b517ea240c62086f511fe0d041b6850708fa0e841d888fb0c6e1b3c4038ae30fda2a6c47c436d91aa0b0c47788f70682095c35a86d1101a1c6c16c88bb10121f744028765100e2b8c02388851092205c4078a9b171e23ec47c8637036a2c142ab862114aa19fc0f1862318960db440188f3088a055c1b483110e3e2fdc383827d0e85111622181b7088a2fa418880f104fa0b9a401c887100506d62b181b50b3531066008c5a93f7171c4fd4c398c3e25a2600c1c318452e2e306897a902b13a423941c3838630023b5c7410eba15ac647818d0532026c23480fd0e86016c343c17518710d3e30f895083871ad463f82cd0386236c2688b130fe628241a0868683870b3463f86bd17e61ad45fa82e10682313c0e188e7066a0d3c343cc830da10d3e46e881511060c5c35a826f100e20143b48a1d0eca0b3c58982e705ca22e425d80eb03ee11cc23886a7012e02c43438299031a08cc029840b096d070e35a8c4f108a204c440826f17161b4451a86cf0a0e144431f86350c6e11f423f872f11ca238c1da80bf0ea615c434f80910f4a05ac14581c311ae0ab41a78a1d0ed52e2e4098881062e09bc40388050ed228743b28b1317160b9c172831909761354307861f0e461c54393874d0e821d7462080fd000202040ca82989883016c101847302da3102648c61f11c1323e2ee8590991b178c3534c8b8c3e231a644c4c11625321e30f895e906317144184c858c3e18dc4af4c7f97e62fd416688eb18fe320e28382cf11722fac15e88d698ff1bd447386b506820b3c45c82bd18fe235a640c0e501ce04ac0b24c7f81962fbc54d848111c623841d08b0498fb1e241d24c7b967e12da635cc6b096131e61da87e098db130c6364c778c1a25da63ac4390a7131ce1458c718af21a7a637c28b13a931b607a84a098d7052c25b4c6983aa16c2633c1cf05653196092808b016d318e2e38a4a97471ad45d14c61890e252a62fc48717d6233a18cc31904420b9262ec48d1175316e48082db11a931662ec859098af0b0c4774c5598761b42629c887001e004c00887ae906320c434f4b8989a22e22628c12f01d1313e260850b162629dc3684c4d926e18dc49d483f87c61e54021883f000d312e2ab85b90b0d312626e87150f59311e00887a4988b2f2416b8c3b1171310e00887e09883025c14c4c3f8c8225ba61ec0cb056a120415c828b051a11c41ba80329877141c5f54c398bea080a61bc39b08e930d606580e4986711cc49e4c318ae21ec2617c39b08e130b61ca84709857028414c47b18b9a292a28bc7170f62145a614c48911a1309e22f84610e1530960c0821698470b344764c21867e246a60fc28b051a1f525f9c2cd17e530760e983b71825306e18580eb05cd30664678aff97d6245a43fc88b15fe21fa60bc9630c6a25822b2c45f0aca1d0a60ac57904161812609c013001e))) (q (q (ReplayFast.packedGroup 6 0x974347421d843a09626a7c08501f535363bc8d4b900a1b526a4c61f1205351e53b8ba29a8b185447e4d43881a0fea6a0c9230322236269fc2bd059a235a69ec14d06bd34ee25c84b10252043a69cc04d0a0934de494861f124534d6047810e9a6701143718c9f0dbd313e022800f189d34c649b8c5f98be254a697c5b511cd2e265c48933098e250a696c20f060134ae215840908b534a619b84b9096204a420985049a4f032423f4a7b83920aca0b3c16502ce04ac53d4d2582620cea691c2470c09346e1ad8d1a9a4314d468fc6630dbd346e33286e09a2f01140088013001e1f9a1e8c3d107a6103c1cf4ceb848607ca64fc14d13c932561268ad498db034c23f4ad5808a2b52631cb0912cd317e24488c882eb1b2c0ba41c3852a070a1f2c57707c9210614688408cdb011409280528cd719ac038866c82eb0a540ba43198d5e0c625efc48918bd22863588bde87cb0f9468b482d905a22825e2c2e11789309635d8c6c975f10f45d74ab38abe2aca5dac5751769296e35a8a5a96a71ad45a947a18af21e82609c65d19cd30261448c948d0f08843434bd98ada2f625e9c24518492f460bd8cea964b023c631442d87a210b41ea4b0997a625e254bca9715b127a6022866713d2291c2d64aef981225da56cc045001e004c0088832948f01145234ad58022304a0d5c1ab0b252b4e00a81a116892a56147869e95270a241aa82b294070a04500c0cb056d26f61408b45114e005468a48b781660a92459c28914e122be0bd81ac913702cc1534893838e0aca445c0b31721220e00a8179168921fe3298a9480f7005c05b407395ca1b4a024cafb0d9d011603d80450556012444d807310fe12244498471071a280a3e1c5570b351dee14082b28e3b05e40d6407b911601ec16188828aa7142c549407f8bca1a9a03dc88b14721c72024c0491126154c56c88af161222cc3e18a0080f3085c032c6730c09018e190806189b61afa024cad5116e2c2445986a9009201fc03d806300c2019402289bd0a9a1dec263845d0a0e119c03f807b00f203a4073809715a611ec4458a75100e0f3434a838308d92b8615a8bd105712b5603f807b008a148c2a648ab964a127a44fc9f906cd20060d082a680932c24459807300fe01ec03c806300ca01240228ad5115e154c2a686f10df614644558801113e2bbc2ee867307aa0e3c1fc860f15c1200658488b31002154a584c5530dee2c22581c3f70961265e2e48996937b01fc03d85190a99229e1528089168901ce0398b08911f043418345a18f321122039c073111e22aa03ec089090101ce02289bd112611c42d0807f00fa018c03286ef00e6227c2b4856b0b122c0a039c045137a224c23883790bc6168437d86ef0dea22cc239807f00fa018403286150d1a229c2fd857900e6022c04484b7162314e423f49bd80fe01e402484671536228c4478c9f1155228e1bc839e911f2a6c44f85a1008a018c03080650c3e183445988a70dee1ba42b885790aee226c45b88a300e62c444de87ed0f8a2024025888f1a36141c28589c90ef5346e2bc857700e61a74031806100ca1b3436986b3067a1dec0868b17096d26f61d0848101a203144de4b038cea1a32520c10d096d168602286a3148215ac2eb88a711561b0c2d04a41808a346c5208b029a3b2b943674d1b8d8622ca13fc71104fd346605984729a2f0e4c301843b07012dbe1948b6e9a2b0adc66282b49a27005c05c4d1185060a84687c325064e014a686c28f05221fa2685c3570cca1b9a18dc6bf0c4a0c6c38f4d098e8a202a683c56f0b25119623184649a0b0a0c6504d038d8613e4680c32b0d8933fe0fe85f899fb11642a54cfb839616aa67cc9130c1e245267bc88b0022003c00987e899eb15b42b787e899e70a141438baa994b010c3e9862c98af329425949f198ae2352004c00913e132760048c9c80ef002403b4c4f8012313a53fc00914fd28b60048a2c987b002461e4c1d80123072609c009182501a6004806880cf00240334031801200c241dc009107501ae004806a806700240194035801200d2419c00910652d3e0048b4e89f3002427c4b4580122d124dfc009137d014e004805299e304d4094830499df102c1fc4265845e0992676c127021d2eae0048baa99d708a410b4ce982520442673c5710b61008e06982b48013008c0044ce58bca27da671c5710cc21572670c65d0dc1337e37586e08243056404e812099bb034c15d4cdb8c822ca266cc3470e59335e37586e299ab15842b1870e99a712c4668c43d0c05333e33185310dcd333615884849997090c1324cc98dce1a043714cc782c61542662c24b03b1330e0d982ba903309e42308778804f1aac3f14009903200240134cc1898e1ab435f4cbf86ae0c0265ec4d1162532ee37a8a409973084c1844cb78e9a065265ac2130c1532ce12783669963084c1ab830897d31bdc5f44b2f84320c1a58fc63516512b163218708936717842ca482b8bb61652413c50b0d661b44250833d01d60c0a411c36f07c1207656283029023183c00d455d84261812025c6b5163d00363548aaa8017149c4e9400980160024006804b0f5e008e006800b0012008c16887e080970a04006800b0012008c3f082c7103900965fb874b0325008e006800b001215743f386a50dee208c408804b004a008c6574823965e) (ReplayFast.packedGroup 6 0x2b0419e85b30d5639bc74f85e71caa121c0f68519031a3a4c4a84e9f9c0e3a42739c97d1cb731dc4b2496191c2257c4b0890f19b62b945994c7b9cb625b2355c6ab1ce52b7616d88ec90af006400a88570b120e7c19b804f18f612c242bce7b0776215c2c685e10bba3a7c4f08ea1002205447508add00213a960f38bc912553a8e43986b512593a861278d229d3f12c40a88011148e091c0c5828505162f2474ec8e91d370b34480485780320e7c19b8e8d009e215a74cc9871d2f3a5c4b44e739ce6261a74bc61f13013a5624389509d27141c2c387bb14121b44723ce4712813a462f5868f1d1f146437f4e8d82a2052425a4857802a215a745c35d06b60042744c4731d0f04940874a6b84de29aa742c8e3059a23ea5c1c939170624ea741c9770c1e260a05dc0e501ce04ac05d4e81859e240273fc55f0b3539f64c188eb0592246273dc52b1cf30eec23e4e779822256a73acac10b0e185447e819111c939ce35486b112f139c65e58e6f92ee259430a8982987f30fc4bb4e6d9c922502735ca9d130d39a61318e678dfe1a3a732c1b915b5398e4758919057e240a730c98112da2b6c4ba41dd83ba062a72fc96112be39763588ada9cb718344b54ac1958225842af895e8d571aa4355897a985730ac4be4e598aea1a7a72bc7030d85395649a89390c1a24ea6aacd5511fd394e3d08e5190b6318a6abc8ff1aae23f2727c9651c9b25f430f89829c97183c68b4cab99561e9a724c48712b9391e243851912b9315e62b89e1096d39163278651189d390e3478689047e089c2ed82629c83082c3044e3f8cba1b9a71ec69f050a0a1c01a4e3b8d3a0a9271cc1a70b92164271bc98d016611cc2098b4f193a38d60d182a89c6703246274e318c1a2452717c9150c3e2462716c5690b9216aa44bc0f5112d044e09381129c570cdc1e74e278a6e389a5ddcbbb123138a606280949c4f14d456a4e25851a0a2c5d54e2382960a24184872b045608626f2c9270c1e24a20eac5370a6a388c0ea8de50d3a0a2c70a85b09bcb075415d8de508f62ed2711c28d001e07546b84e218516019a70fc0cb09062e3436f835d13c9387632d8cde9c370d6c1ae8012816f11d442380b69357072415c43ab8baa0eac4d54b7b96f624d270cc60f1205384e70285371c252efe00983b3177d385e1ae80cd05750ebe33383ae9c2b0ed401a4cad8f4e32b43dc4e139c0a14d40074de599ba0aec6b88de51bda38340184cdd86ba3372708cb8b1301265e2b489969c1f187c4c34e0d876a16c2705c9f51c1303446f64e039c062602703c43d02a2093c0084e039c0625ea702c0d10909380e30689689c03198432f8c4e9bff195432b8c4e9bfb1d3439145a78a6e034c2d384849bf720443dc4df9876a0edc0078034983b075460e84849bef18344af4df5989e0d6c64a86e69be7187c4b84df1850229ea6f7c053073a11c26f6c5750ae600c26f5c0b9009a06b254bc5ab03aa2a5a6f4cd8b08e5379e0d082a49bcb199c3348c4e977f2efc2424de386aa1b9a524ca490a812b163228ac49bc32cdc3708659189d377e05782a29bbb073415b4ddb890e25446eacdd51bb30b6c4704dd79512291a6eac037058e243c56b8a03019605840e48a8915a9374e24382c105ae254448784cb118d374625984b1020a0fbc029463d865618f26e7c6ed1719373616e82c71179372e16e88ca9b931ae435b891e9b8f1b1436184fb193937160b0835d018e054a56dc64115b62ac26e1c0390799084610880109b830c1c0a481109b7f1b1c6dec32d0656014a6ddc3d90e5936e6362832b169d36de37c8d029b6b1d945a94db38222014c0a4832b1b6308241804daf8c9e19440074dad9b5a15dc2bc87a49b5b180c30482490c9e311a688c0a708e501160228d109a0701146814009808a002264ec045193901de022807694ff011453f4a2d808a28b260ec045183900460228010801f01140074013808a004a5dfc045177d2d260228b48969f01145a744f9808a13e24dfc045137d00e6022803893cb01144f24053808a014a674c3070602052467449a588be11844d24dab8b9a19541d7c3af0b5d36a602284eb09ce014a6d3c0b31b4b04bc23940ed8e4603b43974d79808a35e2621c0450026310a573c0450a6214cc5734da38dc2325415d4da186862602687c0451a1d367e65082a51b3b08c46cdc135067136660228053137e0fac2584c47808a004c6234c9f808a0adc2d68c9f0b55365e21b8d958972281c2588d93825234d26c8c47f1b1f022406a472b82a21caa6c6c24d03ad362e02284f109ea014a039c63700e629526c4c4e7096d361e1a186d29b0b36144c386ad129d361635486b3129936064bf86a9130131860228c610d861b141978329169e13e448e8d811241360e30486030492085a6c0c4870d4a24aa6bfc489117d318602286c31af61aec362832f169e13e449889430d4a31826bec6030c0e15e412382169af701142768d79993a1b126bbc04516b629fa6bac43306f60fe26b9c01907e608624ffc5d513fd35c606882ba9adf066c5db4d6d85220a3c3d74d6b8cd21b9a69ac1471a69036e06d812b02c535a60a88d67829212ca6b2c20d0c09358e37f86889ac314843ef4d5f9ab623fa6aec64111f9356e6a488f89ab30c4c6604d578c1a23e26aac60f11f9354e32c86de9aa3)) (q (ReplayFast.packedGroup 6 0x198c5c94f358a5a11f25cec28317393c8e03e840f082616cc01485890b1a0eec2e385e10bb23a4c79184e500a63cd479dcea1041a18143048f3787ea19ca79ac4e313c62b1c79a8e7c9e473c8c79b8ea11e623cec1fa89cf0c113cee75084831e7305346274f37958e0cf45e48ecd930a25dc474896f12fa3b3448b4f35979230aa791c41305063c8c2828f338e060022680cd01137d3cc62548603087a19ca797c92b16262402796c69f10f60a1c0334f2b89ca014a749c52d1cf1103e73c840f0b120eec2968e929e5314ac0084f278a3214146798f229e4b24e44a08cdb126d3c8e0998135054d3c8612786de9e3f062c0344f1d923a25040ba88f29e3710f40094f199a6e24b25cdc20b002215e45cd4f17829a0524033828d01293c560088bbc9e2702540334bbd9a2e003c655440f881e01f41dd8e7902a212a42958edb189e1202207cf1300fa2ef420784e909be3ab42f18f1380fa103c2748e511cf2054403e840f09be0f142748bbd06ca1bfc585c24f16153c3e1a7895a9d8f34d425c4bbd80fa103c2748e79078a2ef275fc919058623aa5dec5310dba1b6c0a88ec71a2e004c008800f1779386e145828d00d51fae037814913c212e2207c07d08260cdc1dd80291146005c20787eb0972386c749c3610d3e0abc2404e1b8032005c36d85311c361b1464e8ac28fd701f401483c5066e0e0c3f58e7902a23afc5d68f0f18c5399e63d895e98c7141c19e85b31cce259c4bc89871306318c2ac85cd0bce25c44758adb03c63a4a733c243049e1464733885a9e1f178c7284e7b8c2a23923f5c017081e12e40a886db0dba14c47638012881f04a40a4810e80fb39ec3f585891d4201f42078f0f02a20e3c7894b9d9a1e0a9a3f5c7eb1ad201f47878b9d081e0e34789cf0317552e763f58d6900fa39ec2078351173a0eec68884731e23363c2404f0f80fa39ec2078e8d9606359e4e48c93806200d424147eb80fa39ec20783371d1a29042588b9d1ace1b7421e80130fd601ac7868c430a32121c6494f0d8bc617443394d678c0e0bf425b4b9d849e266c034407d9cf601f42c48ea1081e2e740a88ebc973b39ec03e85891d42103c58183bb1ace20dc0188482906f2e74007407d9cf620dc6b48baf00fa103c6b48ebc9e17004c0078ea7806a313c5034baf9d4e12ca03ec40f1cf620dc127899b00d20eec03e4837866e3a3476d883709622ebc21e88a300a235f241bc337106e12da76dc24f178635f273dce7b1db6162462b8f0985f61a7a766cecd1e0f2b9466d47e58fc21fac24387e49e0b272477284b09e07003c21a8a4080fb01f42394aeb850e2baa780c979123225c459988ea96c71afc2688b629dff2f2477c4eef9dde261a77ec2a91d2212da77dc9250c6e24a277cc92b130a05d4480495392ae254c4aa890d1d9a237a77ac92b120209bc1734ee7925a261c0ba89029db73b9c2078ef506ca0d8473d83bb071e3b6a77bc281114e0ada773c52d1dcd37ee6fd87e69deb01bc4f08e8c9de709bc18682e69de30dd423e4de59aaa05d46f24eef92f6183c4c04eed80e20d7a773ce7b0b12103c34f84b30962024c7724e7b9cf6103c62b810d05f63b9a775c6410da93ba60098ec09dcf1a7c1bc8baa9dcb27841bb806a9dc70a041524d419a8223c26aecd5d11f53b8648d82c112093b7e23f83b388fa313c06883b300693b761dd838d1db7120406880689db3238416c88c69daf01b47534ec784861a3c7284e7b9cf6315c0a48ea79d2211ca73dce7b066e3a9c7634ed5896e3b4e0868baa9d8f3b1c7284ed199561f9a763c40f1d8e178c19b8e8d1da212c42958013001e32b2768ced10a56003c62185e705b6311a768c33709613b3e5de87e69d9b06e44dd4ec79cf60cdc20784b7021a0bec76380689d970b44764c2bd122d2ffe5ff895c9d8f0de434f4ec3858e242273dce7b1d853b160f38927124618344944ec3866e3a3476189fd106d3b0e19b84b69d832ef468b47a78c2a1e9a41bc013001e20dc1cf4ebf8a56004a75ec52b1d77004c0078baa9d6f33b43634e7b866e12dc73d83bb1d6d3ae60938d348d731ae435a86b1124d1ae649786b912f53ade2408eb19a6a3a5609386c69cf70cdc2588e7b1ca13a460458e86975b2eb449686b912f13a2661589829cf7090c12783c50d1e17342f385e30db63a4273ac93f090e256a603cc0712052a7674a893490af013c0288338881f39ec6b4801110ae2a74744840e953b15bc2c68eaa881f215c73d840f1ad200441ab8c5705e21b1c4f084b10a0e041414783510486091c19e83831d62396475b85b3153a17947284a9d8d56398c54e86d112c2201c0238e749d6f0e5c0298eb5833a08ca758c857081e315c17886c71cf604146b4801106a20d5c1218247067a16cc7588e6f1b9a34647598b09072e014c0cb82329d67179c7384eb190ae3abe1478e5890af39ec6b4885700213ab638086a490af215c744c5791d41215e036840f002a3a2462b440f9cf6215c207856f0b1a3a7c75580110216054425a89e1042a18142e385d90ce53aae147824b1d53083c0c54e9f86ae0d64008440f90ae39ec00c833d070616cc1cf8337081e1e841e483bb09620544703801106ae0d445da8e9f0bd2178c7538b099cd6258442d8b089d3f0544008824306ae291c74f8ea78d8e0bc425b4e9f8f42) (ReplayFast.packedGroup 6 0x2eb42d9830b0bc239f45b18952993337f40c94bbd84ae23825dac275122d033656c8bb5106501e603c8b09019a2ef41e286c31d261c0c28f8c9909652ef603c8b09019a01f45de8f711ef21b1c5d7851b0e323d8c09883ef00a632741e4822f046208ac78885eb1ef636bc3028ea50d3a0ad46888ecb120134467b58d111b993dee64a81ec9ef33dc403c8b09066e3dce28c84b09ee301e458480cd07763d2c3618baf0a5a1c0a7b5c2d10f5d3c467b88bbd977a01e276ecb67126938c671889129c5f38bc4874a5b8c06092430440799cf214bc0668f6b1ee639e474980791c9d096e12d8637122a296c494425b924a296c48840798baa14ac78a83bb1e960e5c1e4807908e636a425484ab040e390430480691dba1a7404a80c51b9901e62958f151e2201e412d82070c0a0934789819703d9071610381c500d101e67888053016202ac03c4f118af23c4a03cc07900d23de41458f109ef33d946e64079802201e27a5c0291e9507160e2818a995732ac7bbc6651b5e01a27bac06d0ce63d627afc4b107ea11cc5d78f5f00da19ca710c665040e181268bc28d1c4132ae68b801119553dce7b580cd0bd63dc61dd8571172e11f44fa852f189e380430285b1040e2f4a7b5c0cd1ca13da60d182a0933b26744a846358c6a315c0a584729e9f10dc4f042cb84560a9a066c2cb0776033458486c30d8e1a047a78397102a32740988333182a3c4a7b3c343120d3d8606780949eaf0c5c1754f1389023a960448baa9b5f15e41088604819b3a4c1658f57082600a42378da913e6179c1e28daf019a3a942fd8f2d1ed93a967208067021212e40a78f6d050e0252720c5791c8103366d786ff1eb230543478067044e08b411786050d3a3c4c15380cd1d4936be37f8daf0d1e089c116825d045e1814303869d07ea0a9c7b04f578bce3d5a7aecc6b07de01b47ac84b3029e147c04a8f5d1cd13d6608081091eba014a7abc3bb1eae31ac19b84730a5e12cc0928d3509053d5e1658f571b5f19446d7864f1ed53d5e16585cd1eae0eec03e8f4b072e11cc7b183f51ece3da42bc86011eb23d840ed805304ba09427abc2cb07763d5c7b24f6f95ca012a7b6c1e7179624aa7b5cc4705b6310a7b4c6051ece08447b482071ec13da60298217015601a27b3c0b5015a014c60a87a505b61f827b2c4810d3e03442bc80309ec712c40a584b69ec3003c6238c4305aa314a7afc4b3175e19b40458f5d982a019a7adc7e1058e1fa27acc04f073e11cc058885e9eaf0a04145828d1eab1ebc3d282d50fc13d4e15a82b30062073c6274f5186922422165c2cb177b2c245de83bb16123d3c62b88150297052c7484f4f96123d2a6cfc08b10290b2e73c85190595209657286d4859739e4749807d07920eec2f38f4d05963d3c7528d190166367c41280e5050a00c27a7c2cb00520e7c19b804f096e2cfc69a808b01c93d36295852f09022104627844517553d2e1cf8337096e013c69a848085970b2c7374f4192b2233c244893c9e130b1c76588ee9a830d2448b4c8f878a152a5dec4b10c6a0cda5cdc923124e35042ac858697270d044914b2f8682249a584c4e90051299e007810e93e7137c014463589622ebc03789e0887f25dc49c848712a901f6533838f00f9103e20786370c6a25aa207c96d0c8225d203ec40f14ce27cc3f5837906ee10fc03e84130bc617a42e885b300323c245848e51158e0cac1b38f2317861a7a584c33d137e014c0828135165e2c22533c43f191e3d0403e8413087e178c20783bb073e13a46d483c50ba208345c98f3b0af22ef4303824f1e1a10f4533806a97270d5c1ac8b9317353d0621f8f41191f16242c68c8e9e8301f4209843f0bc63c6c1cf4bc385063d0221fcbc3071e10fa791c247048608ca784cf231e113c9649c848b11952cbe1a88289165d10fe2078bc313e610fa78dc4e91ca127ce1bc83770c123a844cd82fd0972054478d443f80fa0f144f98bc306ea0ddc20787eb1e4a26fc195843f137e0cac7a1c4e31e7d10fe1ab80130a6210fc36c86c49e7f1c0c3624f2593e63942791c3570a62004a4f9cbc3071a27ca784cf09097139ae48782c111f127ce5e1837906ee103c03e89f3137e39ac780c20d0c1139ae4f9840f00fa26fc27185e70b9a0f145e1837506ee0e0c1958f230b663cfc19e824704860d44119818d1cd639ee4748e6d8586245a735cac11cda25842c387bb14123c9416d8c63890e237a4f9c07d082617342078bc306ee0dd41e28f230bce0de41c185b318c634a425c84e505fa014c4db82f105fa39bc7358ac1067a2b1c79f8961048608cc0c685870f7627cc78082db1cf5318e2078bc306ee0dd41e28f2306f20e0c0a88c631d42266c327801298c70544355852b18c6004a791c35706b2004c2988659087d2f0e791839b00fa3c8c7498f430bce103c1dd84e91ca236a479f824f17862ef6254847c97372e6c5de4f43881e3d0c2c48f488fd705443f54f498d3e3d16148828f17553d0e03e840f1e463a4c2748f431e8a17ac728857119c60d9c34f8291051e019a7a2c2891e8a3d1e2c4869e9e8b0a242f5869f0ae239427a1c07d078a0eec7498f2309d2137c20786ff16163cfa7a0c28f035d3c4e34e85791e253cfe79f8367029a05442414f3f86a611f42958ebd80223af279ec52d1e6a279436f4b938a62)))) (q (q (q (ReplayFast.packedGroup 6 0x36f46b682f317863b42364cd0b05aa01f403c8b7d0d0635b43648b170d8e36b65208ed08d932e5c68582d500fa01e45be86831ada27f46d68a4115e2180c36b86c91da136b65be8d0b05aa01f403c86831ada12bc36387af86060a4476842d58bce0b5403e807916fa1a0c6b68335078a1eba6b6c7a1095e10fa3d7cd6d0d3a2c5c52087e10f5e00cc01882bb05821fa258bc69d095e2c5a6b6cf1f081636f46b68f1f095e3ca4184820d042617fc02981311eaa3d7478142d596fa01e403e8b710bce0b525b8c28f16e10b5668583bb16fa01e419a82d49adb2f0c7aa42d585aa0cdc78984729a171a0c5be8b97066a01e403e85890b1a27f475485db1ada3c7c205852d05e73c7c257843f13fa0194184820d0426014c0988ee51a163c0a032c29105e601a40324d6d9b5a14b4656caf1095e0c0c1488d6d195a1f826d6c28f042a2dfc0c542d5948231ac6d687e105aa1eba754c5d91d513ca6148828917921f8278fc4b705ee1822754c5890d062df45cb833500f201f44fe852d15e212bc754843f851e10fa685c14f01292f0e2998291021a32c4781468396fa2e5c03c807d139212c42598dd11d9e0fd4085820d1e521a0c2f38bc306020a3c7cd4bc3841a042c4e489dd04622f0c78f85791da12f0e0858d0b1e291a0e794833516fa01e46e8820d0966042c25883f5172e01f42f58f4b060229a45e1868304653d2e4e489dd04623d542bc8bb1176e0042794c07916fa374410689c900fa3ca4180828f19253ca65be807913ba29c25becb7d0bce0cd4787cbcb1d393a4e180820f1e512df603c807d1e963c3c7498b7d1ca2146472b4b7d851e2df47c2c4b10966102c08280529ebf0d0c4894f4b80f2162454a8f0f80f20cd403e8f05180a2904772c7e10f5e32b6018803305820ae43f44b9780f201f46568b9719c63b9414782150022042c1844ee5995a15c403c8e5317553b3e03c89b11ba13aa67aa8e5385221a7a6d0c2d50f4932b62e685c700f2315c0868eaf19592df61048301065639420e8c5751d52074400849f39b4224524b0c343122110fe10a8308866b01e403e8283066a10fc209846f1b52343c5be8b9c8fcb243c1a18960887f01e419a807d14ca11cc05a80ad07360e5c1418d0f00a60c04104820d1d9d0cd603c833513e600a219ac07900fa0cd45208a651dca10fc2f18e52887f3b9403c8a6500fa0cd45208f0f1e96179c3f287a11bb210fc30a898305b623aa6eccdd912c93d364bb82db11c93d2e03c807d066a3b945328a411ca7394c7684ea99d520042787c07900fa0cd47b94ee593e601e2584c7a100d62bc63018a5b0ce527ce2c68283073227c668782a0866b0a0c20583371a1e16341808b0d173a0434336820d04123b9203cc07d00f23a4c57889f316121b0c36386f50dee0cd45a683bb073e18d42f485d11ebe3d3415fc9f103ce236415f8906866b27cc5788b0900f21b1c1988c9d08160cd42f4869f1ec63c3c71d4b93972625824f9c0790bc627ca731c2c3123127ce74989f31d5a01e24f9c0790ba201e42f18af11e961c644f98f991d262bc403c85e91f3a3a647a583970e3227cc03e8f7f1ef63c547c28e631f2a34da7c2cf85088a1a747cfcea51a293e767a58719015a2bc44f983971d2639447bf8f7b10f63e6e0348f149e972bc41dd8f4a9f333d8c62b89e11f2f01bc7484f9582ea27c27c9c9131f1f0b0c4724b0f94b627f45874f8191da3de6161891a9e672384161890e9e4f0a04771869f1e1f05fc40f4de59e1e255a578c5dd00f10cd625b8c6b15e101e603c83351bca17842ec8e931e663c9c77c4f3389c613a47938f1d03ce3e02793c4e31e65379603c85c700f217646f24d479a8e28a277fc8730d7d37967498335097637944b7898512fa18dc4c18efd925629de5148a770095379674983351bca01e2766c637009537962c683bb073617846f2847d0a32079c46c82d511e137962098f271cf1323e189831d11e12d0e35f8b430c1e28a4494433580f23a4c19a86c3191e1b1a669ce250d3d307e60f869e991f0eec2ec8eb90e050cd603c85d906692cbe1408be51379254e3688b2f0c823de219accd3066a3a4c03c8f8f12a52eb66f28ee692a7178477f86fd191e171c2f0839b1f262eb42c68e790a0e14ac53e89e1100e201477e8ae3143a254a6a0c92b1a823b327c9c9851f2323b4164891a9f1f01f41dd8f4d1cf13e36494817511fd3e2e04780309f13079c4904c21984224ba7bcc3411249334e19a8cd29a23051c23f4cd380de2784635433580f2176419a49fd87ea334a19ac33507ea27f219ace9300f23de42f08f89066a16342c48f6d1a220a82108c2111e3d3e2674986fd191d33461fa8cd09f0f0b444824f8385020a827bcce9300f20eec1e2839b0bc23de47c182811ec93de637e85190a953ae628c8eb89a230a141438f2d1a213d6e163891a9a2301a46884335866a3de403c85890d3e0a147ad4eb989663ae42414f7580de3dd429784b2991f14646474f5b850e3d6a7c2cf7d0d3d3e0e78e81e71df23e0624389209eff3dec28f8f7509653df660f828b051a1e8c0ba87ae9ef70fd428d84b09e3f181464a8f1f0ce53de619a828107763d927b8c2e5027203f27b5c8c105b2236a7abc2eb05ce08e41014f118202014a73ec6af1ead344662182c719ed2d8e29686e292a7) (ReplayFast.packedGroup 6 0x18dc4b047af8f5e2612685cda9096526b668589ac9d5314c46a94da18cb21b92680cd010d850bce2ec82f31b42178475484e314ca3a726d0c5e10bb20bcc6d08ea99cae26fc1958f3e9b43138c5328bca99eb26fc1188f3e99a30d4c1a88010995b3d0c3634c53851e0c24128810b0021223e148888e895f29940d489be85e701942ec8cf50ad636846298cad19a22bc41f784af07ee1f841488db105e6343c1814db19d4205446ec4da18ad60a3c3d082151b420fbc1fa8605033e014c33981051d4210fa656ce931b621f82629ccf5160233d42b585d91d52334457883f705e63a840a885e118a50bce6688af107ee12bc25483ef087e0bcc6564ea98bb233d42b580651d2636c46068c9303362b1c5e44db18522043428289c909723cec75083ef07ea014c6d8800e9d270fdc1c0860308762bc26d0c7a1042a062c1fa8605049a19ca67ac5d91b423a4c744858b05060a942f0856d0ade3a9468a82c71b9a029467a4e9393c636825cbc283021a2e5c4e44e8f87520e026d0c5e11b41399e75284749ccb12cc258810507d6014a282c10d1392326c18184b91b5235b409a840d0a0936862ec8da09cc336a42384da197963a221d3c3a700d5314e008800f1b42314a6d8c14d1b6137660078c429b6304cc04a4d0d851234322aec6510ab936b67508b809adb13847954d6787ea193c3014d518506005408689c9015a2e5c27381a917392f0e7028bc29a8b326c6d44d3980ca34b626f84709a170fc40354bed87e2004a5efc0511a712f0e597848497372f7c4ac4b97897210346878b93961a0c1c1238218967f1a7c597c56d0ade00c24ecc96f156625da4dcc013021612e2451c31d12011f561a08c208e43249c49789250e42241a2c6cefd13090e7e1fb8baa80cb019473c438b91b606e44844335841a26da0d6cb9d050608a43ea407d9736254203cc22b0c1101960d68065095612a4283841300fa16cc19a85190a5a14ac2978079077617742f485d10902228c6278af107161a7c76282811f021ae416a840f1726399c2c6880715c61f0c30688e50372244a1c5ce5113b226fa16ac8e712da24540dc8e6080f30194255807d1b520e3416a807885a7239c47f82d311990cd62f181ad873e01940d683350716138c5cb838f137120464088e54937339547398811890e0f164a889b912ad0e2e1cf83c500fa019425581ad137e0cd45be89d90d72138c5cb83790a0e0e0c2d98bc30b9a179c1c5898511d220441618a6d122d0e2e35c85071c8e2b041c18bcb1bb20e2c40380470b0e06341638b2f1315276619589d8878b01940d689bf066a14c429986eb078a004c32d8d50835b0e7c19a8b3f00ca104c5cb85190a0a04d40978133009a0cd41ba8019002e12ac03e852d0a5e2f0c1e485e7035a2fb41548f6c97db0c0c240828901d203525e1c38f06692e5e1c68334873f0cd41bc80650952296c5be433580ca01f403c833508262e5c1cf8f4705220a3c7724b97895636a416ac2d50d92326a16ac28f04120c22032c065002e0ddc1bc8b9705a92e6e30a8954972f1b1c25b8c6b0d3e0bd46764b7d8a5614bc00942d580ca0ddc16a837903ba2cfe1c78e5085ab178c16a48118716079c403804717350b560328ef100ca0ddc00b82d5102212dc6358eb692a718547a6481180ca0ddc1bc81dd071e394403282d506ee0de40ee838f096e005c59f804d18d633b47b180190bce06b473782a917950e2e4a986cc85ab01941bb84b705aa0de41c586c685ab14b416a47d59a1e0c022c6c6d10b1a2af44f942d585aa01941bb837903ba39441c7806485ab3a3c16a47af8686245a3d5c1c904a11e9e163898a87170bd434f42d580ca0ddc25b8c6b020a01f416a82830716014c6878301040a089c2e5801285ab01941bb84b718d60de40ee82d51d65172e217843d0d1d163653a891285ab04142c6839300a614ac009820504ba08cc17a8f4683bb31ac4fe81d194b6004a032c2d500f201940e885cb096212cc7828f8513ba278417b8e59065608c42f180711ca216242ef81dc8b97074403282d500f201f46028a41096e31ac17a82f70b960cac36186e90dea1a7c5d58e59030a19ac295801104a217a413446d78d622fb44b446838dde2cda2e5c07903a2019460284b705ea1a0c7a38e5083bb2b1c0ee41d180ca0b5403c807d0d8e07447828f85051e36c20e8cc05148231ac0e885310b960a3c69680108b971ee43f388110bae1e9a0e8cc0518d607442e58c05148237ea0e8c6ab180a31ac28381d10b970a3c74942119a8a23e20e8c5cb0bca175c52085b30af61ee43ea87ab0f4a2b1c73287e880cb0b5403c807d0dae01944e484b10966374476789dd02160bdc11881d10dce17ec34f41d18bc60fd403c87af0af2074410847af8bc60fd40348f0d0c0a162476840658dae01e403e8d6d00ca0cb4195805308163b52032c6830dae14b403e80791ada1ebc6d6807d00f235b416a8435162e1744032869e8f5f01f403c8d6d05aa16242e289fd00ca29c236bc07900fa2dc43638d670a5a1b5a17fc2ff0c111b5e341807d00f22dc436b8dad095e1eba36bc68300fa01e45b882d50b12171458784af06061b261488baa8d07178c16acb7d172e01e419a807d0d06342c6b682d50d922f0c58b8a41096e31ac034806b05ee181c33986d70d863c525e1cf1f0816)) (q (ReplayFast.packedGroup 6 0x258c4b389230c6e29dc25d8eaa825b04ac09682a28e4311545b28dd10dfa05547278eab1cf2122c3904eab877e152a5a1cb6b19e51c866b6815508aa3a8c72785eb1686201475584cb038a1c82755c8bf1d9a23325a1cd6d097628740328eab099607145a18b9b858e24620e2c1a3117233cc5cd80150af2390460a81c51e6d1c8620787209d5722fc51488d09ba3055422a85eb0dfa019472888b91eba27242a784b31ba23dec768813f064a068c78a85791d562dc27aec28309c235b46878f689eb70b74469445588aa26142f38adc9eab084c4474f53851e0c1a7a5c24706053d1e10283009e7f2b347294f2f992e26825b9c6b116e53a1e4df84a9095636c6195820d1e021a741834c4385e636c432786511ad2310a6d8c47705e63d8c55f83ef07ea3a1c3f085791b61224e14588929e533cbc25c44558bce115275bc06b07f53a6e2bc8d67002219446d74abf8aee0fdc55f83809737324c67980a505492b6e1f787a093b30fbc09980528c7f0cf418444938aee0fdc6b3855d1371115624985b30c7e115449588e912de25dc32082c30096245c4038ae3059a2ac448081b31406391222ac45500ca3a74249896f0c7e25dc32086b108aa23a42d98b9b15b61b340dc8807122e2b8c4ec83a1127a36dc4ac84891332233a28fc7990a3d2e6e2838493127a115447482c3122e36dc5cd463f88aa019424988e91e5218fc2748c631d3518fe249893d08aa019479488e9059a240431f8c9d18c61b144ac89bf0d020b0c60a89171d6e3cae24488ce9d6f0a0415182a1014a08a475b4e9d89d211c222ac49302aa25944c18bb30926115474e45a58aee16924e7c9cf0c0d141608682910a0a28941848eb58a5e084c0074bb18af22ec2734c2910a0932b61a28cac88ab124c03288e908aa2634722c2d9119d207643d8c9288ab124c0aa896508aa25ba28dcd3508fd115649e898311d23cac22a892b1a8e13444ac82c3122e1464722445591d2260c31586a90cee16cc141851b12b213443148eb51e0601441f784551cd218c432786510d9a3764402810b143a2072734c6ff1cd13ad626886a9115a21c441a833d0da2201c402880b15c628743db81b700c6010c386879d0a3e105c16189171ba70d4c1a88dd88a3f267c22481570a81146e22c8dd31a1e3c0c75a851f0a3637646d882130af215dc44787e09e5f1e8408687e09e57141c60cc2c305b2306275acd0f05063ad44e48b0309621f841fa8579042a1574183810b18853ad66b6820d136e223c18387e1095a1e82747c20b1d6922e62bb83f71d1d124e2498d3900ca22e2608c98d182122e616d88df091a2f2c4c688b89d0f12cc58182f308ee3d647434c47801e311a794c3ef08aa13b420a4f1f88aa1052631cc9d0d8d124e16d88db18c60b1c16e849311ad3c4e3cb84489cd339a4347823f0c0d3c0e687828306060c040828e829ba701946e94e45948a034c7228f029e1b24345f588c48fef15dc3fb4f0388fa11fc1d683a901a236bc64943bf877e11f20dbc1b70c921f0a77ec48b11a13a0e10680529ba70fbc27084149b0f00b4015859c99fb26fc6e84cd987de1052191ccd911f10186191806099b3374c49a48af845222ba656c06319b1307e09f8c0d8246058a5d6c4df19f9288e06883a9006926a616d82dd117105562f0815485e702b423b415582aa23b416d8984840726a460f4155840601942ec82f302aa15ac2c98bad144623a465689a91d352eb6032820302aa15ac2c985d905e62eb4511c19b034a360c4df86c70d861c0c1f78053024e26fc5114bad80ca080c0aa856b0b2617641798cad179626a6118856b034232741f78d8282ab2eb44bb82f3125617644b789a9081e16cc1a0804b100e20244068ae30fba1c6c55881b3181a24041408155034e3b8c53689d51a8327e42b68ea482ab25f410180650b6623a412b867f088232b41858c9d06d213b420a82d902aa0fac76788cf03420a7c07180c30fc1303616685e111d12eb64d482f3040601945d68281181a069c1528f83193a13b42c9856d0ade3d8c75283e7056a27e46b48a46983f06a44df86c6981b2eb46c389a8975b17845e54b2b80ca11c24d4c5d905e616cc5d685e11a811c86025872090771f2c40447a38d8e0fbc64e42038bb2080c77787a30ad601947498c1e8f47080c7ad898489b3136c26c871e840701944d48c0d1656080c3d189a90ad60bcc4c185d900ca3a0c4028a1d1e5e12ec7498b0f13fa0fbc7ba8dd91d421114420883b1ea53a0e3d1896f0bb225f431b82f3009624aa606c203135215ac3d185d905e624ac0ba8a6d120126a63d185d91d11080e3d1896f0bb225f431b82f312563a8c03285b3122e0d244d48807100a2b8c50e876516ee3bf410181a7181a3a0a101c92b130625f445688351d12240479786270bda15ac5358eb3080e04740fb86050c121c9c1fa875d0ce608d41014efd9cf61e8e2f087a31b0e2eb2778c0c300613b3e1408593054a15b42b78f9e975b17843d347a385e617645d6856b0bc22f243d18ecf03cd1e8e2f08065179215ac3d14ee58336164a3d1c69f05160a3474987a2975b0bcc2ec85e117593b3e28c847d0d3e0ea47be4eb7936e1f82759c31704de0b926c3c28114da15b42b7858b1f3e38ea6c0c4df1a3127ce4f98d810d5225c448c86371b0d27ce36886cd13e6) (ReplayFast.packedGroup 6 0x17ec76382b49e1b2d1476486e7135e0d6c1ae8a47189e27e25d7c0bd03da2ebc7208beb1e1234f65a28e79117211fc5b4887b1a7a00c404784b3137e1b040d18f229d9326fc3608eb983463e0a5d7c4e909662ebc581851b09613aae42b83fa8927183c79241ed83da124c7558bcb0fbe11fc5a18b2d167d3ace21d8437070201aa593c06f00da19ba249c0bd092619940f6856b1ace2c9a249c0bd03da01942494b2d811e2cb425c840d09653aae2f081ec9b2f10ec6cb4b2780ca15ac45c847f0d3e313c0678b270061395e1d68f348927124c3734e338ad62e6210bc2170dc5359e3318b98842f093c1df847f13ca365c62741ed827e394405e821703da199423f8c4f01a633260648dcc98871814115833897670b1c48741ed817a085c0f686e69657050c0a680e683db04fc2f580bd1cf222e41df847f1e6a291c62783c304860d6c6e68f09038a06640f64ae79a2212ca567ce3308fd2ade23f8f351a6a0ea455b451b87de3d6210bc13f1ca20fd405e866300e2180c3038579042e12e4026851a957f1bac556495386b239a403343238ad6359a09fc5d90645048e09f812314cd1d5620684b88d031abc75944938ad63a843028bd10b250c8e05e86811cae0c8c05e868109262b9c73782130cb60d5c2ae87550c0d124e05e8cc9017a0c8c340835706b237644c1896517660fd42498f288d031a0405e86eb16c91a0605e86810de61474191898312ca2b3c5d946818646259405e8abf17161a045b4868113061b6c2f388e90586245c1ae835b1bb2254c1fa8d7d17be12c255fc3231306259430a8abe959f193436f4abf817a14b4191897716561f0403280bd0c9a0c8c4b789650aae16cc5b483bf1d363aac4808c43157e36a43f08acf050e02b471d81a3103d3aae16788cf17d63b22595c92b1306287451484bb1655378614483551bc2368a72bc77f137e0cac55a4b658a5a2d926a2c4ab1a8939261ab87df189d38a623b881f054a06746d44ac3802e00641bf8ac29bb7299c0098ab69b032fb41fd432386462e2c05e4d2d86b61b825c5cf350a5a34cc23f4b6599923cf41dfc52d16790c8e05e852d017a2d943798e41077e0c8c5f58ec296cb02f45b28065131a3cd423a847f1b9a0eb41d48cc91d163a925b3cbb100d12d962f38bca962f022c23a41dd8aee0fdc0ee49b5821a26d44474755962e332226ac52d0dbd115616d88da88a703140184323890e0b1c2968f0c838b14b464980c508fd05565d580a5021a38a205ec0bd02aa261419180651c923a744a0415582aa02f44b4845513022e2c05e89850646138c032845318c63e1a05ec155064602f44b281c512a21354032848708e224d226ac4e916c907160e2837385ba231a0e2c1c51b02376c49a41c585a223e205ec455017a25f463b837308aa02f44be896f038a0c8c0aa85eb03c21c0c79b830b0ea90dce19184e3017a25bc22a897d038a05542f581e100ca114c363830b1b7a0dca05ec4d508aa019405e8b671a5a11c4720c3bf1c822302696cd2d153a18347924b6788aa02f426a832309d2138c7558b670916390624388c4877f12342458932817b115419180bd09aa0efc72b4c0d896611fc0478cec877f019445c84530a323dfc2598c0d077e153262ecc5d11ed3366106888e817b11540e2832309d2019445c84d509de02f44df8cd90a5612ac2548e4115e21a745d5809501a23c2266cccd9078611f266cc15508aa17ac26a806511720c8c27187031d7233644df86c5045e07b275ccdcd08fa071c23f80d1006937ce122818103bd33d6306896c95df043403544d588aa13545778455038a13546f9860d05a223f226ac1c50646055422a85eb03c233d44b7897d09aa0c2c75c87030eab3d741b9c6370aae2404438883512561ad41a0826f0096201c4028ae30e861d9452a87ed06e63bd4172808702e208dc3898755057a07027aecdbd09da1b0a75cc4e30c6e01942298dbd1256012c4038ae31d71135622a84d50e063cde362832289ab13541914cf588aa3cdc3818cf50d860c8a79bc1c51e6d3ae63f683a11d713d0e1f78dbc9e6f132c7844cf5838a0c8c0aa84550bd626fc2718cd919ea08ac11789b7006e3cdc0f648fb85a223ea79bc0371e12071c01980c301ce21040a1816699eb11547a1832299b3115419184e319e9071622a81c512fa0c8c63b8b450e06138c03286c709c63274229c45319b10716191815508aa17ac0e2832308aa1c0c5a24d7b88b60f3269cc28117d6280c5f2852b0a5e291a5a2cd7b0d85071669c85191686138c7b98337038a3cdc34f847d159a0df42bd817f16893cde27187a38f463dca54eca9d1275071626581c51d9a1834489c2c712253b361638914838b14645a184e309663dcc1f78c9d038a19b4151432382aa11541918e989d57255c608c48d11992a7624588cc8dfb08540c5432388aa055472785eb06461bf454e82dd058e0b4446388f9186a243a54eca9d18220b444814c11953a256c0328c10953b187c4ab8a9d1be70b4447f4c35816600dc61a4a9d8c3e1234032898d11991bf6191845502aa393c37e8a9c96cb121c49a46fd96ca1bf473a4dd18af2062a37ec61f090e255a191cd390a321bf422a81551c9e0c8c5b2815508aa393c2458f0909961c8616888ba8dfb11540aa86fd12da37cc4af46fd88aa1bf40aa8dd10e42))) (q (q (ReplayFast.packedGroup 6 0x33de147829117562c660ee8e8716310f961f2870114e20a44147856b0d462eac0328e9287cb0f942b58dbd19ee1b1a56acad51e013e860d382a09f3f0d544494f9d84f21c3a798c29f060d1f964af896312d223842de87e49bf7103c369455d850615e410a855d0c0a193c008810b060e2b6c6874b0f821a26d458784b899b32d9c0088e9f12a5227e14183291bf6336431e803300d2019c018889e961f0fbc6874a5b87ee2c3c7498a5b1e6234a26fdc9bf14c92c262b7856d1bf50f962b583ef14b62bc45878f3107ca12e40868b089f370a0c6878045054606a40578052895f15ac2578f3b8b2601942c84cf7937e08347808f3b15ab12b418247f595aa004c6278cf71a1a1fd27cccc9b04310ace14482b29f2b14cc7c6c3590dc52b365668bfa9eff0b344724f7d86b2254a5b3cb67052204346584953821610fc036853312a626e61fb89b896cf19941098b670aee3dee1fb860a939f14c466783f50cc6273a7bac6cd0c622ec25e7c6af0d6a261a120c6b504ea2f3a0efc1a71e1a07d40f8824103bd3dce30f892c9edf1bdc3614df58ad63a825cac45917290c6e313831a97d3034c6fa4115802a0452399c6f70e65162e00a8be88b1316242c541d586b60752711c1511c45386e33b8e1a9c2f0a3470b4d71851a35c278ac6f91b6729cc27c86c295b31b7c2b885270dc205447508ad8995b1aa465647a98d6e1ea218dc6af063535ee0178d7a822b36cc08a4be9851a2fa22c5c5690b15009600f802497270a0c5c9466980263c520eac66903a9388e0368e229ed3158c7b441b78b7206da0d6c05103593db62378f989b2b14b46ca4b678cca2d9a70dc5971c3539f61378e7c94d71abc5354dc58a52371255dc5751575387e2918e1e9adf15bc6b747d585c21f52378c5190de107ae2b781ea9bcf0a146f34d7380e235ca411c40110453a8e3658ea299df0ddc6774f698c7606ec2cd429381023d5a0bec17d05253d8e5ba8c9c944711fc511847c9ebb1ba43514f598e7603f27a8c0d1167d3cde24488cc9e4b069c7c14f0d83422a3a784c4130b1d009e3208027100a2ca2773ca5b17a21822767cd670dcd3aae4c3897f1cf23dbc3f646f188fe11f43788d3285a7187c1694d93918e12244a84d7f8116049405c47bd81261a9a222c0930d4509460f38d7e8127094422280930dd2085c3de4251812617741284be981a234525a2c0651b250946049844517d2024c2f48b4504a20afa719c8d90586241a5a2c44508fe03440e2847d06f610cc01a828b0d3e15e45a242519c661114128847f038a11f41bd8433168b0fec02784ed1a6a12ca128c093088a2d141284db591be0b0c4864b458dea2d126c9c5df0b1629b2222c0930bba111261cc0eb1b6911166c98d3d012611142f48ebf1d563cca222cc3908fe0344069847d075a0ea46278c9306b61112755c61f11ce0b3447f4c399c6634f46c98ecf1dce34dc7558c389d9f3e344c04eab8c3e05d447c4e7992fe18dc4c348778ade21da726c06700d601a46ed4e338bd2024a710c61f1e6535ee01a806b1af5386e207863312f5162e2c58ece9a0f06846834d93812617746c94ad3850a2b4a6c9c0930bd211fc23e8b43038a0eb41d4869f1b2615e475588629b273a9440f425188fa0ea41d68b4308fe39e463b887b0d3e071478481db1d4a17ec300836104a209a46aec22d045e0a9a69ec5e3012531de43d82811e4e1a7c68a85771d4930667a8891c981b35744824baf8cc638ca2f5c9d31bb10efe52281c58962364c25c4093838a17840498c1911d10716049813f1ce607141df80bd00ca198c3328f24877f024c0e280bd0cca198c6ec8901012611fc06481ed859e233a0e2c09312ca04fc4be8c77038a02f470d81ec838b07b44df8093017a07145cc8e21077e37620e2c1ed137e30542778093017a04fc2f585770fc22ebc6068577182a240416781c5119d303605e8d3d0bd52ebe5738f0d175e33b44808dd902ca0b3c1fa88cf0972030c74880de83db024c4b2813f1c9907ae0cf8592812704fc04981eb1e6e07b45938c0c9e6f02f40f680931e6e07aa79ec43707f53bb648a8eb18586239a55bc1a71dc507ae05e81ed01262b9c0f58ab709663ac423f4ab7817a0efc5b484ed09de11fc69a84b91dda359c55b4eed96d233b406882af17da275401841eb812607ac79e84b3096210dc7764f3d812607ac0f680bd1e6f13b42778d97156d3ca61978eb89ddb11fc69a804f08fa0ea41fd41eb83da02f40f58e1b877e303660686c69acf01bc77641eb83da13bc2768093017a07ac0388ab699db0d6c37341eb83da13bc2768093017a07ac6ed83bf877e2da25d7c35d0dcd07ae0f684ef017a01bc5c581eb06be2da25c5c06f002e0fc408784b883d704fc04985eb03da02f436f86c100de019427789bf1c361a7c566857b021e06240bf84b9046634ac21981eb0799024e0f6813f012617ac2b580650b26080c3f8860907de2e2c36384b30462049c0294b8b83da04fc04985eb017a15ac6b380650b26080c3f886050cca26fc0cf8f08812707b405e809315cf138c5134093975e07b45c584b3096217ec34f86c701262b9c6764b8b817a2ebc332866300ca2e2c792c87b1e1311fc7928ec7819e313a5c5c0bd17162ebc78481ed017a1b6403284ef1d8e1a7c145828d1e4b22e46494ec78d3a) (ReplayFast.packedGroup 6 0x3abc14885328397072c2d747f585062e741928229060d1ef63338ece8f4b3a747284533950200ca222cd3b17da34bc75b401b80361ba437784450a5a288c6378c731ca114c6298853300251116222801b0dde1ba4296847f12a61ef405d87a51ca11ef65b3825b189e1ee6298866307ea2e6425c857715dd13560b2812b1b49111629687bc86bf359c1af8a4719d5085e053847480cb0194353401b9382006c22282ab1a36085c7ca8355199e1fd2222cb65155a3afc5f08e211dd9085e29682170dbd006e00d85311d521b8c36f8aad086e11143f28e50888b006c2988444803713545b2866f0dbe14cc009800f00221ee400d8aad1c952b0e0088ec08dbb0d7c36e814909722b0c13444d589aa093c5b14cfb8cc233ea718c1cd193e2d5269cc3f71a752e2e25c84b102522e2a1f2c10b06b214cc0368d93050612cc69c8bdf07c938463748e50825b04b40b24dfb86ae35aa6f5c6a70ba200c241dc83b0bf12e864df8ba095f71aa457d86cc9b5b10e421e85a89b273e641844d438a8a1a8a60bcc1712d11d560868755139134e65d084b2973f013c5cf4d2f886e10cc55d47bf84120c1a3aac7550f7d16ae5e28a4713ca16aa338c24f0ce100ce01980350b59317e0098011192530a61db847c97f716b42d4824d0ce10f3e4e484b11e0a00d40178d2b079d2b562768dbd137e083456a49dd8d3e27743634bc58b5a32542d44b0f9c2a11f2584c5ab087616b2018cbc500611f9625c810d05f633d434f439f886e2a9425c810d19ea3aca1bec433079500c601885190f7a11fc23e8bfb17b630a4141869f06fa0eb451c839f161238bc75f87e505061a7c43d8b0f1da12c2634f8a71165a2c22614c0310a321ef45fd8c5f1abe394461482bd1c5d317e28c847d154a1e941d48a230176317c01a4c7198e223423f2c7e50c3e3ac2694ca7b111e0a3c0344d0184da2f3267bc56d0ade01a267ac56d0ade01aa531c29114c501263548048996b272410782051cca01a2645cf73125131c664588cc98530a24437825b1da2043473484b907ea30a262fc29114e1314e60c810b1cd210fc0334c1980da01bc4dc4bfb8dee3402018c031178b14b43de8f3508fe0eb41d48d330dd21bbc4a98c4f06ae2d9c7348c93154a39425b2cb650d45254e03789cd06b2254c5934b7d8ada29b2396c82910c222743964b4581963a4c5f24b1984be07240f94b05857a241a018cc8d00612a962b78a9494f73d2c18347a588fe11f406283a9165e2a545d5458b8aee0fdc5be865119691416694847f1172114a1cfc2830d3e2c642c589bd02fe3a1c2b68f27115e35fc798438b96522b9455842d59756031424042bf81a6313a12dc28f18e106264658615118d02ee23e847f0a0a0eb416a4031947200c405d88ed05b2234a05dca3901762a6c01881890f7a14bc28382bf1dda096c71986b506823ccc58283a1090203546c78aa5002a207a12dc8e305b22322018ca3901763e0451c80bb03121ef42838a9b057e1a9c776825b100e2b8c1cf8f33006218347c9403190f600c2039cc19126a0e2c039439f91c60b0c48840319e6600c43f6425b84b62f147b386d284a30af4479403187421204062803100ca1fda05dc18904a228e405d87a5050226f41cf869f0b163c9c0bf8dea8f4b2a6c76240bb81961a9c5a580ba851b0a344fc439f968a1a9a05dcd390196162c05d428d948e28aa128ca3903121ef4295839f18ee3e240c48a390f7a14bc52d828d1ed606243de852f14b628e4146852b073e31dc128428d81961204146858b0752073c019439f8ad61a7c5fd8af105160e7a146c2b705721a74145828d06ca091c1278f7b00d10f9610c830485ab2c94134c4b91a8612ca0c4c3e503121c045f08e5083130f9454d8f3f07ca2a6c16a818904d2141c29780d509020e8470187a5100e2b8c53d8937126a1fb449d4a7b9b26317c3f68f3712ad09a623f8505164a035425c84b300de350a0c4ca9b07ca19ac51c81891c06296c28382688567061415d426986a21a9c15985b3036609145b78e5f04d2397467a42699efe23f20c4cac7051211f41be8bab030a06241d68cd118a60c04117826894b714ac2978ebc936b0a241a88a7a90c73c1c55942d587ca2a6c51c8b190fca218c708850716321f947188f8f05aa33d41618d2e85ab1f947188f8f0d62183416a486388fa0ea45d589b50652218a4dace3112c30af416188d48f4b37ec4b08dfb16e63d7a282c47d08fe0dec59284b887cb0f94141887b14e21a7c437889f1da214140868b0f144a14bc614800f1966084c4478d0f07de181a1f2c3e50f4a33dc5b047a587ca1e9435e8de509a2296c2bb85791da214140868a2518523a5c6d689b5174227226d6c10d144a141c29789f3001e0c2c7aa4c2986a20d4c33441b1846206c24f9c6bd0d522bec4f94a5b8f4a0f9435e8a5b152a394c7684a5b8d7a296a545c0cb15151e961f28a390f4a379475f8b19185134361188dac96330a245f580cb17ca14ac6688d148f4b1e94680869d163204347d28a25060e3ad44da4b198af215dc5d547a58d3e2c64148828f1a1a0b0c3d24cf79a023e8c67b869d0aee15e45d5810d1f4a223c4da8303042614bc1b34fa58d8236f41f78a4099ef33dc34f4fa385122b1c43785791d0e210408680d106a62894749ca47056d3a1e0188033056d)) (q (ReplayFast.packedGroup 6 0x3860098ced0dce1a343f5844f1bb502ee29680bb0a5a035408784e7021a11bc0cf8013032e3d3c32d86590972071409180e1077a36520cbc52d01aa043c273810d08de067c767852d01aa043c273810d08de067c00d8013041e065c3f586e6832f0e34298846f09ce36a427581651bb6038412e8196833f0a0c68782a2821b043c6d480d50036004c1078a81021a035408784e709d614b400d8013041e067c10b865b08b5085e14084e709d6004c67686e706ba376c10b8acd015a0ebc7144217859634ea0cfc0d5131a085a086c0d5131a043c2738da90a5a006c009820f157e0a0c6878b9916c60434540819f0cb20a0c6878b63033e113c1bf83d4833f2d94774410f88e218d406a852d08e20e5c1418f051f0a343c0ce82a081bf098411940d581aa0e5c1c6839b0a5a004c55f801b021e3db41dd8f4f0cb6196425884b9038a048c2758a671ce2067c3f58e4d01be085c68b81c705750eee08780d5072e14b41e784eb0cd2085c67686e70fd60eea334c0d5079e13ac0878f6d073614b400d8013157e1b9c3f5816501d200dc738410f81aa0e341cd852d00262afc0878f4f0cb6196425c875502162b0a087c0d50a5a378c1e784eb08de0db40878e4916d10f3e29680d509621f7c4f0437d8cb22d720cfc9b91bb503560cf847109ce13ac1be80d50a5a004c10b83cf0dce116e32c8c6d1bb50f3e1be8471033e085c27384eb01aa14b41ae83bb8fbe376a0f6c1ed12010ebe0e683ae842f14b405d419f88e2139c6d484eb06fa14b400d8013041e0eec0cf858f042e15b472643bb8a5a2fac1be80d50a5a006c009820f157e0eec32c8e71006e0f5434286dd0dc50eee23884e709d60df406a852d0036004c1078abf077639c462a8b6902920f1e16084b88777004c6ed82cb042e34ea086c10d00250e7e10c8c0886ff0a4401c437d8a5a006c009820f021a0df4085835906da12e437182c10d0a0f2a086c755021a0b2c25c437d8a5a03543ef8c5e86db0d6437342cb889e0df206ac0130a5a01c4036865b08e213ac1658ced01aa005c59682691d22043e05d816501c50356165847109ce01b4038852d0036004c1078d3b07f60dfc2c7801b0026083c32d847100da14b41658d3b09d6043c1608ced157e39c462a80d5140d0b2e009865b06ae2da2107c5cd027d065e1e3868c83070d6c0e7828b0575033601b8b18816f097c3d540138026147450880b701161c6205bc20f0026147426f836d0f722c0c4d780b7077632aa05bc20f002614741b687b909be26bc58181970cd2019c00987b9041e006c1b68e4f18e616fa009c20f00260e5c066852d03060a1c056839f016e0f3c16581091ec10b2e00788370cc60b2c6d443cf80260e5c066820f0a5a0e7c3364183802603341c6820f03060eee43d80668307004c066852d07760e6c1078397073e060c33443bb841e0e340c1819780da3dda066c52d019a083c00d81970fbe11fc06783cf001d02de5b380b6832f14b406684e91b3e12ca066c20f0a5a03340c1c9cf0fcd033600d8013073614b40668397071a083c1dd845b1efa019c049857918e61e94727847d0d3e0ef40c18bc9032e07c23d2cf111a15116e1dd801307360e34655820e877714b427484b31a2214b427484b300260e5c74a80531362043a066c38d041e254c71f85710cba26bc6b485ab07760332009c0131326004c296820f1172207206ec96714b225c2009c52d08e21e9400987df1d8e11fa05bc9cf1efa003a009c0b70a5a11c43d2820f12a613a427380130fce116c06e47e780de0fd469d4013841e273c66c8f7d00251e9610784e90cdb006c1e7c66513110376049847507aa037423f43a79d9616fc480408d811a2eaa107c20f06da20ca1cfc4e918c5083e107839f07363942107c39f041e3db440a439f8a5a1e9423884e7041e205c049858f0ade13ac2b68e4d162e12e41608d2b07950b06219837b04d1083e296801b058226cc6a887e7041e0e7c744420f87360a0c6d484e7064a2e645b183a7041e004a1cfc52d13660b041cd87e7073e354414184b1096611dc08583cf00a20c945b183a71b010f3e085866d07ce341c73287e900d20f3c2f082c9188d2d8e1ab8f46936726cc7284a95996a32fa4d9c2c10fcf13a453242c18a5a006c5b1839b08e213a41cf82c11d110e7e4fd839b0036262414483550d3e0e7c3378e6919ed0b065b1839b0a5a11c43f38cf905823552009c0131af50e9e1cd8cf5152a0e9a3f3c4e91b520e6c4d988eb05922464144835518de1a7c734856d0fcd26ce0d289b297330d640858c9a96c73c6c5b14b8b92060b0448c4b659a1e083a5b1ce510d8e36f419583971cc12c567be8dd88597305403883f5171601ac3038b15015a2f44165451b9606146a577c1090971146e258851b096526c627489b0955b181c113868c951f08fc3464a81835216524e0c261034607d23decdf712d9083e1478011041e3a7c180419f833e2a3a222c52d00e20edc3de8e05088926e6084826892a7197436f801b09d21c12419ce510f731bb4556429184c21a32048cc5708e1006e00d852d08fe11f41db83b5052214c432e89c31c7e02445d583631b5d14c60e283fb04d2013c69a4291803614b423e83b5076e3abc148875517550a4600d89c30cba15c412d8b6705221ee44198531137114ce2b4869f0b8a) (ReplayFast.packedGroup 6 0x1bdc6d9410f89ee3272084cb790061024e699847c80cf15ac2c981a90342360c2068052805f003c723401388e20e5c6df400f80ce1bc4033851d002600bc007866315ce260c36f86f312fa2ebc429400f801e004c084802f122e024c6ec81df14c1024e01780670dda043c48b80130a3a01b433286e7058623a40e28093058a0d7c01b88ce838b019c00986650a3a072a087c02f00262d9c58a402f8026019c28e802f1a3e00bc007c0670a3a2e34086800f029a2912017c013005e0fd44e780670a3a0efa017c013005e0426033851d01aa2984069800e81ab1994676402f8026042403386ed01aa14740498a61038a0fdc1638cc9189e19945b48a470486262c2df8dcd03e607bc0628199005d03565b38cd91efa3c2a009c0670a3a004c06a810f1b2e1b7a087c013021e019c28e8b8d0776003a129c61b0c3a1c8a0bec3550dc50356033851d021e03540858e57001d05763ad87931e5d043e033851d002604367908b8c8027019c37986ed00263a2206ac0670a3a043a009c0d500ce132c00986f3153a019c376801301aa04342658492821b019c26580131dfa24fa084c0670a3a269a06ac91300ce1bcc76680670dda183c5cd40698cb634b2033c0d5021201a4033810d0026333c33183ae821b0434034c3cf12b2004c49e810913061344033892b00d214b40be8d9716d20cf41328a071b2a0fc41348093089e28a41898e1301960ac43ff87e1119e07b438d815d06d20b6412988e9033207ba134c17d00ce09946ca83e700de1112132c3ad02fb0f3c034852d1bb205f4636891682fb01a41e78dd902fa281c0efc0c9037f0b14467417d879e019c49582750a5a2564009893d0212260c26886af14520c4c19f87f30ede0b9c07583c68213019c084817d07ea0eb46ca417d8212043603383cf00d214b46ec810d140e3654064814d07ee233c0be8b68821b37640868d270752233c0bec3c11d0104366ec8b3d16d104261e78067002601a4296810900de274c6cb8b690dbe113c22d8093075a281c54c8e13055e032c1f887e1119e2754167810d1202099401c4109879e01a42968dd907762da466b866f0212034c2d38a0716a2385c63c4109879e14b40348dd907762da466b866f12fa25dc033860d12ca15a434f847d0ad20eec5b485a3076a09a42c88e3d021205f2035c5a719b9019e1e780690a5a019c0ef806b06462c52035c1df00ce0ee40df865900d62da21dcc067079e3a220efc067079e01a40ef89cf1629077e1e780671cdd06fe1e780690a5a004c1dc8dd880cf0f3c034852d03be13ac2198aa50a5a01a41e781df00ce1d5458781be83bf1bac0ef44eb80ce39ca26cc10b04d10ebe1fa83ae8647198c191898880d714b43f28aa507e201a4296801300d627245ef8219172e2e84447445b80de0edc22283e71531113e6cb8d6716d110ce23e843b08661f945b443cf9cae0f3a1f2c8e517e223821e7c52d00d2003c0098d271c810f06796887b0bf62bbc64943bb829a05241e38a06801f003c62f43b982160f9400c8268875f26bc5ef8d7c8637189c26c831a833f18ec0cf436d8302075a033c3af1bb230641ac806706d90ebe33183ae80cf042c21f83b900ce17f453143b995aa27721d7c3f519fa0834303437f81fa0baa187c0a5156d0b2e2ba881e8583069c2ca42659d9226b40cc81c71f0609940f74217834e3d8c7c1420f845208620efcf950bd506fe337836d1bb1067e0df87c2818f0a040634197839a38b2063c0c7056903862b48e3880d301a406ac0131bd501a6034852d01aa0d6c070801300d224f44ac898309a214b406a8357125628a43f9876f06261abc1278989067a01b448b827505ce0b1407588cf021e37d474d8504821f12e4160847c81ab1b8c373865b0e0901a60cb852d00da01c406a8ced06b6199464a8d711a7601a41bd847c81ab043c3328b691bea14b406a80e112b2065c087819f0126004c49e847f038a34ac19b83d51cda23a401b8f2a833f19940cf8b68821f043c0cbc0e10a5a2d9c038875501aa065c5528b6b0fc1065e4be8b671cb5060e7618487138d01a60388531030601a2070c52d01c2065c3328ced042e077c107848b090e11fc06288c483bf19940ef42b383460a9a10bc0131d85083e0368d3900d1077e03680711b5d072e6b5819f8ae2348a06acad101a9065e070810f80e214b479a847f075214c2070c35701c2196c5b440e181c20d5c29687050dc503861ab852d1bf62d9c06a8197021e378c144824901c2298c196832b1b3201a4243895712aa2a944e8410f8a5a043c2df4197802614b408782d111e504fe01b81de824716440d2805281ab196c09f80d4821f0a0c19480e081ab1bac59080d4821b34ac71540e1952a2d8c4df40d58cb61bac37240cf861e1c3205dc3c10d19006e2ea81ca8027004c00d851d0de62eb200dc0e11b52004c05d864d182a1694296801b00ce033c23f401b8176006c009820f0a5a0354070864d1b52043460a85a5001e324a086c44f07ea2ab2070c0bb135e035429680130c9a146c41b8b0300223a9a06ac52d0036004c10780bb0c9a01b406a8da90b4a097474d868d08fa11fc1dc8e6681ab14b425980bb16ce3b5a05dc0d50a5a006c009820f021e13ac6d484e7021a0e6c1c6846f033e02ec1408a6d1aba03843298f4f0cb215ec0e28e8b0565))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c595412d92fe28e44738aad11fe1a9409686e90dee26bc561c2c312292afe40286d0952b032c1448999152a0f0c3534aad94722a6616688e6818700540618d1490970a24425869e952b0ad407380e5165602c40b2489f8ba227d444f80c5818a37b22d5c1510b55292e0598cae8daf339436b4a458cae16ba44fc89f14951b5e3368e50850f1a7414282868cdb37ac274806580ca11c21f8c3f1001e1aac35c866d011237ac65d8471152a28e452286d71efd2a561ce8dbe948b23f4358890487e30fc44bccba7148a25e21f8caf707e12a163748a819b721b0a047c28906aa05f4370843d164e19bc6d1824918120c24196808f02210fc61f8897b0d6e253a533c64d14c7148c36f4a618ee222aa52fc5351aa5291635b894c8a97198c3328010850f0a041438e150a9529061ee8dba944f079c46c47d38d8a2d343e9481d903a24c2508c94508ba24d2005c00b142201a41794095812a2eaa508ce1d0a4e335a4a3cdc9124e1aec4a34a0786923baa44fc5d10762269c21e889e93ff17645ad49e58d5a28743b886bf09420c2c075830491cb239430a88e08b5318c4024454b8a9616a2364c2ed0d9212924eec4f914c927462e38bfa939f10645c749c99a42346c5768010815f02bc62849bb9a1212824dcc39300a526ce0618b3e8fa71b0c5f186c48eef13e451345298fa618ba033ca170d861b14004813500cd149e293852887a30f4415045298a520042364c7450eed061e6948a7b030e1b224d8c1cd0b9e2d546ee8e09193d194667784370c09193e3278651002126be1408be51406297c31a42698092131c13440a980de02a24d6c283060d264e14189ad1386264a4d6c28305460a0c53d808b10de096c5d5499385060a8415188af06020c1c0a489930021265e29a847e9327022c09281110a5631dc6c8498f9a0229d24c5c41308e926261a88cb8898b01bc0388364870f155c1c2838700422b8c22e86b314aa18dc3f687431b0e1b340b988050ee220c424f808508421c3c3c9860d07c50a5e0b985b50aae131426486231952161c0b982971931256e183830102920d9a4a9c35906ae0042447c88f08e630b4055c0ab175524fe10a8f528b1b16344c149258ae60ed445cc47d0a42227e240847b08f9223e6c58dee89eb02d427a847290a739047a048378ad2171c419cdad178920762858932902f242c25e890c902b2f1c36647eb8c9630c2080c101096d1fa654280108fc707342e787e28fcf24f4263894a8caf195c32a80108fcb01dc24247e38ae231123f0c5cf03ad1f564c18afb13091efe4b385c111d51ee62828a190a4613d40698cc68f571bcc29186e48ba700dc2e947a588ea1d5620981350a0100661d480188e331d243f94167806e2fac0658ad7028a059a019c197006607344cb89e5029a0adc1da8d168deb14dc29a8010847b1b3411e86d08de317844c746dd8022149c68f46858ad635da31dc915121e16d448842f386ba00420f4c2cd11b902e66b386e1087a1b8a044c63b0de20222054c07106cd02263428a1701721ba4096828306521bd46bf808914f602a41b3872b08fd02a6194812d142e1bdc05c82f3015218ec37a8089002a35fc38c82830b2e27e463b82a103d21a9a31dc32905061b7417980b9002a285c37b8a710c761c661948b93009a1c62054ca170dee04b4141869f01521b742b48d3081530a0c05c869f05e6005450b86f7025a0ca437886f51afe02a438c8b930ae234c238cc05109fe299237ac28306520a8a378c68501720bcc50b86e90dee0a0c19480ad15d628e41b18f27115e0d9c1838071011e2c4236ec0b9065202b457581a9169e11ca179c0b9002e005450b86e91bd619b44e48a4105e6227c602468581720a0c1948a330c77022c15140b994ca04b414183290cda33a405c8b4f04520a8205cc63b017119ce2b6869e817302e4151466d89d237aa31dc133054504b619486c505060ca415180af1a0a37ac052863b054205ec11486e9025a19b40368219175615dc029806f0dea0fb4301867316f22644457466d8506044453d8367161918ee14183290c7504b637b86a7025a19a60658b4a8c7737045b746358d4e04b406583c3090517f62858ba2821b148c086410f8dda289c08786c48bf71adc3f145eb8dda340a2e9c4590bce0f4a008c0111d7516fe51c86a50db62b822d6c6a50d4e1794380403588ea104c2394019806e03240628019006911ee23d814f1789050e6d68bc5029e1202096c28115ae2f940a1812c8aa3187c4a6454b9b1a16b215fc9f50f6203246ff4033932e0ed40e685c90ad22c240cb8d7100660a2c5a88d6f057d058e2a58551025e058a03cc1350aee104c1bb807900a5169e44a800f1169168e488891b0c6e142c35986cc8a630134280452d8ae2278a067c311019d14765dc89868a3730843ea8f668a0b148c2a544eb993634941814493921a142c485445b9e8a0c0a227c92912461fb4492444594f60d9a219c04b1ece1b3a1f8c6b10d66251a1f3c28f0f7d0f460d48052879f07344ff43c1971225344ad84bd127d0efe37b8d028777159c3bc43b9994202cc36083af993a0d7e1cb8478864715c42e98e30855f1a741c04269928a099630f894883bf25f44b789bb12ed02f600780bc803300640cc8f0d151a00441d683d0839706640e381f081d302d46d380e8838b) (ReplayFast.packedGroup 6 0x121c4698941073626347c347998ada0292342c6850e062ffc6e389408def0e942108427093d1a167c389848c4b1d3c0ca45bf8bc21a1228ecd850a3a1afc4c34101826a04c408083f70129106e46e82cd11e9095e0538474836f3b4c25b8f431395037606e8eac82ff122463840dd901e14ec58b8a9b038a00c45b0817f0b7e1bdc3668807100a20245718a1d0ee21f74312883910ea22c44758967129a25c43df80dd04ae06dc33f86210c46106c22387970f321c2438684c901de20c2312c0630c4a187c44e894512be23844148bbd1422131c2de86270cfe273c24f46f7990a2a8a2dfcb61038a00c4061894912fe131c6a3844f0b7e103c4c9830b18ee27ca2dfc97f038a351c227896301862bec30a830b132625d20bfc17f04d3239c16c8ad0836f06dc32483451a3905fe2838a9b168605fc6438a9b16c2071401886370c3e251447084c704d20b0c717426994ee113c0188a230b7e220c3bd833d04d20c2c4c98e5082ff2a6c4b88ebf14461bdc22785bf137a05fc4f146f792ce271475546518bba15ac20f87f10b1e194430444378ad6107c773858f19de0e641c7807117a210da0e2ca9b11da07141668904838b203c4768f79038a2c1c65d8c7716290f3620883cc872b02cc1ca46a3814e11ca0e2c1c50df6260454d89690dee383a0e2ca9b12d21a8c2f18981184624140e28e0e886f1814304843707f12c66180835306a2004258bcdeb1b092c5654d8e029607029404a4a4b815a0a8a4bdc0eb012917162b985750159103e35385c50ba2103a2e2c5c515ee2b0a2e2c98112f62c0c2e2860d182d03a60748a4a9607386c4b94ac38bba3942551ce7912e1286e4f6855d067a286c7464a878512032c5f28d15153208546688a871c0e10d43054a8d8c9618124e5c9cb14f612cc25b84350021272e08589ca945b1754551439588de06a4516847505460e54679446f88de0a92149c0a300020a4a4f6cf030aba0fbc27384b703ba3b4a4cac56d132907ae5a7832f03d51cce2b7873283d72d3c0d481eb054e11be34e899519e507ae5a781a908de164c0f5873282870ec40a141ab80a206aa0a1c9a70ad2171c0a1483793ea032441b847c91cb1b7c37083570de9216e2938ac28b3b12245684211889e084474c4077851601da108c1751abd072e1278f38831315c4563407d90b61af403e8b0282c30d1c4f6407d90b61af447285e70b3a2dec243807d0916072c0c4401987520eb401b801901ca039c052816103322a3400841cb90b61af416382d11776084401b81cb08b22e541ea8375014a3bc40724b119ac20042445c52518d9167642d86bd11ca0b7416885e70312084444580370166369c4e08caf1b16346211dc59d04761662341c6ef0d06297c5664abb814e03922d8c6f3166e149c36f42b19576034415885730b612c162908525002116be06884808177195c52385ae803707346d581110b9a2d546ee814d0022195c1218b190176006a218c68b086219d2419c1e7089d0eee13b83ba818b120423e80c9018a20ca472ce5111ca2c1447548e591ca3944582c2db1607323473746e58a4e1b920a3cb03028e0052581cf8b028e005a576c5c9017924be28a83470da124b618e8cc0925321ec056492786ee11c2227c80f089d0c8e08883229247175c4fb444f9536113a48fca15156e3c34399c56d0159024e29180931431113e2278b3b1252248c2278aed0d49113e6468d37125a113c336891e889f24bc69b892d0e6624842488b03160a201c571844f0742249c51c89991c65249e4948923147211f42408e330072034c3068539124e10bc4358a8a8e671ccc581cb03117e24742448921141a2f6c78c4b03960628e416188d896072c444838b03125a323469b4b03941a26bc58188f096232bdc4918b3b19152c3e2ef8590961338945384b05978e142c56a4b0394720b3446c49478bb21a223d1caef0f461ae635c894695df24b4439800f10791e8e3d1892f0dda318447886dd16091e8e5e384e30d8e2bbc3d188f095df0a545a686b5178e3a8c2718c6311e23dbc168892a80ef280c5f581c900ed2bb63748f7295d7069427c46b9801e1ae236ec6ed0dba346c29386e295bf15cc2ba8ea493e71b2c4f9408f801e023a545ce251ec9281e3588a0685170a2c545418b850a062a4c4c2811bbd067e2da819e90ef0a244c4484185022f921d5c65d15bd04461d58e24815b02b45d5410382062eaa083c107175503460688baa814f029c5d540a5814a2eaa045c08b1755005e00b8110802b00540884537850221dc29b8535148e0ad44208b2f14d921de43b8aeb05022fa415a4aeb86ba291a43bc30f15a611fc0688b5f17550c3e1408be50196280c1ae835b177e389c60e887703b20c3c5d5419b833617840f74ae7806e039a570cf4514e12b563668ba31df52b4606188cc959b1bd4561cf8d00211b7668d835d0db9062e0d0818a912721044498baa90e72f3c439892c95331a7415b81851a2926ce4d98d14909703a4029463581663b8a1e1cf011b5104b64f28804818728e44738ac3078604b444f8a9b0512030c425885a8b7f0a240658be51a2a0d546688a89160d0f0e44f83c313023bb454c88ff13de0a040658a030c6a16fc0e78d14878704b4494817511fe1b2c35e889f0d4e2c1c77680cb0502280c15a8a891a2a073c5a3828d0906)) (q (ReplayFast.packedGroup 6 0x1943b289850066245c3bc834901b100ce05e8065130a027c0308a1d0d5e0c5c35f84070ece09bc14c801d013215f408f80a3194a020c1a082cd004e23a4019896e81b317d434040a38ece09bc18b8299143a1abc35f846b05a2019449e80db0132019430e8be712ed020e3b3826f062e0a6450e86af0d7e047c25d809700ca027c3b2846901060364110831905d604e424b80fd0e7e1cdc05140d9810611a408f84bb080e025c00e87150e72028e05182d7186502663b3826f062e0a6450e86af0d7e047c00e809908d2020c0a080d90145050650e86af062e1afc20380bd013e1d9413787350e721cec38a862b04420c644b482eb069a125c07e40998ece09bc18b8299143a1abc35f811f080e0074032809f0ef2050416b809910e2156c4b241418d5e09bc3bc8a1d00fa17b43b3831705321afc08f840701b6007403080bd00ca027c3b28295028225944308969194a39ac110831917961f8c175895f0102158c2b087110e261d0439c875d059205be66080a28283287435783170d7e047c203801d013e1d94137862b18fe1c5439387410e721d741498f57098e07a206dc06100ca0b444be4061813e1d943b38a1d0d5e0c5c13786bf0c1e189c203806108ce036c26681410532007438a87270e721d7406c82928283036c3b28a1d062e183c35786270d7e101c04f84cd003e1c9c3ae8141092e1d3c1378779059a05ba06dc34b05c20a5450e8065017a19dc30f86af062e1afc25d806108ce1d9c137894b12ca3be457681911865018650e809f00ca0dfc41a80bd127a0c6c3ab873b0d5e01844c280db062e1afc3b2876704de0b340c6829908d2026c0f4877905920b9a1bfc0db0697287430f86af0c4e0c5c30786bf0eca0d2c166818d023a39f40a0816d196e1d6a0c6c01f143a187c35783170d7e101c313860f013e1d9413787150e4e06343a0874f0eba1de40ca8141010e05b47b841e9943a1abc03083170d7e1d94137846901361de407e813903d10d2e50e86af062e02f435e86770d7e12ec20386270c1e027c3b2876704de0a5414c82d7003a047c5e587150e4e1c8c3a087390eba0a4c234809b0ef207a419e82c910f23bbc4a78ee103ba38945aa8cd512e50b261a5834d0d0e0dfa0f4c68114d607a434340db943a1abc18b80650d7e101c313860f013e1d943b3826f0922330426687e71042215438a87270e461ce43ae82cd01b60a6416b829281b7287435783170d7e1334203809f0eca09bc16480da817b0b4405e421f843e1a020a0c6af062e09bc1738e7d0472087a05ec0bd067a019405e833f122e287435783170d7e003c3f384bb059e30f446740db831a1de205ec0db0d7a01944be861f12ca3a242b580bd0eca1a0453581f701d61814331866500220b3c7658dc5119d036e50e86af062e1afc007806501b60b443f340db943a1abc18b86bf097602f437985231432153c0a080db08e51476438883513450b7e2b5864d0c090b2624b846502da39f205ec00f143a1abc18b86bf00ca0b445e04065817a0b2450e806513de2cec16f861f12a232244a2418d844637f40b740bd80ca0b240c68a1d062e1af44b481c50a3a187c672898080cb063400781c516f2063405e806500610c8e6d685aa8593063450e8b85038a003c4f786a70bae0b2416fc95719122522164c2c9143a1abc18b818d170a071435f84bb13de1af400783c1185a38943078a7117490b2635385df1a7d07a602d80fc831b09bc50e800d0eca0d0434081f7031a0c8c2be807d0b4e0b34535811d080e0c64365809f052a0b840f4849105be204c624853b144d07a650e800d0eca0d0434081f7031a0c8c2be807d0b5a29ac16f86af04de0a540f482c91d09169e50e831708ce32f466085a7006216b62b88a8c8b4f07a4672894289bb28740068765068229ac08e84070d5e09bc0e187790a76125c26e4323831a0b3416f8b3911c10b7e03f818d943a00343b2834114d60474203868104de0c6404f87670d5e0c5c0c6801d01021c9c391871f0eba1cdc39d82cf0146356423480fd00b61a1c3bc418d85320b34167801f02da2b44393861f0c49027e3b38a1d062e09bc04f889105a222b4191800d05be12ec454861f0c1e227445284730ad6025c14c82cd031a2c3c4404323916a169c4f78c8911310b7e16888ad0d7a1b2c16688810bca27dc2d642c98aae125c3bc4191812e0a640c68f3b0b2a15ac7b6409f943a2c4c233876709a2131c44c889505a222b40188191013e227c43e419188ce00c402c805700aa00fc01d803d062e09bc14c89910e5a064444086d706460af4444416f8afe05ba154c281140633145f2407b871a01ec23a40bd801e071403f80bc8537068c14082a5021321bc05640bd817a003c08481c4817b02f4007898112d213a470740bd801e02f44828c2305362e144c2429b801e3e1c05ec00f0f32379c3f881a9034e26fc6b681c511da1a144c282c905be02f415488291236234c14d84130b1e15a44d94799801e1e644c28b8503891e66099800f0d4220e40d081a9034e014c6b688ed08261a1416f80bd11a61e642c74839801e3cec2b6856f014a3d6a414c00f0552343c6ce87f19c763cea154c2a305520a040d38f90817b170c05e47bf8b9e02f21e6c98d08e211d44238039015a014c1d483cc8d0b1a144c389851302257430f8969091a) (ReplayFast.packedGroup 6 0x8b601b80e883e700dc1328053085a0e340f881c71de22aea0f8c1f1045a07ca132c39708960f5201fc03f08362bdc4a641c58af2071201fc265007e28344a14265929a00fc4a18a9b04ca2512092c28305460a8445789ad023e35fc0928015002e0292198c35315f100fe3508331007e14ec5834331953625142a88331126228e446e82d9059a230c1dc88f486630cc44858a3905862372198c331129a106e54d89450d4e187c2f18948866314ec1988089135e2fe2198ca390835099635286fb04c9053e1aa86e1087a37840a78af8855f0abc7a2413382660cc4151471186fe1d4c0e0447b8f62269c4fa85cd0caa11ea387c1a913e11c3671280d11a291c2e35383970792212a384c78f05ad0ee6352802d077106462f081908e0f17840c88c2e8daf14d43ef453180a214c2357c33d10c51a1e1428e588d030a046504663819e0b9a320cf231e8d18b627d83971e3d170631685c1105d18b647385b912d911be05981a708dd189e620868c85e70d6c1794625834e20aa294c0430a5113662b6856f01490f1e243848b12aa01dc46541018512040400843c3834e2dd402240918122042c0368a5b078e01b452d847c812302441fb8577078631aa080c3531b25024608580911a163d141b18c9a812302447a28151029e35140808c6a81233d1403784d902a2351408580908203042c1818c9b07de10fc08080528aff0adc15a81b30afd179610a8dd08bbf38940ce81a31de234522ebc2930e6116c630e861b05ad16b625384a308ca130c18b45ab8022291c123818a8b4f056c0ab8f5905ad15fe19e81448ac710dc16b45618f821f1450e880900c624bc28ec34d05ad051641287c2805700ac0a2403b807614722adc03b00562902067c03b019d0a5e015803b052d094e01d82528a9f00ac5ea40258056009228fc02b0076147a28bc03b0056145a29bc02b007632b2273c02b0076225a26ec02b00762b12076c03b005603b226ac03b134911960158464899f00ac61344cd80562fda260c03b099d001e0158006895f00ac385446b807600ac3d4446980561c3a21bc02b0e0d100e015803b133d0dfe015803b0e5d0d3601d802b0e110d2e015803b0e2d017e015803b00bd0c6e01d8714863300ec39340438076010a18bc03b0e450bae01d870c85af00ec38f41f9805600ec0fc42c991f20b34470427f805609fa160c65b0f550afe3478b0b04c50a4e5da892a8447179c1e5414182822bba10fc1470901038e052845301c5020e15f83b10fde12042ba8452805b33cc0598082805700ac01642038cae2a5a062c5d507620312015c02b101e2192015c02d00561a92016c02d10e1065629a8da0805b00b40ca41e98a422faa0c6c459128d00b60168beb13320ea41d68e2517ca05445238a03031900b616e8842805700ac438802d032b0b1c426402d832a21d40168849005621c416e82db1086211403b8e3710ba121c42a419580561af4016884910e20b7416d82c710862114426807710822fac36d86fe805b00ac1688870805700ac16682228057065443c8a9b10c200ac016884903d221b437d885d04061904434821f14ae16e4111ca391089087e43c85970f8a202410f8851174617f428388591a7a1a9a10fc283197621d4354859704b61a7c2bb821f10b2142c2a986d1109a0cf40688a2a843f00c450d8ed3015a139c3fa8da8840732ec43a86a90aae165c015802d0b3e1f14404804b0d9e1b34227833d0a162164018861513da21a20f4c19510f22a6c430802b0c3e18dc52a88750f8a0224404804b10a107163028215188506563778a9b10c221b4374861f10e9064e29b8ef68013069c00485948323282c0d28b4e823700ec35684c10d7e127c25082250806046c652418d85a221220b7c56f0ada095a0a2c2771f39050641e86bb1299041e1ac830316e221bc08341398b66163c2dd40ff842a083408380ff07da014a08fc06d00de2c644ad403f929232ec4a5403b807e22b401d8a39110104761d8883681b71bcc2d88b370cb2216a051c10300a5027e0c985868133178448f407580ee059a01fc03b110200fc16e82c710fa059c44440598bb6247a02bc5e10581015605988b7034637a201fc03b11020b7416382d110fa222403b8884807700ec04f403d97d62b5c0a284d480770474458803b15ee22d201dc0db00aa015c01e8059007600fc04c882d023a22c465d88a90c6e16f403a87d714121f6c571855714aa2ba40d98889014602243bd888d067a1ad4367411d991a22a430f80db9536227206cc38d08e102f620f8437095e080a051c2cd1109027e16d88ac81330b6c40788ac810f034c7004083871a11d2032c3e90c0d01860568472806728e40e2401f817a007c0328985052a3e1a00fc2d1143a019435783170d7e101c0198223003e018404f876504de21c41a0868114d605b408e87270e2a1c7c3e887ad010e1de424b8bf70106078426e4087844615fc2fa862c810700cc50e82230d5e0c5c35f8407013e007c393875d0e461d3438a87410eca09bc0ca86151eae021c07e805b0272087a019c76704de0c5c14c801d00c2027c3b28a1d0d5e1afc203811f013215f404180a30e2a32943a0873900660b5c3bc85f505ca0bac09c808102de03f2019c09f00c2287435783170d7e101c3b3826f0532007404c857d023e028c6528083017a))) (q (q (ReplayFast.packedGroup 6 0x364048818910de31cc38f4189953603640c2c66d028f01f422540d9851203641aa8185136a3e7c15a81891b26051c0268127073d06260c480d906aa0a240c282b5011e3e7c4f7886f1f163a9452887a508e5062606c8a85011d061606c808f150a06140c480d906aa27bc144853104ce04d40d7877b1456051c184824503b2270c6c9426786aa0a246048a510252051c15d824503b2270c10c41af826a0cea0c4c08f0512061434f818901a20de4238418981b20a241aa82b4830b03641aa8af901b20d541448a9303020f9c5bf40d981b206bc0c4872d0512061434f857301a211fc2408e2318e906be06c844b0e5a061454d808f05121a7c0448cbb147206bc3e8804d04ce15ec54a807a84cf0cac10682330c82099a0c2c28913aa28e40c241b1997631ea0c2c18501b2112c0448cbb066206c41ca82f106de0f921cac57907290bc6144832d05e2051c15d436f830a0364225808906de15e449f81b107290dbe06c844b011232ec1668d568663023c14481150d8d061614481850d3d0a36144886f04b6034206cc0d906dd053e178809481b303641468533011d03660ba814f124603644598d5481b3023c5c282890d4e16241988d8b111e068406c82a086630a24028870e829f05d40a788f9147231dc03e428d831201f20a7c57d0d7a2f6c4458d6100220d443a48d5f0ef60a3412283e8811f023c2258169029e0374164c74911e5053e0478b07011e112c0b4814f127605a430f83e2811f2a6c35e872d011232ec51c8deb007e203c19883f1081e2b040478033078a142c217816b1caa12f43de845d0d9a201c402869515c61d0c3b884011062127c04282c90b82296421083710bd110be4078331011e1af43968a391bd6288c5638e230af60ea429c8379133210bc6e143319bd62b1c12d85771446034454583ad06621af439680110a721ba468d47bd92d62a6c0b4844b19761ef2047ccbb0dd2023a3edc44f12551f5e01989848ac70f7c1ec85628fa32d3c05545a185d616823d8c281193a26241e846fb83a6207c50f80a489b315bc2b484d91de21bea3d6c84105e6032c4cb47a985060d544c48a51028e0ad23a6cf51057510d632686eb086a1b8237ec61105ad18ee5b5845289fb15dc30140a38146180a1cec2130de9045627e811480d701ac008429f834627720b1c45902c50366687839d0b260a7c23b40ab81b202aa030c0d900c1151e34585470d190fa61448b1907cf0f9c18440ff849e054421e80108147084c10680ff00220fa46b980a28b0f18a417543979442018201fc63b0b0e00fc4a582dd072e230a31dc03f129618ec16d88dc8c7700fc4a1894b17fa161c01f8943129608b424688c28b0f161c47a40cd8bce03322d1c1a70e9a28c2293c5270e0904fe2f0813e8b0f00fc168894a89271bac03486f519ae274c1794397807e252c16d82c711ba01dc4854395851e1bf2191c5690b8e0c8c40189e9029a28fa055c47108e60e5c0558052836f13a41ca8f45036d08ee2ab8a5704761c420f1ca3911ae078c16c88bc872b13a40ee41e383c6124c47741e38d4e078c1ca85e3077238ba249ca391a7d078e3528a9b121e24240b4891919762454396890d0dd2246c4078911006218ec2ab890b102e124c2d18a39100e235c0238ae3070e161c0f18a548f3b0a044e1446b8d6e1d0c23547998f32337c32d86f519ad1e665a7822f1b8e0e9c17985cb8b96274a21ac35906ae004432c89d3086a181c17786c48ecf297c59b8acc8eab24f422e85fa8e9f237400788ec8b5f0ec42e68ab9124a16ba3a6c4d91c751d260ba872c83e717641cd845903e60f540d2803883e7362c61740cd83e60334008473d89b2164239bc55d1d191cd66de86c715d6107a377c27301f51096008853908fe363c592847308ea1d5453d417597b628e4377842513de00cc0ba844f052a358412d8d3f0512222c511886f00222d14545887718ca11cc5418d428ddf2a6c03e442582d21af4212857d0b3b2f6c5b0442582d20f8e54d8934859715d42b980a5059505fe008852102c505a654d816917b628e435e846702d203746af8aad059a324206ec9ef14722f6c06e416982d20f8c0bf859c8803008400e846c82ff187c54d817f14723cca1f1cb3b06dd07560ea86f485630edc158848484ff139c13f417f86de2cec0bf86a701962d245a580e482fb2df4386414f8dde053c0be436f991a1cd211ec50b08ba134435e800d063a1fe43f98afb0d2a28243a486d1047a24bc24f84a1104e0cf421280eb173e0d342018c9b0f061cf43c080530e5e045c23680fb06de1004139838917ea0f8a39ac6bd1d5905fe0b486bd153605fa397c081023203ea20ec41d0a8105a654d81688ca3003c3284169991a2672095c12b02d11cb6506844a8bcb071c2f2472789ba0b5a20ec41d0e470d347894447888e010c3ce471f9da621dc38bca2500211c560a88a468e273a9423f46fb956e3452350c3f90c0d112e22586a68bd312bc63e45d18c0a0db6122836c889717a4475844b1cc505e60bc81d88897112c2f18ac2889717442f485dd18ee112a2a8c86f0e19112e2f48c06885b15b44f1442b8ada0ddc2c74285850a200220dc75908050f9e09381468137026c0508562852310ac148426584522d3a08ac4fb169e13a46de811507cd04be1cd816f164502c6058812f1721) (ReplayFast.packedGroup 6 0x2ae01780b703b900be007887301560fdc50980c3096e1aa43eb83351b5200ba055c00f10e63d14055818706060c1c49f820d13961c5c074c151029a12e44ec80948157003c07c86a90fae3e1c016800f01f21aa43eb80e910e612441928d0f064e0fbc0e282db1daa1d3c6b6841101561a1207cc02d01d2003c4398f4513060b7416882c711a2240c48c80f91606003c43980e901a203e64f3843f07ea3342074c00f10e63d1407483f50bfe0c240e580ff08fd03a625c800f10e63d1407f83090426296a061c00f10e60fdc25b80c3005a260c6b68da91ce9030e2bb8f00816f003c43984ad01863b4c2bb8603001e21cc0618ed30aee12b408581d1001e21cc0618ed30aee12b4082843b016d030e256800f0f4221ca05bc7f708263c0402940ab805a36143df8d628123084c1a880b6811f1acc25340898f56065432d8010807b02141ef83d904fd00d60168835125625dc07c80f50ac500ce4c68413194222dc71b8d0f1b3900c60f6802d805a00c40f18a3912c100c60168089006a113c51c81e70066119c407803102d2112c016808e8067024451c802d00662a6c2258c8d007a0b4c76c403d81121a9c334803c806728e457b8032812332340168035127628e478e80911eba1ba42ee89c91db902460168c8d08962e0c3288b5680e7139c0924033806a113c04481e7005b32340748033077200b2019c0e9101e2a6c3528073158202440448035089e00c401f80c302d2117422586e90066142c12080aa818703a454d80731dba030a084c00f007d03a654d80e9101e257c0398147101e01cc0d840e9821203a401f410980e60612074c07302121a9435385b30bc63844039840f0922203c56083f10122022401a80330a162b544038ae30b3616640d983a113f21dec262814d0a7211f2039c07301d2042651c885e81d3203c51c8a9b18ed037614e810880e701cc06e86a50dd200b605986a7011203a401a802d079232841528d9d08f103760398c8d1536030c35286e9089605a45ac4073953628e401a844f00661ad4044880f01221a944d780dd0e02078c28d80c3077209d4018803f0a1629f440287650ee201cc25e845d093e09041eb855515e2180c304843d168605d2039c073126d05d60fb88af155e0b92092c5ad097e128a081c69d05950246044809114720b6446f40dd811232ec583409194720242055c9af03c5024604880ab01ba040c007808e8207022406e80351065037604480350122231435286e9135e36d2055c091011223141dc808911be0b3447b409188961a9c04485e315360d3c568408f8dd2022401a87d281131cb40b480890592022439686bd01b902265ed8a390e5a1af401a8a9b011209a464882c305b2078c63882810c6a32840598d9d04621c2c23c408995361cb435e89ef006a084203fc17b041d019620d8200806b28e401a8065089500d654d807d153601fc3968169006a0efc2ce407f811e00d4044844b02d201fc341893b16022d62047c0350112112c0b4808f04a2078a03fc089089605a401a8deb078200fc356808f03c600cc40e8a75100a287455588f30d7e0c2c0488b0100fe00d46f581248123112c0b487011276187c5f08934811328e4032c089011e25840f140358156019412d80350122040c0d64091871a211a01ac25b015601940488053006a05d40c481ad9e8a2bd47a441898122014c437839107da0ea41574175811621bc2bb83ed05fd024612d8065041a02442388473035a1a747a283771e010246032817506560834028809119361a747a28f01136e0dec28081b708f90246032817506560c94106805104b60bd45388189012105d61068301060a1a747a28f01136e0dec10f40ab82ea02ac7a2869d041a180c4cd83ed108e014a055cbb102ea0834055806503b20c0c0ba820d026a014c209847502ea01941068b4f03b221bc49484ea83b305d45d8886f041a040c045805313162ec4437808b08e505d60328bb102ea062434e8f7b1e8906264378ed3061105d60328bb102ea06240d6c86f01160c220c4c1890d3a3d14493860a831305d40328189176229a43028d0f1b7a1a742bb808b09d505d6239817503131034303417580ca11cc67881751e92266c23a417580ca014c0d6869d0ad618f4239809182ea1402032c08f01220bec17e814910de096c769808b031211cc0328a8509f602a4350406581220bf412d82fb10de022c0478149031211cc0818ed303b202a44f780650a010766047809105fa0bec437825b1da6022c0a481890c0e03661fc8cef081a11da048c25b0122023c06c886f0aee0be41b181890c160ddc1bd83f308e211f44a98539036f151435240d99e8a3d240db8601060e03645408dbd0d82102c23840d99e8a3d240db8601060e036404881d9173e0d5c37a8d7508f906de0db835906ae1b5c00841b7836e07646d88b4f0d8e0bbc30341d9811e02a45708f4501b202440ba81d906c610920eccf45011e029c35180950a6205340d7844482eb05d422541b7811e0d8c0c440d9850621bc047825b13c624a404a814d01b2062430382ef054506262a58cb281b318044d68d0f081a102c23b4091811e003c048836701b2091c4d68d0f07de362206cc25b036e112c06c84b707ee2b840c4817582ea2f6c6af418984b606dc0078b0681b3003c12d81b709be2c1a047c289011e)) (q (ReplayFast.packedGroup 6 0x42e085803e873b13a401f439587d600fa1c8c4ed007d0e36297803e870f146401f437b89ca00fa1b7c4e3007d0d8e270803e86b3137c01f435787ea00fa1aac52b007d0d3e1fb803e86770fbc01f43358b6a0e1a048c6930121020e062808282472ecc07d409b8bb6048a007c00f0f51007600e809a866717641e1433180a21fd2010c0210a9d0cae5828ede864f33cc26c428f851e179218fc56f0b550bfe2b78ee485fb15c467d42fb9cee060217ccecd03590bd627d8a3a822b0a3c08a418b8ade062a005c6eb00150bc662e814085df244c0d842df9b9606c2169c84f01f50b2e630802e85730e3c62d40ff819603fa088c0370baa044214ecbe50e2a280213fc4b5007d073616882c881ff07346ee82b90d3a38941da8e0d01fe12120f8c4b9007d04460e68111145a07c46658b54848f032c5f58999160a07244d58a01048e093c34e8e2506f6182a0a3c27f005e0b7445d88fb179603e447e829d007e0b240658beb0a0e148c5828f87181a07244d589b5102a280419e88f1191e20141358a770eca051c01342c985ba22ec5e582af82ce03e2152c12f11e50a7616e88bb179603e426581668527173c529869d136109fe48182d1030109d62b6856f01a109a60d6811b03a216f40ef4267819626aa016c02d187d096e016879884a300b43aa4245805a175a11ec02d0d0908ae0168292807700b401d4139805a04e210fc02d0b19087601687d483bf00b40ef4215805a374a109c02d1cd9084601687ae841f00b445141ed805a3b2a0f1c02d1de907760168f4c83b300b477c41d7805a2aa20e8c02d11d107160168958837f00b441a41b7805a1c0a0d8c02d12ed06be0168916835b00b44be4185805a1bfa0c0c02d130505a6016870482ab00b449e4141805a240209dc02d119d046e016896e81f700b44b240e9805a16ea06ec02d00c200bc33b8959130624f43eb84d110a61fac4b780dd125616346a38341062628a421486490a0e14fc28887f30ffe0d345f5876f0e361d7c1498e6d06d2087417240dd805a24f44ac87eb12de0184429898309a21f5c017867701ba00fc22e850b01d203ec4028a1d0ee22aac35f84a112020c2c0758283161a1cac53d853906ce10e44cc40fb805a256401f850b05c2154c3688917067a0a24420823d120103a601687d701d2154c57f40e9805a1f5c285845d05c2134441a85ed100e201450e877115561afc031811b09422404185831f0c52155c0758283161a0b5c3a18a7b0e7602145f580fb026e0d9a06ec02d12b2260c49e84d100c21f5c01780dd11461afc3f98a0902762fac07487af0b5104ee2838a5b0b163dd436882131da63d1431f40dd8506157406e858b02a903762ae828301d21cdc3278bdf01b903a60a08bb11d1a04ec0748bdf035e284c22d40e99d1a04ec5ef81af14263d14074414185061cdc2ae8bdf027612e41f78f031a1e03a209dc5a51da503a65128a7b142603a400840dd98a6042c60c80e88123127c252813b1a9d01860c080dd012201840c2814102d1060601680dd01220e9a06ec02d00c206140a080dd074e05040c2806101ba05a66e68113845a060a06ec11301ba052601681b08227276c24682d102ce22ea030c06101f2036401840f9805a0e9a048c1850c9a378c04886f480c300b4007814102d203e44b28185030200fc0d6806081bb21ec007828110de03444948095056a0a8c0a4811280c300b44c18bc1005e06dc116887b119e018416285311b36245c1408f8301ba0a8a0dbc02d125628a43f9896f0aae24f422e85d70363059c42941ad8c9a06b428381b0835b00b43268169005e05044c1800f17821d9c14181ad03631b9c3ef8952835b003c01f86f502ea084c658830b0c0e03ac35f83d70e32128a0c2c02d030a06540d688411352391447441ad805a3c3a0cac7a703110616016818500e219340368daf0282003c1ab8ea11db615dc67783f9081a102458586db08fe11c42298852831300b473d41858c9a1bd43738185075a2cf400841878fbe0bca0c2c6f508f9060632681811762338c4e686f51bf206146f187e1182506061d5864d0ae21814007818717a609140c080511aea300c2e781d70dea333437341878ae221fa0c2c57119c61fa20bac6f50db62e020b4cab50dd61b0c0b484350c9a003c09a8333045e08ac2e586050aee2a7c30341698dd610d43268a730d8a1b0c64e86e1081a35f2019c0331a3105460168dcd037e245a0a3c49705cd05063798a6681f319342b582df01f21b9c0a082f90d3d050632680f90dce37d42b582df17a2316207cc64d0ad6180c007853519de176459840d9819612041d683a905e638945f240c3805a39ba055c02d10a5028e0168c2a811709cc2b1402f805e25e400786aa805f022c016802f007e1ab44c1814105060a245c5408b805e00fc3568d85011605042a583590146008c48c40a3805a030a045c02f1b0a050407c808b0aee0e74302408b811603e401781411b0a3d1465886f4811700b407c802f007e1ab40558983028236140518577011614d437a85230426181c06c8e748147028c30240f9805a00bc01f86ad1b0a05046f1891901870b1c4c140b7805a33842938e3e815700bc5d88140805f003c439802f01563b4c10a85790c0a00bc007887301563b4c7a2810b020a02dc2bc8adb13fa014c0088d0d176d) (ReplayFast.packedGroup 6 0x52c01f4035980a27847cb83c080270e7400940018afa030c0aa81b102d20a9430c8617038a00d43ed808f000208d402d80730022022c06b82f51b7a1b1c08a815101a6388c23f408b846a00440aa87db0276022c07c8a6506520a0c44d8b4f0452047a045c13b0fb60a2410a8be480e707143eb850b068a1b4c40587b70fb6055403780730276022c0928141059a0744066832d01621b1a092c28906523282045c13b02aa02a407c8a6506520a0c44d826516dd01ce0e280d71752110417a83ad1b7a1b1c08a8151158e1204068837910d6088c01c405b8fae142c1a286d3100a1f1c3b888070fb606c435881bf0976130c532831b062e05043a084c30ab2016c24a8c8301161d0a02dc05b0bf207ec23281250dde1d0a000c08f0afa030c0aa80350fb607140b487d70a1606c435886190c2e15640df807307ba1b3440388050ed21f1c2fc813d0976130c3638a6506360c6418581410e721d74100800104e205b45f98298827b1f6c0d883dd082e142c35886cd100a1dc43e384a30bf203ac0fb82f51b7a0f8c183869d1e8a0ea458d4073811e055401a87db038a05a43eb850b0afa030c0d886b10c32185c30681bf00e6046c5b9880d0e36061c1218a490b4211243cb879b069a1e44077848f03f20d1c09e80c1035d07e6358850b16e606fc1218a490b4211243cb834d01de203414481f9067a085409e80bf149d090e0ad81570a3907e62858b73100a1dc44038ae3101a1ac40df8a490b4211243cb8787069a0d1c077813d094602fc1ef83a5198628f20c3c1bf0976130c3638a6506320bac18581410ec6100c1a3815706d20b3412c40738afa030c01a87db038a05a43eb81b1054a186430b860d00e6061c0fc82111c162b1a0fcc1c502b61f5c28586d3101620343db85410e4607143eb850b026e03bc09e80bf08fe090c240418780e6142c0df82eb08060d1c369880b0f6e147a039c1bf0976130c53282eb080604dc32b8072811f15f40618155006a1f6c0e281690fae142c0d886b1054a186430b860d0c6200b42f7808f030e07e425184bb14ca01ca0fcc1c50a161dc455f41878bde1f5c32281c50a161ac40df834709ba0b5c261815b09461dc43da88050839023e0b487d7005a18c42be80c302aa00d43ed82a501d605540398a65169e0cc42e2847a80e705040f682cd0526074201ac1c502d21f5c0fc81690fae0d0417081c50a1615f406181b10d62186430b8559037e1d943b8808f00e617dc17d803509761264363830b05d101ce0b487d70682071428581bf0362185c30c808f0f8e1dc4170857d01861ac415285590bf20bc40fe81ff0976130c03981250d8e0bac1b580f705c6100c0c38417193a0f24316408f8ee21d9428586b10c8619142f885ef05a6130c175840301ee023c34c82ec806b128401a8d4c85f71a6424e82ec85e317e424f81ff08c601ca169c6b10c8619142f784a301ee03d428e425b86d207f412c41878fae1f6c1a086b10c32185c2ac81c5037e0504137818704b61d941728ef30be2125c6a6425b8fae1f6c0fc81c484870edc1f4418786821ac40c381f9900a17f20c3c26f0eca1dc41728ef303f207fc23184e682d315f415280c30dd605a40aa86c504b61dfa0b4c57d01860a9437584670156124c0b486df0dc21bd4121868b0bce06220b4c6eb14be196c37a8ace81ab1bdc27386630f1100d63ed827b006901ae35b877100d60f7c24f406b8ee21de4418827b09cd01a60358069016e061c12580d5021e05a415283c518220a9417d82d282d30d6c6f8806d00e20a043328daf0aa1035672889c901aa148c0b4418780d201ac05b86f505e2061c4eb866e830f1bd40c386e685f718344aa848d11950bc637a828118e61a7c2bb82b181a211fa034c0b7050201a437a87df056101a605b806100fa124c034824b0de60bea158c2f3004600420eac2f30cce075415842a5836206b430680fa80d702dc14082a500d6293417942a5854a1b6436d82b105e5040e2ba857305023bc46ee8102854b02dc140806b83aa319c3738d6b00d502de17888f7016e23fc37982a50ca6298a05bc677076623e41dd83fd12060a942e483231aaa0bf405b43fd854a0bc447b83b311f20eec2e486ed0ad2340c3628b4d14fd0eee5e58140876715f433b8d5705e223dc1528d490cba1bb456c42c9874a1e243c684af1ed20d2a152c2a50766050407c86dd05910a961d9806111fe0a946ad43b382820a940e680f9028e002c6ab42a582820ecc03082a5028d07ce09781f318950a9615286f300162ad43bb88ef045e0b0c52188d481231dc435b83bb0bf609e42b18090876723fc1fe8e1911fa050416388ef05e223dc1ff80d5143231bc1d943ff85e2148c47b43fd85e223dc376814101f20b7470f88ba85e3050429d81cc854b23dc0a082f1090e0a921d9c6f501a60eca1fcc45d194e33021fbc2c303a1020e2e68082820715a408143f5880a19fa1f9c06100f90fc63ef80108497280c125884087df2c145f540918d3202421f6ce1f0f71020e5f78082864f15b419343eb892214021f4c4910a710f9e248850287cb124427f40158922005200bc491002d0f8e24883fc87b312441fc43c989220ffa01fc4b7007d0f0e258803e878312cc01f43bf9da600fa1dcc4a9007d0eae277803e874f12b401f439f895600fa082c105007d)))) (q (q (q (ReplayFast.packedGroup 6 0x3f20a2c6bd0976101c26986c30d8e06dc185867705ca088429441018302134410f40e3938a28f2012c1b1023600940aa408f800203ec04787db01c60652002c289158e2a940028a7b020204941d68bc282671b0c36283911b79035e0d9874c811f0654365800101f6079c14089d5011d019611c806481170004099808b0276060407d86cb028a056c3ed80d71501056e0c080fb02b607ac0a081910385056e07d8c2d08e638944ea80a6828b060407d86cb035e0b0c0e881910d86035e09781b6811704cc0c0800101f6035c167814103d6022a099c0a3000203ec099812f027504ce051800101f6005e61b8b230e6603c2007c00101f6003c00b8133011630dc0f5873303022c8c05140e381c62b1a09fc53719b504ce007803081e30b3c0a040e384ea2a62060c0fb0282069c0c940bf873611c4683884703d60f3402883ea802f02ac007c26b000203ec05f8017035e08ac1368141001e10b40c080a30bb23c347cd80e30192013c651401782ce005c1878140817f1f5c00080fb023a00b408d869704d61a4c0d880bf0192141c366880715c60304073845305aa0e841d68a3d01e206bc13681b90282168c0e840f182ce280c15d81e7042a1f6a073c11d023615b41c783a90572163c4cc81d10b662ba40d740c1823a06cc0608a3d07420b542b6838f08560e02064c63b08fd03060d985b30bc2397461d81da817f000407d856f168102c607c813f0329003e194800f1f420622057c6130df902b64ca80ac811f2b2c0be408b985e02aa041c5f907ae0f0a003c6990d26142c4dd86cc800b19cc1df4001800a0004003826d035e119c055807382ce005e16681d0800f050400387db0afa030c53284bb065206c4152816900020014039846704d60a8415181330116059403f8d7f011e020c0298391002e0054052407f935a29ec03f4083835e09e413b826b0546025c15086990fae1ac40e281bf034608a40ce81d112b6029411a836b095e02bc403869515c611b42c080831666046a057c161146a100a047c26b02660ca4150808f0722014c11489ad073e2faa047c26b0542119c1f2805101962b9c38e8a02811701b403f811e80e70844045833d04d62f9201ac329146635fc1514005800e1f6c000846702d20014009c33d04220a245f280aa800b00d40d78001000a117c23081b10ab205a43eb80070026046c01680250d6218640df8cdb100e201457187c700e607442dc81b50f862964234875b0f26325c4ef8421134101ce0b3808b000100d6000800502d21f5c009802d0236001c3ed81b10d6215f406186190c2e071415580350a1e1b5440388050eda2b8c3e38073028a0ab451e85b9017e0e840e8815101f200dc0738a65015e328c24140738fae0714287845f08c200b408d81b10d6206fc0de84cd08d20b5c3ad84d3192e277c20c815b149100d622f84610ab200943588619038a06fc01a85110daa20143e38073037a11a40ae40738d62071428886d5100e1db409b8145055a16e405f80c103a204ec01b8c80806b00940df84d51e0e117c35886170ab228f45588583074a1e243c68781099e0d2c1f081fb13be05dc3e6400582d21f5c009811b000e00040d886b10c3215643a1880719b61f5c0e281b1023600b4450850f0a22156435887790f821d0c3e4802506860d14201837f0eb21e2c01a820102e200141d28a3c806b100c3c086b10ab2277c4d0800506e22acc51e85b90e2100960e2850b08ba2282009c57d054a023c00040078afa00040d881690fae1ac415280c30c32185c2ac81c5037e01cc01285070a1614442878035028203241a080f10ed205b4058840303fa1d0c2ac846108be001c021831b0f2a1d044d080fd00261f32003c45f08c2156418a888705ca063c3ba80070f961e544d040b18ed2130417580b1110e063c267416d8ed21ac42ac86450e861594230814a81e305040d886b1037e1dcc3e480f105ca05b418a872681e3050417081b1037e07f40ff840305d60c540f180eb01e20f040f8803b07220dac61483fa819305040e287d70a1e14440d88559005a03220b6c2ed0bf203ac1eb81f0829706fc201803b05d6063c44340c98d62012c1a0830d100e20143a185650eca11840a582e4806b1f5c0e2850f0a22142c03981b10d6215640df8341006a046c0168cdb100e20143a185650eca1f1c23080c9029707f40ff803a81930b944d083110e1100d63eb81c50a16141c2be8035029633cc1da848502da195c064815082db0ed443385cf0329052e23f869f0ae61a1c7c58adf0782207c1d58391193a0acc0294035850200d2012c57d054a00040478024827b025c4bd4125871a0d540084115850221041258a0301962d1c37d40cd859e0b3409d80ff03a102c605086950ed211b42c28886811f119c04180aa804b06c430686170c3205a400080730fae1ac42ac81c5037e046c016808f035e281c1a48807100a20346a68ae30eca1c6c07c82950586009405884cf099a1d8416b831102b6096c17240b183fe02c2012c58316ee0092058c1bd02ed023e0b48001011e05040f382cf02ce04ea047c2e1038a016c244813a80e709bc0a082e100e608aa045c467015501ce23382e10156016e420824b06ca2d1c69340358a0e1a7c34385730561004e3a382ec800315f4061815500020e74009847300b600d4238405b8786) (ReplayFast.packedGroup 6 0x2c7420a811b005a0f5c2af883b19b5004e000802100f6023c0c080a30186042410881b10fae1ac40078155035e06fc04084db04a602440fb8013163a046c016855f004e336c015880506d61f1c05785f907ae00fa009c1b1011e060408480910506084405080af14f62c340548a37002502be14183bf03420a82050c1090fae06bc0df836b0ada0ddc1ba802b141e00fc013836d0216046c2e18a4481230a0c08482110fae06bc0df8301023e0c1c054831f077e0dac01580270236170c58e837501750206000802100f6023c0c080a301860a0c084808101220c0408f830701520c7c04dc105077e014c1ca845707261052048c0810002008403d808f0302028c061828303ee02446058b1d02f601fc08289b9077d024603d8109030208440d887d70d62003c0aa81af037e0242040c001004201ec0478181014604240618283042206c43eb86b1001e05540d781bf010206a41198c0b03ee024608d802d0abe009c66d804904ee09e4403880506421a543e385b108da17e43c7843707b6208a047c36f14c901ee010800f02aa00040d8845d00f6060404782a5035a340c2f587d704222c7c403869503da05045328283065212ec27c84f70a8a06a45ce8641012e256c23682090706164c2b68712811f008403d8181011736dc0004081844e09744ad407b832a01ec3eb807d035e020401680e1057a0502040c07d00f61f5c0078155098e02040708211041e0122040c07b001e0554263845d00420b840d8811b0fae18740d781bf042201245948321100a16c439d809080f7028c01080db0001010e22e85650e86159c2fa85f309ce1b22020c773100e0102010c0f9000200840618f150549010617382e501ee03d42f881fd05ae1b54289834c804306bc3ed833f04561ae40078155000206c40df80210082302c08d82130abe07442ed8a0f1e2a2a442ca869d0ada06041c183130086042437980b9098e117423582450e86141c3cf87730dc61b7c23682e7039604f2021c181062606c408d855f067e1f5c0168cdb154e0fe440284bb0eca0e1c17380eb078101060d787db067e08ac35c800f000206c405181ad0302043c3eb8b1f100a1d940ca80e1023609441b783870d8e306c1e04021834e065200bc38708fd004e4f0827e801f000400780c30ed60a92007c00103e6028c26b81808003000407d80130fae010400b80a30302003c1cd8021035e01ec0b7804280f71bc41fb4043858a04ea010c7070736042405f8c6f108e008403d870c804326641d48256803b12240e2400f80261f5c000800f021206c435b80410236157c00b81ad0c2618440e28155097a117431980a3030203ec0df82510e621a6c3a187c10fb21e7c3a287c90156008423680970086141c2868509019205ac00e80af0142050468382850732327200ec45d0c66157c35b873b0f0e0d3404084a507be00741d2814115fa168c2de81d081031adc24d8cff0e5d010e04b8109097a117435b81bf093e20c407580810232158c0b580c901ce022c22980951e8a1f6a010c1b1023606b422e855f0d6e1a6c3a284bd0c6603ec0df8383011e127c41883df07ba0e243c187850f0e010c1d280ef01e6167c1a681bb0041023e0d8811b035a18cc283853d019215bc17f813903a209a40f2867e802f000400480fb025e005c09d400980261f5c084800101f6023c0c086eb0efe2ad409a83e509261d9c0d78b4d058607442ed8008811f000400780130fae010404780fb0bb205040d880130fae0424020800f000203ec04d80c101563c3415440c1828203ec50a83270181026e0aa811b0abe1adc1fc830b06261f6c1418fa10329023e08481550362046c2af86b7063a0fe2045c109097a117435b85070dea20c424f8c25046a03dc2ad4041800203ec4fd80248027000407d808b0026009608e80aa8027022c0aa86cb001e000407d81c50362046c016808f004a01040768181030a028c26885db0026097c345809b049e0c2c024821104ce02aa009c1c502aa1b2c01681b1023603ec01280ed030204042ed84d1030a10c4130821901fa0c2c0098048820303ec2ed8a9081fb1b2c07e8049067a2bcc10840fd81f6083c14181a71f06256a04dc5db0d2210c4345824f04920c1418081050d3a2a8404d40ed8abe1ac43658133036e176c54880ed0a0e04945b9825f100a1f1c07e810107560e443608053034a081406f41018d8e00fc6de83d7085610242fc8f450d1a07dc127830881fb0e7c1df86c70ada2e1c6de40ed8bb62a440768105077e15b4215858f0136104c1e140ed8bb60f040f883ab072210ac1fd8f3d0522014a020c001001e022c0478025005a046c0aa81b101fa1f6c0d7834903c2157c35886cb01f607140df810100961af44038805101a15943a187650f8e206438d814500820c2c186822506221b1c362814107560e440db81a700a619dc06f852903ee303a020c3490d622d4c172804103fa08840ff861108d2169c076850f0886292207ec7db000203ec007808b011e00940f081b10236157c01686cb02aa1ac40e281bf0556012c1a08807100a20342b287430eca1c6c23081010d7a03f417282e7008207f411081ff0c2212bc23485a701da1d441b4850f038219f472e40fd86160c3479281408083118417282e703fa08840ff84cd08d21d7c3e7873f04b218bc1b4804102ae)) (q (ReplayFast.packedGroup 6 0x14634e85790aee292a026c04317620efa021c34f09f9010661c803e803f15c432f801e807300e4301403d8c06359401cc33b00a500b62ab863717b9007e1ab8602801f0cec1e1400d820a00fa002c36f078500060008d61000a0a940518181001e0004006801f00161f5c0d681b107620ea47128cd304ea222c15d847f002206cc28381c904d22b9455e401f8002003c00280a30302002c152801f0ad2274200fc00f000a028c0008181001619ac0078005054a028c00081810016120413a8ac70fae1f6c1a0801e801b0014000800f0146060400581b1054a0cf410a8671001a007a015c1a71ded007e00287d7036206b4152800f1006046c66d880715c6007c0ef81b3004207440ec8a03004f0b6409d40218bc22a44240827516da034200fc5bd03a2266409d82cf0902050413a8a30801b002c19e87d7035a0e841d883a9023638944318cdb0b6616f440381d115c62a4451e80d103660ada005c2f31b9d00160078001000a00840f9815500161bcc445850501121144179400b801a1f5c0168001001e00140108a2f0362060430e802717d604ec30d802f0236002c0158ae30072038c0df80410f960aac01e82cf0282007c1d08bc3141e00ea020c7fb101214dc367403d87860f5c2af803d0bf21d6c11b81710ea60b640e040398362003c002800d023600840008a2f005e060430e802717d604ec3eb802d001600ac571855f037e00e44028a1d0f8e018c2d88757138a28f400f803d992e020a00fc01f00770b640e840398362012c36786cd0fb60cf4213828901ae28f2015c61b0c3a157c0df87c90ff2201c015806300961b3402e84230b621f6c2fc875704020f040b583bf0ada0b3c4f1814080172fac09d800b11160fc2005c1810fae131c53b861b0c3a00bc2af81bf046a002c289805f0ac2038a005c181098e11743eb802f055606fc5b988a1043a201c402831d15c61dc424f8831001600f2013ca2f030200bc08d82ab036206fc2838523160a0e1c3eb802d16e6201c4028ae3143a1dc40f9815504a21174263892d043e20c424f8351007a27940b9823f049239fc2d98546803f176c0258807100a2b8c00f8a3d028206cc50a8ab715223502010c00101860014517400d801e16bc00040058002001437c8021001e0104000852100410016000802108a2003c061800500e219542b485c3032e1a343138262801705cc07140058362046c2af800b0fae00b40c0861b0c3a030c000802108a2105c25d800f0a7606fc0f98155043e00ac0068013000a083c10e8049068e010a002c3250009003625d821f02aa17643eb86b1082e01c4013845d0e86003419982630d1a10ec1e983cb00720e647cd400d83021f5c53b86b10282083c006827304e2087402487fb0a2a0d143e5806500760f7c2fc4043868a145a020c06f1512032c0b1402b8ff2201c09f400b800200842288071001e0424379800b0cb2030c37286890bb60afc1f68026804312ec0078001004215142a1804106b213cc2788d8b01860f8c0c085070362148c58285250fae0974015868f0d22046c0168249049a16cc2af8b73100e20145718a1d0b3200341d0814117b212040c580d08083000401085430a8a141c25d81b1037e05541c38523160a149435b845d0fae010c27c821b04ba1a3c34886310cae046c2af85d901f6185c020404396161f5c00781b101860604015811b005a2dcc10f880513ca0924721404181161f6c1a0806b1a95009e028804d07cd008601081550976003c00081b1037e009c06180fb00161be41b786170c321f5c35b8db71e2a1b143ed814106160d0413780430081009e0078001004e01b42d786f9001619d40c6406d801e00040368beb0df2058a013c00f0042055425d8001036200bc0c0807b002601fc008802b046a009c08d87d7005a087c10a847f019604ec0408249047e11f41d085d9011e15243454081837e2714040408f846a05540df85d901020924547408194ee157c22e861b0c3a020451e805f025a1b3202fc61d0a26145402f834d0eba16c464b832100c602740ac87fb0ffa1c943e5849b0bf1020622e87c10ac2144c4f2407f8002003c25d80d300fe020437982f30dc502063eb802d043e0a2410a82b480ff003c0698137004200040c084bb036206fc03f811702be04a42d88153067a08540ea87db0fae0c4c26e804880ff170c2b4807b00263c241f3407b8976014402683e717d604ec44581090fae0144008802b005a087c1448215040a0c0468780f0805715a4015402180420002015c5c30405009e17982c0804313cc0f980c280270d8c1bd8052801f03e403d802100020a0c04780c3001e0d8c1bd8d0f07a1003e000802100f6023c061810903020a0c10881b10fae1ac40078155035e06fc009838715920f041e1811b005a336c403880515c6287403185b1099a05ac5bb83bf0b6610aa009c001004201ec04781810146030c14180270026025c15382850352026c03f402783620004010807b011e060430e80a30186042414182110fae0b840078155035e06fc1858d0f08ae02040488b1d1a0e1054015811b005a0e540138049077e09dc26d8309078216c451b8757046a0802048c10904221f5c0d8840b072600fc1df81a103163c3460581b30b66046c016838a8103343c22b81090fae07dc17b802b081600fa015c1b10d62) (ReplayFast.packedGroup 6 0x3e400881af04221f5c0038009003e00e43ed86b5032a054401a839106761b1c18580430da2010440240438a0e003a01ac09b193a318c1d5805304c2018c0d18e8f0542037c052869d1be60d3c59a81ee802300442438007001200f4006800500622484055814903ce00d45f54011800e002401e800d000a00c448e8011015605240f3887b055100463f1879d03cd0036026800d072201ba006c877051236f4181830706a60834008805306ae0eac006403d800a00c40c14039809a0ca453289ad07560e44741401f800e0024002864b0ae2007c30180430c0a0cec6798c9d18c60eac1dc83a7007200f41058229040e0d841538011014a3a9409581528013001c0028031005a002201ac24b024900b6002802580620094243808c804b0b1c16d80911211001e0028031036e011c03681c502aa001c2b580670d8a1b0c0a080251b7a12244f58413057a04ec3d081ab02ce06ba012c047000a06dc003806700da16fc0ec400780da009408d8083006205540d68005038a06fc02385ed047a03ec02580350d6612f422e86cd005a201c4028007010a1a5457183350ee229543f6846d093e18843118173011e04641b8883e806b01b400281b70136050401a81d9059e01fa025c02500da03ec08d8083006205540d68005038a011c0db823d0a0e142c28785110136050402587db001e36f400281b70d89003e1c8800e8097155c35a8341009609bc1868807100a1d0c3b48ae30eca117c230862314aa0b943108237029500960028031004a027a050c141019a03e204fc06d0142165c04f40a180da00c40aa8005008e007409d852d018a04540ca408380da06b4002823d0c6e020c04fc1410142046a041c04700da06b4002823d0c6e046c2b88631006205540e281b70d860b2c04d84bb08ba142c0418a611009020e04d85fd142e1f6a036c005036e011c0368067039901b600281cd00da03a400281b7047a00c4165809b0106142c2468487189a24d449b88c1058e242414080cb0afd020e0028031011901b603684870105026e36183911af1020e01880470ae20b1c48483cf08a901b600280311266122c16d82c7118a237c088890c808f000401880050106023403684870156073476180470139023616382db011a2432048c14911b502360a488de810701b400280310106122c24388c517de271a041c933091a0474460406d800a00c44084035800a06dc0994005800a00d403680831e2a022c0a04083800201b601a806d011a2f2a036cf15000900d60028f1501f10016002809b010600042b58a6d006a2b1c0ec40358ad629b404885e1006a01b204dc09b1796026c041800505022b244d4809d8f620aa41cc8d068137020c0028047011901b620f802100da3b9c1d483ad169a0f62046c071010f032c145803713322fac0728a890752023414e4083832a03e400285a302a101ee1448be506a20fba036c6c715d61642023c5e1042d00d62b585e116b61cd2002c53b006201ec0538083037e1f5c0d6815501f601b41558087023618dc2ab808b0282001401a86b308ba1f6c025880715c61d0c52a81b30c46280c013804681170b3c166813b048e0742036c08301f600c40aa81ad0fae01ec07c8151032a031408d8005013618dc2ab86b308ba08ac5e68432808f09f422e86370096201c5718a550fda20243ee88050ee2011c14b806c8113155c1a682c90e960e1404f4083813a01ec018808b05b60b7416380bb017e00140418add048e234a041c08308ba021c0548557014e14ec31b8035011203040258807100a20240238ae30e861dc43ee8a050171030646c8247117d02fe0388247179502a605488c881770b1c16d807b01160274053853b0062246c07c8151032a242440d80c51222001431b85570d66117404d8433120e201c4028809008e2b8c3a187710fba02e63f68a5504fa0a5c311806d811e01b428a80f71061023e35985130842127a036c27d04f61c44164825506e2023c07a806c81370a0c194809a815f174405740b5870e11f204bcdaf01a1021e04b80870cc22c12057c3b119cd021e04b8087147d02a612388e2812f15c404b4035806a0d4c1a88b10812f0ec46348096813b0be416882db05ba027447f40a78b6603a41d885711171028616781ed059a028409d408f87ea023a050c11103a1026e14f82a080f700c4000807b0135025e58289a680f701ec49a848b1baa231a03dc07b0142183404b40a1858e245424582db013b233403b88e680f701ec16e88c081370b446ab4097927207741e382ee806b0a0c01a400586de001419d8c62812300141a78b08811f111c33f408b85b60b7416388e1118e091c48740898d6a1e8a041c8db048e230203dc2db058e0b4446d890900ee23ca002c387000900d6420803480cb018400040318062019403d808182820b3416781d100ff0abc09d407b80ca00c40e6406f867600fc026c04d0216193a018c06f0062032c279847113320dd4712888b03d2004460080a7039e0ada018c065006201c616e872080df019407c406d8d261a64252406b872e014a032c2f500d601941408c9d0d020a8c15080b500a6068c4d4406b80ca01ac0e882d9027618d40598681046232745a7835e80d701947948b4f050201ac05a82f500a501ae1d782a280cb054471b819480c70cbc71a405f8a1a100a02ec5e703dd))) (q (q (ReplayFast.packedGroup 6 0x3c0004015801e06fa008c01d001f0054008800f02a2008c00d8061002d008e00b800f1352019c0a8401b85be183c16e88cc8023005c00780111352054400d80430072011c52e4017802e00560078014801b00342014017802e003c4d44017801e054400b8011136a007c011800f162202aa00bc07d001e0044001c151003e005c563828d0aee000c15a8053029d003e008802d00f61e9c02a800f00560b1c018402b805600b6028802d018a1e9a028cbef005b014401680630f4d014602a802d80a2003c01640518022007c01980050f4d000e028800280b329bc0014057845a000a02ac5a30005014e4948002809f38d4001404980aa000a023c73300050116679800280872adc0014039808a000a017c0b30005007e14180028037069c001400f8006003c00885a30f4e000c19389ff1f35003e00f801b001d00ae03d801080433464001401f80361e9c001801100421734081801e80430044543807c803f080c1a980c68037000c00882830036059c08980028037015400c40178006066414740118006005c00d89a902a20a0400f8021034e2adc7928131002208bc0218a7105be00ac017860f153900be2ed8070805702b40014021808e006c0108150803f006c00ac2dd0029006e00f801b0f4e01b400b401f8006168c00dc017003603643d3401b8036007c017801b003e0fcc00b402180d2005e00b80590f4d005e001802b02a2005c7928ab70262004411781a70bc2015c0fa83bd0041005e015801705ba00e2017c2f90c3e048a015c0030036005c16385a30061006e03a8002802f006c00b87a7018a054200dc0030502005c00d89a917ca092c2628b470196287c03f4017802e00ac3d38151003e00bc0a887a70033000c2e985e7003100be001805508de02cc68c898d19e637a41ba847d04c214942a28543005d00ae0158182803f0b1c00f402b8006054411687a6802f013c00b89a9004b000c12583ee802f000c027801705ba01dc00a40178006017c0278077002e176c0378f25156e2b4c0158275004a04c40e487e500a618941de89c0802f000c027807700ba0204001804f00ee3d6c02e805f002e3d6c0f082ab05ba22fc46388c106820c4c2ab84c700923bfc0038d470c8e1fe413d85070a2a2b8c4e2823a802f000c03b805d000601dc44580b5002e2c441d082df0d5e37c2040c5b706e5017e02d804e80bb0b74464405b80060a0444584f500be0a84008826100ba071c0e4832a801f0b6c007404f809e0166001805b1351013e02782dd0292000c61a8014809f05240018059009d00ce019800280ff000c4208a0303a6291c0528f1680e703d42648311024101c60018281034e026450a8ab71e4a229c012813117ae014c179826106f901be507800280db0c3c00140678bb6019a035ca310005019e0018281034e3c9455b814902621cf4689802b114e224c4458dd680c315ac030405780ae000a031c003064e01865368002802f222c05a80170c9e0eb41d48096805f01f4327868e805b00b4243802e80bf000c0d181991b1601aa002c003000a18d2027c07d009b000c140886f0d3e31cc494805101a20a6c04a81270021011e14a80038006011c050404b803a187c07d404781f2000c5e580ff00e1000e07c80470006050404580008007011c07c80bf05a2000a023c1cd0101010e0e3819a80470d4c0114041807a000201fc6150361001e00383f88007000c0a3403d8006037201cc00318e100d6001821e8063000c717402f80062d82016c0031bc900960018856803f000c48c401d8006060200ac00311a100460018338801f000c475400d8c56161a005c38708b2153460f83c08013000c0614007800600ba002c24b02f2280a001c005000600c40038009015602dc03980f880130094003c0050dda024a001c0050062000c08780ab0b46002404e80b0800700c4002800b000e03ec00281090062055422e81bf052a06bc0068061021e06b40e284bd0022046c0748557002a1f6c11586bb067e0b0c398869b0e521d0c3dd87b30efa1d143e28773033e1884311800f16ee296400e800307460dc4044850d093d007635d80d4801f18e433d8679048615041b480cf001d00560188005001a043c055810906520a0c083854b11ca05d4064893f002a04a4363401180620014006810f015619742b880c5015d003e284805e801b0004003c0050062001c005c00b0f5a02aa005c0050dda373c70f800b021a0d74226817e8013168c2e382871591001e0188183021e00160188005000e002401681c502aa0504244800e8013001c1408005006202ac0a480cb17de2a6434f400781f200740038009001a0b84008400d801a001c0048005006200d400e86bb030607143eb815501f606bc28584bd0bfa1174120801f100900d60c181c50fae055407d81af0282154c28584bd0d661174402898f003f1dc42aa81d7115500760068009000a00c401e81c50fae05540d787db0a1612f4359845d0aa60ca414188050ee2128400e80eb027628cc49f8a7b146e0d9c0a6848307522c0a008c5d9017900360028011003e00340a082cf001f01cc09d400d800e002400f800d050200d402783910676003c01f869f024a34d476d8bd6806b00440038009003e1e740068005050200c40aa8c9d18c60eac00e805302763ae40658a990542177c1a78ee6803f) (ReplayFast.packedGroup 3 0x2c0e8807b0425002e0028007003e012400c4005801e03ec0058005007a006a005c00f000e007c0198040800f003c00381d1004e001c00e80250329001e0078007023603ec00b813b001a007400784590016179c25d8013006a098453c400d8022005400781550fae1f6c18984c7198200d46a387ff0c8e192428a80730019001e0078011002e055400e87db0626046c07d8557010e08ac003838708b2179c2e9803707aa0dd419b80290785005e00b801d0042016c0a84021805e01240108de9008a11d403c804e803b003c00b803d003a07440138005801e07440028212803b015c02681508037003c01f8010802f)) (q (ReplayFast.packedGroup 2 0x1400781890002003c008800300c2028a002c0030ad601aa001c003001e012a001c001001e06b2000c0010286003c00487eb0003003c032800f0002000c02c80610329000e0078005027600ec0018005000e054444589b51621000e0078005027600ec0078005000e03ec00d8003007900160078007000a) (ReplayFast.packedGroup 0 0x400780110146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465810 : (runProg 6 (evenMask 217) (s2465810,get4 s2465810 0) p2465810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h54 h58 h59 h64 h96 h100 h105 h107 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465810 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1025 u5 5),(R u6 Z1912 6),Z2745⟩,⟨⟨(R u1 Z373 1),Z3981,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1246 121),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2890⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,(R Z1476 u125 125),Z2379,(R Z3314 u96 96)⟩,⟨⟨(R u65 Z830 65),Z4164,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1687 u105 105),(R u54 Z2553 54),Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3917,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u54 (R u6 Z1067 6) 54),(R u7 Z1971 7),(R u54 Z2765 54)⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R (R Z1317 u92 92) u122 122),Z2299,Z3052⟩,⟨⟨Z656,Z4082,Z656,Z656⟩,(R u32 Z1497 32),(R u107 Z2413 107),Z3373⟩,⟨Z880,Z1746,Z2623,Z3710⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3942,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),Z2011,Z2817⟩,⟨⟨Z480,Z4021,Z480,Z480⟩,(R u28 Z1379 28),Z2332,Z3200⟩,⟨⟨(R u71 Z717 71),Z4122,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1538 32),(R Z2459 u64 64),Z3446⟩,⟨Z919,(R u100 Z1832 100),Z2660,Z3786⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3965,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1202,(R u57 Z2074 57),Z2845⟩,⟨⟨(R Z575 u108 108),Z4041,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1428,Z2357,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,(R Z1582 u96 96),(R u57 Z2502 57),Z3546⟩,⟨Z951,(R Z1874 u5 5),(R u100 Z2689 100),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,(R u70 Z1935 70),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3985,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1255 121),(R u44 Z2236 44),(R Z2906 u118 118)⟩,⟨⟨Z619,Z4066,Z619,Z619⟩,(R Z1480 u125 125),Z2384,Z3318⟩,⟨(R u65 Z837 65),(R Z1716 u36 36),Z2570,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3925,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1978 7),(R u54 Z2770 54)⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,(R (R Z1321 u92 92) u122 122),Z2304,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z668 70),Z4086,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,Z2418,Z3380⟩,⟨Z889,(R u107 (R u100 Z1774 100) 107),(R Z2641 u123 123),Z3737⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3947,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),(R Z2034 u36 36),Z2824⟩,⟨⟨(R u107 Z507 107),Z4026,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u28 Z1384 28),Z2336,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u71 Z726 71),Z4136,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2475,Z3486⟩,⟨Z929,(R u100 Z1841 100),Z2677,Z3805⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3969,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1215 u96 96),Z2124,Z2850⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z4045,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,Z1452,Z2361,Z3291⟩,⟨⟨(R Z791 u96 96),Z4152,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2516 121),Z3566⟩,⟨Z981,Z1881,(R u100 Z2693 100),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R u70 Z1946 70),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z408 65),Z3993,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1261 121),Z2276,(R Z2911 u118 118)⟩,⟨⟨(R Z628 u69 69),Z4071,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1484 32),Z2392,Z3323⟩,⟨Z860,Z1724,(R (R Z2589 u118 118) u122 122),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u71 Z1994 71),Z2806⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1365,(R (R Z2323 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨⟨(R u70 Z676 70),Z4114,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2422,Z3388⟩,⟨Z897,(R u107 (R u100 Z1780 100) 107),(R Z2646 u123 123),Z3757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3951,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z2045,Z2836⟩,⟨⟨(R u107 Z516 107),Z4030,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u32 (R u28 Z1388 28) 32),Z2341,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4140,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,(R Z2486 u108 108),Z3500⟩,⟨Z937,(R (R u100 Z1849 100) u108 108),(R u100 Z2681 100),Z3816⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3973,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2856⟩,⟨⟨Z586,Z4049,Z586,Z586⟩,Z1457,Z2366,Z3296⟩,⟨⟨(R u1 Z804 1),Z4156,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),(R u121 Z2525 121),Z3591⟩,⟨(R Z1001 u92 92),Z1889,(R u54 Z2704 54),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3908,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),(R u7 Z1962 7),(R u54 Z2760 54)⟩,⟨⟨Z424,Z3999,Z424,Z424⟩,(R Z1294 u58 58),Z2285,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z638 6),Z4075,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,(R u107 Z2409 107),Z3333⟩,⟨Z873,(R u100 Z1731 100),(R Z2615 u59 59),Z3690⟩⟩,⟨⟨⟨Z188,Z3935,Z188,Z188⟩,(R u7 Z1124 7),(R u71 Z2002 71),Z2812⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2328 u105 105) u125 125),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z700 7),Z4118,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1531 u96 96),Z2432,Z3417⟩,⟨Z907,(R u100 Z1826 100),Z2651,Z3763⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3961,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1186,(R u100 Z2054 100),Z2840⟩,⟨⟨(R u44 (R u28 Z543 28) 44),Z4034,(R u44 (R u28 Z543 28) 44),(R u44 (R u28 Z543 28) 44)⟩,(R u32 (R u28 Z1392 28) 32),Z2346,Z3246⟩,⟨⟨(R u32 Z751 32),Z4144,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1576,(R u57 Z2493 57),Z3519⟩,⟨Z947,Z1860,(R u100 Z2685 100),Z3827⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3977,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1232 57),(R (R Z2169 u108 108) u122 122),(R u54 Z2862 54)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1465,Z2371,Z3304⟩,⟨⟨(R u65 Z821 65),Z4160,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1676 65),(R u121 Z2532 121),Z3596⟩,⟨Z1013,(R Z1900 u69 69),Z2726,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),(R u54 (R u6 Z1915 6) 54),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3982,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1249 121),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2892⟩,⟨⟨Z612,Z4061,Z612,Z612⟩,(R Z1477 u125 125),Z2380,(R Z3315 u96 96)⟩,⟨⟨(R u65 Z832 65),Z4165,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1693,(R u54 Z2554 54),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3918,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u54 (R u6 Z1076 6) 54),(R u7 Z1973 7),(R u54 Z2766 54)⟩,⟨⟨Z443,Z4004,Z443,Z443⟩,(R (R Z1318 u92 92) u122 122),Z2300,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,(R u107 Z2414 107),Z3375⟩,⟨Z882,Z1758,Z2626,Z3727⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3943,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),Z2019,Z2820⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,(R u32 (R u28 Z1380 28) 32),Z2333,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4132,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1541 32),Z2463,Z3456⟩,⟨Z921,(R u100 Z1835 100),Z2674,Z3787⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3966,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1210 u96 96),(R u57 Z2081 57),Z2846⟩,⟨⟨(R (R Z576 u92 92) u108 108),Z4042,(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,Z1436,Z2358,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z786 u96 96),Z4149,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1583 u96 96),(R u57 Z2503 57),Z3550⟩,⟨(R u28 Z953 28),(R Z1875 u5 5),(R u100 Z2690 100),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3986,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1257 121),(R u44 Z2239 44),(R Z2907 u118 118)⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,Z1481,Z2385,Z3319⟩,⟨Z840,(R u100 Z1720 100),Z2571,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R u71 Z1988 71),(R u54 Z2771 54)⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,Z1322,Z2306,(R u57 Z3110 57)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R u107 Z2419 107),Z3382⟩,⟨Z892,(R u100 Z1775 100),(R Z2642 u123 123),Z3739⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3948,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),(R u100 Z2038 100),Z2833⟩,⟨⟨(R u107 Z510 107),Z4027,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u28 Z1385 28),Z2337,Z3211⟩,⟨⟨(R u71 Z727 71),Z4137,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,(R Z2482 u108 108),Z3488⟩,⟨Z931,(R (R u100 Z1846 100) u108 108),Z2678,Z3806⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3970,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1216,(R u44 Z2130 44),Z2853⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,Z1453,Z2362,Z3292⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,Z1640,(R u121 Z2519 121),Z3574⟩,⟨Z996,Z1883,Z2695,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1045,(R u70 Z1949 70),(R u54 Z2757 54)⟩,⟨⟨(R u65 Z411 65),Z3994,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1263,Z2280,(R u57 Z2925 57)⟩,⟨⟨(R Z630 u69 69),Z4072,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1485 32),Z2396,Z3325⟩,⟨Z866,Z1725,(R (R Z2592 u118 118) u122 122),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1105 u118 118),(R u71 Z1997 71),Z2807⟩,⟨⟨Z463,Z4012,Z463,Z463⟩,(R (R Z1370 u92 92) u123 123),(R (R Z2325 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z677 70),Z4115,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1528 u96 96),Z2424,Z3390⟩,⟨Z898,(R u107 Z1783 107),Z2647,Z3758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3952,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,(R u100 Z2048 100),Z2837⟩,⟨⟨(R u107 Z519 107),Z4031,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u28 Z1389 28),Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,Z1572,(R Z2487 u108 108),Z3501⟩,⟨Z939,(R (R u100 Z1850 100) u108 108),Z2682,Z3817⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3974,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2857⟩,⟨⟨Z587,Z4052,Z587,Z587⟩,Z1459,Z2367,Z3298⟩,⟨⟨(R u1 Z806 1),Z4157,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1655 1),(R u121 Z2528 121),Z3593⟩,⟨(R Z1002 u92 92),Z1890,(R u54 Z2706 54),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u7 Z1965 7),(R u54 Z2761 54)⟩,⟨⟨Z431,Z4000,Z431,Z431⟩,Z1300,Z2291,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z641 6),Z4076,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2410,Z3339⟩,⟨Z875,(R u100 Z1733 100),(R Z2616 u59 59),Z3691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3936,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z2813⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,(R Z1374 u123 123),Z2329,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z701 7),Z4119,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1533 u96 96),Z2435,Z3441⟩,⟨Z911,(R u100 Z1828 100),Z2652,Z3775⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3962,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1190,Z2061,Z2841⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R u32 (R u28 Z1393 28) 32),Z2348,Z3247⟩,⟨⟨(R u32 Z755 32),Z4145,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1578,(R u57 Z2496 57),Z3521⟩,⟨Z948,Z1864,Z2686,Z3828⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3978,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1234 57),(R u107 Z2214 107),(R u54 Z2863 54)⟩,⟨⟨(R Z601 u5 5),Z4057,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1466,Z2372,Z3307⟩,⟨⟨(R u65 Z824 65),Z4161,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),Z2537,Z3613⟩,⟨Z1017,(R Z1901 u69 69),Z2738,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R u54 (R u6 Z1921 6) 54),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3983,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1251 121),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2893⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,(R Z1478 u125 125),Z2381,(R Z3316 u96 96)⟩,⟨⟨(R u65 Z834 65),Z4166,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1701,(R u54 Z2560 54),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3922,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u54 (R u6 Z1077 6) 54),(R u7 Z1974 7),(R u54 Z2767 54)⟩,⟨⟨Z450,Z4005,Z450,Z450⟩,(R (R Z1319 u92 92) u122 122),Z2301,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R u107 Z2415 107),Z3376⟩,⟨Z884,(R (R Z1768 u36 36) u43 43),Z2633,Z3733⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3945,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),Z2025,Z2821⟩,⟨⟨(R u107 Z504 107),Z4024,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u32 (R u28 Z1381 28) 32),Z2334,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4133,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1543 32),Z2464,Z3458⟩,⟨Z925,(R u100 Z1837 100),Z2675,Z3789⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3967,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1213 u96 96),(R u57 Z2083 57),Z2847⟩,⟨⟨(R (R Z577 u92 92) u108 108),Z4043,(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,Z1450,Z2359,(R Z3262 u123 123)⟩,⟨⟨(R Z789 u96 96),Z4150,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1584 u96 96),(R u57 Z2505 57),Z3559⟩,⟨(R u28 Z956 28),Z1879,Z2691,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u70 Z1940 70),(R u54 Z2754 54)⟩,⟨⟨(R u65 Z402 65),Z3987,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1258 121),(R u44 Z2242 44),(R Z2908 u118 118)⟩,⟨⟨Z625,Z4069,Z625,Z625⟩,(R u32 Z1482 32),Z2386,Z3320⟩,⟨Z845,(R u100 Z1721 100),Z2583,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),(R u71 Z1991 71),(R u54 Z2776 54)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,(R Z1348 u59 59),Z2311,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R u107 Z2420 107),Z3384⟩,⟨Z894,(R u107 (R u100 Z1777 100) 107),(R Z2644 u123 123),Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3949,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u100 Z2042 100),Z2834⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,(R u32 (R u28 Z1386 28) 32),Z2339,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,(R Z2483 u108 108),Z3491⟩,⟨Z933,(R (R u100 Z1847 100) u108 108),(R u100 Z2679 100),Z3809⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),(R Z2142 u58 58),Z2854⟩,⟨⟨Z583,Z4047,Z583,Z583⟩,Z1454,Z2363,Z3293⟩,⟨⟨(R u1 Z798 1),Z4154,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),(R u121 Z2522 121),Z3575⟩,⟨(R Z998 u92 92),Z1884,Z2700,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R Z1952 u118 118),(R u54 Z2758 54)⟩,⟨⟨(R Z417 u105 105),Z3997,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1269,Z2281,(R u57 Z2926 57)⟩,⟨⟨(R Z631 u69 69),Z4073,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1487,Z2398,Z3327⟩,⟨Z868,Z1727,(R (R Z2593 u118 118) u122 122),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u71 Z1999 71),Z2808⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,(R (R Z1371 u92 92) u123 123),(R Z2326 u125 125),(R u57 Z3118 57)⟩,⟨⟨(R u70 Z679 70),Z4116,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1529 u96 96),(R u107 Z2425 107),Z3412⟩,⟨Z902,(R u107 Z1786 107),Z2648,Z3759⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3957,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1172 32),(R u100 Z2049 100),Z2838⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,(R u28 Z1390 28),Z2343,(R Z3237 u59 59)⟩,⟨⟨Z739,Z4142,Z739,Z739⟩,Z1573,Z2488,Z3505⟩,⟨Z942,(R (R u100 Z1851 100) u108 108),(R u100 Z2683 100),Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3975,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1229 57),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2858⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1460,Z2368,Z3301⟩,⟨⟨(R u1 Z811 1),Z4158,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),(R u121 Z2529 121),Z3594⟩,⟨(R Z1003 u92 92),Z1892,(R u54 Z2707 54),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3910,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1060 6),(R u7 Z1967 7),(R u54 Z2762 54)⟩,⟨⟨Z434,Z4001,Z434,Z434⟩,Z1303,Z2294,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z642 6),Z4079,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1494 32),Z2411,Z3341⟩,⟨Z876,Z1736,(R Z2618 u59 59),Z3696⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3938,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u71 Z2004 71),Z2814⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,(R u32 (R u28 Z1376 28) 32),Z2330,Z3158⟩,⟨⟨Z709,Z4120,Z709,Z709⟩,Z1534,(R u44 Z2440 44),Z3443⟩,⟨Z913,(R u100 Z1829 100),Z2654,Z3778⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3963,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1193,(R u57 Z2070 57),Z2843⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,(R u32 (R u28 Z1394 28) 32),Z2351,Z3257⟩,⟨⟨(R u32 Z758 32),Z4146,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1579,(R u57 Z2497 57),Z3524⟩,⟨Z949,Z1866,(R u100 Z2687 100),Z3829⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3979,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1235 57),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u54 Z2872 54)⟩,⟨⟨(R Z602 u5 5),Z4058,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,Z2374,(R Z3312 u96 96)⟩,⟨⟨(R u65 Z826 65),Z4162,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1682 65),Z2541,Z3614⟩,⟨Z1019,(R Z1902 u69 69),Z2739,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R u54 (R u6 Z1925 6) 54),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3984,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1252 121),(R u44 Z2235 44),Z2903⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,(R Z1479 u125 125),Z2382,Z3317⟩,⟨⟨(R u65 Z835 65),Z4167,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1710,(R Z2565 u58 58),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R u7 Z1976 7),(R u54 Z2768 54)⟩,⟨⟨Z451,Z4006,Z451,Z451⟩,(R Z1320 u122 122),Z2302,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2416,Z3378⟩,⟨Z886,(R u100 Z1773 100),Z2639,Z3735⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3946,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),(R Z2033 u36 36),Z2823⟩,⟨⟨Z506,Z4025,Z506,Z506⟩,(R u32 (R u28 Z1382 28) 32),Z2335,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1544 32),Z2469,Z3467⟩,⟨Z926,(R u100 Z1838 100),(R u100 Z2676 100),Z3803⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3968,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1214 u96 96),Z2117,Z2849⟩,⟨⟨(R (R Z578 u92 92) u108 108),Z4044,(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,Z1451,Z2360,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z790 u96 96),Z4151,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1585 u96 96),(R u57 Z2506 57),Z3564⟩,⟨(R u28 Z962 28),Z1880,(R u100 Z2692 100),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R u70 Z1944 70),(R u54 Z2755 54)⟩,⟨⟨(R u65 Z405 65),Z3988,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),(R u44 (R (R Z2247 u36 36) u43 43) 44),(R Z2909 u118 118)⟩,⟨⟨(R Z627 u69 69),Z4070,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1483 32),Z2390,Z3321⟩,⟨Z854,(R u100 Z1722 100),(R (R Z2588 u118 118) u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),(R u71 Z1993 71),(R u54 Z2779 54)⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1360,Z2317,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,(R u107 Z2421 107),Z3385⟩,⟨Z895,(R u100 Z1778 100),(R Z2645 u123 123),Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3950,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u100 Z2043 100),Z2835⟩,⟨⟨(R u107 Z513 107),Z4029,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 (R u28 Z1387 28) 32),Z2340,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4139,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1553,(R Z2484 u108 108),Z3495⟩,⟨Z935,(R u100 Z1848 100),Z2680,Z3810⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3972,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),Z2161,Z2855⟩,⟨⟨Z584,Z4048,Z584,Z584⟩,Z1456,Z2365,Z3295⟩,⟨⟨(R u1 Z802 1),Z4155,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1647 1),(R u121 Z2523 121),Z3589⟩,⟨(R Z999 u92 92),Z1886,(R u54 Z2703 54),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1958,(R u54 Z2759 54)⟩,⟨⟨Z421,Z3998,Z421,Z421⟩,(R u28 Z1271 28),Z2283,(R u57 Z2927 57)⟩,⟨⟨Z633,Z4074,Z633,Z633⟩,Z1488,(R Z2404 u43 43),Z3328⟩,⟨Z872,(R u100 Z1730 100),Z2594,Z3689⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3934,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1122 7),(R u71 Z2000 71),Z2811⟩,⟨⟨Z468,Z4014,Z468,Z468⟩,(R (R Z1372 u92 92) u123 123),(R (R Z2327 u105 105) u125 125),(R u57 Z3122 57)⟩,⟨⟨Z686,Z4117,Z686,Z686⟩,(R Z1530 u96 96),(R u107 Z2427 107),Z3415⟩,⟨Z905,(R u107 Z1789 107),Z2649,Z3762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3958,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1181 32),Z2051,Z2839⟩,⟨⟨Z527,Z4033,Z527,Z527⟩,(R u28 Z1391 28),Z2345,Z3245⟩,⟨⟨(R u32 Z749 32),Z4143,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1575,(R u57 Z2490 57),Z3517⟩,⟨Z945,Z1852,Z2684,Z3826⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1231 57),(R (R Z2168 u105 105) u122 122),Z2859⟩,⟨⟨Z596,Z4055,Z596,Z596⟩,Z1462,Z2369,Z3302⟩,⟨⟨Z814,Z4159,Z814,Z814⟩,(R u65 Z1673 65),(R u121 Z2531 121),Z3595⟩,⟨Z1004,Z1895,(R u54 Z2710 54),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3912,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R u7 Z1968 7),(R u54 Z2764 54)⟩,⟨⟨Z437,Z4002,Z437,Z437⟩,Z1312,Z2297,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4081,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1496 32),Z2412,Z3372⟩,⟨Z878,Z1744,(R Z2620 u59 59),Z3707⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3939,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z2005,Z2815⟩,⟨⟨Z474,Z4018,Z474,Z474⟩,(R u28 Z1377 28),Z2331,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4121,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1535 32),(R u44 Z2442 44),Z3445⟩,⟨Z916,(R u100 Z1831 100),Z2658,Z3784⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3964,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1196,(R u57 Z2072 57),Z2844⟩,⟨⟨(R Z574 u92 92),Z4040,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u28 Z1395 28),Z2356,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z769,Z4147,Z769,Z769⟩,(R Z1581 u96 96),(R u57 Z2499 57),Z3545⟩,⟨Z950,Z1869,Z2688,Z3830⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3980,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1237,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z609,Z4059,Z609,Z609⟩,Z1471,Z2377,(R Z3313 u96 96)⟩,⟨⟨(R u65 Z828 65),Z4163,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1685 65),(R u54 Z2548 54),Z3619⟩,⟨Z1022,(R Z1904 u69 69),Z2742,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465810 ok2465810)
