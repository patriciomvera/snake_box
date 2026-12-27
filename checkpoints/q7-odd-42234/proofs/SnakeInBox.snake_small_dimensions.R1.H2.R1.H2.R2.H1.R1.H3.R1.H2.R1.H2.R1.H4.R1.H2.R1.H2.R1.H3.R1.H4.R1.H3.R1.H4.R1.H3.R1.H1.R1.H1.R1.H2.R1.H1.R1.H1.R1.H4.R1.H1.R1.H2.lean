import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2307651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 16107217008) (lf 101716705222821) (lf 101716705222821)) (lf 15235326147) (lf 999920078253867162)) (node (node (lf 647175) (lf 3227927) (lf 647175) (lf 647175)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 15369789635)) (node (node (lf 118209782145171) (lf 3342661) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 138551887888456) (lf 101717107957911) (lf 101717107957911)) (lf 14966972615) (lf 130307900334283)) (node (node (lf 14966579351) (lf 3408241) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 52232641372183) (lf 61030076833839))) (node (node (node (lf 1597587) (lf 141304358756543) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 12482723847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 1826911)) (node (node (lf 401425) (lf 3195173) (lf 401425) (lf 401425)) (node (lf 7583703087) (lf 131952670539816) (lf 7583703087) (lf 7583703087)) (lf 120410282221763) (lf 129757741859012)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639543) (lf 136353804124246) (lf 8120639543) (lf 8120639543)) (lf 941365585509941392) (lf 62129722712109)) (node (node (lf 15235063971) (lf 3539321) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 999917878962077846) (lf 1080995317913600174))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 16107044871) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 12013707411) (lf 3178801) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 17046683700) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 6913040457)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638710399003) (lf 15704342630) (lf 34638710399003) (lf 34638710399003)) (lf 14698586323) (lf 139104396091627)) (node (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 8120901717) (lf 141303419363505))) (node (node (node (lf 630813) (lf 3227913) (lf 630813) (lf 630813)) (node (lf 11879686309) (lf 13422362641) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 23623090264)) (node (node (lf 117108525670547) (lf 3359035) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 7583899689)) (node (node (lf 14832607389) (lf 3359079) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 119311307530437) (lf 9298240007368016167084)) (node (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 175926021685304) (lf 50033349713947) (lf 15168323762)))) (node (node (node (node (lf 548871) (lf 140754468700348) (lf 548871) (lf 548871)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 121510733455565)) (node (node (lf 9961593105864873607174) (lf 3424537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 17046683665) (lf 11879702695) (lf 11879702695)) (lf 972891882211803272) (lf 1053967672365564066)) (node (node (lf 963870385950048390) (lf 3457353) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855785096552530086) (lf 125358553464916) (lf 855785096552530086) (lf 855785096552530086)) (lf 1712209) (lf 131407411962027)) (node (node (lf 10805805200) (lf 3391859) (lf 10805805200) (lf 10805805200)) (lf 8389107765) (lf 12617996333166656798742) (lf 69826438291503))) (node (node (node (lf 73733) (lf 140754602934462) (lf 73733) (lf 73733)) (node (lf 129204361732267) (lf 14227767303) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 6376087583)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 7583703081) (lf 12214255668) (lf 7583703081) (lf 7583703081)) (lf 129206509461699) (lf 129757741613220)) (node (node (lf 10404368998033204142098) (lf 3424597) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 14630568026) (lf 3825639465) (lf 3825639465)) (lf 1728595) (lf 68726792478797)) (node (node (lf 12013887651) (lf 3391869) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 48934106603593) (lf 7584211053))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 16912449543) (lf 7315234859) (lf 7315234859)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 14161207443) (lf 3309873) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 117659958689846) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 7584145449)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 17046683750) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14430134467) (lf 130307900350669)) (node (node (lf 774711505958748292) (lf 1106053) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866551) (lf 119311441764553) (lf 1153054011731837104))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 14362001425) (lf 15906218149) (lf 15906218149)) (lf 99135164195684672269221896) (lf 1859683)) (node (node (lf 116558702747780) (lf 3277117) (lf 116558702747780) (lf 116558702747780)) (node (lf 11363446580124630417428) (lf 131953878499386) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3309929) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 121510599237781) (lf 9298240007367613317292)) (node (node (lf 783718705347707014) (lf 14228168788) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 1558297154224209946) (lf 17181909208)))) (node (node (node (node (lf 9518817198302440767492) (lf 210015244632158) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173576) (lf 1105937) (lf 828759099802173576) (lf 828759099802173576)) (lf 46734143692867) (lf 139103053766813)) (node (node (lf 1302663) (lf 3162395) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 102265856147496) (lf 12819226795) (lf 12819226795)) (lf 58829979623499) (lf 7315693605)) (node (node (lf 1261038683465875464) (lf 3260747) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 855784546461073558) (lf 136353669906516) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436448841) (lf 1071986469458690218)) (node (node (lf 6644080675) (lf 3539315) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 122610110881991) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 141304358969585) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 14630469639) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 8523604047)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849705) (lf 14362001460) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 7449927719)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 138553095848026) (lf 8120639529) (lf 8120639529)) (lf 5704933395) (lf 62129722662957)) (node (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 8120901719) (lf 7584194609))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009381) (lf 11274616849) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 1220629) (lf 3506485) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 128655075131446) (lf 12550856883) (lf 12550856883)) (lf 14832771277) (lf 8121098341)) (node (node (lf 1279055281468424212) (lf 3514795) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11584834533905444192282) (lf 139653681234026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8043744303020015894674) (lf 139104396091621)) (node (node (lf 1368103) (lf 1187973) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 119311374647496) (lf 1153054011597390000))) (node (node (node (lf 1679493) (lf 3162383) (lf 1679493) (lf 1679493)) (node (lf 3288719403) (lf 15301640209) (lf 3288719403) (lf 3288719403)) (lf 119311039013063) (lf 6778806307)) (node (node (lf 3691241495) (lf 3408193) (lf 3691241495) (lf 3691241495)) (node (lf 30239992635415) (lf 116561655005256) (lf 30239992635415) (lf 30239992635415)) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 990910679573217428) (lf 62129856929839)) (node (node (lf 3288670245) (lf 14630821978) (lf 3288670245) (lf 3288670245)) (lf 5033746499) (lf 122610379350219) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 425991) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 995415378645057692)) (node (node (lf 1695903) (lf 3522845) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 130307497681093)) (node (node (lf 1261056277933621256) (lf 3490125) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 66524279136309) (lf 125358687682646) (lf 66524279136309) (lf 66524279136309)) (lf 114912858317001) (lf 1941613)) (node (node (lf 3422904355) (lf 3424633) (lf 3422904355) (lf 3422904355)) (lf 103916332482716) (lf 122609976533143) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 141304291885296) (lf 1105927) (lf 1105927)) (node (lf 837765199746654370) (lf 835591) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670170696942895236) (lf 52232909938719)) (node (node (lf 5570224147) (lf 3391789) (lf 5570224147) (lf 5570224147)) (node (lf 1080961229026295952) (lf 15704342580) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 3490135) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416630952) (lf 131956697071716) (lf 12416630952) (lf 12416630952)) (lf 6107586627) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 5973385289) (lf 141303419363565))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 11879686315) (lf 12214255633) (lf 11879686315) (lf 11879686315)) (lf 963880284776317062) (lf 1144036915530023070)) (node (node (lf 3557007381) (lf 3424567) (lf 3557007381) (lf 3557007381)) (node (lf 12550824083) (lf 139650191573046) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 8120999977)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (lf 1531272257522515988) (lf 139104396091565)) (node (node (lf 56628540203047) (lf 1089588) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196232862) (lf 1794139) (lf 203416228479026))) (node (node (node (lf 918828892453732484) (lf 3293455) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3154468903) (lf 15704342545) (lf 3154468903) (lf 3154468903)) (lf 114912455598217) (lf 7181459523)) (node (node (lf 47832447049751) (lf 3547567) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437233557518980268054) (lf 13422608456) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 1761367) (lf 69826572574799)) (node (node (lf 101716168335525) (lf 1089638) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 121510733373595) (lf 208915598770236))))) (node (node (node (node (node (lf 286725) (lf 139104127525053) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 16643981317) (lf 97318121808009) (lf 97318121808009)) (lf 13624729795) (lf 999920078253801626)) (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 15369789603)) (node (node (lf 118209782210711) (lf 3162439) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 139651399532616) (lf 105015777091735) (lf 105015777091735)) (lf 16040714439) (lf 130307900334251)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 12617996333166656897094) (lf 69826438324303))) (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 12483354682) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 6376087639)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 3288703017) (lf 136350717116456) (lf 3288703017) (lf 3288703017)) (lf 129206375243971) (lf 129757741858980)) (node (node (lf 50031738740763) (lf 3227987) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639465) (lf 138552827412566) (lf 3825639465) (lf 3825639465)) (lf 1080978823360118928) (lf 68726792478821)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 4228341815) (lf 999917328870719638) (lf 1144046262788145326))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 16107233392) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 105785658223678075989245982)) (node (node (lf 14161191059) (lf 3211569) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 102266795671606) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 6913040425)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064487963) (lf 16107044966) (lf 33539064487963) (lf 33539064487963)) (lf 14295916739) (lf 132507057873101)) (node (node (lf 125905424130211) (lf 57349) (lf 125905424130211) (lf 125905424130211)) (lf 96114251522628260181950494) (lf 8120901705) (lf 141303419347153))) (node (node (node (lf 630829) (lf 3293449) (lf 630829) (lf 630829)) (node (lf 12685025453) (lf 13422960712) (lf 12685025453) (lf 12685025453)) (lf 48933703852101) (lf 23623090256)) (node (node (lf 85771907383428) (lf 3391803) (lf 85771907383428) (lf 85771907383428)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 13282196226605524254760)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 121510330785989) (lf 8855504637150434525356)) (node (node (lf 100616656707747) (lf 13422362629) (lf 100616656707747) (lf 100616656707747)) (lf 175926021685296) (lf 1558297154224275530) (lf 2039929)))) (node (node (node (node (lf 286739) (lf 139104060407996) (lf 286739) (lf 286739)) (node (lf 828759099802173604) (lf 17046683653) (lf 828759099802173604) (lf 828759099802173604)) (lf 15235375299) (lf 139103053766869)) (node (node (lf 1302673) (lf 3473689) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 17046839422) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 1876069)) (node (node (lf 963870386419851398) (lf 3162443) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 855785096552530070) (lf 14227914836) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436465229) (lf 131407411765419)) (node (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 12617996332616565440534) (lf 110620845065368920025317422))) (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 14228185172) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 6376054863)) (node (node (lf 1712273) (lf 3309863) (lf 1712273) (lf 1712273)) (node (lf 91882494582086001678942224) (lf 12482723892) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 7449927779)) (node (node (lf 10404369013426501148690) (lf 3473749) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 66524279119913) (lf 128657491050586) (lf 66524279119913) (lf 66524279119913)) (lf 5839167571) (lf 68726792478765)) (node (node (lf 15235113123) (lf 3416479) (lf 15235113123) (lf 15235113123)) (lf 4228309039) (lf 66526426882133) (lf 7584211025))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 12013756563) (lf 3375413) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 119858981978166) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 8121016393)) (node (node (lf 1946378261) (lf 3408225) (lf 1946378261) (lf 1946378261)) (node (lf 11584834534455804051498) (lf 131957099724906) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14430134419) (lf 130307900350637)) (node (node (lf 1026913085091496068) (lf 139269) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551866543) (lf 136903762043093) (lf 1085498367919390896))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 14362484822) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 6913040483)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 59930564976683)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 119311307415701) (lf 1957999)) (node (node (lf 819750800901554310) (lf 14362001413) (lf 819750800901554310) (lf 819750800901554310)) (lf 4765294659) (lf 1558295504352788506) (lf 17181909176)))) (node (node (node (node (lf 1204357) (lf 210015244632126) (lf 1204357) (lf 1204357)) (node (lf 828759099802157192) (lf 1187975) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 6778560549)) (node (node (lf 1261056277933637652) (lf 3342667) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 7583965261) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 122610110881943) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 141304224751857) (lf 1220741) (lf 1220741)) (node (lf 129204361715875) (lf 14630838362) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 8523603999)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 14630469684) (lf 132503030833321) (lf 132503030833321)) (lf 1053962173398221003) (lf 6912794663)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 991289) (lf 139652607492186) (lf 991289) (lf 991289)) (lf 6107619411) (lf 68727060930637)) (node (node (lf 29140078338083) (lf 3539325) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 729175) (lf 62129722499121))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234853) (lf 11275477032) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 1144036915530088654)) (node (node (lf 3556941843) (lf 3522869) (lf 3556941843) (lf 3556941843)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (lf 15906513101) (lf 7584129097)) (node (node (lf 10537361557) (lf 3539297) (lf 10537361557) (lf 10537361557)) (node (lf 105016045559987) (lf 136355548954736) (lf 105016045559987) (lf 105016045559987)) (lf 1744981) (lf 132507057823949)) (node (node (lf 56628540153895) (lf 11274616837) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 136354006221012) (lf 811091))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 114912455614601) (lf 7181492323)) (node (node (lf 5838725143) (lf 3440961) (lf 5838725143) (lf 5838725143)) (node (lf 34638307581975) (lf 117661166649416) (lf 34638307581975) (lf 34638307581975)) (lf 14027448523) (lf 109411845445267746617638954)) (node (node (lf 10551960982613777399830) (lf 3506539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4094124085) (lf 972894631594852500) (lf 69826572574823)) (node (node (lf 2751766537) (lf 15301640197) (lf 2751766537) (lf 2751766537)) (lf 5570617411) (lf 122610379350171) (lf 25502392428)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 58827026554915) (lf 1105972) (lf 58827026554915) (lf 58827026554915)) (lf 55531042086981) (lf 1135028616763703452)) (node (node (lf 1695919) (lf 3408159) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 130307497681061)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 14362132566) (lf 3825655849) (lf 3825655849)) (lf 132505178595533) (lf 62129722712165)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 138551150198956) (lf 999917878962176198) (lf 140203773485231))) (node (node (node (lf 73735) (lf 141304291852528) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 1106022) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 69825364451407)) (node (node (lf 3422773267) (lf 3457325) (lf 3422773267) (lf 3422773267)) (node (lf 1080961228892078224) (lf 16107044916) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (node (lf 16644513974) (lf 136354743648356) (lf 16644513974) (lf 16644513974)) (lf 6107586579) (lf 110016382146554406048989228)) (node (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 8120901717) (lf 132507192107217))) (node (node (node (lf 237573) (lf 3383707) (lf 237573) (lf 237573)) (node (lf 11611234469) (lf 12215001142) (lf 11611234469) (lf 11611234469)) (lf 963883583378350214) (lf 1144036915261587614)) (node (node (lf 5704491029) (lf 3473719) (lf 5704491029) (lf 5704491029)) (node (lf 837769598262853778) (lf 109963645616186) (lf 837769598262853778) (lf 837769598262853778)) (lf 8707854109071898132676) (lf 6778593321)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (node (lf 103916399648923) (lf 139654620758136) (lf 103916399648923) (lf 103916399648923)) (lf 12544182333624451366932) (lf 139104127590605)) (node (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019320927797406) (lf 52232909905995) (lf 1859795))) (node (node (node (lf 253969) (lf 3326223) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 15704662122) (lf 4228243499) (lf 4228243499)) (lf 119310502109321) (lf 7181459491)) (node (node (lf 84023517546408279781031942) (lf 3178821) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579666835849238) (lf 128656283091016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 131407546245347)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 52232641470535) (lf 69826572574767)) (node (node (lf 92919941079177) (lf 15704342533) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 122610245066907) (lf 208915598770236))))) (node (node (node (node (node (lf 155655) (lf 140754468831452) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 16644087928) (lf 101716168319113) (lf 101716168319113)) (lf 14161600707) (lf 990912328639266970)) (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 91277957943850287122169894) (lf 16912449553) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 972888033719779464) (lf 15772442819)) (node (node (lf 819742003734659206) (lf 3227975) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 117661971955796) (lf 105015642841239) (lf 105015642841239)) (lf 16040845519) (lf 130307900137643)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 12617996333166656897046) (lf 69826438324271))) (node (node (node (lf 873787397950718084) (lf 140754603065566) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218878664867) (lf 13422362631) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 6376087631)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 138549740404776) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 125909249589412)) (node (node (lf 50031738707987) (lf 3375445) (lf 50031738707987) (lf 50031738707987)) (node (lf 466997) (lf 139652339056726) (lf 466997) (lf 466997)) (lf 1080978823360086160) (lf 59930565189709)) (node (node (lf 12013854883) (lf 3219847) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 1777753) (lf 1144045712696787118))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 16643981319) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 10403111059) (lf 3244337) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 109963377180726) (lf 3557187603) (lf 3557187603)) (lf 12249124497688531386436) (lf 8121098343)) (node (node (lf 981886983818403986) (lf 3277151) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576115739) (lf 16643981414) (lf 34638576115739) (lf 34638576115739)) (lf 14295916691) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 1105925) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 729161) (lf 141303419347121))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 14227767313) (lf 15906250925) (lf 15906250925)) (lf 5436416069) (lf 193520355442768)) (node (node (lf 116558232961156) (lf 3440955) (lf 116558232961156) (lf 116558232961156)) (node (lf 11363464596172608782372) (lf 12483084346) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 1925227)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 117112149942421) (lf 9298240007368015970476)) (node (node (lf 100617059377319) (lf 13422862408) (lf 100617059377319) (lf 100617059377319)) (lf 175926021652528) (lf 12765570287405265141786) (lf 206716306915384)))) (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 792726454291169416) (lf 17046741118) (lf 792726454291169416) (lf 792726454291169416)) (lf 8338874188302428700867) (lf 121510733455517)) (node (node (lf 1433745) (lf 3490073) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 11274715176) (lf 16040468655) (lf 16040468655)) (lf 43435877294147) (lf 6778806309)) (node (node (lf 5972877333) (lf 3195211) (lf 5972877333) (lf 5972877333)) (node (lf 828762948696850582) (lf 128657088397396) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465225) (lf 129207851638955)) (node (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 122610110882003) (lf 110621361578709332567638062))) (node (node (node (lf 303109) (lf 141304359002361) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 14362001415) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 8523604055)) (node (node (lf 1204243) (lf 3375401) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 13422362676) (lf 97318524526761) (lf 97318524526761)) (lf 129207314768067) (lf 6913024039)) (node (node (lf 87421711769747) (lf 3490133) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (lf 6107603027) (lf 68727060930661)) (node (node (lf 8338730055520019054755) (lf 3441021) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228309023) (lf 5973401685) (lf 62129856716849))) (node (node (node (lf 4899282953) (lf 3326211) (lf 4899282953) (lf 4899282953)) (node (lf 4094042157) (lf 17046683655) (lf 4094042157) (lf 4094042157)) (lf 98531217821735768159698950) (lf 140202699612319)) (node (node (lf 14161240211) (lf 3391797) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 8121016361)) (node (node (lf 4093878299) (lf 3440993) (lf 4093878299) (lf 4093878299)) (node (lf 11584834534455804051482) (lf 136355146301546) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14698569923) (lf 139104127639757)) (node (node (lf 1026915284114751620) (lf 1187845) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866527) (lf 136903762043081) (lf 9445818464107209818288))) (node (node (node (lf 1286277) (lf 3293453) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 14630469649) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 7181475939)) (node (node (lf 3691175955) (lf 3350935) (lf 3691175955) (lf 3691175955)) (node (lf 11363464596172608667668) (lf 138550948364346) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 61030076801067)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 121510330671253) (lf 62129856929895)) (node (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 12765570287405265141786) (lf 140754200232120)))) (node (node (node (node (lf 1335429) (lf 210015244501054) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 11274616839) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 10330573028832359645192) (lf 3391821) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 3825655861) (lf 139652204838996) (lf 3825655861) (lf 3825655861)) (lf 7583965257) (lf 1062978719843958954)) (node (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 119311441649815) (lf 140203907735759))) (node (node (node (lf 1351813) (lf 1157564759124410608) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 15301640199) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 15301640244) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053962173263995074) (lf 61029808365639)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639529) (lf 15301656676) (lf 8120639529) (lf 8120639529)) (lf 5839151171) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148527) (lf 5973401673) (lf 7583965233))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (node (lf 7315365933) (lf 426001) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 1004422578034032798)) (node (node (lf 5704425491) (lf 3359031) (lf 5704425491) (lf 5704425491)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (lf 14832738501) (lf 7584129065)) (node (node (lf 12684861595) (lf 3309923) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559979) (lf 138554572243056) (lf 105016045559979) (lf 105016045559979)) (lf 48933972369429) (lf 132507057823917)) (node (node (lf 30239724199971) (lf 11275378728) (lf 30239724199971) (lf 30239724199971)) (lf 1144019321196298414) (lf 136354006221000) (lf 811059))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (node (lf 4228259887) (lf 835601) (lf 4228259887) (lf 4228259887)) (lf 119310502125705) (lf 6913024067)) (node (node (lf 5838921751) (lf 3506497) (lf 5838921751) (lf 5838921751)) (node (lf 11437260579666835947558) (lf 119860189937736) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 13355938164705535279146)) (node (node (lf 12819112095) (lf 3539307) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 990909030104334484) (lf 62129856897103)) (node (node (lf 89462576903014139050622984) (lf 15301910628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 121510733439179) (lf 208915598770236)))) (node (node (node (node (lf 1597575) (lf 141304358887647) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 12214255623) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 1135028616763637916)) (node (node (lf 927837191354318982) (lf 3522847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 11275124776) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 50029859676187) (lf 3211601) (lf 50029859676187) (lf 50029859676187)) (node (lf 466999) (lf 128657222615126) (lf 466999) (lf 466999)) (lf 132505178595529) (lf 68727060930667)) (node (node (lf 11476967587) (lf 3473785) (lf 11476967587) (lf 11476967587)) (lf 138551150198940) (lf 999917878962176150) (lf 1144046262788374734))) (node (node (node (lf 188423) (lf 141304157634800) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 15704342535) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3522861) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 16643981364) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 7584145509)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (node (lf 16644513960) (lf 138553766936676) (lf 16644513960) (lf 16644513960)) (lf 102157552558725185994768402) (lf 110016824881924623227781164)) (node (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 729173) (lf 132507192107185))) (node (node (node (lf 368645) (lf 3178761) (lf 368645) (lf 368645)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 963883583311200390) (lf 193520355442768)) (node (node (lf 5704687637) (lf 3506487) (lf 5704687637) (lf 5704687637)) (node (lf 31339638579221) (lf 116560715481146) (lf 31339638579221) (lf 31339638579221)) (lf 1695823) (lf 8121098313)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (node (lf 103916399583387) (lf 139654889193596) (lf 103916399583387) (lf 103916399583387)) (lf 1531270608053633044) (lf 139104127590573)) (node (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228358193) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 16107044881) (lf 7449468971) (lf 7449468971)) (lf 119311039013001) (lf 106993846205060452603936802)) (node (node (lf 100615985488019) (lf 3195205) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 131954818023496) (lf 105015777091763) (lf 105015777091763)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 52232641470487) (lf 69826438324327)) (node (node (lf 101716705222823) (lf 15704563818) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 122610245001371) (lf 141304224653533))))) (node (node (node (node (node (lf 286727) (lf 140754468831420) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 16912449541) (lf 101716705222793) (lf 101716705222793)) (lf 15235342531) (lf 999919527894007962)) (node (node (lf 647215) (lf 3408153) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 16912621692) (lf 11879702699) (lf 11879702699)) (lf 972891882211819656) (lf 15772442787)) (node (node (lf 963857191810515078) (lf 3342663) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 131407411962059)) (node (node (lf 10805821584) (lf 3359091) (lf 10805821584) (lf 10805821584)) (lf 4094074909) (lf 12617969311018801217558) (lf 69826438291535))) (node (node (node (lf 1089541) (lf 140754603065534) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 13422878792) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 8523604059)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 7583703085) (lf 139649252048936) (lf 7583703085) (lf 7583703085)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 10404224882845128286226) (lf 3391829) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 125358956118106) (lf 8120639541) (lf 8120639541)) (lf 1080978823225868432) (lf 59930565189677)) (node (node (lf 15235080355) (lf 3375485) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 5973401685) (lf 1974385))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 16644104312) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 12013723795) (lf 3260721) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 116560447045686) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 7584145481)) (node (node (lf 981886983952621714) (lf 3318163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 32439015923739) (lf 16912449638) (lf 32439015923739) (lf 32439015923739)) (lf 14698602707) (lf 139104127639781)) (node (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 991321) (lf 1153054011731837136))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 14228267092) (lf 12684992677) (lf 12684992677)) (lf 5436416009) (lf 23623041104)) (node (node (lf 954848892909928580) (lf 3522875) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363464596172608782356) (lf 128655343566906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 61030211084363)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 121510599237829) (lf 9298226494919463764140)) (node (node (lf 100617059360931) (lf 14227767301) (lf 100617059360931) (lf 100617059360931)) (lf 175925887434800) (lf 1558297154224275482) (lf 141303956054201)))) (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 828755251310133384) (lf 139271) (lf 828755251310133384) (lf 828755251310133384)) (lf 1613893) (lf 139103053766861)) (node (node (lf 1695889) (lf 3522841) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 100066832859176) (lf 11745452199) (lf 11745452199)) (lf 50033081294923) (lf 7315693637)) (node (node (lf 5973155863) (lf 3244363) (lf 5973155863) (lf 5973155863)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (lf 7583965263) (lf 1071986469458690250)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 119311441748119) (lf 140203907735787))) (node (node (node (lf 565253) (lf 141304359002353) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 14362402902) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 6376054815)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 14227767348) (lf 132503030849709) (lf 132503030849709)) (lf 981897982156300482) (lf 7449927751)) (node (node (lf 102815008792731) (lf 3539285) (lf 102815008792731) (lf 102815008792731)) (node (lf 466985) (lf 136354072559706) (lf 466985) (lf 466985)) (lf 5704933443) (lf 62129722662989)) (node (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 8523341879) (lf 5973401673) (lf 7584194641))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267629) (lf 17046757502) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 12214648886) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 6912811049)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (node (lf 11584825526706189451290) (lf 138554169589866) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698569875) (lf 139104127639725)) (node (node (lf 1026915284316102788) (lf 1089553) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551833775) (lf 136903762026697) (lf 1153054011731607728))) (node (node (node (lf 1417349) (lf 3326221) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 14630920282) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 6778806339)) (node (node (lf 5838659603) (lf 3375425) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 990910679573217476) (lf 69826572574827)) (node (node (lf 3288670247) (lf 14630469637) (lf 3288670247) (lf 3288670247)) (lf 6644342851) (lf 122610379350227) (lf 16711876792)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 11275395112) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 1135028616763703500)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 13134568224772871192612)) (node (node (lf 1261056277933637640) (lf 3440973) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 3825655861) (lf 119861129461846) (lf 3825655861) (lf 3825655861)) (lf 101553901283135817486237712) (lf 1071985919098699946)) (node (node (lf 6644097059) (lf 3408249) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 122609976631447) (lf 140203907735727))) (node (node (node (lf 1613957) (lf 141304291885304) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 15301927012) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 69825364451415)) (node (node (lf 3422740499) (lf 3260715) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 835636) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1679437) (lf 56631493189671)) (node (node (lf 120409073885339) (lf 3473751) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297257) (lf 128658162139236) (lf 136901614297257) (lf 136901614297257)) (lf 5839151123) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 8120901719) (lf 13577312605488510795824))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (node (lf 90673421238059478307651620) (lf 1187892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 927851487757353094) (lf 1144036915530088606)) (node (node (lf 46732801122323) (lf 3408183) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 138550679928886) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 8121000009)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (node (lf 105016045559963) (lf 139654083887216) (lf 105016045559963) (lf 105016045559963)) (lf 1531272257522516036) (lf 139104396091597)) (node (node (lf 56628540137507) (lf 425989) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298398) (lf 136354006204616) (lf 679987))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (node (lf 7449485359) (lf 1187942) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3522881) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579666835947542) (lf 125357748158536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 14966595743) (lf 3195245) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 97318121824421) (lf 835589) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 121510733439131) (lf 25502392380)))) (node (node (node (node (lf 1335443) (lf 141304358887615) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 12214919222) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 1135028616360984732)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (node (lf 3288719401) (lf 128654135607336) (lf 3288719401) (lf 3288719401)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 50029725442067) (lf 3244369) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120639543) (lf 131955757547606) (lf 8120639543) (lf 8120639543)) (lf 132505178579145) (lf 62129722712141)) (node (node (lf 12013838499) (lf 3506553) (lf 12013838499) (lf 12013838499)) (lf 138551150084252) (lf 972895731106496662) (lf 1144046262788374702))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 1053944578930204834) (lf 15704580202) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 69825364418639)) (node (node (lf 10403094675) (lf 3359023) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 16912449588) (lf 3691421747) (lf 3691421747)) (lf 5436448837) (lf 8121016421)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (lf 14430150867) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 3506559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 5973385289) (lf 141303419363537))) (node (node (node (lf 368669) (lf 3211529) (lf 368669) (lf 368669)) (node (lf 15906218155) (lf 12483436602) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 193520355442768)) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834773) (lf 117660227125306) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 8121098281)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 1531272257522401300) (lf 9298240007368016167116)) (node (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1441185969646010416) (lf 52232909840411) (lf 1728691))) (node (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 972891882211819716) (lf 15772459235)) (node (node (lf 118208171532435) (lf 3227973) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 47834326425623) (lf 61030076833871)) (node (node (lf 101716168335497) (lf 16107044869) (lf 101716168335497) (lf 101716168335497)) (lf 14161584323) (lf 999920078253867210) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p2307651 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27fc2e285bd0a1e278c4f3853f18162ffc21e84510c4227dc5d487750fc219a433186bb12c22522644cc9f13b632244f54ca388621a9264ac77d0d75322618e85c7140632545038c89192f0f8462c88f0992b323c4198a0b13fe17142de89e313ce302c5ff843d0c4227dc40a87731376214c46c896505ea1f5435d46b191aa0bce4db88ee80bb27ac17885a513b6059c07582f30d62017464b483590a6266202ec5a513d600bc0158ca514160174501883513d6046c6518a0713b60c7464a4ca787b60a441b6405d994a282c08d8ca3140e276c18e87e300b922464d18890994b1694410859d0a7e16f44f34ca393b60c744e28027191e282c2e38a030b8a16f44f189e718162ffc2288621030620541eb83db136a2ea4148885b06da23bc1b883e08d631ac464f4ca19332266c4794c9f8b4a325e2e387e9140530262d287e88d63046c2e386b1140520d647788f110b621444da8927102a18845ff859d13ce14a42ae46b1992e282c18e89c5004e17142de89e313ce302c5ff84510c4220544da885b11de275c1f0837306e2277c5d4836880bb20d43d3805d11de216c4da88130d6227da02ec05d00b6272c00083e107ca0de41398127112221044608c090555325e18e802d0056321e6478a0719120f844788851119a321a647c82d1907171c50142f193b60c74075802f005600a408c8885110e223442d885110ae23544da8927133e320c1d082f10fca280c6478a0b102a0bd431087d7192d323e1d082f5139a2714017802b0fae0b1c6474c9d83060f6a647c55b13be279c5ec864f17fd0bc61788c8e9937205427888129933157c4f34c8d86e22022642c5470c8e1802641c88d10ae267c4448853129a23cc442885b136a23540b38c851906281c4438851119a323264bc55b17fe279a646c02d00563224643c2ed13ad320e6418c8d14160ebc17a82bf13ad320e6418a0b075e204c1f28277190d32160b382f3190a281c444885311e632561f08c898712275a642c88d10ae267c4448853129a23cc442885b136a016c4e58001138632246468a0b07ca205440982731909324e044812910e632464d28892991f221c42888cd183b00b40158c1c991b20a4645c6210cc132261f28273190e320c5054c8780b6272c00089c3102a204c642c4f1011221cc42288930c4e04a2641c82d0fca280a640c5cf0fdd31fe1748c7d98ea232a63cc62d18f131ee256860498f31f94611881498ef160c277881098eb216c4da881498e70cdc0fa89d298e30cdc168830a98df00bc0158c6d8a56156a635c3790fed31a63ec8c67919626dc4c34c658c8a12ac3034c638eba01e2630c85b136a204262fc16700b600044e183a9075e049c07d8893134a21fa62ec99718b726ac4d44c5990a226a43fb4c579842232a62ac5cb0fdd314e2e587ec981b00bc0158c0c98a31b2436789ff13c6313e4188c4d8b9a1fa2625cb97119531263138814988f18842ce4c458c92168a621c4ad0c0d310642c88d2987f19443cb809c986f30dc4934c3d8ea21f4261dc2e91873233461bc851186b265c3f24c33902630c661187e4985f215c4964c2d85d230ae4968c2992a22342613c9ab124d30964098c23932a30864db89b4983f191c2d141df85aa0b4c01240039396000c4e1808903be21d4454c9931151307617489d691c3216c4704c1b85a20c444e689c5078e0f1404e4c19858200b401582e8982f10c42444c158b9e1fa2609c935133626ea608c875120b264c4824c0f8ce61f6231ac5330c6a111c2c14c0d8a5a156a605c53f0b92167a5e8cbd1119930260e989f6980f225c45bc97b116d3016160837f05c925864db89609807058430e84cb09b21c52600c52d0fb12f7e2658bde97ff14fc2e5859c97fb26d442d88ef07c12fee1f684bb092e107c5fcc90b134623ea5fbc6a50d46135c3aa807897eb1a9435184d708692f9e2818be697e708dc38b4bf18cda1c6c3784bef8cda1c8c3774bed8cda1c8c5c586ef17d7269c5f4c9b712d52f9e14c809c97cb20c44124be38cda1be25f0c23106dd2f7e266880497bb1f7c1ad860097b7089c1b54bd9879a0f2c04e4bd78d061f825eac79517a720bc4124bd19356265a5e7c0f901ee2e1a4b3c98512cd2f3620786a09797031c3f04bc9879a19444154bc781a20ba25e2c16106d12f0e1b481830c012f0609f8600977f21544ae4bbd81ea0bda5ddc1d305e92ee65d78930976f13643874bb58c9a192c04e4bb390a223341734bb1908600425d7c85b12492e6600881bd17312eb6307807897570e5c5c94ba985ae0b640124ba78e221c5c13584cd00f12e964398ba380ca21144334ba1907e00425cfc685095a1c525cec6850d0e00925cdc0111733019441f89a310c92e5e4db88d4972b21c44d1891a97271d3c3a68078972312ac32585fe971f0ee44094b8d8e5a2e2e1c487f49713113c253840c970f075c0ec8b858022022442189a510e52e0e4398088970303440674b7f8fe62df642989ac96f710041fe870e96f315242a5802496ef10ac2b94b75863e1f925b9cab70d8a2aea5b8cb0b0d8a2c3a5b7c5b10b862bca5b6c31f064e2aa25b5cb6716d32cec5a286bd16a52d9e5b38b350d8a2ce25b3c6bf0da22d0a5b2c5b116312d8e5b185bb0b622c125b1cb110b4e2c825b0c141002601e25afc033017e054c0a0808b00f1) (ReplayFast.packedGroup 6 0x35de3918b8a9aeb1df46784d73875a0f926b8c0d905cd1a4e2d286bf0d821a4c5418a630b9e173452b8a6714d631b606e8c6c9adf0dcc1f04d6d864e35ae160837305c9219643280649ad335545414d45815602a438c871b1a89354e31086271aa5359e1c483271acb1fdc62e87e49ac72dfc4cc4d618efa29da6afcd41150535762d285cd14d6356e2958d5981ba15626abca731aab1afc53b4d538bfe29ba6a8c3a106cd353e2c1855b1a9b10f4207848297433504531484190822e826a5ca771a93110c2c14d478e461fca6a2c7d114fd350e4d88c2f0ab135063658a769a7f03741734d3d8906298a632c54718c934ee044878b10f2251c4be4d398fc2102469485f5100934de10c821f0bce178c0908125092a12445cd490b9346242a1cec3fd099210ea1cdc39d00e60e6a69ac5410c0134ce40488070c2a0172698c66b168934be3fb89a710b626d45c74d2d818e0412695c4d3099e1a82694cbdf095d349e26a84349a4b135421d4d159a2a349454986d515ed349637086d31535348e58c86bd163534866908aa115261b1c54e4d219a421b843678b429a432bf43648af89a3f1b3c53b4d1d808a01242d18a2e9a3701a403580ab0ece1f4268acd1516713466194804d0231345e59285cb1629345657e86db1541344e6888af90db62a72688c6c11a1f1b0c5494d0d8c4e2cba685c5470c0e17fc2d180c50c220502684c59d08e2168a5d6c611175925ae27f84f30f9d176e3fc89a710b625ac4c386ef0bb61f62683c7db0ae5341619387e49a0716ac6374d0190a233fe4a5866099fb114c2cf4909930a242267dc7190d4133e6311866099ef27ec39189f299eb309c4cb4cf384ce01e2678c3af102533be0e8830c99db216c498858299d71ffc3514ce98fe6339e61089a699cb1e3c5f24ce390b626d443f4ce18c5a337266fc3890fed33761d7881499b718b443f8cd99826160a66bc99b126933564db8930995332a44084cd1902621544de4cb38cfe1f8261dc13f019d224e016802b057e30ea001c67f0e7e1a8a000c00314060ccc0008892994b138c652487b805e00ac2af484f8112213c43d40039966000a664c37f069932be28a8664990721fc639c9b5115f216c02dc9490cc1000e64180f501d6016c00080f3000600bc015802902322214443885b10a224f449389d7195e22bc1b88a071012157c4f3860b13de14cc31185e6915f0e24657488b8fba1c42001c029005604644458855115e2224429894d110a216c4da89db005a275c657838906e6281c4ef8833105a0b444ff8a0b0c5a2054332881107420ec41ee850f0ee60c2c0018c72990732cc6414cb786261faa64cccb70abd323e49389ab1295321e18987ee990727ac00080eb005e00ac0148119110e22244288853124e25346458bff193131fe42889270abd306e310881493970fec22b40018b660002424c13f06dd07d63a980788003320c0008c08821f1e1c408400198fe276c4f5810f01d600b401580011386321c0b680fb13ae2204424887503ea282c6478cd1140d22b64d687f683eb0e844eb85a51396270c1d883a90112277c26e82d118360c2c0e8833713a607d442d89b5115a20443c389f6915b188431d8cc90b3907d6016802b005222b446581f507ba0bb2643c02d0056321c66a89d313ee275c016802b0b7a279c5ff8621102a26d442d88cb05da0e2450388330d9227fa66ac5a519a70cdc3f74c7f981227ac08780eb005a00ac63f83af1416323c50389d719a30e241768ccf96fa1fda63fc02d005631fc643cc871415333665582ec98ff275c15f802d005616f44f38bff0c4231fa665c631103133262a389ee998f1c643fa4cc58ea2322621886a080bb1d5c644405b80ba16cc07a89db00b633144eb4b7d96fa233a662c3a102360c9465783710682277c661c2d106d1016e02e80f513b616cc0b38cb300b533065be892898a326d442d89490c5a198202dc9d7195e016c505811b06e227344ef837313ad273616883c906d1016e014802b0232221442d89b51112214c479805b07c921fe316881480b7016c4e5800113862054409863f0c6e09dc649405d80ba21fc1998892919b114c6054893805600a44e6487f8b8e017602d81670002270c02e82ef01f621fc4228893024e23341a089d718a20c946574cbf902232f66108948995f00b4015802902320bb462fcc9f110d314602e8a03119a27ac2d28caf0fda0cdc4e98c5f141631444fb4c3f904e30fc4144caf8002016c0b389c300ba0bbc07d887f108a224c09388cd068200b44eb802b021e0bb44678853135a317c5058c8f0fee281a466c05b02ce00044e1805d05de03ec43f88451126049c65788cc99770a5404e4cb98a2a32de4948667196b214c4a648cd919a32ce19289d699532ebc4da48cd805600a408c888710a223346544cb18c4e1982657c05b02ce00044e1805d05de03ec43f88451126049c08789d718320dcc4668cad90a223c41f04cab993e23c2654cc1913ad32962728810993f26ac466495993562562644c75900f127363f2811912c3267c178c951111901764ed89eb02ce046c07589cd138a016c4e580270002270c178805d19120e8462f83ab0746282c4ef812711262114439808909ba258441388290ca202742e285bd0526278c4f3836f181611445d449618b8e280c4e280271062)) (q (ReplayFast.packedGroup 6 0x393c428882d106220ac30e861f0f42150454385d3142601ac03489d11c620d9c15e87dd05a22ea452d8e5314ae0c5438c8769071210ac3fd89ad10a6233c1728e59835e1a92718ca1313a21c2437f87e11ca62ea2428ce4f0ba601ac0338a831c6220bc543861d0c3e1504428878f1055214672c8367057a0b4452d8a57063e337c1c489ad10a2214c06888cf05cd39660468069047606ac0d487e097d72fac3784e5798ba1fea72ac42b0d41394e3ef84ad173e0d943034e51811e02343d04e4f900201a4033839e9c63390c541485194ee1fdc4d48851132e1f942d285c30d7e15cc7188a6290b716cc33045d38ba6216c53586210b66392c5434e4d87123882680cd011351392e330894b1c6721444d48e329c9314a43f04e4786b21c52722c37f0fed390e7038a7e9c831b2c5314e3f8b4a375a71ec3c9104d38ee66a89489c7321444d487f28ba7216c2e9808f0116182c32a4e37811e022c32d4e358ee62042711c3891c59385e3fb81bb16cf26cc62082e490b7388c5b38e170c422a1c52d8a8b19ba26d442d89a71c671fdc1c48a569c6310c45394e2f8b8e1f92716cce70fed38ae3f98e2999ce2042713ca731b9f02ac05286d71b9d389636f8a529c472d9c5458e17150e1884047808b00d2019c1cf8a5707121fdc4d3885b136a20541d083a914be0b4432c85f306d138863308e1f8fee387662d894a9c2f174c047808b0c1619625b3c5d31c2e29fc033806b0c8e187470e8a830dba298c70b85d300ce01ac323861d1c3a2a0c05580a50b9212242188b669c3b20b47014e1b857e0b9270bc06700d6191c30e80ab015220bc70b87d09c33171c6ec4e1780ce01ac323861d0ea229cc6b4806700d6191c30e882f0ba6380e2e587e89b0b37943f04d45880e115a2e9c06b00ce174c6a286470c3135162f785d314ce18845458e0314fe36146a24e158e120dba6c2c741015602a44ab876b0fa220cc54185bb102226d442d89950fca35861938a569987297c6618a5a9a8b29ec54586931ac1255e05580a90f9e1ff43e546938dca02ac05489b51372216c42889571c2a2a0c4198c3d0cda35143f486931b0a1a5a70acd57015602a4047808d1c271d44708c7a50f95383e7038a829c1b1dac4084e039516299c3108e029c171e8c3874e098d7a29ca703c6c514ed304660880889c07380c53b4e058b9a1fba701c7731c0320446ffc9b510b625246fec5bd0cc137ee10681af1bf303741744df78b7232ba6fac7e9150537ce1d78cdd1be30bd46f7c9bb1bdb266c46c49659336259261ecc3d14e537ae2e080dd186f30dc2ac4de98ee629da6f3c5c11baf0ccc3f248578b821f922f7c06b00ce187a2e9c08f0116196c03580670c3e375c31085ef0ba6215c6e5c82d0fd5357603489d1033e072242bca6714d6169c2e88a5706260af42958d5d01ba2494496885b10ae24c44688dc505ce296c1688dca9bbf24e44a888dc8bdf17bc6eb86211bbd379600f80210d11378e49989ab1311377e3f08a6714d6169c295808f1426377c340845d0ba202ac0528483081e155c493cd01124d377e53b8a6714d6169c5398de11bbe298a6f0c52b088610642c18bb90aad377e05580a51b46101c20084829b4702ac052808f142601ac4e88da290ab20b435e8a7f1b82372442a4ddd8fa21d446ab4ddb8d7e29ca6ebca6714d6375c54186210b5637661998cb58fca26663308cb51331375e047808b00d6019c32d861f1bab20b43f44dd381ea37462c288af915e24c26e1c43d1b85373e2448a628bdf01ac03385ef0c31373666a89949b970dcc52f4dc981ba295a6e3c0cd0285371607a85849b87121c5314dc1815602a43c787410f9936fe20c85569b1b14ac2ab4d4f8c46197242acd8d10aa353c3108db510621fac4148a7706260e843618a53066e296c52b80f5057e0ba462582f69a9f21546ca85cf14ce14ac6c685a51b4229fc41887eb14ee0c4c3618a53066e296c52b80f5057e0ba42c28cd5119521566ca85cf14ce169453d8a8b0c5a353c42a8a7f1a9b1dbc40848559b2a2a2c31685cf14ce14ac6c68a7b0cda169405580a51a8a36fc492892b10b62154498895d0b06353434b4dbf8b4a173c6d98a669b7b153c0a04d4f8a5602ac05289b51376216c4298925126a353a6ddc60b0bfd36e619b830c9a8b1c8c6a28833150d36de1b8880a9b6b368453f4db38a5615626d8c5831b5f10f42414d619ac220426d6c4b10c0d36ae1d48c489b5320bc4034da7905e20126d2c8330fa123de34487e090b3216447b4da3887611742414da18d7a29da6cfc5cf1b29367631688109b3314ac6cf85589b1b06bc6ce8d991b19367e66087f89b3b3554541869310a2235c53d8a570fce0c4c0d7866d0b4a02a405281bb14a60cdc1068a5b03a20afc17c82f501ea0e841d78a6b1516172c6c28a67105203743238a6f0a5a30042ad8baf975e261a6cdc2c705ed366605480a50425365e05480a5066e084a6caca630d8229da6c9c5351081364607a8d8f87460bda6c6ca530376295a46ac8d5136e22126c5c7230fe9362616387d89b0f20b440246938d2629da6c2c5cd0b96298c20c8a669b071ffc1b34bb181b2044a421c9a510852116422841517612e965d280889b0303d42c34d7f84a2092c1f34d7d81ea0be26bdc2bf05ed1a4e49386929af31be437884bd092d) (ReplayFast.packedGroup 6 0x18b472548d9950e02ac054883110521fac3e883a10e322dfc18988d90d9e294c19b8a5b14ae3a1615f8bbc9b87351453f8dc31516398641887e89b87351453f86930bde370c53b85791d06298c2d78a87015602a43168e610f961dac6398d9c9cc31c6439f8a7b0efa33a46ce4e5b8ece38426e1c5791b8629ca718cd4714f537d638c87f29b8729dc3608dc29a8b17bc34985791a8a29dc3638dc39d06298a6a2ce610bdd33c66f48a7699a3173c73a49b58fe6256e6608556926b266c49448df85a21f82446c693187a02ac052860b14ce1fa429585a7105a20cc5458a7f0ede18b440889bb136a266c4db89351292160c73c8dc290a3266c4ad469394ee29ac4468a8311be1a4c5d48a728d27284c4e8808b0ba630f45358e31111a2a0c2a388510fc21a4c2d18d2d1d0e29ec33981df05a2342c1fe848b14be396c046808f1b4a1a8453f87a10e321db441586ef151625c41d48cd0975317345cec6c114c5214653585d3111a2a0c61e869311be17345318a7717522e743408850975329ac4468a8314ee237c2e68a630cfe21425cec5470b4629dc2e68a630116284c047806b1d2e041474c88518d8229ca349ca6b111a2a0c46f85cd1426023c6a28e31187a29ac2a385d3011a2744509808f0fc237d452d8b9d0c0e3a3c1b083651752214453b86930e2e2e7c3a087a28d272a2c535888d1506237c71885cd14c629ec3be8de90d2633c26f4c6c714fd2e76535888d1506237c2e68a13011e100c22b48df9c6222345418dd5111a2a0c3f48a6b0ba622345418c3d0a8e167446f81011c62166c6fa87e10c16299c2de8a8b01d620044198a7f173a0e846e48a57064a37a408989bb1113266c4444df59d123a140ef4b9d8116019c4e88a13011e01ac3ee8e91173a0d9c0a048df9516174c61e8a6b111a2a0c71885470b3a02340458a5b07b60ebc6fa88011066237c3f74e858806181a46fca7f1516296c07583131d0a0bdc46f88f9138237a2742ca5b058e3a1452f4df5911a37d2718ce31111a2a0c535806700d6172c30f4ea1875e3a6a5cecb9d0fc13a5619c87ee9c6330f42e98a6b0a8e167474a808d0116284c047806b020a34b40628ea115161f8474b86070e0e20ac4128e3107a53a862a3859d018a296c047806b1d460e841dc8ea114bd3a8e2a3859d018a03ac5438a5b101a0234045808f00d60f6c18e8ea114be0de416383e10d620bda750c85306de1f8474fc70d0c0d3a6e15f8cdf062a255a74aca6b111a2a0c61e85470ba6019c035861f0b962ffc2cd81011d292e765ce84071b593a563f78a7700ce2744509808f066e038c5298573139639d43618a72911b29ac4468e949d23023403489d114263a424abc9ad1bda0bda446ca6b111a255c52d4c3391f2237a4abce9b1c0e29fc61e860b14ce16ec54589570ed60ebc18f8c329d3b19fc350488d987a29ac2a385d3111a168c2ce8e0714fe29dc74d8c3d0c161f8c2a3808d011e175c22881df12ae1f843d2867f1bb5223661e860b14ce16ec0758de70666267c4a8888d1b92044a74dce0714fe377474ac06700d63a5430f4e9993a2284c01281df17ad3a5e01080c51b593a5653b8e0f8d7e1b2c5398a630b92383a749c70d06dd3a460d58b9d047521462e9885110513a3e04580671d1b032c0a04e8b8f5a0f920efc9d11426077a744c08b00ce0b4416a81409d0f151c2d1810105a20b4c68584ad00493a160458a13020a34b473bc0c506d130f661e8e769d0702ac0528a13011e121c244842308b93a0622b80210046101c73fc2db0fc134e605580a90ed61df43e6874114f530f661e8d390fd139f605580a90fa2023404787410f4a255a73dc31307c139e62d78cae9a7339e44198a7f1a7236845394e7980ce01ac30e4e779506355c69cc06700d634e430e4e659cca2a0a707c6cb1c1d39ae3b588129bd337a44094e659cea2e82707ce7514c5330e1d083af0752330a69ccd391cd639947074305860a1f8273ac0ab014a305a4c1c985130539966d28a7f187a02ac052806700d629dc30c8e750912399273ac4311ccb1b1c5314e5187fa1a8269cc5d3011a023c73a8e6f1cee2a0c7328e510f4601a4033808f105a201c414839906aa0d4c69c87149ccb02340478e649cdf02340478e6e9cef39dc53b4cf599ea155a73bcdb11ceb019c03587511cea19fc53b8da5150639dc30c4da58ea202ac0548da49cef1b2c350843114c539d63a880ab0152023404787a5105e1f42739c53f0b3539c64968c2998520b9a737c67f0f4139b61d488129cd7255c53f4e698ee6110c66c88109ccf03d418e8dc5075e377c17b4e658e8e1e822a8c01f00461542731c3251c1b0dcc16082e69b631b1453f4d4b85ee2f3c17a487590ea022261eca6f00ce01ac30c861d0b4a36c454185cf0b96298c53585330c4630f46a585a514ee110c2c1893912a226fc4ab8e0d1515352e311853314fe145432e894d133624d46a54c3d8b9e298c4168c3d14fe39862e78a630d8e29da61ec0ab015229dc3608c3c9cbf1d446d44db18ace16945d085c914d614cc3118db1133639726eec82f015602a46ee4e5d929a19826d8c0ab014a24d46d84e5b8116284c1828d2c929f25444a74e4f8e3a1fca718ca8710a20f2452d83a114ae0e2418a8c96995b32b44d44853804204fc6d648518ba6023c046806b00ce))) (q (q (ReplayFast.packedGroup 6 0x16d42c34dc785a21f841b3836d078e371a75ec3c717cd3aee149823a9d6b185430980789d57189c70c4ea7840a1222752c62b0cca13842c14e8180ea01dc1cc4e0983060f626c4c5a71b1934761bc8ae697eb2fd465dc0370d492de6269852085ff2de417f8a1a98cf0c6c61fc2c717530e8c17a4b7998ce2ea44188c3f18ce20c46268ba916f21e5c75a4baf93121f625bccba918ce02741e88cbb175e20c417f8b791a270ce43f54b798fb6276455a8b790ea22f660e186a2975f319c5d4809d02fe19444188c4d1976152422b85a10b4a14a45ff8ce507a22f6417f8e99155a2aac5548aaf0832155c5d78d88997720c4328817f07a22ea46338bd9189a3a02600cd13166a2ed657b86cf15350bfe6338831189a2ea42bc82ff0c8e151c41488251a3a2f643cb809d07a205fc74042ff906231346008bb51976006c00e89c9146e1d443f587e9100a36a42e581611a4e0bfc1ca86190d5213440e482010fa132ee6338ba9106230fc6008bb518ce2ea45ec8e6105fe16942e58da90ea22cd45938b3715c62c2429686730582037449685589853011c65d4c0198ce2ea441887410f1e36a44138ea706aa2f64389801d1a512ed64188e03176924b64968c0112a2263a5dacc67106231345d48bb5185236fe3cb83cb104d30a66df8e08976b319c4188c4d1752398417f8bb50b4a20246d484d90fd614841898337190a30a2633c64f17a930a67598dbf1d320274328882902fe3a042948ea518ce1064360855715ca24b406e837318513a9657886c11615319e56d8af50a5a0dcc06e8c671d4936fe51d86c1144d321615887970f9d2ed64188c4d1a25234e01980370ae51eee2dc852d1b7d0bfe4188ba91d4e1e543cb88d30fd61fa418985cd0f763adc13588030ea20e640aa8c8505fd234e15e82c1057e3aaa17fc7e30fe20bfc2d2878f06e2234c5da8b35164e2cdc06e86731802319e63382e6976b0dc420c8bb5165214b475cc0dd1ce2155a75bc8050fa20584756c26307311eee3dd8eac9d4f0dc45d48831104a209c32786510fd61fa42d285cb0b9a3a9c19b83d31d6b0a2c3e487cf0eae1482753c31306720bbc1e78ea7013a0b045138a171456013406e811918be0b9a759c2c1057e2b0a758c53f0b9615c2756c52109a220125d4cda514e620c453b8ba90fd13aae7538e09008a011c4468a1e9c1302745ec8e089d4f288c561809d1c970f44704c65110512ed641787eb06261fa436088d38b4a369c3ab83710f2e1e543c789e5144e017406e815505ce2ed44698af511f214b4497855885ff38243cb87951c960bfc7538da71cfa3aac3f485cb16361e543cb8e0905fe392c7538da71cfa3aac3f485cb1d593aae5238b21013a14fc2b88eab0ae93abe523809c9d5b173c3608af29d5702442e48651139620a4754c17f0b453a9e5828b1116161fa42e68ea38d822bc2740ce810b45257601080231cfd0bfe3c78e4b1d3238243cb87950ed60bfc5888b0d145627a45328a2913ce2c2c04e8da702ca1c643ab805d0fd205241cb81550b4a2b741608bb5160e14cc4ae4bb5976a3a463008603081212c217fc78f1d321e5417f8e911b4d3a66335866d16813a4673e87570a8215d401b8e8900ba3a3e0aa860485ff1dac3c787951b4e3a3c73e8e090f2e0bfc2bb85a51d322d144fc8b290fd6173c02e83970c462b946f18e91159d378e6c48de31b893a662d28e990fd6173c75186c113c93a8e2e785a500ba0e5c75186c11d0d3a8e75186c11d493a8e4c489ab12661b0468983370c4637145624e998e32291c5028a81148a280c5a68b2f013a01740b28149072e2bac160895d8fb226344c48985135625c449986ef0de218d424882191d450bfe3b5878f0f2a369c74787bd0eae1c647048797081e00dc02e8149072e3a6436082ff0fd2291c5408a4514062d345978aeb013a0b040b287d9131a26144ae89710d2e1bbc37881bd09261244751c21d174921c64d1887085ff00dc20785611d4626344c2895d0d2e1b0c0d782ff15fe10dc68987eb0042008c20083371cfd0bfe2b085cf08f6108c5518213041a0cec0f182ff11ed3a8e75285cf1d462baa752cadb1d470b043ec4e99806e2d143f487eb0b9e158421b8021004610043f082db1d230cdc6894e8f9cfa1d5c29485330aea00dc02e8e890ae205543028e870d822ca2744c3fd09613a1e59785cf15e939f6019815d00b9392e70487970f1e2cec51b89f5166a2cdc58486731b4e01743f4839702aa16942e585cf15c62c6457b82c10886392c73d85290a662c9c5da86009cf71f646f185829c9718843118d35164d3826417883116b1370e01980370ae9370641e88249a8b376c541492985820b92446c3c9062117be4468a7f187a17bc6e0882d0ba620a41d08a770d26182c5338d451c9624a44cd8e0911e620b43a3880706e2370a725cc3d0bde1a4c3058a670a56169c2ab85d30d2629dc2f78c3d0c16299c4468a7f1a8a103c35e8a730e8e3a726e1ce7b0fd537063498a770bde30f43058a67151622343168a7f0ee620442d38c729a8b29fc2d38a77011a023c53d87a10eda2364545862d16ff31cc40848d9905a2092446cc3d0bde182c5338a770d2636944198a7311b2370442a888c91b317bc4198e7c911b29ec44685ef9a8a29fc2f7869314ee174c6e185a50b9e298c54388d91516) (ReplayFast.packedGroup 6 0x1d245af4de18026005416d4d9981ea2b2a696c023035212bc38b4baf949e18742b74a4f8ae6057c2b74a238ba618245114a4b82020c2a523c5b1132528be1fe8427145d290e72287f30e5a2ad251fc5b3164128ee55885b1157928de1bf872d144e2df43fa4a3385b60114023830e8aff15fc17c4a2f8e1e28243b44a2b95aa262c0d18308939306744e44a2783763012511c5f10c1a282403c4a1f8a8212b425285f1086e15ba50dc2c10646285e0dd82e494270e8c18d83de942312b42064a098e1e097c38b49f1865e0f9a4e4c25b0391271616383a30636074c17a89b78d620f7a4d5c5a71b3126962d48de0804b2804012499393da264a4c8c9e91321263e4ee898e931b28244c6498b940a262a4c3ca0d130d26164fe898492f727944bd497793b225da4aac9f912a925464fa8950928f27544a3494393c2250a49fc9f1127d02764e8809c927b274449e4939939e24e2021c031008500e64e3803891db009c47649a3806a3bda4cdc2871a590146018805080a700c4029404f813e00ec027409d9392027200ec01d0139006e00d809c8033006404e4025948600924c9ca2f004926465158024931f287c012498d949600924c5ca470049261e5278024930b28fc012497b944e00924bbca1b0049255651d802492a328dc0124947942e00924a1ca23004924fe5198024927b284c012493994220092049c093004902460488024809301240124047808e0092021c043004900e601c802491db27140124095812a0092022c045004901964768064802323b40084089928e0222425c9471095218e4a3886290d725ec435484d92f62132488c97b1221231e4bd88c68a7b264c29e48479326211a451c993114522064c9888090c3264c4304923934a25da486c9a5121922ce4d288b29143269445048b1934622c243ec9a310f922ee4cd88ba923326ac5d744c59356131243bc9ab10ed245e4d5893e91c726ac47148b9936e22e2142c9b7050923e64db893c84af23e412b417391f205ca0a8c8f902a1239e47c88e6911f23e4447489b92a2226a48ac951128522fe4a8893890f3261443c47d993221f6245ec98f0fb122ee4c587d89173261c3ec489d931a1f6233ec9550cf914f6491853c898b2454262489b9232131244cc91709890a1645f828484af22f412b48799176095a43bc8b904ad05ce44e817290df226c0b9415191320542044c879011121ae43b808880cb21bc032486990d20192426c86b00c9004642680109097212c0084847908e00425f9c68717e53ce618b8bfc979f00f45e74b87807e2e1a6c2c0cb1b093a5e2a78e9690a7153c429483f805a20fa78dc67f1e353cde3a88ab49e6b173c7414bb1864a2ec268dc0a91a3532563398c949d7b012475e48938632224a799c5b11a090aae05082aa837f00b40df40fb807a03ea0eec03f03b9076e01f81da88930104224444d80821132225c0410895107e017841e97f700bc5fd441d805e107228bc0a30a2d013e014804e9def096c77b4d2d81523cca5bcc0ab16f1272e02489ca9a4f00dc6934d25806e3492293c0451a591496055852488bb012422e44598092116222dc04908b5115e0248456887300dc21c45238156149a290c0ab0a410aee055852281c700cc07140e58066039215ac0a905690ae605482b8830f02a415d40a7814e061a028c04300a10626053818880a7010c0294be780922f9a082c0450209041e0228106821701140854109808a042221ac037086903a601980e8856f02a415b41cf806a073a0f5c04703d507a602381e8887700dc21d4437806e10da0e6c0350399072e01a81ca839300d40e440e78066039a744c4c91d110e7601b839c907f19ac33a8677002206fc41f89a3113d3cce12c82b69e630c941f04f2f82c2187c796c077073d303e25585fe931326ac4c48c0e9e5712ac3874f298a0a13dc3e74f278f9213e43e84f258956141a791c6c715e13c8665e866492e326144b84e579cae1f9278fc8350fc93c766188d9c919f266c467496d935625b2439cb090d7a2c2a433cf0f0f06022443989a510ce1fcc395872900c93c6e3a4870f09921a8278ccb7116213c5e0be83689e2b1d0c3a280789e2708bc1b3487190e20222788c25f04753c3e1c887f69e1b0a0c14082f49e170f04784c63310293c1e06c839105cd3b7676e86a890db01944a3886c9e0b18dc781c5330b053c0638e87f49dff0afc07a831705f2377c2c44efd98b624ca77dcd4d19ce393a421c8430021222e445836691ff264c47f4ef984ea09cc17a48fd923a269447e40e7817e054c0734ef7833a073277ac1a503460d9a779c7dd0cfe1a0c778c23b06cd3bbe6098dc4935326ac4d487f49ddb0dac16b823a9dd71c643544ee9899a1d92773c77d10213b9628b8b95972a0222771c23706cd3b86228859e9dbf0dc476ec1af05c93b6e21286a09db307441084e7785b239da76bc6210b353b56323882a9da7151c3f0496192c2045a768c21506dd3b3e35e8b0e9d9b2c3c35e8b089d9714cc5834ec9885e1a825d3c36f06ce05545d347618e8e1c420fac75503e91d7e3af80770ec136160668d849207268c4814ec78ee62c2a762c2c707720d32761c07500e61d8a760c5410c16202469a89318bfe09ac0aa8bdf00f10f5e0bf818317fd0f561eb809707a90bce18e8dc507c20bcc4984ebf81ea)) (q (ReplayFast.packedGroup 6 0x2c8c7f38b5c9fbb21644e04fbf9f1a3efc5928b33158230241608533151628345a48fdd16a219cc73d8443182a2c0a7eec67f0e8e1a8c402880704ce3ad27dfcf8d1fba2ac42d98fbe9fe70aa419183de9fe33fac58d4fef9fd62ca27f6ca9d1fd719cc3be89191fd326e44084fe787523f961b98fe390fe3f7e4e08fd790b23cc251dc4310e8e1a8233ec4e11f1a19f455f8b5916462a947eb8b5c8cfb19f45608abd14762ac419883a918f119f63458f8d05823f745ad8a0b149a2a9c5928b33065616c429987e5132e265464f891919aa19a42c1858507ea0dcc6b682e7035e06c4057884b1fbe2d4433e874708861a9c7f0c43116053f7e3398b489fbb3e347ea4fdb8ce62d127ecc543085610327ebc5b106563e3a270cf8d09c22ad459f8fd59eb23f4e4e08fd190b23f1e1d48fa586e63cc2608cb370ce62cd25b2cb370efa2cd2270c33f09c230445b28fa516412d965b28fd09f8b2a8c35f8a9c98fb1df45a24b659f1a2d945ad8aa714362f447994b6598fa2a8c1988b650752338c4ca4c119f1a30445928a9718fa2ac2608cc1116662a6463e8ab2982316cc6084fc3954e1b0c5a44c1198222b047dfc3a919053ef64a786609f7720447dcc77d156d3eae0928b9a982314cc1608fbd058214cc6088fab16ba21fc4dd8fb911753eae16085331f7614cc334866d1f5618542f78fb9102a28345a88eb514362e4c465880711f209742f1848b0e293ee6338866f0cd614cc4dd89b919ae245c2c185850bce178c00081251f893eae3368fab16a2286c1918373193e2014478874107be0aa45ab4fab837621fc4dd88cf10120dc4194892898230b042998fbb1f7214cc49985850b06252c79d816d137219bc33586db169201041dd881109de30442254f3b81461992270c4e11e762aaa7cec9170bce3f1c2f14f9986261fb279dcadd15be169c570852d1e76309c6ac4f3b95c22b7c311894b1e7513862708f9f1f363e645b18fa11f3a2c5c2958fc29f3b14b43118b21152e27ac5348a2d1f7d3e6e58c8623164d3e667d082c118123e6458b852d1f3a22e44928d589f330b0429586231f362a62537ca6f003a006400d893e89c313845b18f9916122cec4f98a9b146a2ad458c832b058214ac3f28997132a267c613891919aa3e8e4a7858308c3118432e4f9996c63e6454a8b07160a2abc7d58b109f333e645908a9713d629a45168b1715620cac0dd852d1f453e667cc8fd1951a1b6455e4f998a563e647e1c9ef146229b454c8b2f1f7f06ec1958fa38fca3ecc4cb4f99858214ac7cc8aa31f4622e47dbc9951e653e8e3358b45138b1b6454e44e198121382273c2a9138913867d18b0913e628d455a8b19164e0b042958cff184e245c48c85590aae178c1fc80d70976139c2c18cd51292197426f84e09f53107c008890089cf155c25d855901ae0fe451a89f309ce138659a86770ce63e9a230c3f509c215642ab80d708c212fc7e14fa39f462a545838b05155e14cc1608fa91f753e8e7db8b17156214b41608d59124a3e8c45c4fb78a563edc54c8ab305823e6e7cd8fba9f6f14ac7df8a8d13ae3f3c67f8c27122e24642ab85e3059e106420a8fb7115e160a7e7c66b156d3efe29582c11f323efc45e8c2f1ab53f3616089189f9723e45f48d370de13f1e2c185851f8e059c48c812705863f2642388949f6f3f1c48c82cd0d863eda7e3c66b0ce23eda7e2c6db1f6d3f0e20f88fb1206210433b844a9f8322fc4df8f589f7b2a9c7de89191f7f19ac54e4fbd93723d627dac91913713e662968fb91266252c2c185850cba000419180a309c201040dd852d1f7a19bc3388fb5124a24bc47c8c410bce178c4948121024a12e47cc4fb58ce219bc33580410aae36cc20c80d71f693ef629682c11f771f646208a1a9f73327c50d4fb78082139c7dac44b0022241a7d9c2c1184e327c48c82e9125219bc33880df01ae0dec42088651f63106c2ab4faf95463eb659d86c316893eae195853305821f944cb89191f5319ac5854fa78932211c4874fa58db22a5a7d1c66b16353e86559862315613e7e583862316093e76335862316353e6e3358b289f330dec5cd4f97926a250263ec3a918fa286a7caca910db22b8a7c9cc9117053e46299858486630cc41938a8c9f1f1f944ca8c211eb1286e1b98a1a9f1b3e34313862d162d3e36592862316653e2e16382f49f1308a43894f878ae60fec2cf4f858c9e194400e4f8389ee14042434f819ec2101c2cf4f7f87460de41ef4f7d846e2e9a5b2c7e516ca1b642d88a969ef7144c2878ba49ef311dc3e54f77931625444c7898516ea31746c54f7581ea16227b9cad10e462b327b8c5c315253dbe0be81429edb08dc78a87109ed73c543874f69813613f47b3c717141208e27b2c50109fa10327b1c091012a19527b0c049008a167a7afc18102153d76280845c9ea33d647a84f5b953e0cbc1f04f59875220527abcb510e462cfa7aac76d0ddd3d4e0be81409ea333745614f3d9e7a2d2c3918b38997700d465d4ef7802e19fc5118ef69e9f0ee440a4f4d8a0a19647a5c0970f453d2628287a30caf025c32d46538cae02643294f47812a024432d4f458a861a143f04f438302041a7a0c5c70b8a2bfa51fc5c7147d3cfe197831d151d3cf638e872d166d3cee42d8ade9def150433f842b095a15d43878a090c0a) (q (ReplayFast.packedGroup 6 0x21644dc88e31376233c16083a906e60d341a582e707be02c409482711f250d060dc8341068e406a7d3c01d0032011a7c7c2e702960d32760c6f1097a1be2747c67f0e961a9a5afc77d168d21e67e889a0868f0cfc43c8a0d15162a9c58a8b5b0a82182c4048805126209ac36c8b3f0e8e0d1c1cc487990f22c441fac3f5152921e643c860b1012201413585411b860cfc7e98f590c423b0469a85ff00d6023c5418b5f0db215d453987471d1121e6305880906e215041608aa31d1e26ec19888789d1f182c2a08dc314a624c43108f5890f3233c41a82e70fca03442d28570868306e41a08b5d1626380c7f38b2286830cfc1a08a8b054a2c521a0c2c10bb20d0453389e9152a29945148fd50c4218cc318862d160a151c4988bad065221e4584875d07520dcc4848e8f10263dc647988f1119e238c173834d069602c40a58c9384fa324a484c3731fbd21e653389e91faa18843168b050a8e24c4308890911e63a3c02e88789d1f201c1b883a91e6124c6404880512621802484c8cf143521e636a8b0e8e632e4c4034341867e0d04152c60b1012201413585411b863b0415287470eb601e41a3c15502ba18142ba834389fa3a221a0c60b10122014135833f00ce0e62152c60b1012201413585411b863b04152815d00f22f7c30280bf1ea50a9613585410c16370c2b885750b9e135c21b807907fa3a3a0dccf7106822b045468abf155e16f45578ab30c4e06e455a8c731566189c7dd8ffd102106e63138a551432275c4848f59059e0b3429689bb137226f44df8935122e253c2ab85e70bc6197420a841b08320d1c090834309be210448d88650a2e06e439882a510f124263138a1913ae3d6429689bb137226fc49a88bb122e253c2ab866f0ce219b42f385e30cba106c09284df1f4d118647389c086830b047b884610682282c5268a89154e2c54599852d12122d6c19585bb0fca265c6138c9f1232155c3348f8f167e35b47d9c40f1cb13e3e0dd8fb292132c542968aa71512293450582c112122cfc2de832901ba30b48178f8f035e249449786211172223c33487e90b9a2c0c026811501d61a945fa854907f6168a7c7c52d058216f4616902f036206dc4928c2711f222e44a585e70bc61974090812507f212e45cd4909858206ec81a434185823dc42308fed06820cac48486270c6618c458389ef146229b459886d90b762c9c3f28997132a309c64f8c211ff621d47c789190aae15641f780d7108e06446b6437b85820dea7c7cb07146227bc2978531108e06c46b649099fda0cac48485bb1f1d24267f683f58d9a2c2a1a0c3f516262cc4313890906822052484c52d08d326ec226c935205d0fd61608579202a3d6431386330c622c1c4f78a3114da2cbc81c8b271ff62e0c43a8871120a16f419480dd207640d481781b7124a24ac49788b912123104173837d10ca1fa42e68af5009a105c28884690d9e0fd4226503b8c4e14bc2988a3113de210c0d882c10b7a0ca406e82e90fd223442e682f11a322bd27fdc3bb10261dac3c28ffb165540e631382c12071312e6258a1aa07306ec2de832901ba0ba44688c2f0abe10646268af4a06f30ac2af43418a5a0b0419480dd205e249449788f91882179c1a082e6a06b0ca4616c0dd185a40ba819c52f0a62210280ac9c110b226ec4679014a06314542e2865c9fdb2a9454c8627152a14b450a89d314a20b047f68a9f205e249447c8c211172179c2f188151022049409183f907761dac2758ffb10ea2a6c3388846a05f16f46ac502986e63f7c40a4fed85823fb27e2c62101d62ffa7d6c53b108d3dc67b884611f5a2a6c7018fc49f5b3dc423090291c063eb2816ca7514722e92814c6d920071b3459a4f719ee2400c8148627153240ae59786cd165140a68019024a04f14e448c4f71a0063dc4812cb5b20472a9c810c6cd1691407e1b982e6a03b06bc6b64f71a00611847b8901b954a2d6480cc6cd168d3dc67b89017951a403e55e86cd156d3dc68078f5913762704467883510b23dc4551901587520dcc19183df03e224a27b8c53f202616944698f71086239d42b78eb50eba1aa413388069ee31b347b8501386621f92808c5110cb9403e1d4881513762704467885906e62d1454e83271ada07c41ef500d835e1aa2805c6a50d4209a40e450098ea21f1a803cd2b0a41401615483de86f70dec0db82e4a007380c2305001855227c2270c74709c23ad4402467d9696145457d44e18eba19fc403826704ba1a9c3888715085613fc69444619f1a1384345867d08c22c4c55f8a49140e2c8c5ae82c11eb23e8e2d3852b137626fc49a8cd71f4622ea676cced13293ffe4a7865c9ffb2ae43b58ffb8cfe1d1c3878805100e2f7c7e044619f1a11845928b151582169c29582c11fee2d445a48673123233fa7fcc8e512823fc669b834a88c33e342308b05162e2ac429682c11fee3fc458e4fef8ee632fc6fb44619f1a118455785a71eb731cc7ac44619fee3e3416084610b4e2c1c5858b0d0a663faa230cff71f1a11841608b07165614ac7f7446185823fdc7c6853308c23fac1d4837310fe3f747ad4ff78cfe1d1c40288070d4213547e0c1610c3111867c68fc10a661a2c2c18585000201041608b0b08c23d627fac5a70b5e2bc27dfcc13102111864dd89bf126a22ec4a784608cfb138433e8fbf157e) (ReplayFast.packedGroup 6 0x2c4443cc5c710f23412849c6c516150df6160837d1ae142461608feca11f22244a6508d8ee62d1283fc2150e2113161c087f504920d2a0dcc4c5037241fc560508b81c2058a844c4c11749421e55690858d962ada841c9b92103316c635507f951a41d61979074a0f7131c290507587523e666358c9393662164604c37907c122de52b8019003a006c4bb44c5837213146498aa706522a9c7cc8b151c8a26c44a789ad106a22dc5ad90751812198245bcb15116e1f9429f85b11649324e26281b920f60c8c649507b95320ea468650759c063e32649c4c503720ea46868a6d14623e3c6499074a0df41bc069907b0b4a3d0451f907d886214fc2b9507b8c4e0d0432e8b831746210c25c85390bc534363139074941f339c40a453d9c8a26b44d388351842215c6868814802312644898065141e0042262c53d154e0ca4262507982ce02d40944c53988226cc72244c5898a14f458a8541154e0b040dc837f116e2d6c72289ad119e0b9c5138b3f01a22c5483c85cf18a541e62b9843118a53f860b8862b1705314e58186cf169122de58a82c106fe1b6459f8e45135a233c41a82e70fca03442d285c31fc215ca29ec4c50bb206e41d4853d152a22dc6299074a0ef006c4a34c53862618b454b832d18a62a8a45bc8b720eb205483589b8916f3e3c50a8a51192514f6191853c8ddb006c4c5453d8bb20b041bf8f8f1c8a26b44d388cf11c23084494837b05ce0d341a5887f102620540d880b104fa18cc0948895112e22dc111877d0dda22ec29e800914ea324a7c7c2c106fe3e3a839c5d905820dfc72289ad134e233c41a88e1184224a41bd82e7069a0d2c43f8813102a06c4058827d0c6604a444a8897116e088c37688bb0a7a00246498a8120e3171c68248939126276a7c7cf0f135a269c46788e11f1d41be7878b7d1e0d324e318863305820dfc72289ad134e233c4708c2105ce0d341a5881301a6324a836c5c70fca265c835cc5b1c8941a605785370b0931f663e8b4ca0cf14343325063805600a40008114a0c310c4354503d886215ba81cc92906f606c45cd44c5837213145538f99865239144d688cf05820dfc69f44c583720ea4262455591222192262c5d905820dfc72289ad134e233c4708c21069a0d2c409881504fa18cc318832b207216942aa8a51142a21ac44b8f99098915562d289ad0bb20dfc7cc827d119e0b04494837b05ce13140d88555112e22ec45b86ed044540e672289a718422054318863310260dfc16088e1069609f41a689ad119e24d42ec887b18ee40e45288a1510d62e0c44b812901be0bac2ac818f20b140e619488cf20790cae31886331c8a26b441a832b15460cb442b432b8bb216f419544c585823f4417380d702510cae72289ad119e24d4160837f10f613141958a4515022e0c6488c770252037c17585590362416263bc53101ae1562262ce45135a24d443d89b1129e269c6108835119e0b041bf885712523f441bd82e7148a2a040d880d7098918fe31f8c769e6f13bc2c14cd98c7e336408744c5a0aa0d0631884c483730cfc0dc834115822a3452b8abf20722abc30582a5100a2af436c86df1e6e2aea81ccabf151a40e455e83a920c2418c55a50658cda2ae2831c6c3156d418619f832f14ae276482e8e8106e2418440a89bf1382253c42c83df053a0aa455d87511d6e3c9c2848521189a19742d38ab0a0c3295c4ec905d06e218843168ab10a8e24c45d6880304c60f844778c2110261dac3e4905f95761dcc55b505d9012201c3ae8baca0771b3c55b5039957e2a342dd83a90db2295c4ec8a8d06621f944ca89a118422164409881510fe1dac3109039100e20141b88bad07be098c15487c915750d1e316848c86830b041a08347154a2d74194903aa0b740bc82cc52f0a62210a82bc5cd0b3941564388875108e41144325053834608e2623c8d713720bdc40a80eb188d0d1e1a08347037141363a3867f0d450d1e1a38aa706464132828c52b164941362de904ca09f0e8c56c504d954e40845ad82c1209a2c9406e83731ce339c46d9504d85820dcc06e82e711a20bc468c8c4d16050d1e1a3903f20960cc4551504b864640fa824c5bb0fca265c613887110ea21948228847208f14c406b8c36a08b14bc2098556a08720d4472503f858240ee1d48fec898b329432e4347868e0c8c2624d6b8a5222e2262c347098a40ec81f880f1ad641064798fa4a07f0d1c81d8d6b13763d6281dcfd303760cfc7ac86210c5a40ec81c903ea077019c03485ef0732202281cd03b20721d1c3ae8751175a24c42a38b1f0ede2c7281cd03b1632151c498861100ba40e281fc80706e2203c81f8c9f11e23cc281fc80706e240f61608d3ea07727d43a3875113fa1dbc500503997262ce43b78b36a06b19b458e4ffd8832157a6b5c8cf1ad513162628e6c9ff717342444cb78a5e19e445d4347996e3f541608347101e3fb61b989d581ba3cc4463ccab05cd1cbe343822d0e210d1e52989d51faa18843168a970a8e24c45d682430c6628544e98a510bb20ea41a38812898b270442c83a91add12362958584868f26ec4678fd1138221644dc88e305820ea41b9834707be0d341a5892905ce021c058818f0252225444b88a3108e231c42681bf082a0aac246872f0a2613127efc52b11753f46160837d1f77037c17343479382))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac07a917d125e40bc4ec518f8fba32ea8c6c017002a004c8c5ccdf12ed462638c872d0d4e27d28c3c8b9134d46162d3852b1b8a2ee4817517fa2fe28344f687df1b8627a42d3918513ba14ac31682bd1ccd46168bf8a0d0fbe370c4f48017002a004c168897713c2460e1d48f8ea30313f4302517f80de01b4416880922fe0b441cc517f93da1f7c6e189e90b4e14ac4ee917f01ea37148be893aa2ff20b440487df002e005400986210c462364414893f06a60a64300817b07a545f618e888f022603744ec517b8fbe172c4695179a1d20f828bbc4570b4545d639c917387161fea8b8c74b0e9201e23b3c07500e61d9a202c40509ea11728b7c445088e2e12679c807100a1a8c0b08cf2a2db1b3c581516ba2b20bda8b4c2a50c1620244028395072e135c03c5167923224ca8b2c52d205d458e09b8604a2c30e244d4515f917626b43fa4eb98a5616b475c515d87f611728adc5b30c563dd28acc91911ad455e3618aa6a2ab1b245ab51538d7a2d5a8a8c5ad1ab52ece5d988d6a29f0e24173514d86d209741b7514b8d7a2d228a4c37909cd255e1d782bf12ae2e2a8a3c38d07cd451617b9133075a21c28a1c3c906cd107625d841ca28319c416188ba973306d45cc513f871e1ce43fa513d8ce20b0c48c513b86fe44e61738c2b0ab144de0bc8104a26b05c45c1513385ee09fc17c443f8a6a10fc2c3513181a60b141734f678fba3d9a897c42d21a944b600d801d008944ae31d810ea25300cc01b8576a24f167c28089caa24b19ac4fc51238c6e2c62890c52d0bcd447e111834aa23b170406e911b9a0a2f4417351198b561232111c18f048e088a6e6c5ab0a5616146e687e4a22f02f40715115911e24ea889c9a711f2178a888c8e71365443e61788bca21b0c9469f510b84d60e62884c6e115f1441e4088d4d0ee62d02631c75b18c53b1e6108ec6a20b19b445c5103808200f42c3510180ca2482846d08d102141d61b99004a04b14fc81e41b9a04a2b0454690750371420e1d4908310290e061c0838310ca43fe39987f287070e0c3fb50a785a6429a1c0c381202f1cd43fa41b9a04a06e455f9017106643f655d8a8d0d922ada87dc32f07c943e61fe84c9086d405e8129016a1ef42542ba50f5a0be2042875c3a907c140961959025154e0ca487550f38d8e2d22878ce1d0cc543ae62990eaa1df1a0c0e286a2a1d730141bf8aa71c8a26cc42c81f121e543866808e449a0f173c2188d070d4940961958aa703722d74812883316ae438487550e597463f82870caa710662d5c154837321da2a9c191837305820b9c06890e510662d5c87090c916294386553909121c2182c7c685cb21be15ca872caa710662d5c87290eb8daa2cfa872caa710662d5c154837321da439458a8aa706e60b0486450e5954e20cc5ab82a906e643b48758aa710662d5c154832306e60b0417380d121de1ff487988ef06460dcc16082e721e24392879c9f1154d4396191837321c943c606885a50a5215cc21885c5160543be2d28eb10aee2c9421885af160543b664f88f113e143ae553883316ae0aa419183730cc20f9c874c85912a5439e1d28ba4a1cb24a40d782c1117219a435150e390b227c2870c57521bf10c43708b02a1bb046c303502586564092810d02116b5436e0f889f0a1b310c486a50d781a215d286ac53f0b9215ba5e3c1af178d434e2a0860b0ae143462a0860b20790cae19590cf875243361928c0920d623c2865cc5b11ad43261948d3ea18f2df417350918a7e15047c65073886215ca825c5350b0540b662d8c469fab391470e865c9ef7028c7bd4f7193ee40b2195cf7107520cac54a8f8f864a4242195c32b1ee22a947ea86210c4e18b454c8a970a82182c2e590729ee30cac0dc8f711f1e412c58950c58a56160a861cb3d0d7a2d1a81fc0fd06153e3e41983291f1e3f4c81f50c18e1e42fe3fe85fea07f0ca41d488130ee642445854f8fa07e2c3a7b8cf711f1e2cc485ec6271fa942ee47c8948a1530ea47f9c3731fe53e3e0dc832b1fa63e3a850c4f505753e3e194883307520b0440a88131936189c3198a3114da2cb41b98fc721421dec479886b119e225c1be82e701a604a27b8c3a91f1e3f4c40a86331936204c5428a490bb20b0419483731ee23f1a7c7c3a91f1d41ce69a906fa12a15c2836d0951d613e3e3058fd32142205408d86211a6934362e7903c90f33ac484a8d348a7b42a42ff432ba0da2a8c43c832906550dee39f86a086570dfc160837b07522c4429e8e45134e2384610834d0696204c195881486f72a045228a0315460dfc1608f8f165e343472283bd077626b44d389b1119e23e4610894f180a0b9c1bd8a2703622cec068906ea0db0cb4836432b84fa0caa836d06d10f13e3e1d48f8f0aa60ea483950b793921c5280ac54f05aa1f8243cc879216e405455150b9969a19b459d50b790f226ec85ac83520e142ce16990b18d0e1f82857c1210bcd21e643c8f58a15b245c2f650aba12a1812854c17d0c09429e0f38308a14b1b345a1509582a602fc0714879a12a1884313887916b22cbc3058d3502360ea485050a382a615d2850c2c106e63cc41a6909f91c623c280cd019154942761b9834c9d8f3b1c408509b8e8e202a84cc40309f6115a84ac2c1212a2a8c54a9097865a16ec68280dd132e327c80f5095a096) (ReplayFast.packedGroup 6 0x8d41b75089a3ae26427ddc8f11edf316c66f4dd185320f6a6b7c23507960dba6adc38907bd328611d836c977f0afc18a83ad01f20bda4eec3871f75273e3f289c799420f824a2c315074635ba469c76f1025190e4aa84418d8a0092142cc5d16e900c633988bc804f005c00a8013050a262c4ee833b057e0c5401880350b8e34144ca89a1172e216401382f507ca074414e91a6804f004c00a8017004e2634142898b0b8e2774682899f129e0e841d78a0d1c32199c31084411322479c49f8623132614fc46988290b9220bc4f28515004911064ee83ab139e271c1d68017002a004c142898b1c32171c682899f129e199c271886b128a0ebc4cb8c271ab640bc2968642804f005c00a8013050a262c2e389dd1a0a268442c899f129e265c64f8c5b057e0c541c48f0705ca3cc46bf83ab075a171c4e789c7004e38643fd866709c64222142c9dd057e0c5400b801500260a144c6892b08822642495c38901ba47d2220c9dd12560eb41d58013002a005c142898d07120c5401991d90b4a173c4f689e5088247ca4e8c62b20cd110607a82bf139e271c01388cf1bda335c89882e505f210fc0c688431fc22e0c2208f749257004c00a8017050a26341c489dd057e0c544ea83e1132223cc8ec8ded177a27b2142c9dd057e0c544e8806d002e005403880131ba2264c8ec89e91ede0a14506882d13aa3e3c1b88943101218642a38647104a20a41e68be70ef304142d142858026005c00a8dd1132647f42e689e51ede47644f485bd01ba277415f83150ce2273c036802700e247e44ea80f101da0dc41c2838723fe202440386190e32151c3f086690ef228043a889f508323ff464c89251256143428888b9177e219414286968ef314543bc8666a3ff005c00a801310661f9c012917b128e0aa468c83e505e223d28fec9dd062a004c00b80151ba2264c8ec89e91ede0afc3f489d5070e0e144168a0d106600942de80dd23f203ac07880ed0ef2198431086270b3a151c49f477993ba0afc18a89cf138e009c4a6894912a624d44678ded1842216417482f50ef20f940c682a120a93dbe4ee867100da005c00a801307420e8c1d78943141a20b441388290c8e193c3288f6f013a47ee149836ea3f3004c00b80151ba2264c8ec89e90b7a03744ee82bf062a19c403680710226221c4428c9f172e0b9c17b837106e60e841d78943141a0da44168809105217cc30c4dd193ba005c00a80130b6603d46ad899123ce24fc29986231ba1356e4ee80f50b660c5406e8113110e309c6ad51f781ba16b473851f585ce233c8f9c9ad19bd44a639687fa9ffb16fc7fe403380da00dc01980710ae644a42a0861c822b045446a82f8a3e3074c8f7c4431dfd47b65cb8948a18f431c3fa51eb8f0621c26a8c2151aa147a60588126a02f0e3c80b43c1878203c417b51e7806e00cc8f2c60b23c715042ba51e18c4e20542f383a123bf046c1b44285972e273c4e38027206621c40c6818f077e3be4786828491d3213447451dd8b561f928edc7510d5147662e591d78a7e234a8eac66b1cf5469e10491a6a3a70fb424b513b8a5a44ea8e8cd4912a9473e3178660a39b03e42c251b1a362009289dc0dd2275472e3658954a3931b244a351c7806e00d435451c5917226528e1c6c51315470635e89f4a37f0e84310882aa23b0e9c6b743bd877a3c22665c32d22391de63bc8ccaa37b16ac6d951bb87c2053c6d951b98ef218c440851b786b208e28dac6231cf146ce1bf8e56a3631b144fc51a7a34e251a8c4c037006a46228d7c1bd235b0e1417251ab931e0ea41688942a3530efc7868812997708d43884671802e0054009867113161f7465d519f875e0bd265dccbb233e27d28d3c1d313f1467e35f89f8a31b060c0be836a93c31e5c3ca809c8ce327844ec466f8cde19c4420517b80de00c401a820f04260a2415b49e1802e0054009918d131a45ec419802513c21f7465d89f50da625ec2e6919ea2f727848bd89e90fba32ec3f487eb13ea16942e6831313ca106406e855f193224bc233888f02314696293809908ad45f68be8024a31b0c944f0917b13d203748c651a38d86251a8c6c2bd07120b9c46789ad2319284e1548a12a34325548ccc6c7004945f635e8954a24b16b473349e193c2004c00a801722fa2634892919913f1466e2958d491c7637da892c8330fd52d863a0870e93c327b40098015002e45f44c68b6113c20af43ef87dd2336182c46985cf127e27942998cbb13ea46844999125123146862d28d4913f1467e01b803100e212148508488a33b169c4938d5aa33727a4295831316c20af43ee8017002a004c65d89f5233625dc16d8c2d066e06ec4a3519b802e005400982d112ee46144ee51998fba32ec4fa8017002a004c6f0c6bd00492d863ef8017002a004c310862d0c46283449f882d11b220a414c8b61079a0d848cc809c96c32364416882905321f7c4e8806f00da01c46f083d1013a2d848ccc4ff0c0d463e3698024a2ff0e243338e1d0ff545f64f0806d00e21fc43ef861f11a6173c00b8013002a27948c789f50d8225526e1ce39129527864f687df002e00540098dc313d214ac8bf898d13c245f28cbc72d0049278616889e1002a004c00b897713d231ac8cac44d135945f63ef8dc313d227b48be89dca32730ac2ab5191883610545cd517d8b4e)) (q (ReplayFast.packedGroup 6 0xfac825505d811a022c04785290a82160c3118a6e8027004c8b4505b802644b2631c01318c53fc600991708e63004c3984cf3802633ca498c01312613e9e009905c9f03004c7d344e1802613827b6c0131ed93df60098f7c8127004c0494f4780263d1a7b5c0131ed5288e0098a228123004c048404580260112519c013146502560098094808f004c0234f6180263d82024c01300913c560098f809d6b004c75a41f5802607d25d3c013174d35460098f149a67004c699405d802601725d6c01317592fde0098bf680f3004c03c4b9380262e4a5d5c0131755217e06e80270232416c42f804e8c8705840ab836a80db190c4a8806d12aa3fc42e78d509fe3190c4aa89510d8225ea4e7c4d7086d01b60098643139e01b43ef8049008624f42b784d7086e474402e8b931fe246828e8c01300da1f7c4e7856f09ae190c21b85710092010c0ae91a19012121c009806d012a1f0c15d4643939e1f7c321898b1a1a25ec03687512341190e03687510c85470e31b8810a31f13342584ff184d61f7c3b18ec3085a038c2ba49cf802601b449e87fd100634cc01291c300da1ff44e78eb7982a25ea4e7c01300da24f475a875d12a21ff44018d33231d01b64e780252386205c0368992902f004c3ef8eb680db004c0368613012a273c15d80490086205c4bd85cf090d205e036860b127e188c29989cf004a16bc73c894d19ae4742036c013139e00943ef8045009220144059217127e47e44168987242201b47f885a30c4e205c4c989bb0a66335c90f897b0b5e474290fc7df0b9e15c490ec15d01c547e64e791f8a437132425751b784ba46da90cc263056d485e00980911016485c40289cf004a484441691c2a423004c3ef8091012a20ec32d8eb78b963d824e7ceb7100a202c6d3883306e2261c4c592111fe20ccc4e752178fbe18045ee91ab82aa05027f8c3af23553ade009893d0fbe02440228049012a182c49f8eb71a6636a441989870cb2262c31385a32422264c4bb8f6393323cca75bc013012a184c30584af127e24f475a82bd0fbe1f740488045009200e449c88ed06e20e5412e89430e2a261475b89870cb2189c1d485a3132614cc43f89b911c6245c7f84eb780260254309860b095e1f7449e8eb504ba1c544c28395128620041b8804500923d8c60585211d6d3d8e009893f057a00e449c88ed13263d8c299862323820e844aa8ff90ce622ea908c0132421485612d8238a42725ec36e898aa26b1b644a844e389c644d2908c5a5148e1f7c7b051d78c5a19725ccc41b082a2e62629c58709da16124f6c0f3022501be0098047008a0af415f82c1131e22344a14027836a0b0c174401781ea044a00ac06f0615004e00985bd004d004e0138017002a004c4c885a523ae16cc4f649f998a63012013c02713f1483e0bc8106a3470e140de82ec93eb110c01ac5330c46160a019c43d1dd5009e01a89f5002e005400980270066468c19b8d50a34700d44fa8017002a004c8d1520d82460e9c0b9520582060c421c8c39101b20bb28f3c3a1102927f629989fca3b31df440951c78a120a743e54eeb8a12120a677c0eb19dd354635f898a93fb18dc2c240338026005400b8d5100661faa4f4c38505423dea019c013002a005c019898d1066005c009801513f900ce00a8013002e25dc01989e91dd6337c4d68935141b24ac338c7d7205d00ce00b8015002625dc8e391d913da00cc50687eb0c5a19c44198e4d131944a670e8cde8ce3005c00a8013238e00cc50687eb23b227b4316883923ce24fc3308533004e19c44a6894919ae30842c291c9140303ac4f2c3a1061500ce00b8013002a471c4bb80331b962632019c027006a27d400b801500261fc41c480330b9e279490291291c8a362c5008943130a20c43c78e3ca40b26c44d9894f10b23cc433086670742145490251db87662e928e4c6371029471e00b8013002a35428e0c82f105145ee29986230b0935466a8898a93fb27f44aa4eeb802a004c00b832512ed27f64fe80249aa300d44fa86bf12a92816295858693fb00d48e049e18bfe1414387427f8f32192c415409d85160ada036c77312a900de3668946806b00dc01a806d013a476c500409d802e004c00a89550f4e02748bd91c8813b005c009801504fe28144aa8027066e4722038c859125d01be14a81e880db01c404e8a0d0026005400b898d12ee19c4037806d006e00d4354839f0e321cfc3528b8b13fa19a44aa89af134e1df44b88c211cda1bc44098d5112850276013827f140a01bc8e38a0110621fac19b8eeb079e0f4415a809d13c23ca45f251c78f4e01c6037803700e200d435486a50cfe1d928d8cc5b11e142260e883109dd7009c3388015104e20a44f08797030207a4188427f802a004c00b8977064e09fc2d285c10b6e422213fc0170026005413f8977071226348d88751238d09fe01b80351dd64832139c27f04e506560ca818d05c909ce13983dea41b005c00980152362005c00a8013238e1d4472b898ca4170b2c2988918a41310445cd51898cfe1a92894c017002a004c3fd91291c9e46223d9c7b307cd481e7de88f4a40b28043108831105146268c489850cfe27d24ecc5ad1b89009e01389d8a11342244c952038a5a1562900c38505ca092e12583dea3ff16c41c389cea3fb1e3c41e51f9804a470e8e18954a34f) (ReplayFast.packedGroup 6 0xafc91081d11bf5490633287b507c945a666b89bb19c144b62e985610856077c3f0510187123cde15f82e69e6b14cc31b8d48945f10ac5174ed7902a05b60b685849cdf38e44994e65871a1fda72dc4170aad3906150912c9c6f068c1b74e318a9a1f82713c0dd05d9384e07986410b0938462788f368c7f3354610863e9783153c5e04ddd87621e244094ddb937626e449a8c5b0aae33ee3f9840f19f5373e06e8dc999be33049014db19ac61f926d1c3790fe9367e25685fe9b2b0aa41f34d458f461c422e9ca770ba635123d9c7b30cc9355e20384569a7b101c22e4a7b87423cc234dc60b1879174e53b867f0ba62a1c34d8a83015602a4046808f0d8a29fc6ee8e128ba71a6c54180ab014a023c53d86930af2171c53b8d5714ce36c4340845d0ba626b449a8d8d081e1b2c69e45d39b621a0c340893d14f6174c61e806b011e19fc4298c6b14bd351634d8d449aaf1a6c5418a771c8229ec3498579011e29dc6ab8a730d0211746b0c0ab014a10c42414d578d3630d635f8a82974304fc1b64a7b94f61a6c5418ba114ce355c34d8e64974330d453d8ba10d362a0c3ed8d610d021a0c53b893d017a16749204d6194f6154c34d8a8300d6365261ac69b1506358461a4d9594e6494c6e74c35974229ec3ed857114ce1a6c54185bb011a022c047806b186a29ac29591dd132e309c2ab8d9f1b4619fc6ca84b1249d368e53d840f0d36389c5414d9f881e02ac0528681080e29cc240841914c530d634d8a8314f61f6c2b88a670b7630d45d08a7b0fb6166c203859d0ae2299c34d8a830b760234045808f18b6367c49e80c50c0236545374d9f8d061a1c7188a7294f71a6c5418d610116023404787db174201ac6d8867f0d0212c42ff8a6f1b3e29ac299869b150629dc341893d00d208ec53d85a50fe21f7403387e51b2a265c53389891b4615d405f88b70582297c1cf836c9b471a6c5418a77086239026cfc08b011a023c3ed8ba100d636c433f8681096217fc537869b15061a0c49e8069047616943ee8d9f0fca36544cb8a6718b6172422b85a30fee03141b8836d14be391445b4d9f8d3635845414d958a5a1a6c5418dc9186d330e1bf82e697431a6c5418ba10d362a0c7218d95198602ac054808d011e368c5398d9f1c2136c65398da38d3635a26cac69b150619fc6ab4cc38d362a0c6618a771b2a298c6ed8d9f815602943408699090612242c88f5c9b2b1a6c3658a829b0f440428b4d53923a145a661c69b150629dc6d880ab01521f2c40e87d08d371f6c05580a5011e17bc66185a51b3e29cc33f868114f61a6c5318d0d0b9a299c535845d0a56120c20786991b4629fc6a98e371b0e26d45434d539aa6367c5398a770cfe29ec34d8a6301560294340808f1986173422e84830d32368c53f876d1cde1a742078a6b0bde1f6c6868a670a56169405489b5150e2364402880b15161f9c1b88811042627045298859200126d638e89b49aa7330c34d8a630b9a29ac035808f1b3e29cc33f8681096217bc3ed808d01161884311924e8d3729dc6f48d9f14e619fc6d187191b4a2a1c661869b14d6172c53387f3135a269c49a8c211aa62a2c41887eb0626283452b4d5380d6023c6cf8a730cfe1a042588a7b14ee17bc3be8d5310211a6e6cf8a730cfe368c34d8a77198602ac05480a51b2a1f3c3f38213248936566cf8a7314ee110c33f8da30d361c646d28a870cd20234045808f0ed622dc5c589ad12ca1aec36781d11b29368e05580a9011a023c3e587d110621e926cfccc31b3e1a2c66180ab014a01ac9298a770d82298c2e68da29b6b1f9c1084da39b46101c2414d95a2d2294a661ced714e636d43ed85ef1b2a299c2b787e9015602a4046808f1062330c539867f0d323842661c06b0fb617bc6ca8a670ade100434584370fde0c4c3f48831151620cc5438571015602a40468069011e3cd492b8cc3127a1a1c72d4cc3950e0234045806900ce023c05f88b7073e0e245c58cc31959495e3ed80ab0152022c04787190e461f2c53d87070d0e24f405f80bd0c0a19642ce4d958156029403585531dae29cc92984891b2949566398cdca4a7100421d4d538fb6354a927c5ff14dd3b5e33f8a7b14ee1a043f487db015602a4052808d011e493c53f883310622a1c54587a50f961df438c869909121fcc22b89a7184236744088ed714d5494609f8604a49f1fbc53b8683015602a4052808d0d8e298c244869d0d92294c19b924d83d60832925c401086d215653b82ff14d6369442a8a72a49310044e752479232235c5de52458d9e294a921c5331f6a47225e5c0c91795490605580a5011e1b2c531923f890e4574244523d8e9210a43878503081948ee19b87eaa4731c6c377457f8fae15fa00ac015061948de11b871489df18b4408858309de112a91ac2d705b2263a919c13702c548c648a89bea45f14fc2e5856ea45b13640b080789f5b14e47d6522b872a201a914c809100a0e5c02e522794b6006c00c801d131d489690582c9108d1cee03289790e7546062a091811a69244624c8911112d488e0648f42a3ab0afc8ea5221857e0c5417a521f8a26475a90bc7df06120c340bf8106880b12242028484a423030c07251f9955a1b1c55d51d18eda2ae28d0c8291e860c428b8ca8d156e2aa455d84e7155545a605480a5041944b61538ba4a097))) (q (q (ReplayFast.packedGroup 6 0x215453981c31c49077e047808d011622dc3f181f30ce224f4543806b14c6215453985d30152029403486a30d4a296c5068719225a43242128d6d1c8629fc0ef8a5f1abe0b941b888091076450c11d81a3041a38926afca0d132e309c42a8a730ba61a9420785bb0fae155a52dc08f011a022c45b885514e601ac53185d30d4a10c45338671084a077c20788d1185e16f406e8e490ab5283642a8a7300d6298c2e986a50862215c53341f38ce22154539806b14c6174c0d786a50862299c20781f3141a2a0a0f9c08f011a022c45b81af1b2e294c2de80dd18fe221c0f98118941b2154539806b14c6174c0d786a50862299c338842503be103c2dd87e5132e309c70d46718ce2357c533469b811e023404588b710aa29cc0d7869f1b6e0b92338c08f011a022c45b8a5b062a19c45418a0d0b4a1f944ca8cd5132e327c15f893d150e01ac531885514e6174c2188d610d361a9421e81af24da435c1744d5f8ce2023c046808b116e296c18a8a83141a16943f28997193e0afc42a8a730ba603746fc81af0d4a103c63f4a0d8ce22154539806b14c639d405580a50912103c047808d011622dc52d83151506299c2dd87e52516265a338c5d310aa29cc52d8671035e1a942078a0d011e023404588b700d6298c6688a67062a03746af85cd14d614ac07a855b249b044c82bc88f125d357e2e9885514e6296c33881af0d4a01ac531808f01560294243915d0ba621545398a5b0ce206bc351893d150e023c046808b116e01ac5318cd114ce02a40528e050fd20ce4926882d0ffe083493e81a315160f6c1b383af1f1e297a338c671011e023404588b710aa29cc0358a6319a2299c15f8315119e37e2338ca0d10aa29cc047808d011622dc0358a6319a2299c15f8315129a03743388c2d0cc2221c294852b0c42044c53580eb20ad283642a8a7300d6357c531493d927a1c649448a670ba6215453986a3035e023c046808b116e0e2419280dd05da30ac5064671993e309c047808d011622dc3388df8a517037463f528980d6298c42a8a730ba63222721ce430d254a1621885749c6715e4349806b14c6215486c8a729c371f846f4c5290aad357e66885bd14cd35061c48cf1862a386a035c06b1abe26e2035cd41150633c4896928510622a2c05480ab0f961dac6f4845f0ba601ac7368d9d1026297c53583af2512237c52d4d5f9abe38cc543528987fe14fc21a4d5f90aa29cc6788da51abd4a1e16b87e0a50b02ac05487d0a50714fc3f052818c4e19726f4ca7710aa29cc2e986a1225a37a293fc62d1a99432642a8a730e321d1c864527985a20f2418452758b12304c43f5273803e038a896c85514e61c643a890c9927a2a1a721c93d150e265c6138d89081e215453990c90ea2390a864c85514e6174c3504f1f8b763c7a49ec93d1b3724d44d687f2927b023c046808b116e24f46cd8a670ba63924817505d8b7636c281bc5bb24e535761bf90c6927b0af46cd8a67011a022c047893d05b20b5452f88b714b60dfc3fc89ad119e347e06e831705cd284e1bc8a12927b41746cd8a6710aa29cc2e9808d0116023c45b8d5d0b7a0374352840f206e174c82e8d5d10aa29cc5298d9b14ce023c046808b116e1a9415e90c906fe297c16b893d084a347c531505d811e023404588b7057a366c5338389171626b4467905d062624aa82ec2bd0152029410981af01ba0baa6cdc85514e649d454185ef24f2366c7588a6b14ee3344531844320ba15d42158571011e023404588b70ba602a405287e1225a296c18b927d127a07ac16c820d14be06bc6028b7d171549f642a8a73015202940e181a50419417642a8a7319a2298c2e2808f011a022c45b905d24f73dbc49952798ba6019c071854501821f8293bc3af1e72337293ac08d0116023c93888b6a4e734148b08996821f18c408752718fe642d685a89ac96cf0e245b34e8386fe1fd2707ceb1017a2ffa6cdca531b3629da6d0c3af2441366e42a8a730d9a1b3c5418cd114c523a61688cb28aff15fc6e2439391d20e4a6b4c2370e21307e2a38c1e9a37078c1844cad8746366a61ac44722b52e761bc831d074632b43fa4a5787c20f9c13a82aa90ab21546d08a7f14ee2e7453b8a570b9e30d252bca57151629dc7308e831c1e2a0a42aca671b4229fc68d8a77186a295c54588551cc1346e6d08a7f14ae2a2c6b4883114ae2a2c34580ab01521f3c3c78d1aa49b02a4052808d1b2e4932937c2bf05f149b629f905d14d549ae46582e4a4d3008407152679c5a204a6e1cdc30cc1093e127825507cd49962608666a4b709341554d558c62419a52bca570d1601a46aa8a8314ee1b0c52983371b2e496c0e65263811a022c033808f05a20b5452f88b701c60ea47c78eb114cd49861928a0c9bf7151c46f43478b4e0d1a69cc9bb19ae12325e3c77314fe20cc69c4a5794ae294c3618a7694af296c05580a91b4229fc6fd876b1aaa2a0c3e787cb10661c645438bc714ad497e2a7854d127949766749256978f0ebc5e389ad1715496e05480a50426066c1085259842608440cd81cca4af189c66e52538806115a927c54b0fc137ee6b48a5b075e37ec40952458e8220126fdca5b075e26ec52b8bc79bda233c2f780a9014a0c5415f92211bf63a140e88a6714d608345e38eb09d0b0c547424dfb9bda233c05480a5062a) (ReplayFast.packedGroup 6 0x3df60338f7c9ed7019c7b5401b80ce006a00cc06700310076033801c9f0b019c7c24eb580ce3ad20fac06703e93af60338ebc974f019c5d34d5180ce354273ec0671cf934ce0338d3280bb019c02e4bad80ce2eb25fbc06717ed0146033805080a7019c0294be780ce2f9a03cc06700f12e4e0338b929757019c5d551c58a5647148ee532f8a5e14c45c3532d8e821c4a995c0670c1a182403c532984ce0732993c36f264b05540a15131864a44c2991c6810d06262a376c067003a1bb2757c0670c961934757531f80ce4c7c328864f00314c863108828a63f019c328864f00363e144c5531d904e29fc188531b8fb6135c26c8574a6331b145a45317875e2d5a98ac3af05ed4c4e2a58104a62346c46d1530f874220aa986d2c516e94c2e0338b930e214c260338397072a0d5c03c8bad094a180a83bc067003a41da983c4ff260b151c3038c1f0bfe4c0e0ab9238a6032b3c56a92ff8d8a2b4a97ec0bd02093c5e0c18f16a5f716bc6a452f9875e206297bc7150e1e0a4c11c52f58d7a2b8a979c6cd15214bc6033801b003200744a152ef8d8a2ca2975c70f25d61c4a6a5c31f1a954bb6033878f1ed61c4c41392eb8d0e4ba61488238a5cf019c3a88ec919e54b960338431207a1a843528a4f09b209a403c52e389f6100c25752e1804612a411d52df82020c4296ec2d905ae25da96dc021020d48e60bc9238a5b306bc13652d78e3a2ae296ac18302f61802969c6bf15694b46229859aa59f1af455a52c1a5822ad2966c3d1079e22da965c6730ddd4b261c582a707bd4b1e3628ab6a58b42044cb51e98bd6178c0b591e8a5871e5441252c18d7e2ada95fc62101d6164c2468ab0a57b03fc04852bb926a363295cc17f019d475e31689a50b4e14ac4dd89b9137e24d466b8c5b129e36346d985830fe61fdc8eb841b029e111c39c8d86840f019c1038050a56f13cc83d52b583722aaa959c7f319ce3372958c6bd15754abe32688b6a55b02ec09352ab8a5614b4558864715654aa63608ab4a54f1b4c55652a58b9a4262951ce6d19ce368a950c9191372206a94fc26706cd4a765608fb99f722ae294dc6c315194a663608aaca52f308447c88151022178c14184eb1a754a5655686c1156d4a4e8db8ab4a5232aac1638aa8a51f132c2584d4f8b4e353a8b7d16f1569363e18a8d8ea51b461c3f9528b95d24a2657186bd15c949f657181bb152149b618a8323151d45c6555837922e1498e0bf83d2a4bf181c2ff815702814926039861ea47b2ba43968ae2a47303140a04a8780ce20a45438824a46f2aa45559225863a0e8c60452158d821af457e520f95762adc8e8c6c7155946de55d916f8d7a2ada8a1c0670032416a89dcb0b226f498455b512d9d9e2c2a876cabb23a22ada86bd0d714ce2d0a86bc6c30d7a2a82864cfd920eb2cd4829cb391fd31b1c57b4fd99f023e765a18f878d822bf27c0c6bd0da62be27b4cf150c0e17fc0ab84d10c3d3c5627984c7057539d61ce86070bfe055c26a861e9c9316f4493902e9c8707941844e3381ba0c940894e2582ba0e7a70dc33706de068c0f44e078a56169c73d87d9088e11146198d4a9b8f286c65590749b4b0f3c6d24db78c9e1e644124da58f36209a6cbcb3d1ac331fc5a34d5f85321e82696c3150b4e0afc07a80dd177a23540894bb397662ef2668c6c1160131fe35e8b54987b019c00d801d00322632614c6c315492f1e2428487099e10ea5cccaf90da62d0a545c28b04212a1e0bf8be695072c643618a9694ff0a5c0344a7782061672034c06700d1299e36a8a9c949707b4533449b8d0a126a3cfc2d514951e76033815300f1186e3ce809b0f3d185e30b80750c3529ce2998f9c94d71f549124a67901a06e2179c5b305e5298e0168b9894bf01048b7432b901a0caa24dc49b2479296e160913a92af0c544ab4a2f880228ba529c7dd1a5928362a18f8693a319b491c492b864a24aa49ec5af13a121562828f688d371f6c78a44e38146138a349c687246d10761f6841c8ce30b448a145ef8d023f622e9c28f20a507ce34c924883bf06a48db40ab833a4852052c0c5226d023e24284f509110236033801b003200744aa408b818a483a035c067185101a600d8f8080cf023c046808b116e0c94338893d150e023c046808b116e01ac531885514e6174c05580a500ce2a0c2f78cd114ce16f406e80691516077c53585cd24c63b4c2448a7714de103c5e3862718fe3fa2034c067150624f4543882d00d1077e42a8a73127a2a1c0338a83011e023404588b700d6298c6688a6700d220b454580a98c5a4672034c85514e624f454380671506369453f808f011a022c45b806b14c63344533867101ba17bc0f987eb10120cdc1b88a5305da0aa4876406783e619c4047808d011622dc0358a6310aa29cc2e9806714ce39d46b08e330b4a10f45358f33132e265464f8cd51ada49b446f8a5e80cf023c046808b116e07cc2dd8069057a1f944cb8995193e30840548a7f00ce389a054c93d150e174c05580a9011a022c047912d0fa21f2c417876b15162044316862714d63b4c537406983be16ec49e8a8710aa29cc2e98e0714fe44b4350840f0fca265c6138c9f0d3636243494067941a19c4047808d011622dc1b98a5f05a2174c49e8a870fc20dc442a8a7300d2019c92f8c3d1b8e426c11d4a0d83be)) (q (ReplayFast.packedGroup 6 0x52e63168b1ca96f19148a1548583065212a5ac2d905ae3d8281ad035163152ce8ec93e6a91b1f74343948ca9632c8c55f8e8515ad3c9632587991e4952be07a8e9aa95b191c9f954aba81a08bc388871509561e8aa54cad10e3a2b4aa53cbad072a3e9a8f7cac315222bbc5558adb15ca2b7c0e9862d0b5e47baa52c5f10e1e14143d154a38d624d4a888c379222239128b8d171157d52865758e451579521e2a68021095a521aa4fcb151c922b02a4dc6c7163d515ea4d94570fe55276589852b1645525658694951629526e72294999576393c55c54978582332aa4ad1d91615524e07a8adea9230a64412548f95ba2c541958aae89cf0dcc2735111a2220d2aa46c0cf0121522e6358ae289cf2bb456b8b4716aa139c552548985a60b5404a5487a902181aa42c09902f63a243035483858e4712a40c15702f60502a3fd09b072a0e5c1aa807909921c52a3ed14b16ad50f62a3943c981f153c6078018a8f705ec048854f0c0151e61908acca8ef0a647c492eaa8eb2f04a2185fea8e7006427e92518a9e4942a0ecaeb169a2d645a9941d157951c658186cb169151be5ab946d954e1b245a4546ba1fa0cac5728a9128d31b2457453ab85824eaaa33c0a50b455196291850694972bac5ad8a4b1545518e26483fd086951865a3945f96b251763628b54a8b72b943b98ae8a8b32bac55e82c10699515e573871d15d151565788b0b28a71b1c587509d85824272a28d44b241e0caca27cadb15ca51363638ae8a89706e457754498582425a60ccc1913bd511e04d83d2a88b1df440d54439d120ff404a544195b20c64560543fa80615c2a1ec645003a00647b0543b95d2357455d5439818a041a5afcb5f169d50de00c8024a2fb45f44a85435864e0c5456a54338c9617fca18c54d0a9e0252a01c0bf280550be5b18b1116b22c8429593dca85b15342a78092a85724d49305429967e2c0ca13c6c1169150965768abf14362a92a11c38915693f0e7e18b3ea3e32d0c5508afd15a647c458f542196a62d143638afea83f2c043658b46a83b1c7474154159e7a505459e541b85ae0a54a0cc2310359505e1e583cd003550565a7871b16a9504e5848b0b28231b0c54a540f902a204c9f2877327cd503614c82910e21502e0c1817b0c0550261e883cf0035501e0dc928aa80b2b9435e8ae8a807054c0a0540183722bb25b7cb6f15fe16bc5904cc9858233229ffc1a50fc14ff654e8ae51fe62ada9fdcae51f4a2ada9fccae91f1e2aea9fbcb0f0a562c7a9facb0d0ce62c2a9f9c5470b354fc656f852b15b94fbe3258602a7c72c049f18b54a7db2cf46148b46a7d72d743168b22a7d318b458c53e78c5a2c6a8a5d14b167d4f965ab862d163d4f8e3638b46a7c32d0c2218afca7bf2c0c879d0f316ad304674c8c10a7bb2d4c5a689b516214f6e3168b20a7b320ec40253d78b6616f458253d5960a2c7c4da8b1ca7a72b1456993d18d8e2b3a9e7c39700f14f3623b84cf08694f2e999903ca7932e1c17a53c7999626426f0cde112a14f160bf817906dd4f0e14a83daa78318347584d9f85b20dba1dbc54d1b3d0ed61da83b717054efe3ed859f0b3a14046ab539180364e422bfc93311ae15fa9dec54123023a24302511b8aea15bc06885a522354eee30585411f4e20143a38c6302aa05748c086051d1215d29dccd8d0aae14b458b53b7812e02643d053b58a66188c2d88582a7672fa444248eb83862fd21e1c8eb07853eae0908faaa76319443278068a75f05f4168836f1e2e097411d53ad808e0c429d5c37f1d064ea6888834ca74f0b4c04853a586de0a3c18852d18b924b429d1c1e506214e861e783d100394e7e2b98a4f01c54e5e9c68651272d4e7616981e324094e6e1e880fd06214e66256870ea72f4e343278018a40b0f44902539587120f829c9c9270ab14e4600c801d130d4e3e28281830532006a9c6c1010a96168a9c5c1f50f954e2625692f6a70f007400c801b13254e1605780faa7071b7c54e53818f6a0f9a9bfc85d009d4df63cb879520b54dee108820f04c20ada9bcc79910553e167c285490b454dde1e4882aa6eb1e4c9b9c2b10f9532fe65f8662a6e306940cf820ca3d71e148f5536f9b7e209c3ca9142a6db3ac4917815d09ae01e29b4d3690c014dae2a08d3526d317fc09b84a500f1174e3ed87171412174a9b3c54d0a9e25529b2c33700a14d8e2e58e729e270e5478953618b9e334a9afd21703c6011a9aec5cf1cc14d6e1b88373139a2b929acce23102508f612e823ca6af070c3525355a0fe0d2a9a9c2a921f54d468758fdd24ad4d3e50d866b18d14d3639687f2a6971b1458f42338466006a9a4cb1f268f1b1458d53458f4220aa9a1c7db0d4e10cc2b1934190164cfe1cb839500f14cf64048805072e318a3b0c7db0ec14cee2488ba49e9702647a55339872a3ad299bc82f24514cd63368d8b0e462faa999c53f163614fc2a2854313261f6c36586cd0d7e2bcc54b8b191947070c6514d3b888639ea128c813193634ea125c25104954cc60a1807902f60e541158366a0070d8c97449c5938a400c54d49c58d7e2712916cb3d0db22a92033c067245948a603392288027019c009505b80ce416a631c06718c53fc60338ff08e63019c3984cf380ce33ca498c06712613e9e0338fa6854b019c15244e180ce13827b6c0671ed9) (q (ReplayFast.packedGroup 6 0x3df44c58685273158f62a3813f05b2578c632836f2c77192411a80189efb1a1c16b8f7cac730b64af144ed876213b2b1bc3c7078a577ab1ac5170cc54dae995936aac671d0c252851f085a182426d563181420f92b17c1b915c558b600c9076ac57147c26d53cfac4e3c4c9e756299236145ab13c36906ce04dcb1056258a2e199a508c6851421588e3188633170639945d15621845e01e2b0fc99718b639928edcbad26d115ee25284da89db39948ed43f389da15ec1f98448ac3b0afc48c561b98b6351a6bbcab71aee2cd2b0cc10108a20122b0bcae50efa2b9ab0acbd11ad9584e5d6880aac2339b456e560f9cda2aaab06c48b0ddd26f64b889bcac17181c0ab8ff0ac1303bc52f52f3a5e62b92b03c1570c0d43deaff932b21ed58168f58864ac07205440893170ee655aab00d4c11025564eac98b5aabff4cac69a46ed879a0f2c00c86ecabfb04dc1cf55fb955a1b3c54646ed87960f3437655d5abaa50ca376c08d0dda1b3483b55f98c964b0aafbcb0108862c8aabfc67f04ce52acabf909aa94f529c40255f5872a2eb2a5cc3c7078a006a63acc2118ea4f9c8ec94b8abe70b5c1b7829b027a006a5d0c2d9174157c6a0687a2abdf12b4206870f0a06557aaf6c2970f4557ae6748812abd354142b955e7838e4caaaf2c54d0c0217fc09b84a100f1578e09f8bc1229a0da4303932b02c25786265861e97132e2404a55df80321bb291ac2d1246932ee3c98cbaa53f4a7c0e455dd803a450c8bb55db89561e4438755d98baa15ba9c6d38d2ba1575e8a6932aabab129c04a55d3894e0072924c077249156862dd95a09de71a0434180931de55746ae585a2ab9f0a4411d55cd84ce0e7a01bc955006e262aae5c6810d060112ae4c54d003a04f430355c787122af2acbd59703d157161d4904eab871f7c2fb914cab83145457851f1a7ca47c2adfc7f707125262adeca9503a62b1aaddccdf15715366a6c8aecaaff52ec11785f9095656ac8a6957f06d556e62e18afaab6f012402285a0ab6b181cad5914d05b2510aad9d03115e156c628a8b00ab5f2a845aa8b3915d22aec0dd832913f156b654a86d51611565e147959697b70e545ed55ab85ae08ac1b755a98c8a192400e54b78b9652daad3c64b2b0e0072ad2c8110efa562268ecb4f15723474a638f30ab470cf418555a18b862bc26becd7d158d567e1d18ae2aa6f54dc408559d955e06ec54a559b957238cc586559981ea49baacbc28904d9565640a95891a9a4c5aac9c3af15a9564666e8accab1f079414d558d8a563522ac5c4f70a0a1f32ac4ccdd15a127862a6853d13c2540400e5587906236fa7a3cf611e8d56164958990ab070d9438a55818e2a0d943f04e938fba17f47494ee385ae3b8aabfc2d906b2024c6a2557d86ba1c52ab1c2d72ac555ee32682d9027e35bca39557983c20a6aabbc52b1fd555d6a608810aae717fc30084c9026e01e2ab8c3af15a155be11581aca2af455c59f556d969245b68b68aa697d71c745f58f00a62f4c5c569556b875e2b3aab4caf91aea2b12926c0f524994f569ea8b22aacf2d0cab2c3891e01558e11b836ea833506400d55618d260254aafc70f2a021e8aa8ad51515a955765718a910d862b92aadc3471635195e04d8656a29345245ae555986562ad2aabd50500293fce5698ff3151d55562a094df277a3a24aa9c0992805382ea8089e11c1545265778b4916ae2a9c8a48ad8aaa31c1c3f0554f966a2a7450d8ab6a3e32bf458f8abb0b5e47c2aa6c3a3159d552e00c801b05b53fd67fa8af30b722c12aa4cc271b19551e3b98e6c98cf074c63355458fee0de466f8aaaaa8752b476a850308ad55061bc8389155554fea2b93e2aa7b3f74736553b813607a2a9cc3a915b554de40a9533aa66531aa9ac06922860c3aa99c77d2a5554c62808456aa5f2ba41958abaaa5b031402252d7a5ae2aea827d04f15dd31162a38c44aa570ea457253dba7b62d6a828d051162953fea7f8810aa53058c03c49e189562782a93c62d15bd54961938ac0869f0d3c1a581690251548e6e28b1aaa43371458e55118fbe0c440349511008d547e8008a94aa3b365454e551b952e365458f5519803204d4a8bd4f900f1545656286cb159d544e5628d49159d54463ef81e70621543e1d18ad2aa1b0e8c563550b85522a6aa84c2c715a9541e07a8ab0aa0b02f40225503a25a2c22a80c70f05261c52a7fd4ff0ee62b4c7a78ae8a9ff2b947a78ace9bc30064046801b1bc153f65668ab506320b9aa7dc019011a006c35f8950a9f31e6c1148710a9ef04ec04853a785aa4e9aa7acb3d28731afc5a3505ba0b60794a1c8310a9e720aca7785fea9e32b3435e8ad2a9df13fc74454ed875e2b0aa75c37f069d53a62cf80bd1ec1539e34382330e215396343822d0e295376098813b29ba01e2a71c33d061153862cf87e102021a1c02254df8bfe534c30254dd8e5e0242a6dcb23168e352458054d987462b5a948ceb32521535e58e94c710fd53561dc8ac6a9a705f4a0154d1888a160a82dc01920b601a418854cf8b7a2c42a66c3a915c5532e87c843709aa17faa64c3a915d9531e1d48ae6a98b00640a054c3a9161fdc6a38d1ca98353043b9876f168153065a1877d169552de2a09363296e167aa5fc291051609b2650c3c505a23282a5ec3cb0c960072a5dc22f0e29) (ReplayFast.packedGroup 6 0x1f429f7c82d2e6e3e9c41488d9126220142a6874718c65c946af815527dd5e9656f8f8f16095e8e42c8fa4af4320b446c88050dfa180abb4caa115d22aecb81832305825da2bcfcb190daa2a5abcecd852f354fe69fc8b0eaeab20a41e8829907425d543cc92cd2742502400c8f8f13215c3e692854d2e1d5e6e010854f2e4a181a6dec82d105220147618dbcaf332c3c98b93f8af2f2c0c36d8aa6af2b2b8c55a8b3f23062c22bc9cb0b2f232adca958f8eaf1f2b045818b150832145406e8c98af1b2b745578fd31cd95e2e0dc8ae4af131b545535787a21e155a6ded40b1b795e163618a90936f26dc9105755905220946d283d12ea9438e5558abb151a0de41548c6b21c626ca273c4e715d95e0e00c8950af031b0456d577f8da62c0aaacc5470c0217fc84c9466a2af5dfcba9955922ad5dfea978b569f0f3e1c59c577d88a611442589302aab31af4aac5053a42a414abbdc29503d55de65aa877316b95dde59c8773167d5dd65768b1316ba5dce55f9771a9923e3abb7d0990b455db626c8768aed72c548fb8b24aed32c7c8fb8b0eaecf024404a80931b595d96508970f08b55d8e4148825288e357abb0d3b710551206024809509015d7ea60876d16a15d7600d9436aeb7042c067575988322c0ababc6c716055b4600c96d0aeab1e649785753a5ea2ba2ba8c5cb2e915d3e36d8a96ae9b066c0234cdb8886336aba4c5472e921672ba5c02102095356a6a8adcae93166c84c9302ae8f2c943be8b1cae8b2bec3be8b02ae872d9459f5741961a1df458a573f96025cf63678aa4ae772bc43678a94ae7315043058930ae672094b998828ae6f1d6c3078804ae6b2f54aef5733a60e357a981c5ff2606181ab98c1c704d917d65d685f50e9e5392b97c3a31f1d298e06f8a62a7530b1c1bc8da307464ea2b96cfdf16415cae3ae81c50d4d5bf65a193f716965bf455d572985520f92b93cadd1c662aaab92c4ff09615c8e5a18ad318ce2a82b90cc6310161a9cb8fc26707313a3674694892e3b01d4258571b977a2c72b8cc0230d0239fab8bcd5f10515c5618f8ad0ae272b0c00b8adeae233b0c40554478132511ab87c0990042129c0a08606ae1b426c30082672e17055403c5709916e35b497845558aaa41e2603cc0702515c1e563902f15513f3e7e78ab4ae0b0e8c913570386e62aeab80c50309fe103404a56ff95ca1b2c56d4f2b8f323caab7ec6732ce55bee62d9456a60f140c9834e97818a3a5c30384cb0c015be61db92492c155bde12d8b9eac1712b41db960b27115bd67278b40aa33539ca8c80929eab19cc7aa56f38c1a4cac7f88e8f04b61c42504c4ab14115bc633588b8ad8b20a414c96c4addf1fcc3fb83792479465e00c801b232e2542b76cb4314862b925dbc4a5176d5bae5768b1316462b5c29582c711715ba603a84d91b795b9e5898b2322a22afab6bd6d716895b8e3a896e2adcb0f3404896398a9e58e2b71c82f294d5b863aa81f5026e57fab5bc67f2bb54bb63c7873f25da5adc3e356df8996181ab6ec8b706fe4bc2abdcc5d2a894e66757879707964e64abd96d985b2575ab03c4ab2db2581c5c8568589565a12b5ac82f2d695b6e29b862f170d5b666a895daadaf319c56a56d587a20f3cafc95dea0ff0de462d88e31b460d2c38c907eada70b1c48c536f85a20f249b7931cada3006c00e8950ad9f1dac9bb55d78be6575ab66c02109615b2e56b801716455b06b608b1cad93351c66f8ab49a932b9456f8adb27e235226d6d4c5003a36b2b63c3cf104d5b161e88c3cad871c8c6d156c1802e2b42b5fc3cb1efa024ab5ec99718b6368c4cb8c5b226b2e2c5555077803244d483b56bb8a825ae630094030ae95aa600c801d2d515adeb5a864b0a414bb603a807725d95ad63c78824ad672d1cac68b1293c31a1425689e0ad63301491b4e9f8fb604fc74f8ba0ad5f1c443ee836ead5b191c41252eda5da01e2508c54d14215aae5918c6b15bd5aa64c696a798d6250ab52c3cd282e007400c8990a5db129497650039042400c3034a6381ae298ab51d4df23c55a865fe91d8ad3f1f5c4ee569d97261844b4dcbab10115a662b896672d2f42549de56959e2a0aec27c870ead270cb45555691851e068c0f5568f827e0252b46c3b11ef55a2e252933ead130c9c55b42ad8e9e266c156930b0e2a13fc3d156878a8e5a02240c2bb09015a16504936aad0716c458d56818a9a153c9af567f863235eab3ec2370359551e5aa954715d959ee35e8b1ea0f71f3483d8712ac4b327c678491d97462474b12556f85ae55baaf0c60702be5782b3cc235174159de16b836caceb0a441b45673858222e26dec5ff1b7a180ab38c22706cd59be3058d33248a201402e8e7d02aa4ef48f1566d9aa21e4c7c4566b9bca59a616c87e0accf15042b75665975a17c42f99663872a08bca5d87dd06d9598608d909cacbf0dcc19383deacbb2b7c1608ab0acb718b457956598146199a68dc2d31a354e667be85412732262c3a28d51095a4cac8b15657ac963d82b2acf591555594e0f28068aca30b842ad564f8e6e1fcab26c0950961592e34395db2c96006a9c4c0230d0a4e22b25c79329cd59260e0822d04d9591e34284ad141159166358ae4ac8731ac56d55e3894a1a4a95cc2d92bc64ae400c5635923a58d2b20c22f175958fe8a695fea733)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4c56e838104461fbc58587eb0b4a151c41897dd171b2e3447897fb98b65512bfcc4cd0d415fdeb9d8b0a9b2714dc6c957f58d922a52bf9d75716915fc666091509767037418b8bb2afdf1b2455257ed8d922a5abf5cae70c5a3faa97bc673117142de97b90b6afd31b2454757e7835e33c2bf2c3371a4142de33f873f0d421a8ca3190b6afc737a45a34daf8a56169c07a831d1b22235c46e8c2705e222fc6c481170b0e103c0258dae87030e045768abf16265f7e59197d986e60b042d380dd064a39c26f4c6c716010e061c0913a9a9336445674381870237a49ea8ff515be2bbcaa2862d135a335c6a452f78cfe1cfc35086a328c6071c0e192f6afab518c3504de987025f8c6f4944da89a2b6a871c6c715f537a611183812faa5f8c6f48ff50ba25f7c3f787db0a520c4c19b97d921c55f8e2e88e60afab0e0494897d527e22aac56d97e319ca5132bf1cae719be19cc8c357e1958a1b1c56957d5afaa37a2be1c6a12f7f518cbd9d5012f5b02ac38a4de987022bc456e8de928a50e061c093d528172b7456f8aef01522aaa9ead7c312b72c1458a8fe7155d0e061c08add2f7e2aaa22ec6c915210e06bd982232f5a0de41c097df0fb614a42a7854d27aa256cba6921726ca4d7c3f38405085e1a7cb4a8f2b08ba121a4add3d70d4a103c4ad53d58fee26b449a93d5081e1a9435082690eca133426c96e928165d829ead3d71b1a4f52befd7df0cfe5be43f082bd05a60b544958976afbf4f5c1bc96fb0fee252c4d68935119e5f7c55d89d714322ac455c90ed1b6619cc5f5821d0432199c33080db0c5e3deabefc379198f0b04886438186f25ecc5878a2914ca279cbd68223155e0b0466387ef066e4f5ca8f97dd11e623c429488cf1176316c89886750cee21041c04cc786f25ecc58797ad04461694bee85290a9e1534bef8cc70fce4d7ebaa8824998f26443ed935f242e547c0cd88f10d46316c66357df955e0de49fa87f72ce6269abeed7dd0cfe5be43f082d305aa2642beecaaf064a0b041bc8b0f1452279c58693f52df61c743b68beb043a0864478894b1aba447406c97db9ef6199abecc9f91f66256e4ad9544af5b5f54bd657d781324edc415817b290a1804303924909961d9425886810d415f561bc92910fee26b44d988cf10b2443491b57d38fc25f460cf86a2af5b5434563831d2f595f3e0e186a30d4a37d4207895aaf672f9441887970f2a20a41d08de915ba2b7c97883d12b0b2b0c6968aaa9bd320c44148be50f2a1e5c6f4940927420f449668019058256126f4c83110520e8411187eb062639842d28be50f2a1e5c67283d302f65eb41bc83392e321f6c2a7854d0122070c35186a50e32103c3fc89b1185e37a2b8cc6010c0e132c258979b2e315eb65828ac718125d4e3588d90ae9f0b1cbd656438d862a826c8c2c7063a3642967cd23163d3656ba78af294872d54576837305820c4c7c780dd07460b9c56b8c9f066e23c46ca8aa48447088c5218d96a56326cc42c92249d9b3c8c5874b8daa1a5ecc5634a4384463b3489d92b10a8e39d47b4913b25622e3496785cd09124d94b218abb155648dc8d88a42ac874a4449552b1971a0c4c9588ae316322ad41bc82c123ed4ac65c692b122af0e24bde87f6971b2b745848aaf161e50445c6833713665434bd14ecda276455c1118e051d9a4b3e9678ae32f762ad2967d2cf135a1b04b2152cf926a49849074ecd84463b328abd13b04463b348ab87d512563f3a8abc2231d9a455c9679752af9b0b842ac52cf8582491e9678abaa2af55144d688bb0a5624ac5584223844620c441495f917ca1e5c730976f0fd60c4c1d08ce51822455c5768b132d8a2c8c56b852b058e491abe4c2c722b2319a8abc223106220a4afc8be50f2e3984bb7876b19ca30448ab94c2aedf151c2e695dd02f605fcbb78606a5330f449c35157874226b449a9157253249849665299935a4a441e99299117605ec24597c8a2af269c47089af12e22b745579157213a59cc245811b2f9314a43035299935a26bc45d897122ae14ac58c8bef1639455e5848bef1619088e11197c92532455c19b97992f971af4bca57c984465f1e41c87ea9fbf3f7c4dd57c58b9a02942ce57c1917647cabd6d1f31bda363abc5c92b15815dc60758e9aad63334459e422384462d1c89dd645135a24d489d529986265ac2111d7ad0a8e4a642ce87ef01d6088cbe08aaa84475eb494c87ef0626151c2ce80eb0bb206e4bc597c1066e2b047e78222a5335eb42e697952ee24a62751cea316115eb63d397ad2f8a277c52e8adf15de2bb4571862d23ae4674b2a57c5af5a5f0ebe18b5d2f762b02be1d7ab058224acbdc57ab95625eac55f57c18bb25e2cbe0978b062606e419b97950cd6088c5ae8ad9209e3a6abc5d78b15b95eb6bd68adcaee35dc456e97c195da5efeaa297bd99824982bb8d78b2f765dc45ae57bb858224aabdccb2327d64672b58cae5168e2d24a958c932c89301e7c78ac084470ea41118f8f157d088e1d492912a8a0de44d689a71366233c45d8c2111c2216429891d9077a204c1a5834d246e5ac43c482231fa2301abc5cb13162a2abcaa291b11f8d3446688978aaf6f06e4a2592b52f6b2b7c0548adcaf670c7460457b18cd65ebe20c9786af5b2c4c58a8b052f5718b484157a9a3ae3382bd3c4d909a2) (ReplayFast.packedGroup 6 0x71c9f7546b8b9a1674b0c859a98a34f5c79394c118a25ed49eb8f2718a2256c16081b9038e1a8c33493cc9e4f2c548b58aee9d730bcc038940700e25e5475c82f3066e1fbc2d2946b0b9a24c4793912515d13c9ea6092bb07523c9aa35d40b12b645aca60946b18a32ac4628960ea8d73044a28c2c1279b0ea47efce6d1fbe5cfa95dc3a927f145ae59297d9158143768a98b489d7301c411e809d0ffa2eb417990dd1d720e040e383391c0a51421c0c5470d461aa43408d270b9a16742cd845307013ae694882230372071c35186691d71437604e860f00e20bcc6088eb90a8e43742ce859b2efa5d2286ec07105e6304475c979521ba5e6211ec07105e608f43f5833727dd24c6bc78b56847b01c4179809d22d6201449888090fb614a43ef854706e21fac3f485a525765cdc63181551d22026ca18823d27994fbea35944aa79b062c94883130672088c0e195c512b606b4b9f81d1180e5304736862d137626e44df89c1111237b466b88e3129e216483182f5068e160c1a6834b1e764fec56880ef02ce4d7e10e8a5ea5770274402880904d60bcc7408762a2d701c4179809d0c1e18445d6916b1f4e318c1338cf30d5219a434087e91a4e173475c5171af2e2cfa8b5cc1100e20bccbcc97951d721fa486ec5a50b9a5e3c86e91258da62b6a86ec2f3298201c4bcc95c51e4f39b44e088590d7a4fea75cd29127ae088c4ad95c52e7e14ac48c88b913722494a07855901ba2b02179c071013a20cc17992451b5e31342fa923b2f6d36f6555862d1c9117d641992450e82201c5d68daf04c61f243c987d104ce1fac3f4833908fa08340f585f50d0e4ffa179c09d10661fa440182f30a8e31346d78930900720cc7d387512a0e20143408bad04ce098c35493cd0fa10bce038809d10660bcc3f583132476200c3078611175a0174403837104c61f2479387a52f3a025c14c8297020e0c4415e81b915ba2b7c8fb8aaa9b5f183c3088bad00ba201c69fc26312d50bce04e883305e6151c62687eb12620ce43078611175a0acc02e896b8fa23c9c29042f3813a4a440388833044657141798fa70ea220145d687e904c6099c2e887d108ee1aa2179c833100606e4179895a900720cc4028931101201743ab854d02aa1fac3f4843b0c063a442e8896b09f613cc103848285e718445d6805d0566201c3e48f2706e2099c3b587a5052e082c189880315622aa4560852b0c5a0bca401d76b102626ec4678d3e84472b7456f93f115de2b0c316912480e302744168daf26be0274416882911b236bc1e88be70fd64d9419b87e922d6088c1d08d5f0ba213e4241840f1b7a3e9c1b897692e7e200c56e93f1155640bc0388f30900720b43f485a50fd60c4c41483a110063ae45469353257623ca75cc2c11d7136f646c84ff1b7a1844b87480391b220b44148d5f09fe0e84ad68aaf1f4a3e9cb9b93ef11e2200c4718cf3213a1f6c86e4daf813a20b43f4916b04461fac18988d910520a641d091710f320f4c0bd97a10c1e184415d873106e24a442e88daf2e7e2b745558bb3158536be948973f2df236bc7f656f9adf22b1ab9fd7a515615be65828aaf2b0b3e943588e84a2e30274416976322d7027446c882d10520a6417f96b52bf245ac3f58313259a4e841e89409270e0064978808d00de264429580dd130a0dcc33982e72ce6232a8b5c09d2d6a0bfc41687e90fd60c4c46c882905320e841e9817b22e21f6c294916aaa0f5cdc3a88cf2a2d74a442e892e7182245ac56e958515bd45ae7f6950722d53fb65638fed1551541e9fe8f8f2a0d51364488128a7fb03d45825171abf25ad449886072e32183cbce84b11cff008c2058e7e88bb06e422e4a438d9e2c021c0d8032605088e4129733105236dc3cd976e81975cfc5a3409da89a0e0404e91710446032c3f3974884472c4c5218abe81974ff41c08223013a51341898547227619fcb7c87e117ea032c0d7819f128627e44bb53fd8702088c8b8809d104a5cccbaa97fca2e30274a268223216e45c43f388312e9d45c6111809d216e513418983810fd2139cbdd913b15da5dcc589513baf7644ec68e8add161a0de47f9c3a92d41139e41288292bf21e5cbb7409da89a0c4c1c08547044617343f4859d0b3603ac22984512ffe20e498198030cfe1f8415e8301018e56dc0cf81a50d4a1a8c23787190e961bf441583a1013a08348b884e722e23fcc5a1964523624ff27f9cff315d22b0c548838903a60aa44db4ff39b4626b44d98ded10b20bdc7f958039d2e3a2425895cb2ff15ffe1c085470b9a166c22882230fd220c4bff974fae9e5dd2bffc5470b3a19fc39f87e10d46031c0cf95b6ae9f51341c085470b3a03acba783372f764ad41958d1d15b95d3e68e8add155e5d3c56357bbaf762c52774c6a11dd21032beed7dd0d9e1b1c55057dd95fa1b24549517795ae319c55240cb8a8e032c0638c6522ed51361c082230fd63814bee944d107242dcbdd8d1d2ee62bb268ed13b2f7655144d689a7136624d461088591a3a1df4930960eaf772b045ae97bb15dd51361c087eb1c0a20c49f183810fd620c4bee8e0522765ffca2658018d8e2b6abffd7bb241d5ff62a3867f2df21f845fa819f05b6032c0638c6508ae307abeec38104461fac7028b1315ba2c2c5578379064a5f7441c8b15216e0ea4b508b0cafbb)) (q (ReplayFast.packedGroup 6 0x2c2aa8dd23b0371514600c801d2f2550464188797104d45aea03974f280e5044bcb951b22d54aeea4d8af2a2d745ac95d877328a15dae00c801d003625eaa8dd4072ed65044bcb82c12fbe20b4bcc8fa706e25f64b9f83a3064a44345648c9f247623c4a8d5799905a5f6458f973f07462b2491d979eaf2f2c3c4ad976b2df22c4abc9c01b13215be641696f924765fd2bc8c76d16195e3e1b98a952a3e32ac50d5411a80e1884a088add233a2b7abc6c67f2efb1cfca065411a80e5df4a084d959b2a2c62bbec62127ae5dcc7de88d0aee70dcc663576f84c61f32a08d76b16265044401c83310061fa2a08cb0910665be491d9410adf35434b7c576baebe5d3a269c4d305755d7e31093d721c15d563328e1d1b455d3e56f8add2e5718848ce5729a1062c92b87c535088a39ea35bd26f0d6e161ab79c2670d515b564b8889c91471dcc95142eb90ca21a442088a301ae0b9c1758323037d5afe1d3909cad6f037c2ac54078066501c575569596b2460c59d48678f0a219aa07c80d281d51fe3a3947e828b007c0a24bb3857e2ecaa1ec64928794ebe0c193aeacc71d3cb314e8da74e3a32a46c68529195a0629685eaacdb1e9cbaf539b85aa4e6a9b6c06726d94b7e16a92de89c34eec27053c985ee03e407b93c890bf0c9442f44ef8b6213ba774c6811dd10cd619a9728ab2b0074a7d5331901a565295cc13f2571275619289d4936f0c544db4cdb8b5e336a240c043090144461609110828b4cc40a2519b8b72466a66cc44719b14fbe2d393ee9bc300746f053af812e4eba95fc5a5257d487e2d3921ea32f00748cb4e8d85a23a32b33c67f2de5581e3259606971350c45c455558ada5552a3dc18328f552363ed948ca8330b5ca0c4e338b7a38ca982c647260935761608d5c9b1f0afc6c751ff864e47fa7fbc4e11fed5636039966c8b5316a4ac656498f365afa9c6c7db271957463ed95d0a9d70b04a755473a8e62f02a43d487076d52f60c194bca6db09ac9b656198a7e4b424fac5af13e93db63438f6cab8b0cfcae2560f8d065caaad6c60b2ccd4b8604d92e0a3a712ec8e952238b2e488a90dc3fd2435019e1358066aa470b048c38e44a37b037c8de40a181420f9aa03c03316222c84bec8abca7df037c738535f9a36078c1e7937aa59b1b2455152a595d61b145745125a8ba2d1a7f4c3b10f122062709cb490d7e2cfa6dec62d1dcd317615583e298a32f5496691c0873b20bcb6a91c085e71cfcb5b42079ede265a04ecc5d1e6501c68c3954480670274179803318a201c410391832f2a0e747779125073a5e4c179809d006601c46288207073a3bbc8c197950ee65e343698931aa723e3c556439d80e20274179803318a2081c8c197492f2a169449842078a8e17342ce859b0fde1fa498184511e2a36f41ce8ffb26ca0ce405282071d4e18045d688010ffa592413695b70e1a031c7694dbd8cfe1d1c3518ed3018e0c040cf82da98a3027401982f318a236f48c18e13254a0bcc04e803318a236f48c18fe91c253fd690a8af69c273fd47098b42a54b2be43698b349fd348547f451838cfe1d1c35097bf0d453c9e35e8acc9b7b3144038809d00660bcc7938c6d8cfe1d1c350842f2d2a36f4636895b2306417a6decadd15be4fc46de4c6d8e8e19fc350842f19e61a8c212840f12b631b480a974d254a1f8490b9365066e1f9c4e484870ec2140c8ae52a585a6460c4bb4c6d92b64f5c73695c513765cfc49a8cd718da4f32929c37319e13c9e628807105e63c9c5728b0b16363f36bec8ab69e4f5f2c777d2bb15d12e665cc8b349c272ba49fb8b1f15fa0ea466d4461875239b4230909c87035d5c5ab423d98222462019c23d013a01c417983810066151c30085ff24a6122c11180eb247203140aa95cb10163b4c38c83010fde38142d28e1329825e347938ae51dde2ba2793d2bb29825e44777ceef102626ec4dc888912da3d54acd4eef8d8e54e2709cb1516922d445ab8ac11eaa4ecc71942238b3a4a942d1403385e64f5c628822315ca2b7456f93f115d22b9c555862d24fe03741928e69137626fc56d89351112335c4a78c6d0232160c332840f009600ca111cc5104460ea4b9f422385e60274628807112b6088c9eb8381047a384c334901503720cdcb4087ef0c0217fc3f085d105a6510c350972117121d6c09884b1020e574c0f2830f0742503c4e0885927f619cc7d28ab89c2753041d4940f1372270442c89bb27f6384c19b81b89c2714ac66b8e1312da335c49a852b037222ec7e68c6f2d020b341678a55157217fc316848b0b064d7c37c4c5180e23c9a111c2f300e2088c7778aee844701c4ae2973f00e20bccae28c51281e26ec6f68eb91382216466b94c127f64f3411186731d0a2b429e6caa901ea0d1a628cb2516922d448288ad90ce63142929c5472f8a5562777d3d715be4fc45748ac315ce18b4777927e9fbf548c5674eb9960a36445634c51858e45646c84381847a02741798c510a8e18042ff8d85070201cc91c81410b3a168c04c85cd24a53146038809d182208f417994071e4e530411183372d0218042ff8d85070201cc91c814102f60c2c15e8c5115ca2b7c9f897ea98a33c9c9e6895a87030e0440581550731088e79392910446256cae28fde870313343b1423d9d7208f404e87fd175a0bcc0388c510702) (ReplayFast.packedGroup 6 0x169c52089ff0a56335c97d967aa25b4be440c8ac707420b4419b8f13279e38c41858d1b175a12949288044935726ac422912d166a2c2458c8ab516725efcc01c6c915355efe416923b2f7e2b32896c845225a46da926c5a7239e3dec06d924d1b6544b64d5884522595f7e6f29014a25b44b4baf567b926a2224467885ea25b44b4b3d86bd14ce20b491d8acf2f7f34b48c297b787424c82b3dc82d1686590c8a8923b125e2b4c44780f51c6557d640295f5100d26ae4229293108a26acb3d8d96a32f337c6738d9c935721144d58d96a0d30f34bd049ab908a1f8c4ad85d92a06465c58c8b390a56169c1c497b71e7a2cdc5c589b5135a41a44d557b7aeda5e0a834cb39166e55944d789b112e2253c8e79068af075e0cbd096d12f535ea416c813f1add5e8609e95632d5d5e0e1e59417079a0074bc1506999ae2cd453889f318225e8445d80870c560b0c8345197908a540c3f1895b232e2d0c1c4872d0ff644de4d68935226d465e35e9196ad5f025c32697b92dc9465e1c4942b135a351c3fd8b4b0e325db4bdb97bf232e1e6c11a97a9027e5ababdfc0970c9a04f4b1c9563004a5ee625695c8af6f0f2c1e69196af531e6c11a96490d0a5dde2568716aedb192c13f84ab0f322fcca1894330c0e4924bb683630e255a961e596a4a0d3160c8348a5eacf751f4a81967b166a4fa4bbb8e2919bd59eeb3d8b1b27ce4672b3dd7bf2cf55e8659c8b371e7a1b1c5fd8f54aebf59ec58d55a7908a540a8ebd2492ed921163f1895b108a338e41989a5a452183c308933f00ba201a422c7a70fc6256cad389a5108a29544eb8ab715622abc55a8abf1582475c670887f1b3a2aa41d08fb905a212acbcb9251027e3cbc1b44845ab4e5ee4c0195a72ebe2694671884527d24672422c4dd0f4e2112bcbc4ab0f2238c45f98094908b14ac2d38cdf135a24d48a0884499c7569cbaf89a50fc6256c5858b092fbe5e84255879105a22fcc718809524a204fc7978cdf06d2269c1d08ce2934b569c3d387e312b65e5c32d865702fa06040c18e1b134a2aa452a89d7156e2ac45578ab5157e5ea456049a58fc6256cad397970cae196c0be81810306386c31089a516ba2d1c59e866b2f6d386e168830b1c360c424d2d75f134a600e8ab8b04934b1e9c8ce8b0b161219ac4d295632f420b44bffc30b06220cdc0f45797ab4e1e9c3f1895b2f2e29544eb8ab715622abc55a8abf1582475c670887f1b3a2aa41d0876b1f720b44b1c97fd9efa38c44bb5797ab4e5e5cbdcd7b916255e5e8ab9796908b362463b841910895fae40a881107421dac7be57c5857e5f02bdfc62d0b4e3932bcbd5a72ebe1f8c4ad8b0516162c24bef97a105a238c4711887f1b3a0e843b596391efa2642718c6851c61298e53182e4aebf455c58a55a78fc6256cac388312bf25e5c32695a7116e0064a28801b00de5d7abcbc8312b0e20a41e688b72f2e30f2507ca0f17152696be297df134a5efabefd741161a0e246ce8ce71b155f2e15f928caf8b4fa459b8e231dcd5efe29585a70c5a3364bdf82c3058a211631685a70a56337c4d689b1126a335c4a78fb11b1231bc88188452c695efe45c8feb134e56eabdbcb23168e2c4c56b8a0714922a149f583af062a0afc70357b5895a08dc04857a1960a2c4c5638b152f33388c67057979062561c4148ce5282e0f34608801928a200749c3806f12a22614295872325195df64ec8ac299f7309c62d8cfb1b1128ce38c8e9c92b728cc4ad8abca80f2eb430052ab8426083c14481ea9c130c746c888d5002d0dee33f837a9bc714243334c6d81561a8a519c95b156e256c5558a330ce6256c6f18e0915824aac7e78ab918da460a704c0330c42192c32686730cd2275c52a8ab1155e3f3c55c88b704de382455f882d2f3138262d386770fa60de43fb89ad136224d466b894f1b6612342c191cf015e297a6f1cde32556200c7e74de38ce600cc325864d0cd23f3c55c977d116d28ce4ad8ab712b62aac4ad94072f422ac4bcb81b91bc65e5c0198abb0cae382419b8d1b0a56188456083a92caa336c2d389bb137e2ab466b894f068e160c075843d061e0c2c33287dd05aa142435e8a332f2a109424181fb0d495e864ad8ab112b600cca0397970a56188456092911f6a5952bcbcde300661884325864d2f422aecbcb97ab8d922a32bd0d7a115615e96bce8accaf43169c2958aa92f3b37146ef8d90af2f48ec19b974f904254d40f2830f06120b5408357298b4e5be66808c6a9bc700cc3108de3255620cc5608ab12caa14ac0dc89bb24764a4445d52abaf562b026f1c0330c42192c3268ab1255622dc2d3940b1bc62aa2a05c3cf2821324e6498da2a80f256c55753d5852e209a4adc95b16222c84bec8aeaa2d72cfc3a38b5092b7501c8b5895b2f2d44268848a9c9e93377c742495badf2502cb7c86570ce619ac334862127aa3d244ad972916322c745918747209a02ac388495badf25f644ad53d5adf219ac9ea880310663044b17923b0be9256e4ad8adcadf3193432586730cd619a4b7c974f105a5e74bec8ae315ce5e64978579d96322c749c397998e8e1e6ca068826ae9f5be4ba787d512565f7a5bcc7cf16f21f22bafc92b18795be6326864b0cd619a456e93f516125144bbe8b0f2df25d7c589577daefa50428b5d16b2f2f2c6c5729793afb2))) (q (q (ReplayFast.packedGroup 6 0x1dd633f97a905020f34046864b0f32282425588250e2e2fcc9b3900285035ea413f97a1011902a61618fa8813f1f8c4ad8845013e31c43b586b90a5602a44068e670eea465c1c48777057e0a0444686210c5618bc5f28a7d1482213c4bf878d0ce622b68c387f6850309dc1418281136d223615f83890b4e14ac4568cd70b061ad445d4777ae561dda3d4c069003a450c913923511191dde5f2937715a51dd63f1895b0ed61a2c3b6916b0eea2ae433f97a90eee192c9574777af5220ac41283cd116e282425591728eeb1dd43bb85a70ed60e2418a87a9126a37b466b8e1d0146028487486669c3b14ac2d39103177e362415f8389062a39c406b802b27de21d447f8e1d0c4220ac1d0922103ae415439a9811259138762d3919b2096107c2618e1ca2d71db43f1895b0ed645ac55c8aa90cfe0b441e490152ff945aea1587a9935a1ea45c54e678ed6399c5aa958710622f94afc864d1879399e3b5876d157e2d3c33f8e6722d62b5a926c3851ef545ae07a8d2d237e6012733c2d1079240547188f7d131902a635c85a70fc6256c422809f18e2399c8b5876b01523ee482f867f0e7e0bcc1bd8cbb0e1e1c4445b8b7b2f6a4b742a78cb29ccf1f8c4ad8845013e31c43b586b90a562afcbbc8b5d27d62d7c33f873f05e632ec3878711187a5ed42a788df15ae0afc733516b958250ac4d68bb898e31dac40195a722d62d5ca60867f0e8e31c28b5d5a710061dac345876d0ee659b48b5867f18e331c4bea870ea2e72fcc38b9431200531c63a3867f2b4e41343508425085e55fc99f961293570cdc61d81e505a20c2c68d9687301e022c65995cb1b3e1b8e8a6823a813f1f8c4ad86e3013e26ac54686c9232d26ae3f1895b108a1b8cad3809f135626b466f97ef2d191b8e4d589bb0dc6367456046e393561b8c4dd89ad1b3a2ee666f8b5c90c70e2480046e3813e26ac4dd86b9108a1f8c4ad88630dc527b61c38f7a90c7169c4a688f30d922a9c4e98a150c5a1ed204fc09f13ae286435c85a7135626b44a688f3108a1f8c4ad88632b4e465c55f87a7293219fc333980f15520c744b4924d0e6a45ca4b4c3ab05420f92431c09f135626ec42287e312b62b043168dbd10322ae41d7867f301e2aa204fc845135626ec4d6894d0d721f8c4ad809f08be1b1c431927f0ba21fbc730833715a5218e36386e30a5625a497d8bb910c525a666f93ea90c7169c6c484650cb91b8e4018b5727ca36f440c97bf1695027e35c89ab135a21143f1895b013e569c2d39151125e223c66f9736813f26ac4a688f30d7221143f1895b24fe0c9406e81ed0b4e14ac34587e322a224944978cd5111e440c7528e3313da0464075809f009e2174431887112d21b8c15083e507420ec46388ad8a4ff0c9406e85a70a5603d400b9805110a2e5c66a85870d6616049374c539b5e48a261dc2d106112766ac388312bf249848968c3c9357335c35c88450fc6256c4d587a713b249fc560834701d61b2454693cd05a20cdc91d8db92d0e603c185883903ca078c34083c712ee51cc09f861101d2033a4ecc9ab19ae1ae442287e312b6569c61d8a5514321b243638a8d13b22aa416883c9066e603c18587ef2b964afcb1c49d98b4e335c6f688890a560c7407a89d90b0e314c08b862f0d66013c17d885d075621c261dc7e312b62114ad389ab11121ae461d85a70d922a94b9bc0dd064a38ccb6580eb05a20f2419b830a987750ac35c49ab99ae24d435c852b108a1f8c4ad89ab24fe2aec56085a710060d1c55f80eb1b3a36cc6ed80d10fb61f743408683187625da93fc6b9126a45424d5c6b9108a1f8c4ad95a7232e26ac93f968d96aa561c41895f90fd630f432683392d8a2f9293fc93524c2465e55d9587106257e445b912d8c9a35f61e68828935722249eb942b16aa20c406e832524765b2a35cc8450fc6256c5858aaf13561ae447989ad137635f43b98b152b4e44b45c58b129afb35f44d5512dab4e60326becaaf1b3a2c54ad38b130712559458697a91e620e8413f97368d731f8c4ad8845161626ac5578ded19ae44b43b68773161a2c5433f86c9152a4f5c3b58325301e2b1c35c82bf237e2ef235ccac7057e3dd435c8d7ca25b1f8c4ad8845161626acc0a919727ae1f8c4ad8b0b162a1b2454a912d138221644df894f0c5a2abc51489e70f6b0c9433287b507ce0f941c2838707665a32896c62d24fe44b45865817952a0c8c56395bd057e467a8cbcb15232e2abac0ac9ab155e569c589980d27ae0c94c0987b522fd604e1c483e730234584478580f91be0cdcb434e1d8a26197470e8b8ab01b2c4c38c871d161a19fcbd48f2b2d4a5cdebd09450ab4f20b497ccfa72e6e4cfa4d5caaf161e200c58991f3161e26ac4018b130712233c97c876b2e8219fc39f82f319761a8c387871128a206bcbda8cf10a9e237c56352f9961e26ac58a8803232f465c58949abab0e20c4afc96a528a219344144845908a4a4c4d595a725f22cfc9f4919d16315d7e720885907c94be642292f92ebd602e78993cf175a602625295e324a2264a97cd5a713564be4c03c0a916914be635e92f8b00b169c7199115091936e61688db8a5f321145a192f92c855efe1d0931705a23c4c9e78e31175a1d3425295e324a2009297cc8451356569c9f285a716864be44a6884513564f9433052f983da) (ReplayFast.packedGroup 6 0x4fc2a38bc124a219142c984b1019e01d4074563b8c222eb46938c632beb071c3545443827e151c19b81010f3e033c1e283c701d21844a3952dd930a00944c38955012a024c048897b2bba14543108cbd8cca32f47734c5798e21a0c34087dd055a027c2a38f61027e323432286490032315c8c78e94822b037408a518f827e151c08083c5019e0da40ae80e898af027c1568c710d02151c3418f61027e32343228649003218843ee87ef0fd20c4c19b92bf24a2463c62b52bf975a20041138ba098af04fc928880b1d120dc41cb86a901d206bc06780eb18ae2b0456c8cf12467317c7194c57a66226ec4448c571bc20afc55b8ab91d2f0ebcb504de19c662aa262bcc571bda4c5262bcaa915a22b3c7738c571bf132362a3859b0b3a3a5c27d860698e30ab404f85470fc2237c15e8c711616279c5148aaf161e2c54ba08ac7075e0c544098df1137e2704ade894f10b237848be85a50b9a556431087b498e3027c2a387e105b20b5c46f82ad191a58ec2e680e5288619240538c712b524afc631861124654afe31092dd175a17cc5ed83a12bea4afc4df97dd129e2d0c6fb8af898e30b6416b8c70a88717342a395590c1e402ca2184350c0e0feca33563b991a027c2a388df1d2957d6bee8b48991b027c2a387e105b2237c6f085cd01ca32348be95590c92029c96e8c6324670e5c91952dd8d42202c214933ea2fb18445d68c632007071c3514c8d80a60b6416b82bd17ea4b7491a8047130e024c0e383af26f627545d687e7191937862a387e105b20b5c46f87e91ec203942c88649014e04142cf83fb0d42318c3ff87fd246516462a3859b0b3a100c292c0a50c0d0ab62c895030b22027c15687f10a4a1a14343917d2c7a04fc6328de128fa400c74f8f2f1781400e09f8c650c421924801801906e259e26f0c3c5078e37829e1c5470b3642642ff50039c5a580a292c2ad0b22027c2a38525250e400a8ebc28d0421400e2a3966922f91ae616c8101078a0f1c034830c8a4b1fc42a384ad20061c648eb83b70c0a1884ad48137046a1c5c14c857b06ce0af416885252f1515ee135839e8a4b1fcc4d38c212c050ab62c8809f055a4fb435c84390fba15ec09f852518ca0db4b1d8e9e8af71a1c342857a8d7310e42a387e10d720b6416b857b928e25543618950855b16446cb82ad08735a74afa42ad813e57bc2c88547055a1f743428687087217347b0813f0a4a2e8474f8369046a19241ed452590024cfc25292508873027c2c882ad0d0e1a142a3805308724f0c3f38f61027e31942928d570af6167c2cd8ba1030208d48a153c38d0e1a143ee95ef2bda04fc63285250af62e8474f83691346266c32493c3041115ee400933f0ffe15eaaf6c04701264dea156d5ef0a8e1f8416b89ab0fce173402992ab13460734039874f29760ab498584ab2bda0842af7c2d11bf60cdc718868726b21e7c09f8101078e3194035830ca6b30114023830c9357151c16b82d91ec21ae625686b917261ff48b146b993c259947294591813e19fc6fd89ab0b222c2c5578b0f16262c5435c8ac69c173ce440945918b2226ac41c809f0a8e32cc15e87e90b4a1734bc5867f1bf624ac55d905f15522ab41d78515102632f433346b9875e1dcc9ac4591935620e404f867f0a8e32cc16c82d70d7226345aa84ad1c16187c09b8607157e1fa42d285cd01ba2c0428a8c99081e16442064e0b8cfe382caf7860493571ae433f8747267e26ac405488d911a52eab43c4290d4137c66f88812a21f443c81756438c5a55d2af1d5e3168d584e25594310c09578ebf78b549a7334e477346b9abc61ae2af7c1371fe11ae633f8749094a1ae4a18955eabc71d24af155dba26e5abc9c3557fab0e20c4afc912d270d55862de8556a957107434b54a796ba4faca52cc7319c1299ea5294a714ce2cd2a53d42b294b2ce4b218b42a8571af49f7d80316694f361e48d1aa6cf18b4b0146d596122c3c36a8a94a5932cd4c018b38a57f530440c52af856a1f2a8b9c13f07b60064a39836900ce576a8b5c3711c5944debd4801b282e5e82801c54d095a382caf79501294a39d2738c64d2dc9399e3a98ec88f1b1e345854e1d8d061a04638c025128e1b244aa4a0980ea01cc3b249d98a56374a422c6cf15891e36bfa8b0e8d7319fc3a484a52a02557c70594a50936181c09f9560813f1f8c4ad8845013e2c1455886b92b4e2c8c3c68ac9116b0afc495478dab4e2c8c1c483c90f1a22d43fb89ad126a276245acb1d163e5ef4ab2478daf5209fcbd093868d73027c5828ab10d72455c59146b9813e2c944228b0515622c6c5168a6913d61f8c4ad833f100631c435c83af057e0c543c68b1d0ce647644dd89b91382233c6f68cb712da482c42c89dd244248040ec81d7108e22d443489b784423b023c6c67f0e8e1e34a53880113572eb411794bb295622362fc836a8f1b1d1c84d89e130124cfa35cc09f108a200c58f87e312b62c6c5928ab115924f5c35c8b1d0f1a0a841d891d91382216419283e48f1b2c14564878d0c6218cc5168a6910ea22044468935111231dc07d8e32911b200c58f89bb23b20e844d597ec8f1b31cc77346b985a219fc3a38e310d72602ca558bac8eef1b1c57946b985a219fc3a38e3121364054b459560813f21143f1895b0d72027c55b98072b4e2d1c1c491370fed)) (q (ReplayFast.packedGroup 6 0x1b3c5564223830e027c2ca8223162a17346268cd310663972111c5910446027c0c385950b9a151c6268cd310663bcc3108c8b1d462c2c56395a5075e5352751cfd91d3e3a8c959916b8e462ae2645cb13168e37fcad245918446027c0c385950b9a117c0f685472bde42c462688331916164431086450c923b84b1e82d9027e00641d0829106da45ac40a4ee19ec204147704e9fa2ae2aa22c8c5912b6e2f047978e9e99172c4c5038abf167a2b5c52485bd057e0ebcb3d89d5129a0dc46458e9f8a8e16742c895b701fe58f416c8e9f22e60a445d04eed8a8e3a5ea3386068f9f2d1c56b8b4f063a3a5a2cac59504461f3c0c34ea3857e0e241d7831518a7316462347cf98a61f3c7518c5303da32ec77696b0a1630b5c8584eed9fb21b047764fd9959a22d455a4c539066314a490c9210a2d165604f8dfb030e0cdc3f795ef044637942ca85471fb2168c07586b925522c2c55b8b4724c2415c7194fd9866e390c7ec52a9813e061c19b87ef2bde088c2d286b903da3a8cb588eed2cca26b449a9261255159963f98cdf2b761c8c55a4eed944a278c5568af72cf647ca35cc8332475088e0c3809f10061ae41118b151cbb2d7456c97371581088e04f818710061ae42a382230b9a3bb477986211cba5836ad2956b1029560606e81189cbb31cc4dd89351cba0ebc2de94d596262abca5ac3891e713bce2a3859b0b3a164422997789ddb17341bd8cb3084a52d2111c09f030e200c35c82230f9f2c2c5678ab7116a2d1a111c09f030e200c35c8cbb1dda088c4dc89bf1382316c4b6894f10b2322c3e74cbb8b8a16f457847cf862632ec40185470a4a16943f39653075e199c1f28509053a1f443e7871903ea1dac3f98137169e181c339960c8a4b151c2924223830e027c65d8547044656942d286210a4b166c2ce90990a4932ee2a3867f06f61cfca318cbb2b02181c30295a91a4d3bb60c38803013e1ae4a6a87ef0b4a088c4dc89bf1382316c4a788591dda322caac4eed9dda1df4b324eed9e5e014cb29831d075e0f9414e8211042607440cd8df103d60af4147829506cd088e0c38803044624d472e83af292a204c94e88b516bd397656b8ac724c22aa2111c9ad1cba18840c38803013e151caac92491e5e59a41d096391de63bb43f085a304460b5c024860707f604dc0fa86a0acd3204c8ec9665ab762d7ab29cad72bc3337c55454d58fd6014c2a3867f06f61cfc659946319760b5c38781eb0f82084235cc54705a20cdc6fd8e430d021a0c9ac813f02021e7c06783c70d7251cc32295e0a48316f49204c07890e121426782ba855b5c8c5744187830e0ab460380330c4253fc4e08859137e253c6fe94d52b9f2abc7d28adcaabf5fec4dc4ff3863a2b1a498c93115b5301e577904f180e2c52643cc71155d0ab604f82ad10723134b2942ad830e027caaf95cf2ca61734a258c871dde0ab45858b0d155e2b7422ec3731fe50ab622e82acaca73484ae7c09f2b9e173466955cf866e027c0c380330c921914669859300a656c40f28a8b061d56c6034937aaabf027c0c395b10b9a334ca258187013e56c42e68cd300661914aaf8eef2f2a573c557978f15b9573e04f95b10b9a061c01986452abe3bbcbca86bd0559557e2a3867f0e8e3b4c80a955f05a612b47b055b1830e460cad88d119a225e52ad8c09f030e00cc96ec6490c8a0cdc66985932ca60c3418787dd05a60b541ec829105325ddc04942adaa562adc7c78ae4830f027cb3485cd1a42061c04f96690b9a4324b3285a5055a1884ad842ad830e027c15696690b9a4324b3285a52ab2492479792dd003e58e4ae78ba0a5bb55642a38eed0446181c09b807909b2135435486a103861a0496e4eed814a572c08287e1012e05fc776569d84760daaad8d3df2c0626e44df8c5b129e5a7432e95b116a95996168809f2cd217342d282ad0a8e37ec340868325ba04fc08080cf2cca5e2e0af80e8aef30294947c607251e1802b9bc2bf2f155cae2de967aad3b337c9075669830e315e41c87e8830f0ab404f854718ae59acb348186ad1b19f4332567996722cdc57b8515197959a604f85cd21913f6632286490b2601a46dc45958b9a16546ab84071b72078c04a4187855a315c04f8547030e59a43108649020a167c21e8a6728fa07b499889bb137e270449a8889119e25944a788592a06530460896791fb2117cb4686bb0d7a00fc4ff885f15755a364fb8a39156e217e2de885eacf327cc51a8b39156a16f43da56698a8e16742c880a5020a181c3008099251d061e62b82ad0c36027c2a382d111be334c0c3943d078a4fcc2cc809f00a2151c46f93c31a294fce34d81a706214f0e2428401178d061e2a388df05a24fcc2038f61034e06ac9e18453297257cc1b38263030d4f0e2a3859d05a24f0c3f487ef10020c0c1b3543d8c8a192400d943c9c870b441e28e42a8872d043618a9ea57f0c5418d8a8c9af7202c26d933e991b2b3456986d3158931c618a8d7a98af0ab404f854718e21f7434086832cd23d8462b813f16162abc58a9741191a18843228649102251444dd89c11bda216495f918f302d4afe09f8c8d0c8a1924a288aaf28861fa456392bf075e494479884b106e21d6c405566998e21a0c34087dd055a027c2a385a50b9a4b74b32860f0c222eb4693933f18c62e8412d86a8accb) (q (ReplayFast.packedGroup 6 0x3bfe9ae966f0f4e004cc11912d0f5255fc046801d0032006c61e976b0b6a03d418e898511da24e42218673232e01bcc1583a1075a20a431085891dfe5c3c73d8cd70a6e253449e8b86b0570bdc3589394b04759bc009854130464a443f583131cfe20a43268c3d270e489c97883a3304f2ef43588c089cff0f4c411817b0c0e4a3c0108e7eb04b20a43269534b0472f94413864d07a5004e009935d2e3b1e5ca08828b16f146865668ae31c122c6283acb1b15ca38245674de58a8215d4a6f80e308165c724afd54f15c9004e0098827079e0f2c1529822802730548d08097053229fc14682931bca20a43238f4308b6004cbf2830e802715043f082bd002620a49f18d21304a0b5c9078093304e41d400994151822014c2a087eb041a0c4c0d781cd265201cc1b580e30be615d4207869712be3104c14c38905c9609e2158f691dd1609600994a8b03b4dc416d5559a43a0daa8d0cc15012e0a6453f828d0526379400988290c8e1f748d0981d00a652a414682992ab1607669e80513039004e2a0860b1012004c90e85749bcb21241528de5202a608e60a94a9a89e4f8c9079545136621644a293d29bcb0a946f28c1500a6607c91d87eb041a513c9f18313035e1a740e3932b23c603449078c051aba327ca54982191e24892c0fcc151a41607669085cf180d10d65fa900b039201dc21a577d95be2b749f8977cad3b2ba47c58ad29ce304f41e6864d012e0264738854d0c023a44924969cafdf5fbc55a581baa3e2c3ac0ccded18e1605e5d68f2eb02b0f6c3715811851e2122c07c09701220b643714e2d9c5a2042c06c3af15ad602e6d08abe8dc71b8c1b75809956a601e58c8e851599600e5928ac11d0a2b62bfec8510d2e0b8445d57f9962a454459257ef961255f488657d7845e1d143884853827e214c5e04e919e5e3a44796c0751e595b7e115836c90a75b7c4295005a00a2a9a95ccdfb257126f637789bd10255f5608497bf83120612bdcc01d003644eaabecab5057e2b32446c60f267e2eb43088b93045e22325eecbdd0fbe4f3c3a684a5101655f43014bdd8fc2476c5ee874f10155ed6bd0813718c61a84405842f267d5e863018e9109925fe221dc43b08fd5e3e360808caef3181c09f83612cae1f825d9c3cd07960e8445b96a50f5230f45d99386ae0313fc7518607027e595cb8051d588864752a6ad77529a95d16ba28af8a9ab450ca6a5775866e390aba0c4fb08fd57f616b95f306ce0dbc13195fcacf7007400d80192c5a59ec04657378af60d9ab91c6c9153d5ac633986f097670e245d956ad9bf62e8416b8092acf71b240124fb5857e3ed2b3ac68911bd59a634086830125559e55b95671681595e3408683012959165ec8b89084a0252424c2d91091339e40a8ce70fe957ee1d78f72abdf098c1b655a784d20732aacc09701360a4c53f836f06ce083409b95cc813f0b4446f90c90d0204fc04f9250aa6b5dac04686cf2c5953c633f822f1fe21c52a6ac2d1066e36e4035830a813f12c48a6809ea91f3da435084cd00f1347e15f8d1ea803078c69053c38356069c1b793ad81160c428bbc6c716ad432675182d111be1a04ae593ac9ed31a9413486a09ddb22ec15f920e9ceb53c45674db5857e0c548fa4a8789ce04f4b1c95630121139e04b80992f71027e03a839e8067027c2a381870c8e00cc27385cd295a16742298451150e20b44188f691c3a450c1e5963922763a8c73a81050b9a334c0288ffa89cf027c0c386471b6a20c427387e89c3b02645e483cd2f424eda6dad0c9013e061c32380330a8e569c75193c32ab249246da8eed1c3a4fccb5795dc9c3b027c0c386470066569caac92491dda45cc11d91771c3a3cbc5d053f38a8e32cc13f836118c93bb6ad3864707965ea4b1c91731c3a45da6dac09f030e191c01993c30a8e3a8cad3852500a64fcc6da809b03d64dec3f396ad09fe140c7764db58c8e151caee83cb1daa20a453f828d1b694fce75180992d5e5f5a9e1c5471d46569c32383c911be58e49c6868100913fd67fa8af8a5bb01d40398768a5535d04585528793f628f453c8ba4a31f27cc51a8a71174945de2a38ea303921a8a8b9c4d90ec944ee02480450b4542de4aa80250d8e25ea7ecc3171bf13d1ebb58dafa332023268ec3d92a69344615881e50421338e4a78dfc8beb59145a34595a2ee2bb2111cb470d822cf20c3c09f044600cc3228621030e165467188330bea31346d7854710122014740805d02aa181425880210046102c16d8ed299c75eecbba8803aabe3d422fac5950bea061a2cac2231006338c2ca8223030e027c41986b9189a3442401c09f044600cc3248645030e200c96e9401256a455ca47480390661d049228807175a17c412e958d0e2a0f6403491430fba0c422cac09f044600cc324818710061654671d7751a3a44ec1928aae8b2b151c33f90b706f61cfc80a85cd084a595a111cce30b2a027c2e687ef04460ce2751c683250d37eeb3a836c99c7027c2ca85cd030e1fbc671854705a237ec9b28f471d464f0cb35845308a20124a5c81ab06ce4fcc79785990bfe39d425884c71ff53a8e16885cd0a8e1a043418f611d4651aa7a3c2d1013e17342a390b11c6251ac7a38ea3a31e50f272ec7d10f8e0a3415a4c8b98e620522cac18719c6088c06597f70446455cafd8ab68b23) (ReplayFast.packedGroup 6 0x49bc9ffc53522b62e1a9e9c64b0f3212acb4286070d0a5a3a96cc019003a010a944c0992d5d48f6b5787a8a0a7006400e80249047004c418882317313bde0da8d929047004c41890528ebf5a3471d8f7487a7208c0098831105a15041e985cb2ea23bcc5bc875f1b2d2de633f92e48ebf172c3f783132dde26cc42c928b246e1d7c9ca8b7907461cb4566475fa44a2b4a1e9c013105a46641e9875f0b9e208c00988310a82343421892ed25ca18242b98099288e19fcb2b94032f3620aa3afc01310621d7c1e985cf0fde0c4c91e8ef725122de61d18b79159d41beb8292f09def4f4c9488ef6931f1504aff932b20dd0f4e0298823002620c42a0898f226a0f4c41592d9276e19fc3f0907f0c0e57fc37e9002a5b3208c0098053131e44d41e9882b1062150496c867f04fe1e6caa587e0a5b3014c2a0920f07120c9496c809b09fe17fc92f932b003e337c0e381eb1366083442c829d07cd4b662a091d714fe1e84b8c87e7051a500c10695e70ae10f4e2a0944707a605ecaff81c725b219fc3a586a2a5b305eca42928f15171a047b443d3a88e15041e9806b15160a2c3f3820d038e57fc995943ea26b004c4188d20a0ff19fc098813b1fe25f4416d498f802620c43af80531046150491e8d2120fe20ac89a8097276e4b64a65898f25220de46d189ad1366233c42c9237064a431c60280d1035e15cc3f3937b2556069c9ff52d98042008c16d8f44a26b150400988311046014c415943b06261f9c96c882b1d6e29fc0298541226a3d7c06881af0ae60834a65828d003950ee41591d725b309fc27f86071b0a497a8ebd5b114fe475a83fd23d0ebe0e8475b89ad136637b442c923727f61af4c034ef795be2b0c55580f530552a2ea2383d300d62a2a4c7d80115c9208e2a08013105a20c43108647103a41fca1d867f144634344118aed16aa2b5c5918b010b66364428a91ed0cc9208e00988310c8e1d7c2a0882d0c42207483f943b0cfe288c6868823002620c4323875f0a8220b4310864b0c9a207483f943b0cfe288c68687e1057a3bdc053837925b21c64a7387110e1e085425285fd131e0e8c1a588e111de48924c7c64d0c96489c4c794f907360304a9452d9a5b2489447988f11bda316c6c88e83156150eea1d8aed15ae2c8c2d98d911f7a2372a1dc75f247a4f4c944457f935a316c66b857f1ee94f4e5ce92f59e4e2b3a91ec75f247a1cb458c82fd159926a64d488d690472b7c5728ac310462b6a96ccac5159214542da9754a0ff192c3238013106241fc96c92ed8a82173c686843125ca182469e82bb08fd4b660098831105a52a283fc013105a20c432394a90b9e1fbc189941520fe46665768ad70746287a83fd2910ebe41fc58d8ae5159e2adc8cbc0f5074660aa865d0cb1b2141fe97a8b799b4626cc42c86bd244a2b323afcad3163e2ba417ed7532449004e17e801324761d7a009cc1516f2004c2a0912d08725ea4858907f04fe465c140507f8026150485897a9225a30545bc907f104a1e6404691978032453ebb5801d233141fe31086470c9652f43d4808d00324e1cbb58025104716cc22185151eea38ec332475f982a2de40098541054a380c3af8829104a0e843cd87e90fd60f4c189817b0c0e1804aff8a1f0dfa1c2c383860d0ace523c1cd8823053a09b40d796ef1ebf4a444d689b3119e2164c1492369047208c4788c5b2dda4854a4548239ab648da3afcc1516f2004c325864d0ebe209c3cd808d00320074bb5801b23311d7e17e864d014e0a941cd8c1500a6004c2a0882307a61d7c148828b0cfe1f8451187110e2e60747f885fd0182058a3afc3a1054a380c60a875f143f2bb456b8abf2b0a2c8a3afc013104619341e98e031ebe0bf4a23806b05220a2c029907f16f21d7c50f85a50a82453c38c923d281a2e7c38987dd012617f406780d123421cb45698e09163d453e3f585a500a62de49488e0305fa004c2a08313041a07341348077173e10dc2ba80d1287641d435e91a0943f15042f98a230ad21f7434280cf01251d7e15285410fda287c18987130e321d7c2b980d1229e2bb45808ad7164616bc704514f9d6e44d694889ad1366233c42c914f246d41fe2a0868726e21f8217ec0131a260bbc6d282fd225a0f2413f87a885fb15040098d131b4a2de415282fd105209fc326967a85fb36941e8907f104a1e643f5801905fa554492f507f87a20e84325882325e230f400c962d003a22dca048fa5004a0cbc16088f1146e41fc33f96d0a07343e43af871296f3004cb3795f926ba380c3c78ce5104e19341d0903924761fac5bc8313056230f49c3801d0032006c45b922701ea01bcc15503980263394326935d2bf240e4ac39534a073004c9ae92ed18013bfe3678ada9d6f368c89a475fa1f207cc38b40138a82004c32595f910522094b9c83a109fe17fc303932b1d6e0f24bbc835706c650543af87e90b9e4f8c9078389064a2e2c4d689b3119e21649e983df19e20a7496c4eb78026192cafc97630fd21fac2e797e48027004c77f87a1104a1934046801d0032006c01286c71d6d3bfe701935d2cde004c77f82ef247640e489687a8a07360941d083d1274250240468019187a5dac9c392f12c5a0cbc4c288ed007224e42da8c0906f222dc33988f311e223d416088cf1176316c4a78da322623c1c29a92652071))))) (q (q (q (ReplayFast.packedGroup 6 0x182c85b942116de4f84a12c7e527ff0c9c5b953e1932e316ca9f50b7a35617cc995864b216e505cad550b78c8e192c22d915b235617c42f7864d216e3a3400c51ab8026191c2a091ab24264f4eaaa85d50ae14f0e9868b46a6ff2adc1bf8b46a6bf1b145a052ed96864a263658afca47b1b1436e8af8a427150432380132bb144d689a808ca357456c32380130a823a8c8ae8343085649449098024a2bb1504aec515b80262daa885cec322153d4e6c291ab2e223d4a8a7c2c106e6446e193911aa26b1b2cbb550f795da3e9455f50e582764a3a871d3a915a940fe5918d9115ad3e5664f8c5b2986509459e4f779b463e527aec82f2cdd3c9684e8aec9d1b0f2cb6c80929b8f0b5c0364d978a421f2a687cb4d16761c8c5ac4c5f967a508ca7e4a8395aa2d6455e92bf2b8e431a508cc3d116e0e247bb498fa60612c49478075247125562a0802105b204fcb72810b178215a40674701879a04f4bea43d3857e027e1c490c6811f022c37140138a82004c41883d3011e191c04f946b26c22e64533409f811e191c9b185cb07a61504ba883c911be101caa1408f87a6004c418882d0a82027c2e79361011e263c4aa8a1106264d943808a3704fe0e84ad78a83154a2cf45768dc7157d2a0e8b78389192d28de8ae8c068e030f4c5089365002620c404f808f26c215044c790b30396173c9cf8701090a00847ae408f8b9e1fbc2189365011e4bb24c7c3d3013e4d840098831105a15044c78423146e56bc9f692c928ae26b435e88cf12bd28de1e488df05a24f0c3444a119902027a4c7c3d32fbe027c2e78541273d251e16895d6813f004c418882d27c60f4c00988312fca251c02983d3013e19fc80a8541216644d41e9801310621d7c864842b2bd9251e1e9801310625f944a34701931e1504009882d07a625541cd88310ae64e7c84a90150c0e1c1c380870d105609b41e782b8928f027c2a083d32166004c416895510621fbc2d28a370c42192c410881d0ebe116c50890f90ace28bc302894701160b5400a4a118736072c508894705aa005418480eb017a478c99595af2b2e1c643f989ad1362253c541903115b52a0e66b88cf2a9e2a0c2c484431a1e2bda51bc01310620f4c2a0882d013e25543f790b31b2e317c7c3807700e6148cbb284591e4a251c16a9015002a4c0c07e8707228625de1e7882a928f00944a3895112ee250c1978a3698bf1fbc62f8d978a82532c2b383b698bf0f4c00988310a8220b44aa805326be3e1c03b80730a465d9422c8f2518be50ec9d3903f0121317e1e883cf2b61255617783c92f5242c413f923c813f004c41883d3013e317c3f3875f1a41027e0098831241e0e242a083d312aa2e6404f805318be1f9c6cb8f87219201dc7b487dd0d0200549ac808b2f3620aca2b83a11fae26ca6cbc01310620f4c4aa809f18be483c2a0842b0ace4ef4a7985ff1d1a0e8424587e10cd2365c57496fb1b6b23c47d24d97a41e365c38e8db4a1933e1c0e3821304ca1aa27c3c54121ed365e5c589af136625c442c8d971b6b438c5a04d978dde3d543b5930f27f5317ebf287ee97330b4c5eb409f87a6004c416854107920b445cc813f2c72273432595d7013d2e661e490c892ab004c41883d30a82348419b875f12aa4ddc1e482d12cd64edc083830a92ab004c1e9882d1062483c69083370ebe50544aa848b17322e2c4d789711f0e3d548714955802620c42a085ff0c0e18346c294812ec205023afc64b0c9a5d3a399c64b0c9a00721e9c013106220b41e9873318be1d7c32385cb1de64f8a3afc013105a0f4c39988310a8225542e7875f1b2d317e2a097a921624a247938c3c92ab004c4168733104720c49f1473387a6004c418882d0e66191c2e58bff1c3a208c77987330c8e172c29248dd95a61dd455d48238a825ea48588f2722851dd61c48db48e670f4c00988310a82208c39985cf0ebf10c497292ed0c96595c39ac13f0c0e3c54ba047338a820f4c4118ea3002620c441687332f5232cc3ba92891e4e0b648a74733802620c4907873316862d0458d8af90e3a14542d7917e8e67004c418920f2fc20c5415f88dd12aa1c7439a8733163a2bec22185af01ea1d7cc15862b0c5e0eac9438bb118be3c1a4aac77721c60afc18a83890ce61db4ab286c7218e2fac4d689e314c2034c4678ded19ae22ec07a82e5177e44cc29a818f14be255246ec2bf062a29f452089ff163e2bf49f08b4b0b5e03d4c1583ab075a4dfc394872b22b6235c46e8c5b117e3c3c8728f74a2b703d42d782bf24de075c9e988871266005c069915aa7a7316c4c48f0f1b2621928adc0f50b5e456a9bfc0f5062a0afcc1583ad0b5e0e245c590c7135a034c6f68cd722b710fc4aac0f522b62e1c93748239046173c1e98013106220b42a089552f5242c49448f270032007496c8049180d3c9e2a093d292ab1504b3594151822173c22f939f081e108c3f78313067207b479389f714722c6c5678b35156e559c4aa85b301ea0e2415f89ad0316431c44497fd022e364c9bf4f27a82a4e7c207943f18223c9c35e89f314e22cdc58c9423156a55f44a8876d01ea3c04863818b17d660ac4d680d304f60eb46f68cd71176297c9ff82f8a87f30445a18a7d13fe2b4c58f8b391576009407a8389057e062cc158b8b218e0eac1d689ad01a637b466b97fd14be) (ReplayFast.packedGroup 6 0x3dda803ce811015376603a842d1b2f038c8f142418482427c3c794dd200e004c9e782411bb2427cb5a8b590f1e537457585411676365c04c93e30c1a4cac3048abd2942354429089ad0f96233c1598a1b1545365e00993cf0482376484f96b516b21e3ca6e8aeb27a6183499586091aa2365c2558713157a085413f83a12221365e6cb95dea7a709046ec93d329bb4f3c6ec824100264dacbd48f27231652f683495dea8e75f5c9b5541f8d8a2d1a9f1c3b70bfe180425281311aa253729e7c2412a861e3c9e794a9200f19fc39f82f3200e1a8c38887cb01560ac44e453d38a820edca6596baa79f004c1208dd90f1e4dac79380770e8a14843e582b30dda20aa9e1c67f1ed13c9e3cc84ab17e63c9a944cae527862b3a8c5c60b0e9e0e54405515d8cea5c3a6ecc0130482192c84f878f1bb23abc5a28aff0d9e1b045518b3b056219fc39f90070f9544d65a38ae527522b3a873c71304b21f2a864cab7229e2b9284fc01320cf550ca10433186622be282dc81d1042182c32685412f5251cc858873300da1f849e78e930e9a1c4c302835d10153f86362928892f71b145a548e18d960cc636e8b42848309040098331226a2d6457f897b11c25d2457590c90b4a0de47f0932b04862bac1bc8a81148a280c55e94a105820c944d889b323ea253c42c80d90cce3e9488e850d0a22439a7f0c0130a8217fc30090990236168c0bc80c526fa3b541d08e1d957a516484f8f3091c309040098331226a2d1457f897b1c3a238499586092b2e416a470c5410bfe18045e09099027a168c052937d26ed14d66c88ad48483004c198915d226a50845908b6f169a2d645a2867315fe25ec2a0839b11c2183499585350236181c3608b3b03ea43bc3678aa30566071c354826d1d12026c12048e1802645749e9453595d62af416083791502291450194a100e2269c4d885350a6e23844a794eb28b2473c10e821f10863f848338b82a2bb0cc4009913528422d1457f897b22ba183499586092afe2b545ac8541157a571c66f89ad119e33c40d786c116765b845fb95b1264545761988013284225ec2a085ff0c0204dcaa7915ca26b0cc44bd80132e7220bca1050c9907a5cca198d1350c16462c4bd93e32e9216942b38053283e55144d688350fca0c4c1989689219252f29f1d1350c16462c304932b12f63874abf93e32b2e5614a5e85c315f1565e2a096e11d4656c489d868108563da2ac2cb6d0fca265c62d95d4aaff0f24ac24e979daa1ee44144e1d8026150441e8dc11c3a20a41e48d5f17ce13fc74b5551906a375a9f1d1350c16507a8c5d1350c16462c0098b6f283e55144d688350fca5a2436583271559462e89a957f00262dbc3058609265625ec2a093e32aa20e841e48b6d2b2e1f94b70842b132e26548778c5b172e52c48c595b1827e214cbcd860709e61f2c12c8263174155464bd96392b0a2db4acb87e52dc210ac4cb8c5b21de5542abfc01316de44d4305932b0c1a4f8cabf83c92b6150fea1f8dd6abab52f46bb55b1802625ecacb96e11ed21aa434095cd038e096c5d08683006d565e5b6943f0fc955fe4bd85412c7255fcac2c2ef05a24ddc8a687970f2a04f43d4557f96da1f944cb8c5b287e3da475186812aa3462c4c6543f932e316ca1f8d772d922bec3608b36a87f52f45a353e3802644d4305883d287e0e841e48b6f16da1f944d0885927c64e54907543f92f620a289ac97b0a8217fc3009099226a550ca1f85a3018a05e48a180a526fa57549bb96bb173243e2aa5c5412a9550feaa8801327a715049e9943eaacf2adc84e8ae4a0872b5c55f8aed07463c965918f2520863ccaab2cabf229e2bb2aa8d5430a8225ec30085ff026e50fcaa7c54121f251d4ab981f521dd52f635f94bc9423006c508554b8c0242548f15543a47a4bb28e5cc6300f2202c13386a2a26b15044bd85ff2132180489a87972396168c76a83cf0149365e1578d96a26b026c4bd8013226a20f4b8b8824a397004c2a0897b0bfe026c74495d8a26b026c2a0897b0bfe3a24300801323ca054c05f8b6b18c642deb3486a092f7192c4bd86090a424cac30690b7002619346ec95df15fe2d143cb82af0f9607d482d4dd98026191c5b786211bb125ee4bd90b71eba193432586470026150489a95df16b22bac8e5915d277a10ac219811b0a42550c38c81f5026a262c5cc90e2a26b42dc009897b1eba191c5b78541295245749de842b0866193432591350c961484aa1871903ea1a7c09a8093283e5af43f2831306620784158820aaa871e5c3e582af00f204d4b3497d3012554fe35f96d0aa6b1afc59b54a9a95253f2a94c6bf168153f659a94bd8d962bdaa54c6bf0dae2be24bdc01312f6472c32680130c9625ecaef86470a823a8c8ae83430856494404951cba3962bfa909caff0d822d128e5cb4520b71b0459d497b8a82484c1a193bd24a225ec2158ea3239525ee09b86470c9a192c4bd83c905a2416c600497ba16e004c7ae864716de19343258b6d0fca265c62d94a9283e25ec2908079086e1ccc15787cb0e3235dc35f8b8b156935de6bb8b4092f7109c79693e112a21b5c4bd51cba39625eaa54c7972b29522e35f808ca903192c09b815d0c0a37ec39984b0a87f004c8ae543b8566084c13487caa7c30b5c00d8231282e0d9a8d5c6bf167942de00986472356)) (q (ReplayFast.packedGroup 6 0x79e120823f084610c400982db1eba191c3cb809309024cac2f982af044a079c14d8a3f067607047ca88d7132e375c57585351641070615781e10382082a14dc3cb2b55079e1e781e70535120611f93bd02360904211809305b610c40098f5d0c8e3d0c51f8481150615fe2bf8aeb16b2343c8714a83879e079c16983108aff410c6eb8997132a316c5cb8d770d7e0fda240c0130c8e28fc16d8797048210c4326864b0c423d741e593e104620dc4afe81d103ce078479f93ed138a2d3459d8b2115aa15fc6c54471938a3eba11fc64d0c96191c3108241002608fc7578733003622dc523804925b2120c2848d05061f3ffc4cf423f8c960b6c1208541061e59a49728c890d4a399c7b485a50e3207d499591e3212a487430284b100460724325932b0a82478c84a86050962008c068801305b63d743238471047e446c94884811506559288dc797079e4322541cb6d1bae395c4cf837905e25c4a238c2db0562425406880131eba15041e589cd29020dac19d82bd051e565c240430f8a82090416d8a830be2004c323932b1eba1884238911b157a0c3c575511b855e1e5c4e2911b079e07948648f431346089412f8cc3041a024c3e587dd08e6103288dc9c5147e0cec6eb911b132e074462d8d9729860e8450f447185b62a0c99582af0be217cc3cb82410a820f2c11395d72a9e0dac3ee840d00ce1f2c238939ea367330cad1511b9bae265c4ca8b9707ee316c88d8dd98d7e35da6cbc20b13460a6a541c2db0c96191c7ae8241002615046cb8dd923c601cc068921d02a618142588023039a2a0c11f91b3157a2bac5ac8d0f064a35728d9c79718be0f3c4e290c98562563a62fd0c90ade169435f91a095071504302848b23c603442b785a505b6004c7ae83cb1bf653ac4e682bd042a0a1c1478c110676082c79f8c5f1a1e2a0a62fcdd7132e267c64f896d05e2317cb6596c10e461bda8adcb391536542c4f851118676083a1fbd11115690b6e009824107ee0b6a511c64d0c961a1c00d879b144540fe81f8aec88733c9c834801885b70b6c21c932b2786456a88dcb23157e2b5c19695989d1f0264255925e9c130cec1054439aa960b6c70484390be2456c995860d0cfe599c7f88e8f0f365eb282dd43516da2af221cce090872193432580130a82416c7578c3d25e222dcb6e82c12235416e16d8e090a82478ca6f84ad22b619fc3f080c10126067c3524e3f968e2adc8d98ae499870f3c9d1484ba5222db4425971319865b2a704c4390c9a192c16d80132f5244dc75787330032579a21cc2db0026182c8f2843916d619fcb90815d213537965758ad51c122c82425caa90f662ac221cd05b0871120655e8b592b8e50d486343f788622daa16dc24105b610c48ad42db89020b6c12080130a82456caa5860d265618243058f690cd21a0c3409767015a38fc5a28a03148a2a045a68b53157a2d64575941d0eda1c74160837f135a26bc4d88beb12ca25c44a7821d043e1bbc2458607023602fc2b985a50b922c848e7928d14be0fdc35d884b0d9222ac6f281da9c7f0b6c120915b2a96182499584811ed21a0c30685410d025d9c009860b1b824edcbcd9403023615cc2e48ee907423c94a2b89ad106a38fa792cf25157d3ba641e88289bcb4ea45754a8b89f6100c9474735a76e05ec415448185b60904009854122b610c46f2932b0c161cd42408b4d16a62d645a2871d1c9e19cc3b689af12e21bbc24586071ed204fc9914735848210c400985411b820b441e487e12e021e84b1c966889030b6c8ad82410862379499585411dd2120439a92cc8903150416d88531dd2456c12084311bca18249958ea315161202774c2db22b609042188de50c164cac4aa92cd1dd1255612085c9003e2552966c2410862595c7b44ee984820b6c8ad84311bca004c305932b0a82214c6e093b72bda3da26f2c5410c022f0409b8d968de717e409e95c90036291a16dc0132bb21bcc575915b0c8e188455e82db0c160c3e5ac8a3f21c10b6e0098b4d16a60904218864b0a82478ca6f848b05b60084258830f16b250745a28a098e3a26bc4b88f5485b71504120843123c6004c81e80d10b4a2bac3238b2116a63abc3258de514124eec410881d1c121f845a28ad505b6079496647b3863a005a379c0132bb23abc1e5915b0de6575c16c937e8de7004caec8abd1d5e0f2c5a98b4d0482456c2188541207a478ca7585a501a2425410a828f0c0a122c37982d9017a37ec5a283710eda004c3238b210c420c941888ad5002e221c444896d11e625343d986f48de71504120903d0862478c84a86050916004c75783cb29d608c410a80d10b4a2af43238b2116a62d344c5921d0806273456a8b45062e19cc3b68ee910161c6437993b3002d57b634086832cd2579e220808cabb3188470c537fa656090421896691ed1401e9bf8ae4941310c46cb8de514123222774c43129d608c411385411dd2024a187c75b200d0b6e2a0843123c6425430287dd01825c846ec8f4300e612c401182db047e0c3c14d833d04021a92aead0ed0df1565e6eb899f05e22db4108958580960462a75c84929d555667048ad497f311bc106441d883a2fe48e9554f8be64cacad58e8ca9d7478c84a95589def19b477b9672a9bb12fc32e53d395da59cc55f53cf969e19b459e5111959a567cc03509f98b6) (ReplayFast.packedGroup 6 0x82c049964b0e320a1c64282b103c211e41084287861e3eba130cd5100f20abc3e4422b9aa2545a114c7c5050e1c420f3c82105b63d740e0839b0482050421184310c9a192c32380370f1e004c0f38a3f014e08a45758b210456082c4c582332af23eba115c24105b6108c00996330f1e15046a880792c963de4a7c80930ae21f7406880bd0a6a5562114c64d04820b6c01b81410846029c7ae81c10736079c41084310c8e004c3c785410452082c0498687216608aa114c0130c8e090416d80370c9a05042118a3f038210c4b19878f0a82354403c964b1ef253e404985710fba034405e853523421afc83a41e7ac661f14157964b00f2024c053820a838309040a084310c9a192c00982db006e3d749cc97a929165e0a0a0c64d0c96004c16d80370f1e05040e0860d2656288cb3385f11aa2591cac687131d5e01a496c80ab04b2083483b41c18282004c326864b0a82079c0e082db0282191c00980370a82369451f837b04c215d20e0c1410026193432585410382079e75788b7229e4bc20e0c82105b63d740a0839b0c9a191c12080372c661e3c0098541038228fc0f38d5100f2592c11494f904da19fc0e58575219209860688c5f1bc9079e326803705b60904b1981c11042079a115c33b147e0e6c1da8997133e316c64f82f1109603440b185fd0e2e540414787191b2e3ddc80d420b826a422a0f3c03702821934325864700260b6c3c7854106f615d406894df01c212b40498233216655e462f8fae838315043e282af2c96278403c809301c215d20a0c64d0c96191c310801304820b6c01b8f5d27325ea489b84390e661ea496c8a4700920c7c3f28483133e14247ff4037848200dc21684230862079c16d80130a8205040e094ef0f2e1e542ff860726061834a6284710e025214bb3820b274e078c18841c18282090401b842d0862004c16d8f5d03ce15040e0860d041625dc41583a1290a15f20e0c03702820b6c7ae82410862004c0f385410bfe1804744811b25a228fca7983a10382011c112c225076907067928b588283090401b84230862079c16d8f5d002615040a094ef0f2e1e542ff860710a64cac2b3813d2afe1bcc5084141848200dc218801305b63d740f393770282324c51f822b26ee004c19d82411e864cac211843105b63d742a096392b6a17e40e08e8d0a3a141c237943b08e1070619d8093038211c20a0c1e726ee090401b843100260b6c7ae85410bfe180474492d1147e42540a0822b874208ac7af8abc8457375c4cb899518b62e5cc048dd9296105062a0957328ea08ac16b82db04820d9c13582631ef215c201bc0370282079c12082db0a820a6c306932b0c1215fc0fa90ef1ed21aa434082612ece1c043ca851d0f951c068728dac8aff0a6c99582430c12183401b814103ce0b6c7ae87a70482004c2a0820b0afe20ac3ca8dad0e02172453b470188e207b451f8701140629145a68abd15d62cec5ac8b212b8e5284b0d8325134e23c44fc8a571dee2302380c3b5132e316ca6194f48aff00dc14d820b0c1218340a0801305b63d740f382410a820e841e8857d9b5a4b4451f8225047e0ed63f2968904bf3414969423f957a2bac5ac94a123623e92112c9971342316c42c94c321ed082e16d8f5d0026079c2ec9291192628fc2bf8225047e362c058814b02d604a45228a81169a2af45758b3b16b22c8456a8c910cda18ac1da80710afa3a6a0e2ca8b0c0d011eae38e1c806f079c023801305b609042a096e12a961aa4644932b0c12071c0e286812b6200da023c14103ce004c16d8f5d05361834995957f192628fc10580470f2a1c0474640478026090416d81e705364cacabf820b192605047ae8f43008d082e16d8f5d048215044aa8d84808f28fc19d932b0c1a15047468471273e1474159943b0f9611d42bd826904be141c10585f92ba659dc0234f95847619c27afcb59164252bc56a4d8590a604fc6c286068de70074aef801b251e56dc3794f43879a20aa746c01d1421361628e97408283004c16d8f5d03ce150404d8797053618349958d8512ee0504010928f0236324c51f857f03ea1aa40d781c71e7e406c7af9544992709042e48ef28283361414d86090c1a025c04d81e70a82497c258840b291e004c16d87970536025c0f385411b0a497c3068141151625dc7ae8105183e28fc6c58abd15d62d646878ad5286a0e8c6494d8b9bae265c4ca8c5b172e530c81f4d8585b6079c3cb8481879620aa14dd54b03cf004c12082db03ce192c3268019053612046c2801f00423a3421886470c423d7411f4d85848210c4bef448183ce090414d93bd08623612187cdd7245a427c4cb429b8026191c0f38481147e0b6c325864d00321e5c010801f0c423d7414d860d26563a340fa82af0d521f2c0e385091b160c3c809429b85b609043cb8021003e150414d91e301c2537c0fa84b10d5201dc28f93730391362e55e8aeb1faa2d62240c2db0c9619340f380190902007c0108e8d0c8e18847ae80132fbe08fa240c64b03ce193400c829b090114d61e791b28903004c32381e7147e0b6c7ae91e301a25f7c112429b80420b6c7ae813f24a20b641e583691e5a12c211fce1915d62d645908ad52196530a112d1a11bca375c1998997133e316c17896c12d965b0cb8941e78c9a192c1208013047e10c40f395951d5d))) (q (q (ReplayFast.packedGroup 6 0x14ac33987011312104453549c795da2b5c18f91dd132a2e5c6c84999a0f20d223afc03709022664009803709021bcc2bc8b6312aa1d7c295945d0d8a2ba45a586732a462aea3afc75f13331e6c6e0495596e21e5c4bb8438924300dc3798579002612045b18b6b0f2e25dc48ed28923561afc5718acd06f20c7c1d18c968bf317e429a88a78d7e212ea3c87e48de700dc1e586ed0de51c065ba899f129e265c62d8c27063e38648e2862b0c5e0b2c1648b8310861fdc73290450716247229ac5350e011bce00984812f521bcc2bc8b630ebe1b145aa8d6715751d7e3978733935a20d46f3472f96865bd45a347019aee2d1a379c0370796004c5b886ed8f2e20aa326cbf7038e01e22fdc62f239917e64cb899518b6530c9e796ea890300dc2fe85fb0af2004c01b848112b62dac32585f915d2379c00996fd1329192e04b809b0f3619fc3a38f1b29ce53e49c49519285a501a2fcc0130af217ec240895b0d8a3f3457241dd932a2e5c4cb831f07460b1c5d482f7123203dc33c867b1086229c36f81dc8903026c01b97a90796192c5a28b5316d6120414988492cd21b1c3648aff0bf22a8a325c3cb2f52026c01b8b6b09020a4c4248647acd2191c7f086c50d9a17e4550464796861b7436f8af90bf22a722fdc0370bf617f63cb8bd28bf7004c78c45f9a2fa5ed21a4c37507be09141a4457f8a9a100c92f4037802600cc326864b006e1ccc3239387002651443108eaf0afe30f42fc87a92e524bc22fcc01328a202342d3801b003201240218b75132e26544cf8c2719aa253c6c485a90cba103c775976a8aff00dc325864d011a3abc00994510afe0bbc3d492f1289222da2bfc0130c961934a288647270e169c00d8733003224e44768621244e1b1401288b706321f944ca8cd5218a111c222801328a2169c91388b706321f944ca8b97057e4f2483796e32a7d09063628ae4806f004c3108647006e5ea4120457dad560a145644535850a2b3a115ca2114ba2b945618b75132e267c1158c27129e111c2218d89239e197442794dd124110e65898add158e0de4a86831f138e2dd21dacc6b15ad0d3e5a68b5916222c845b18b53285e1c7472786c7135a26bc66b8971218a3d5435e844717f50a1e0098b70806f004c0198036848338644ad40378c8e004c01b824112b5098644887d70a6e364c10f834e847b265c4ca8c5b0bea08f45738ab91c8a2d3a11ec6732a8a4f4a023c995132e2adc57282c12ce608f43349506806f191c01b801316c609bc310804704c22d345a28b1116b219cc55e8b4516422a045018cdf135a26c466b972d129e0a1c8624261802600dc023864716c60984187cb231ace2ac216dc6bf16310a6e58586bf1611098600980370c8e2d8c326864b0c42098414d901323ba0c4c5b6875f26dd0a6e00986210c8e2d8c4cc4287858a0b0c8e78a5e84c33d8c557424196c618844cc8b631bad011e1e58047266d08ae4cb899518b6335486296aa806f004c0198037168a191c009895b16222c8455e862124fe601456a80eb05a214d201bc647002618845b5822b161e4fdc58f8b4b15762d0c7998673132e265466a967322322ba407583cb006e26241e582bf15a60b4412087e08457191c9a3801304562dc45b986c52fb22b92115c0130c42191c833845f16d62d8c1e5803716e22dcc3628a7516363ccc2958997132a267c6138cd5129e4464752822a848359a4c088310845703ac862852b220609bc751822b08960fa482580930ab604fc16c8b808457241c8e7884e841759cc4ca41e186e233c20e0d5c1161d0506404910b1009011e5d685f317b500de3ef85fb17c250b2009c1c126560b6c01b878f0c1a35443979647008e050400982411eba15040f0820b0122098411585c901fe1672130c82b047f0e8411f422b90560e841e88a3f143e55ec6eb420b806e004c12082db0282011c0e081e11eba1e3c995860d1aa2082c39796470a82577c00c913b0139082e28e84ab21cd027645b96a9013a4e1a0f0d32b05b61e3c3068d510e5e3d740098f2728e641a411787dd00d24b64389882b0bf21bb41b682b32b9a08320e0c541006e2e44023814105b61e3c9f188b72286303c1db801b0092307c9c38f5d187a004caef860102363ccc4cb88e303824bc49878cc88383150401b8b910026011c0a082db0f1e4f8caef8f5d187a22dc1938389181e0edc00d806f2286012460f93871e66265c64f82e5035e010c034936b2afe20ac88886ec808f0504009824105b600dcb19878f1eba150404b97a912ee011c306932b1aa208acb23958d055e592c3ee85f90f96024c41583a1038217242cd859d08d657a20e0c23f021628fc6eb80cf132e267c0688c9f05e2212a023c0372f52025c2a081410c02500c1208047038217242b840478a820504300811b006e0b6c3c789772f523d740098aeb16b22b541d18046838309040f0801305b63d742a081410c0200dc1db878f12ee5ea40e041e78d7e2b8a0e0c431012e500c08d96330a8215c451f8dd70382265409a8b9701260fdcb2587190d7e44d20f0c0372f52025c2a081412d7107066a88079055e3de20a0c03705b605040e0932b0be256320a0c2410282108c21880130c9a192ca7d8eae83830b6c01b878f048258cc00981e704c236947ae81c10736050421184310c9a191c51f80a70676) (ReplayFast.packedGroup 6 0x11c58f91c117aa4a62105cb4b23822f541e89409274200644c2404781061b7c009803704162f540238ae915765bf47db40478dbe020c01b820b17aa011c009822b050e2d8c1e48abb1e66265c61386cd1fc22694550420b808e19cc009803704560a1c2958a47114e31448e083d125e2082c79948a7914e4d12523d3770792288e8e087a0850f2c3c8e08bd507a25142023c03700262c2c5a182870a5620bc62880471e651b7e9a386df0d8a2b9455b80132f251b7e9a3801301062d8c36286de8d671f8435986068dbf1e9c115803726ee1e841e4801316165a248ee8997184e1b7a502c25b04751b7e0098b0b0f4e1b7436f8b6b15f2291c54e4273a25a5cd2041c08304e62b52359c13f2cad09ce55e8013168a2c8493f8b1084c31e847a195de810708ac01b808304c22d2c5a08273144654d2130c083045600dc1308b1f163609cc51182da84c3020c0098b6304c21acc5028acf0ce62db453b4a0584c2281418f867314ef4a448e24a2397aa20bca8387db238239fc4124a058a562d0c417831f008e4772376c673058e0c7c8e246b381061acc1398ad28d670c7c04182870ce6004c5b1826123ba265c4ca8c27172e335437986cd0d9609cc57e8aa10dda269435983a105f7076407a82fa8d670a1c36586cd23ba265466a81dd0a5617ec4cb8c2718de2e5c4ce896714fa2bf45508875134a0e844e386b31b01271e35d82f5088a29aa4d2cb6b045600dc52393448ddb14ac3578d80850f09cc5a14261802617644f38a2916164fd45878ac7063e2abc3f282bf132e26544d08c9f11c62e5c42c827315ba0e8c7c58c672ce60dcc8ff92012cbe07641558261118109ce41789a48107020c9af41dd888e1bb2041c01316c617641399347212614ac36289f714722b94567954d058e0c7c8e291dd0cf219ec4cb89951342077461388e3172e2164041821d226646ec1a880f71f9204a2139d34716da00dc0098b630fca26545cb89c7050e33543798997184e31bc295868b134221644b68c9f0f4e08ac2ec86c50dba1b7c5b98acf15f22a748de85fb057e281426e8a23148e0e84910920114ee09cc13c83711b1a103c5fd86f50e32202c35481c7175929de3f2899f129e5f6a523c82b09fe27445d68d8d2b86103cb8049d19782180cb2b89d0944700dc3b5882b074234b2502c7a11e8602324e8d645026e318a143c7a7050d271e3d38b6a914f0f44a0493a1286d1bce020803d140a28b2376c62b21891206acf8acc86930f34a0b90528457004c019822b006e12041e7834904562d6401b84810796192e5758c6b13662164323d22515a9120641486f3105508ae1a4848115d600dc1158b210a8e004c58880970136191c4bb83cf0f3629fc96f925f138e100c60f80eb157a0b041b992332219191e1a484810bfb2bac56a83a300262c442bfcf8f15790d3e010834e890300dc1a4822b079620ac1468293168a5ea459085470136214c2fe8b5316d61b245518ea3131612041ca875d2e610d2611580370026191c32583490f3625dc2bf857d1daa5e3437685bb05351bb61a4857f0f36004c11586470c9600dc4bb857d1daa5e3494488a7132e316c01b86470c960d243cd897725121bb463591aa8ddb00dc3cd897703ce4a222becb630af915fe01b83490f36192c6e043498026192c323822b013600dc376875f1bae0d2432380370f2e004c115864b0dda3b54145809b0ebe25dc1d089d1132e316c14a8995172e31ac2a3809701362b5c80d82c7063e0bdc0758c1f0b3a15fc22b8475067608424e8c99f129e265c62d8aed0fe61c646f187ca8aab279c5328b1315ba2c34563837916ea0b1c18f8997132a587c72b88e3172e1ca4395834d0aaa0bda4e3c09b131e2a0c04949218d9a2a82376cb6326921e5c4bb857c8c97191c01b85fd0692192c5b543498c8e025c04d803700261bb42a3834912ee0f3c53f92df24be122c7448921161e2d2c4e38857064e2aea4e3cb430ce60f3c04d809712ee29fc96f876b132e25b43778719216e2daa490c09b006e191c376875f138e24849af49c78d8a5a243f249218136025c01b86470dda151c1a483cf12ee29fc96f925f1d12122c3b589970d8a25b464f8ae513a22cd4b3486a5203a2ada1a4c0370136191c376875f0a8e09bc04b801312422c3c52089ff16862ba45a58ad32a1e19cc163831f16ea1b344cb89951342238c48c8b9710b25a7417b81d701d640cc60f88c10afe4a3c08d834912ab0aac1f24921806e026c32386ed0ebe24845ba93009243191c37680370d8a2b94aa68995172e265c4718547012e026c56782c7063e0bdc0758c1f0afe4a3c08d95668aff00842bf475f8a8e004c2d295a1295a1674228898e8ddb08ac9a44647806e0f2c3768647079600dc77446f38f2e20f2323c0370bfa5ea404d8647006e08ac2fe934b006e17f4bd4822b1636026c323c54710a6191c5b54481975a57921a7c4510ef108ae1378037002617642bc848104562d144ad97a907961bb45ac8b4d150229142bc8b53069e50bc727871d0c5618bc4d7884f12e2244c8e98f54845715e4009848116c600dc379892112aa1d7c3cb8977138e08ac50fd2c51bad284639f867f179908ae3cb897725121e9c2bc826f13be288452e8ac304562dd4315862f132e21d46138d89081e28441bd8ae694232dd44cb8c271b12)) (q (ReplayFast.packedGroup 6 0x151c28184fb2ef23b52397c285006e2f545b546edacd61de22fccc87158d0d261e885f8850b0a1401b822b008e151c2aa834920d217e41d0817f0b3a16946eb89971342316c42c954521ed0d2614280370456011c2a3855506921cbca43817f25aa307c2ce8bad08ae11b49e186ec8e5f00dc1158047050a0d242a3855500263b5441484390dda19fc82691830d423b4c212842f033e4e9cb86913b20fe184407f97be8ddb00dc1ce82848dbf543429a462faa9a4fea21cc6fd217d0a1601b822b008e151c2aa857d1daa20a43d087b9050a040c60f859d087217ec228846d251e4e9c354813b2e9a0c4221cc047006e08ac2a38555050a040c60f859d0026175c228928f027601249ce89c4850b011c01b822b0a8e15542be8ed510521e843df843900261d7c1429305188a166ca7780eb0bae0ccc6eb8483133e012c1788116850b00dc023822b0a8e15542be828510523b543d084390ebe1ee448e862f08a2263c947859d027611b402486a91bae070c4cb97fb203518be48e85fb9aae272c35045d395d21b7456d457d8a8e05fc0bd81c5183d155600c97b88693151c8ed874f045e0e545d08b9f06923b8c89d4439808e151c11580370026214c1a482852f720ed609e8e7100464a3a1a4c3cd282e007489d4285808e08ac01b828194463b52023c0130502011c4ad409d984e327c5318556808f0a04023801316c600dc1a4809d0f3212ac13f8825050a20f417983210fb6153c2e98f2b0e320ed421c87e5132e316ca7a8da303cd10e61899216876b5a2471f432189561e640098e8f1722181c92481351aa24baa142c09d008e0a04a23827e813b00dc1158047050a0d2414085f928120f4404e4285808e1554009834905022d8c2be80132512176421c867f050a2bb456b83210769155601b822b008e15541a485f907a256522fcc82b23fa20a22aac01306920a042ec8b630afa4a2421c81e7076a0c7c38043b58a561f944cb89951342309c62d88e3172e335442c8c6f076a1bcc0ee85fb058e0e8c5d4963123760bdc0ec81d7170603dc648899920a914d67d28aae86930d2402380372d6a4d22220c1af24a50d2602380372d6a0a040098b63069214d433f8747209a460c80a86a1035e109422086c50d9a00940e18aa088832b94b448ab72c2a1f921a4c047006e5ad40098b630a6a19fc3a386a116da103c3f28997184e36345b84281808e08ac01b801305020c3ca5e879909562fcca1894330c0e492409b813f00f20d244c5430f861e577c27383cd0bf23d0a140c047045600dc0098555050e0a04aed879909562fcca1894330c0e492409b813f00f2264c1a4c685176d0a1e17783c904fe2a1c3d442818aaa011c01b82810f3212ac6e08bf32862581c30387dd027e5e5a140c281079a004c2aa822b008e2d8c913808d050e1b141a44287879a30f400996a516ea265c6138d89081e0c7c1d089a110b246ec4ca8b970032006c00e8939007223b4143837b2f050a062aa80372c72011c543822b050209fc415801d00361e3c220430f8f320c3c41245f9827a558c2fc80910e1221222aac037008e155429a92f90cfe207c2fcc88d17b9155601b80470a6a20ac33f874726121c44b20909a8a6b00dc023839dad6a2daa187c4ab17e650c4a1991db0ffa0bee117871284e31b3454b40838cd22462023c047045600dc009808312b60bec56a937707920b44414883d0f2a09c4aef42fb8026020c5888047168a2d343398b59157a337c15f972d135908f666f8abc8107011c04182fb047a1cccb55423d85f6379c17d852b0106011c11e42fb808e020c0098b631626287c56e408381060bbc0098047045600dc9bb83c905a220a441e87950f5209c609e8e9105f5020e009804716c61764041857d25120c3c1388ad1261a2b9a138c57d16c60e742fc9289061e09c450f8ac284e32dd41388997210228821cecadd2a1a1552187cb1315da2d3c3768ad68107004c5b1804701060c3a17dc13d079a0da2041c01316c6011c0418ad71ace2aa2142ccfb132e375a041c01316c6011c04186df073a004c31785d9063e47744cb899519aa1bcc17d82711ede2ae2138c31f23ba267c4a796590a56265466a85fb132e309c6c48c6f1342216462d87f71cca1fcc1c587291c3201945d1862b12262e0c8e983ab050a09c43348cfa85f70c7c8ee8995172e00dc5a78b470a6a1e041d082fb150a19cc18f91dd132a335429585fb0e5d1e063ca882a8e5f47744cb8c2718de265466a852b238a482c1648a5f1b0114d61158037002630f4738813d079a0b5c341836f06d25e840ce816117ed0e7629a839d0e031afc566439d8a6a304418f91dd132e26744ca8c2718b6259c5cb8cd518de1bcc39786cb0d7e2cdc53887f70e0239943f9838b07391cbe8d585348dbf004c58980131ace2aba317cb0f14fa29044ff8b1f16962b4c5a18b550ce62dd418f8e19238a265c4ce89950c5618bc16582c9184e316c4b38b970fee39943f9838b20aa0e76394886903b20eac3c089c6850f316c613852b1f6245d420a886914d62ef2138c9a110b2265c4b686f904e20f92142c31f041709dc1f240838026011c5b187a70d8a2b3c142872e808f08ac01b80130106011c5a2895b073a4ddc168826116a613fc36486c716d62a8c57f86b313a21f6c8be4047810608ac01b86df0416) (q (ReplayFast.packedGroup 6 0x2f86869860b21552f762e5853f224e2ffa5e9c5cb0a7e2f4c5edc0990302272c9b14bd3a5fa04142b880210c2610da5e6c8331c052ede29f8573273e02f40108bff2a62167a5d4c0f50b6645ea5c8c0dd0ab52e06a138b3e951720e47014a778b9e10c459f87e910664372531c2d91b8d294e2b9853f0809291e0d782ec944724d458a803322ca2cca50fcd19054603645d14a0987d611224e8cab5164e271e2968e48934b19ec48c4999871247d24c9ce850b6623543d9498f830219524c5c07918c63b224c3c7dd0fbe1032489cb2319f22cc2210c421003a113c489498585b62c6a32ac6550026196a4bbc4d90c312476296852b162d244e28c8482914f2cb48bd8b1e911b2d1c59e86bf16b11efe14f83a521f51e062a18545130d1de65998f8d0ebf14cc6e9464b8a66192a399c52d16651cbe019833715b20c4c5998b150a5a1fa437acac1057e2c545268a0b125645942de8b5d293e30b44978c27106618a4620885912962d5c4ee89691afe5f6a376cd170fdd1ace56c8aef158215e41b983a30c3d192e2bc8f8d1ba5187e56098031bda23cc79845fd8aa600ca2fdc38905523eec1ef457f9bda47ca2becaeb1aba2af2253c81d103e061224ec59b0b3e193c32880c7008a450c3cd8a5288ab182c3138ae088735bdc9c443b5acda2d221cec62100262dac1ce8b4d16b62d6499889bb137227044718859119e004c5ad959315aa291450185d910764eec97c8fa716222bac1b89291157a3b141a594351fa20b9c172911d016204a40c78cb71f910e765b5862100260e745ab8b4316aa2b4c998831f137620d45ba8fe10b4a434442b8b0e873b2daca0f862100261b145678b4926620c7c4dd8835002620ec9dd885716150d264dd831f1e3d0c3e58a9759167d0c1600e975c85e71e6c4bb427f8d9a2a7a139cd1f155509860e38bf684571ca4395886883ef0f24414413b803a006400d8984808f0de455540378f2e5b1a009c0130066011c01b8273027609840fb85470026026413f8799095631945c88e8f026a492430f96e925d507de09d81f704e608ac01b95df069207dc1398b5904c2192a09dc1f704e60984023803702764c1c11f8ed4850f2824727413b83ee2d340098b11008e151c11580372bbe15f476a876b050e2b542de8103183e16745a287a10f4e3a5c1798b3b0bf61144236928f274e1aa409d974d24090bce009827303ee2d641308aeb18d626c44a789af12e20de40b28a81148a011c2a380370d824cd45f7821d091617fc3039249026201e433384b709be3b92143c1f704e62d641308aeb050b4ac4635427383ee09840098047006e1fc413996b516a60a14255930508a65a543698afe850b09cc13081f7008e151c11580370026577c2fe810307a2307c2ce8ed5105210e41ce867f230611b4350427383ee098457580131622011c01b8273260e3b541d0857e8503238c84e427383ee011c11580372bbe15f4140426183ee011c115803704c20f249bb882904e6212401b822b04c2011c0fb8273050e0a12139c30f04e61acc523426183ee08ac01b8261076a0c1417994bc860b0ed41308047060a0a143ca84a71da90c1613080470a8e00dc6e08455013213fc281830488ab00dc6e0822b0f410ed613081f7008e08ac00983b5297a1e642558c6504fe5db45f98137027e0d8c3df898a876b07dc59d8261008e151c01b828501320ed45a286c115fe0d3c3bc801f0e5d0ed659d845324250a160fb80470a8e08ac01b8013076a577a130c1f715aa004c5888047045600dc139828504c21ccc60f80eb08aa13fc76a83a1157a31c446a8e3288ab151c3998099060b181c09f877884c300dc11581f704e60c3c1304273905e09ca142c30f169a2cec2a38b530e360a1460f86ed01d6004c5888547079a2f2409e912d0ed6181c300848b10022af41b58e33042a221c4b686f4850b2d4c18782610da6114c57f4225827a4a3a0fbc0470a8e00dc142849d0ebe4c1c76a87811b8208940fb8c1f271a0c12190c7550f9507de01b93070a8e0264115801308a613ec22a84f524be17fc303930329124924693813503ea1f2c35482b5040207dc18642258ebe00dc0238285260e3b543c0849d0a8e370419083a1111a166c2d28224911b4c1c76a85471b820c8404c84fb2fbe497a429d67f15ad1e0601b8047050a1e043afc285008e00dc3af93770f2a1ace3598b6a8ebf127414280370ebe214c179c79905e63702429c047006e1d7c24e8285094e3b5441488498f2a20f2253c547006e5de475184a70e5d1d7e24e8285008e004c3af87990956319413f976d17e604dc09f8363012a1efe6a88b9e8ebf011c2a3875f183e0a1404c966b02091d7e009849d050a011c22995a1287d1cbe1158037002602545e092490476605c5d0449d850a011c2a380370e5e1d7c3599307104a1274255867f2181127601b8047050a1cbc3af86b30a8e2e6404c822b0f7e342c9cb849d094e59323dfc037008e0a14397854717aa004c22984fb08aa17fcb1d8d208d67151c9bb82d109fe1aca3afc72f050a011c01b878127e61d7a3c0d307288e3b523afc72f050a011c01b8bd50132151c115801325f23a8c3998c1f0b3603ac2d28779014a149c5e086071da61b8c400848b0cd20e845d08dd7042a265c4ca899f12da2e5c17885f92b363784b3f95d48e67) (ReplayFast.packedGroup 6 0x2e4247c0331b8d02e677480b91bca14fc56b831d16ba0ebc5428a07157e21f43f482bf067e20e43d387ef067207b45a3848f1bda602c63881d703b203ac5ff86210a4a2d3c5af87cf2b4a19cc6238385070e27044b6885907ca0aac46088c3116226dc5d145258a7e0dec5bc8bdc891f2d1c55f8ad7075e23cc4dd8f3124ae47641b88b31169e2a1c5d040b9968e2cf43358ad7157e0c545ae83af1bca14fc43e833f1dd607440eb81d901723bdc5a787cf2cd647641b8939f1382149c1fd88590a4a263422b83e505ae11bc14e87e10342083205cc2bf062a2d741d78a851492281c5988e0f24ae311c48c8bef1e72245c05c8fad01e20e141c3889510ea21a4093848f0bd13bde29f90b115ae2afc15f8315075e2a1c5d083711e5a4ca41f088f3119e37b41738c7101a203ac2b993c10b3e2f74237807904c60832543c3d70c922a1a5d0c53f0a4e14948588c3d046a2e849cf8ee1020a2f72292c50108a61492775cad7157e0c546f2887d0a7e2d741d7980b1bda23cc4dd8f3124ae47641b88b31169e42c405e852708a226345d0963d046a0f5c1ed45278b36167c3248645014a450c2938dfa9dd33794772c5cb1d293b562b984d51d6121f656b8abf057e21f26f2cb230b663792769c31f10ad3b2e5568ec5002620b457a8b011d934594660ccc119bd3b165818aad0aa600cc57a8ec38a5a3abe3138e4892ef3b0c4bb4ea5965a1b245944e97a6223dfa2d6cad9164a2c5457785ad2f393a4699985708eff124c3bf86ee9d1f29b40098a889d1b00340589681224213a424c4e7f8c5a188c56c8013159539de29f8eb10ae610cc30e4c1f8b96151c917857117ba307c97e86491ce539c65678ad90ee6391631388109bc72b6457782c71bc538fe2d994a49c3b01cc30e4dad95ee2c9c56685c51b59383e5ae862716613796a538ad69bc7361456c8b5d164a2bbc79f98269bc3308492b4dd9958e2c5456e9351160d371e56b8b1316ba2cc46e0c5bd1b5b189c6cbcc7324ad364e82880131239362e1b6836702f6374267dc3a106ce361248eccfb123a2c126c2d04f2b8a53b26c0cf7315ad35de7ab8b5c9abb2c9c5988723165535566cc8b169a170ebc5654cfb923a3b2a664d5c51f15329e04d82b49927415c08c4c85902626ec4df8935129e157c6588b06983f2f744e5809925f9231e15f88c697ef4534712836897df33741d78be1b03226ea506ca77057e4c52401c8030c422ffc0758a0d2a8929de3138aca941b26b453b89b290fb2d7456b8abf15da03fc7e340bd8b9614fc05e85710ae6135421b802107f6283408281810b3502f62e5853f10fa18849b18bff017a4e7c07183fb00ea10da43ec5cb0fde0c4c0638bef10fa232c6108bf716ba2b5c55f83af17c20f825fbc87d119e26b4468894f05e2172c3f7831301a2307c58185c517ed307e06885cb0fde0c4c66f8c1e90fb031c2e587ef0626380c0688bef1356307c41c87a700a607b42bc887d07122b5c15f83af05d20f940d7829d041a07448cf8ded13762f8243ec0a105ce0bb415f957d058a06f450e8ac50b8a3cc452b83b30762230443e887101f635548478112983f2ab455485c519ba26ec4df8889129e2fde08c84670cc92fbe06888f311de233c61089ab17de33745544bef91e2316c5f782bf2ca52fbe06888f3119e26ac4778c2105ce2f861c48cdd15ad26ae5608ad922022d7207fc8ef184223cc6f68f511f8a4c52063c5cb0fde0cdc1898e03105a2f3406389ab086210ac5ee80ff1d622f6e5ed92fc81ff0294075853f1d6a20043fe81c721de1a8c8268f610fba03fc62f8dfb30292f4ea608c871376270453bcded10b22fda4d5ce03245e3ad43fe95f4818f172c3f783370626380c4168bcd0a7e031c91785732b5a4e7c3098eb501a2425400f8021017a0304a748bff0fc24b8c31086892cc6307a463c373118e2512063c5cb0fde0cdc5e98e03105a0c4c5e68423085a031c6058bff08a618844d5865907ae05f453b8a6318be51f47a88bef137e04347de4a7797a6302c229882d17fe26ac32c80970f4605f41eb842d25c6108c2e5853f17c2034453b8a63a67e298c1b44a7797fe18845e98bef14ed2f862b8948d0ffa1c3a4d5c62117a610b441685cb0a7e434c5f0864901a242541a189ab183f4a445f78ac115de413c1b988c71f492fbea7f89c110b24a2c317924729fe26ec467929117dd2fde9488c1e935726ac99f8ca72c4d031e2e587ef066e031c869860b10f2060497e40c78b961fbc19b8bd308460c4c7018bcd0a7e32149b1846f018e01cc30a8eb11c1e4874a8292fd012e0adc9b88bf698bf4a4435894c118be321e73694ed10252fde30a880b0fc21a1c76140c797a610b4642936325c658640528423105a01e45fb8e0f01fe031c00c8c93100237ec1ea4bf7814a03ac41685cb0a7e3d84071857110021ff4a728bf30d6253045fb8ded1376321c9984c93ac3203ac416853f003e383c07f80c700321ff48a687e10d621a247c4876b17ee37b44dd9603190f39b422a4bf7a5222fdc98a92f4990b03ac41685cb0a7e18840c092fd020a19642b8809b10020f6c73b92910d6253fc62fc9bb138237b442c8c1fa62a303e5548fc715851ac65608ad915de413c6c786b11f492f4e2e58bb717a62f725fbd317157631c45694bf385ae5b7a5f7c325203d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4e2d9875e871f2d2458d8b0b068e2b3a182cb43195e2be20eac56f0ae2135c3ce408d9f06301a041c94b1292245c61091e080df40c464787ba80d3171433340498e560e3c3fa40398e521fca00ec0190119006ea6e855680330064b1680430d9a577a00cc08d116e01a40ea87cf2722007400d801900de010caef89b70fca268442c8997193e4804471801314de07b401c80490a660c143d489432e120dcc84e891905ce02c441f40498086577c00d801d0032020c4c8804922864e1c9998c0b2bb25772182c995172e22dc02195df00d248840eb81d92cfe33543e79391003a006c00c801314de24e44768bbf01ee297c9da41d5808622c4aef409d84ca0ada041c0432bbe38643e793910086577c00e801b0032020c3d48943116e01bc84b40838036007400c87cf2722004c537852d0086577c03489b7127223b418f8c370fca265c4ca8c27172e155c0418943195a0b1c7c5816f015e24641f7808d0c4a2e1a041c0432bbe26dc18f87e51342216403483e1067e010caef89b7063e1f944d08859060a26dc3e79391002629bc29680432bbe0c7c61b814f0fca265c4ca8b97010601a400e801b003224e44768039013a18940ea430580d209341f241d58a5a309c2ab8917208a12ec2f591e9016205ac44a8c91108e2e0c53581d505e9027618f8c37029e1f944cb8c270aae26545cb893911da00e41c9886500de48848238919032e0fbc42040838f9e4e440098a6f0a5a010caef89b7003a006c00c893911da00e449f8997184e316c48b92030aae3994b538c6b0fe61fdc3d48255098621944348891121647a41f684e914d61264374891880d3010caef89b700d230b461e40698c6a4e1c02195df0036007400c806913224cccaec855480d3010caef87cf272201a43d4831f074226dc45b87e5134221644cf894f132e327c00e801b003201bc476803913ba020c1ee86610cce188429291c10609020e3e79391002629bc29680432bbe01a43d4831f074226dc45b87e5132e309c2ab840f0ab2327c00e801b003201bc49c803905ca02740d796d10d6e263404186a6931b318c3ae8747072e3bc235bc7dd0d4901a602183a10f9e4e44aef9143003a006c0348019128641bc45b831100de0dcc6ad4635916e1f3c9c8801b003a00644c689430f520eac1d6808d0f9e4e443d4801d0036006403780432bbe0c9c0098a6f0a6626dc49c88ed00721f944cb899512322e5c66a86750cee18d45c1884301ee1ada4c6c7cf2722007400d801900de010caef8d1d131a0e848a180692e0a0dcc1888d5b80da4f1a68ec0432bbe26dc616c93f132e316c66f88b68f9f010caef89b7127e1f3c4cf894f136e19823e7c01d00360064310862d0c4e1f3a543cb93101521be2968c2c874f204c7ee8d5a8503048c1d3863901e60a0443749fd85824d3a21ac9fd0c6e3efa09dc5330c6e39a2021ca872ed604ec00d801d003201240218c071a3a004c537801b003a0064543976b0b9e264421a93870c4614cc72488b69a3b006c00c801d027600949c8808d0ee610d49c88a872ed64e1c3168811137624d468e4d3b8a82182c8c593689a3b22dc09d801b003a00640248043180e173c4c8803322ca29ba641c6211e9d2f1e4a6893522c910d621a85cd2ed62a1e00d801d003204ec6d744358036007400c80490276010c6038f468277007400d801902762a1c5e3413b82765dac21a9227270e320c9ae8c472721320e21a9227270e006c00e8019136e264429583472722004c4a88a6e978f04ecbb5801b003a006402491430b9a00cc2d08e610cb10d1e07a9169068d04ee00d801d003204ec5439387178e4e4421a9227188f18b471f4bc7802629bc00c801b003a04ec54393870a6610d491389b712a3188c6e941e1857e459a09dc01d0036006409d978f12a104ee22f88b70036007400c8991006629bc2968435244e02344db8bc7131a20cc3a8813b057e1f64bc38c41081e1aa40d781e1100d04ee3a8801d0cd219cc350813b1a4e49125e3c01b003a00644c8803314de14b421a9227011a26dc1c48bc70cd219cc5fa813b035e0dec678840f23252f1e21a97c5244d2e864d38cde886b006400d801d086a2a1c9c388b7136e19545d08ce5002601bc9ae813b14de0234bb586730a66188c69d4ba18032006c00e8435150e4e1c8a18069116e0c944db939117420cdc3168bc7131a01b418883a119052a1e2e58a86978f0bbc1958943246a0c441d0887f1fba4e5221ac8b7003a006c00c8991086a20cc8ab8c3c886b006c00e801913222f1c5d08337188e4e1c0198c4d0036007400c962d00925dac36d96d1086a1964ae84c478036007400c8991178e22dc9c8801b003a00644c8803314de18dc8ce4bc7916e0c944db801d00360064009883126de01bc537894314b60dcc4c682ff23ee4e1a5d0c01d003600649ac82d11a392a1e29f8f60936f169400d801d00320124021808d150e577c35f86cb136d2a1e04685a50036007400c804900862a1c01286c7180e5daa543c5a50036007400c80490086450c2e2976b150e2f1c60585b3270d2a1e2e2976b0b4a006c00e80190092010c24291430862398401989910cb2169c2d09386936f5b44bb58485086216ec4c8493f8fca22c619388b690fb1d446d347cfa70e24fc2a3913a8a4f4cfc84d45259ae625a492683e68173) (ReplayFast.packedGroup 6 0x1de4ad690d3085a108c068909513260e845314779964a16cc3bc49e99582154c4f483370e5e2b642e68b2501ea28ccc0249e98aa600cc7028f8d13d128ce0c38f8c93d3154c01985531ec127563f3872e8d3720b43138b1481b71a6c48f80331432275c52a8ab315762ad4560852d13aa2afc9a689ad136226cc49a894f10b21eec55685cd1c0a334c18985bd155215647d88dfd01b61894314866712d239047bd838b07cd27564168c4d25291a6e48f85e50d362b04416933c8d37247c01989d5066e2aa45598abf1582271c29685bd08be173434d89e513d202442a484511dc219442cd49e98a5a5f3a4f2c2d9249d1a6e55d89d714321a2c334867f0d36526455c8ab7015a26b44da8287117612ec1f682c91f5127560198e05138f32ec5598abf1ec614b44a6894b126a316c2ab87f32932103c519491f8066247c3138ab2923f37f44a48c2121e9179601986170bca20b440089c7155e2acc560852d0c4e37f44a58949122e308466e891f1551271e4f480830066185c2f2882d10661bd44ea85bd0cc225344a48889184238cc4e3881501d60b4419b89e4938f33744e346f596662d5c296832522ca1bd46138ad912960cdc7ab8e051d9527563138b2d1652037431383250b7a28c453689ef0c6618c43b986c715ea17346698a771a160afc4ea8387070a2ec42ac892f184e21644a589692fb52ec69978df093db2bf43dd8b3893d300cc58386170bca20b458a862710662c3c04189e91d8e25224f4c3250c4e279c5328a292b66198c2e685130a1e334c56383af24ae2fbc4e080f110b23cc44f683e4923f0b448f040838066185c2f28801105a3e3448e93d7293e0d1c48f8b07160a374c0418ac6923f3e347244347a7ae24745578ab315620d1c55480838cc20b44041491186da0d9c0bd83da8cbf473c32e812709be24422f2c5e50066185c4f48be71b2e1ae40f689c7006624747d380330c2e0c749eb891d0f4e4614559834701ea2ea456089331276335c7308917111e25342e881170cbe117c5d8804f1572218448f85e30972124c28b4bb18e821e3c40387c70a3e4cfa2f2c0330c2e27a45f38d97123a1ae40f6833f155e2c1c5638b05062a0afc5328a2927ae4ff46e289331276335c3f48917111e30cc4a685d10f66045c5d88bbf2266197c22f80d3009e21744488871024e137c2f24d978d720bfc3f485a51f6e2c1c5638d9716293ede3f485a505fe1ae44e392551ec12f9e4f4803317ce3edc3f58337138f2b2c4e38aa880df27447628fcd157601bc5594fcd88323f2606e89270abd3ede5f389e900663edc626920f1c9214b457a8b291f8b1b1c5964fb797ce27a4019891d27ae3eda7dfc8d7126653449e44fb79ba63e9e7248ab09f4b2adc8c28b1a9eef39245594f61966614b4a4f4f47879a0f2c00e4dad8ca200725f3c03313d22c2c587923b158e3c8c6268b05123a4f5c6e949ed870e39024f4c0330c2e27a458386270c462c545828c4d05fe51524f4c6210066185c7a3882503ee20a414c83a1079a00745f38bd50f3227b448e8fa10b7a1fac18980dd205e24944978c27185e2e5c4478859129600c40898a6b20c605bc798866707ca0e1c4f449ed8c4231346d689ed0a521f5c29685a315662bd45658b2d01d60c947ab91ed05ed27b67b0892f184e30bc447885912963d8c018824d864a38cc7ab9063007a05bc56283e51e62199c4b4824d13d93dce3398f4280632b4c5a18b4b057e00c27b1cabb1eae2ab27b0d02f241d3d1e01986171f1a3d1c5998ac11ebf45947a7cc27129624bc6208c4d16063d7435c8ad91a3e0dc47a788069ebb2d5c7abc51500d13d3e6268b030ea22e027a3c0330c2e189c6424dad989a32ea642cf8d156648ec6268af50b7218cc3188a3114da27bc53b8d0b062a0afc7a38b2d01ba27541b88387070a201c3a08751165636b420c8c99190a1444b024f479a16313457a85b9146229b44f7851501ba27540348c99070e254c20b975e9e870afc8874f2b8c4e38aa793c60d0065396e070809098870afc7ec43b7876e2f0404840e781ce2fda2dfc52d0b7e480c2ab8e5b01b60354904454d8a9a310a792c2372ced0eee3c483bb102519d633a90269e334dec04b91d69def15142a180910fb6328a778c42308fd3bae2db8b1e9dd3171ca674ea9967e189c5934e698382197271fc54f1b8f1534048484b8b8e212a04ac1831d51024e3b78b528123024404a8093003915de2bb85750a7e175235bc1310c091a6e34195cb0d350e3e48e880d1f1a4f5c35b8eb31ea226ec45d866b071d35266a48ae490c72c8c5588a9719be46c44314daf965a2c7c55d8b550b66188c7264d738fde4d947c146d18da22c3a6adcc311e9d347656f82c7159133ce26a81610c3930f6421905907d6156a61bc013186e1c4438792e900ee4b8a61bc0130e921d2c97192e90e2d0066328864f003130b699596a294df1f7c215939e94d700f401f926f143926de4088283102926461b88915128726c43fb493f8b62198249cd3d1158923b633f8747100a1a8426a8cf2916f2a7c19b8ad091631af459447cf87a200723d4cd931172232c3afc37305ca1d7cbb9959c8ebf443458446e9af222c3a35bcb192f4a2b8a31ad447104e14144144555828e029c0b144d789ae15ba274c09b07b50fbe5968b270da62bd21eec5b31ba5)) (q (ReplayFast.packedGroup 6 0x2e5c45c90bf07ed0d1e3e88833061e2024914923b05fe1d043f485a50fd60c4c0f6837104020d1c60892910fb231044a097ee979b4a447f68ac292833614948803311761f6445e88f3111e31046198c2f20c637642c082f7007a5ebc42f8aac8b03303c56c43478fa220cc187922924760bfc6c287410fd216943f5831325220804b378bcd1f1a30444a08a7511761f6445e89bb186622fcc01971b216e3f7a17fc8330fd216943f58313061e48a491d92910fa2202473e83710eae1d0438c820100260bfc31a90df068e438c9ae876b0f7a014c60888e70a52250453a83a30b0129d65558adf15c62b945708adb0c4647524a0cacf15922b142218e7f1cf5239e2ba89cf249625722c0d2910b01161e5588fa12f39160645d87d91f1623944b7888f188230cc65681d1007e0d341a590632e36355410681930dde08640d7849509223eac4948a54868f203417f8d93002620cc31a92910402437c871876b18221f6445e8c41186622fc1398eb9068e0e848e0910d0c422ac46e28aa884e72b0c1398adc868f4a443ec888f20c622f445f8c2f186622ec4b7894d128229d4b83858705ee160469b430f8fa21d644198eb5061e1ef41a382ff104e2094871828b0caa0ad42f2923b0c690d1e3e887591d6a2eb4100883311ce0d1c2f2923b0fd216941c74b91a0ca2ad253acab1160a40d488748e790661f443ac8eb5175a239c1a385ad1b2d239e4198c4d04022b0458a8b331ebe45c2187c7d10eb23ad45d6820110661fac3f485a514ea179419b88e7071e17346cb85ad15822c54399830f1e9e2e422d6c8330c4e3214583438f923a3e34847838f0b59239e3e887410eb22eb475a820114ea179441987eb066e4a443f485a506261c6440682ff1e52364c86f90e30ed6304448c87d9113a22ec45e888711ae24cc4a588e712e2250461790632e0e34dc310907710520e8417b971b1aaa524c37785df213934debbe9521195a1bc401e8d551e7634da871c8270306209253ac8330fd608043e8834705fe3ca453a90df803a19543cb8be494eb1d6475a880d1b261d04608831300ba055c5d680670e320ce44e683d12382209c310876b14ea434486ecab50f522b8a868d7851f974a6c3d4c2c10f5129d660889f714ea28e45948b4115ca257c7e588caa19708046004f299e522f521a3c7d1040220cc3f487591d6a2eb40338c010b9a3e347e190cb068e4ad2865c9d11f1a432c3618a97233a2a52865cb0b233a2c6a4e8cea913a22c22860caef05822b0207ec183104d011607e8044a17f19b4b8d47338e662c5285bc3b9288942ae1068338a13f2c6c31b8b28a127448c5934a1795522b3450b8a8e8fa320cc402880702c21fa43e8807904c625ac2e780331f811f46419816100ee184c2688e5d0bca0e62100c8330ea21f443f58805100e0584131807909aa134435482011cb9423e5608ab315562ac455486372f391f463a888330fa21fa440288072f4e05844b5807908ee5bca845ca9f0e462a6a840c28f03d1349e35186a90d02349c4054d91863a36424b9c91512e541fe6d586271e4141e66db8da51c97392c00e507795623e8431680131581301e311919a811b0234603859b0b4202649895075a462179a837c1830ca93f064028fc1100d41a634181c8a0cf15447515057905a20a441393b720a7141432a505198425252827d81b107223d4009894f19f22c1a823c6232f39410e33f87152f66272499f85e5213536468bc8f5683535ab46fd81a90ec30b6404846b9a6c22c0c5c0923b0d722d741c48553066e1fbc68b85cb0b4a4d840298b03064a1d84109820f16920a743e282b303c60f9c35486a311e6159c219842b0cfe335c03c809113ea2ccc09a93bc8ec32d741c481c70fee26b44d888cf129e19847c6932b035e150460282ed15de034446f869d0ae9038657781b90ec22bbc33f8cd315b2364435086a3086610ac0d781c7038601e404880e10ae218545ae831713f136463b0878116061cfc87947818b9e2de23b0caef0cfe14fc3c08b250ec2070c82686a30d4a2d7438c856106fe413c66989ad15b237b46c8476195de1504160867f154e1d845ae837f20861c6482386a5035e413c4d688cf06520b92827c7f516b9411e39f8b5721be2a9a821c67f0d421a8cbd989c9207f486c27f87108ec319fc3a3904d0d425ecc4e4921b09fe1d824d4cb3f1352404c2a08781204e40c639f946ea04f08dc33f86a11c4e486c349501f87121c6439f8ff116ae2e2c4d98859200a0e8480ecee314df0554ab149a986262cfc33f8553066e2b644d490b119660b64048842b14de1a8468b8ff10c961834256916293532b6433f87df0a7e1e045928237038603d482686a3035a2d7438c81d1071226a493750138cfe42c4659900b05b210ac048464b966616cc3254fff8f221e4c00e4fe1a2aa2d22274c09909d13f665598ac115522ac431b92b29b3336644ab8aca9fa31734531859c9f9b1afca11447586720834029847508f6261a7c5c2c722b23e2a7dbd16113713e9e299852d1646380c5894f6196b61afc5a44e278fb6374e38884ff0e292f9e3ed85490a8e2efe3888717099a12ba5d8cfb519b9298e2a58549012128ce65d8c4d27ad27a61c48e268b0f160c2c386231b31264e1e291a68ef34f7c358cac113d22c549b08ad90b9e031c59280f50d62) (ReplayFast.packedGroup 6 0x193c91195108deb1f7c41488310dea5f94184476f8f321e6c00e46f5905220c4a008a628d372aec9538ab487ab3d7c586438f952a0e063648b0a83ff3b145784031818e07fc340824d00621d1c82686a108520ff4821424d8a92008c0108e050b9a114419b859b0b3e06047704031818e0804a2a8201018e00cc10880310a5a3f145e64031818e08040198211006240bc8fc4031818e08040198211006221bc59640318402309c4a58f63125e21644478c2f018e32ec01986f5247600c47ab8e491d8a5edc126421196862c2c6078af9125a3d3a0ffc0c7040200cc10881ff16522d0c5858c0f156e3d3c61386f5129631347ab8af884230844063867f209a07e4ba68e0513ca460a0ffc38104221dbc406838f189a38140fc81ff07aa0a54bbd82d70d06068c675891083ff084470281f9189a0e040ff86830346069434d8d830d4507fe1088e0503fe0e0410085cd011a114c063803314c607ac04887b5012e0a3c6cf8659014a3f421c7c3810422031c46a977b071d235634188ea871f2034498805307020844063803314c607ac04892ab0136025c14781af08ae1964a338d9f11aa0e3a498c3810422031c1008033062607e45fa87db0d0607acbbd80910136025c14784570cb2168ca3380eb1b3e317a3b7c3810422031c0198f290ede20b43f581f917ea1a0c0f5977b27a91dbe56c8b150e662d447b98ac0870308440f18a6301220b5465983371c0a48ec41680c7040200cc1c08af916522d0c5a08b490a2a189c3b78cbe87030cdc702923b105a08041c083370422078c048879f0742298c16a8cb319a6169406382010066530440989bf129e24c46588b2c92630cdc70280c7006611bc437c6c715e911be66985a5196108462378201066e3814029821126f60a2c85392df012111be23780c7040200cc1c7869b14c602443da886f15a62b2c5548ac522ca24b66478f568d370e3c94880c7040200cc34181c3209a2fd44cd8f290d3653046438529137624d445d86731e9d21be18e846f071e4a4406382010066152c3da9183133621bc0d78bf50cd2483c06e892d118e2b82496c92d22c921be9488931165a21bc55d493199764a445e988f31262232c4688c2f1d720e8c3178db50ce60c3c45c4931a52237e44984bd3926a233c75c83a31f1e24c660e8aac91ab08040198cbb101a53046c28c8727f226ec49a88cf12611ed61c780c7040200cc70285cd0d3619fc3a3904d0d420814bd9842f25c6023234dc201018e31344168d8527f23ca470283130b9a2f4cb0080eb137e27042ce894f10b21884920438f818e3fcc1008033155e0e3c4068f2928a911be06382010066179423787db0d0619fc048933d105a23543da8b0f16163fcc55789e714ca28a45638b0d160e2c5415f83af24ae3ce434d8df313720dc41c2838717de07644b6880b01e2376438c8f5491ab04046dc47b5818e0804019899b105a036c79d9165165a2ca459987b511aa28363638eca91ab18841928fd128d603ac71988d514191ed65998b2d0b7a28c44f79575137e27044a788590f693e863138ee69e7724bc4478925184220b406380330dea2ca45998e3323b203ac6dc8d0a8deb14b475780c7040220b437a4f29989a20b4358499b84022cac55c85bd0a5a45947248c270c4e252c5a88667105a313433e446f818e080401989e501223a8c16b81c3035a55bc294904d0d4a2fd43518215133608c46268e050b9a262c21787190ffe083441689d5096a11bc23c861b29823ca400e85070c4255d44dd89b9126a25b479d8f4f2d623d7e595916515713d3e8178ab69e772c2cb588b0c9e5304bc78b836902fe168260ed2911bf22aac55483a30a2a2acc60e86670c5203c49068952983b14549488c1d1bf20c3c52a8a1915562aa45598ab90cce36444a6894b12a60dd41bb8935122e21642ab83e512d2105c6ec8e410c4a178a6dacc9f1b6924c675c89310a2a41fc5598c4315953ae65708add22ca2aaa6ecc4932675117659b8ab515c6117459f4d97858222f269bc8071d023f02656c3a31f1532163138b06981f2ca42968b0a979b2bd42968af097232a642968a9494eb221c08b4941959214cc56549098d9e2ca2473cadf0a6629d2419cd8515be2ac4564890919b91f464998ba88f531b6c54c438f95ba0dcc6ec430f956614b4557427395622c148b28b168403080441987d10e820c3c914880906e209cc3f587e9062616941c789410b9a1ea4406962f11ce2e44558832b15bd2e4640681b915564fc456e927d14ba28844ef862d300a037407780f305da232c4688c2119aa22e431f8c2f136e43141618c3d17051ea61398833061e1fac3e887e9128217341c7831324521d0410087a90026304486e8c11172243445724b9198222e447e58ab697230b043af88d1185e2e4454c916515292e4616086c303762ca44378b0a8f532b0459f8b5115de19b43d4494184e6432a473cb910cda0cac57345ad95220b0454643f787522b821c7c27310661fa42e790ca85ff47245584273906648ec3e8830f101239f49148757040209cc29482ff182a239a17fc27305fe061c39985ad10660c3c914923b05fe061c10087e90b4a365c1c74347819e0242139c7d110660c3c404922924760bfc6c287410fd60c4c3f4837104020d1c2e685cf0d622f341fb88ef119643ac13943f7a522))) (q (q (ReplayFast.packedGroup 6 0x57c6e68cf50dba03ac2078b01019e2e22665c2bf1995153e09b82d11326007478b83c702c20dbc38286b724a2371a035d563046e4e3c0c1871709fa0c9c42b94b900d650644cb8ad7035e589224dcff1026e004c3a587470e3257fc019849b2ac63c941d0837102c218043018547095652e46f28b630a9e2d6ca208e568a9f339c9ed84cd063e395a24dcff1026e15343b0874b0e8e0edc24d809100ce057c2a792b889370edca1884ab0c0e055c09f8079093602426c1c52b0b5618fa67ac5ab0a5633d48ee476185ae1d82523c80b0d520dc45234d618c4e55d265cc5790c4632e49f24d598cee22ea675c7dd061a069c00a4ccfa14a2a8265cc0131659323e87c8a2f139e1c3a646c8c514ad15fe2bf922098bf0c6c62f4b9b8bce178c0a583ed17351cc640486150e61317e1c482bf1c2d30ae66782e496cf2d9c66f4c1d818e2a2a5fac541265615bc2b893bd085a1e725e6c03300da2f340098a8b259e50543f989a71842590ca3e4a0f875e283a5f3c2bf1ce92f360368b3d00da35825e0c31d064a2aa23b1c3af1581133673f8ac885b32c34134cf8f1571038e7778b5680db00cc10080130a82182c071806d2b5a47942d285cf29be122c16c880b0e3209a43ae8f870c424f7ca609575137226fc4b6894f2d1a4b2c1824269840201b4ad685cf00a6038c152860b05b2202c2a091e529be13343b182690fce09943bcc2131a290b6603680e323ca0a9410087ff041e1aa4305854129be42545e08e8123025b32107c15d2e3d01b607182a50c1608040099555277a434c758811b0fce173c045805305b210cc03687ff02aa483c1cc91cb04ce098c87787dd042600543bc406d8026182c9de842b00a6046c2a0880b03e6318c34f87e1026a01b49078b99034a083c3bcd46f23de530423042d981c6555486985cf0c164ef42a0820121f214f47a985fe81c7080407182d916722f342e78f9c85b3080455d854100262f342e582d90ef12f4e2a096988ef32d5c2e58b1f27ca3a8c048868111be2b4c07a8bee81c7182c2a0820100262f342e5877923ca552c84a86572302196c96a82d901c648745e0807306d63a8c11d42d98c16007c16c4bc181c64874b884779979a173c2d287790c16150410093bd026e2f0487c85ff0c4255d44df894f060a3e04b3c4bcd8c1615042b7969721a51de6305854100262f342b793bd026e2f0459f978904021de25e6c0130b9e5fca5e0c43318c64d0216cc541002604fc16c8bc12302195c32d92d50dc52f1e1e6801c93a3199471d8dc492ef0db46fd823a8f534cf475a875d2455020e01880832679031616883c903ee209c28293b70f424c74149867106de0e5c06281428b7f1b2454c438b840234820ffc7a71a4104162748d8b17cd01be2df81050a7e298c0c5854703fe2aec5598aaf155a2b041c585bd00de00c43708a8c83ff16fc082853f0a8e298c2948cbb03fe2f1c4bb89d10f522f340e08b07190a19944a48c2124ae2b1c19b91e71a352f360378419165a037465c855a92ef14a42a3853f020a16fc5e6803112ed2f1e58a8b33178e3d725e6cbcd0dea2c525e6ccbb179a39248ab8e0e979b321458991291cd11ea60ff8cbb22e227443d486db15291ea63d4806f8c4e01ba4bbcd210b7f041429f8a630a8e14a40c58201071632ec2df8b15190a393458945bf831608041c585bf1c1e392237ad195177116fe0c5820122ae0e2e52a8a1913ae2acc5578aad15822afc2de86270cc225344a5893518b616fc1c587f68d370dbc99283668ca30e24557458d94c61f7c3ed9601102608dc3b58be709d22e9a1ead547168d092e192832f151904162948a630a8e14fc0828bcd049608041ea83c920f234dc328814087df4594615910c828325dc0a043d58a7e151c12582010a52298c0828bcd0b1a505c6db83d50ca230421eac24b0a7e151c10082110a520f541f78651806234821f7cc8d0d360afc45c892522ca0fba1eac2010a7e152453183d5161d163629f8547049608041088a630a9204141d086f4849714a453185470a7e04145e6824b13365024a0b87e90b4a163467287eb062623ac3288b2916162adc52d8ae49337193c961424b8a8e14fc5318549020a0e84108899b049524c64a689ad2a8a1ed2125c53f0a8e08441d08a63031614a41258930979b20b441889311062084441683a1031624d412583c9008e2f34aa289b310b2573c65d8d58808f3d8c55f80471c3d092e49a9707063a092c52a8a1913ae2aec5598aaf155a2afc6c8838b0b7d092e6f688cf126a0afc6388a6b17762f341c48cf105ce337c05788bb136620fc42c824a979b40bc589499b87921bd69fc83d58d8e5f7490a88d515ed041629f85470a521bd4082864f10524de44168831126224d41ea9706926325344d68f6319be1ed65aa8f5716010f56108893507aa19cc7764651a52223acaa289ad134e24d497b83d4820b1bd429f85470a96152453185290fb6115c3288829105620b441887b50b4203ac08280a5276e558c4759545135a26c449a88891bda253cb838f631976363cb9348eb95ae2afc589972f15d91ed641880530fce1ed43d08d211e325d340d18213013a0adc38a8077095d1ed63f3883100a6025c8eb8d208ca3194400e94110a7e151c10886210a52483c7248ecc8467298c1198be68deb152c2a486f50ca2) (ReplayFast.packedGroup 6 0x2c8c2da813a86533bdc3c0423990223d64a2d41058e7e1d1c11c81051072607a082c7470e7e578c39f90fd0bea041411c80250e7e1c6433f8a4b0f3e21543fd832b1542205c1944855981e2a74194c7f301ba0ca442a89ac8ff700943a387190cfe1dcc19588170ff60c4c36488a3135a037442ac389126a233c1768fb30ab9205e294852d11be2b823fdce0527ae3e346ed88108f3f1cfc3c645f5847240c21dccf4f1615041639f81051a41061e5c589570712269c0758ce7184218844098bff0771041639f82390e8e34bc2fa818702091a7ec068b5c830f51b40c3956a8b1b1d8c5544187875e5fa2082c73f0e8e08e469785f5004a1c64af1810510f23f645538ad9257e17ea082c73f0e8e08e4af18d2f0bea1c640c38105084a1d8434f867f2f8e27943f083130122163411b83710f3d17d62fa8b54820b1cfc3a38d2f2bc604142facabb15a622d458741058e7e1d1c11c8ff10e32061c33f900b0d4a067c0ce87fb2bc617d4be387e1062616341b881051dc516363fa89a71366308442c858d20091fee1d08a6f19f517d638c873f0e8e00940c395e310f23f6456c92bf203d0c660ba816284730c6411c8e948b2b007c01196490086505c6d8447796262abc56382bf16cd0c6639f83191a41006600c8d7d00850c6640688170b9a364c2d282390e8e00947f8873f0e3219fc19c88631b5e1fac18c90672016103c23b846d084a02443b081330b2a0da41b8904f1b1a309c49a894b135a1fcc48945958e320e8440f88211766141c382836d06e2413c6c68925126a2e5c4d687fb29610c662fa85952e0d08e63a38025102e185c7f8867f0472292c2e688552016109404882d50fc2484406680c9002a1f9c6d281e906224e6c1e480a7063108e640b8d430e7e1d1c012871900a2218c11c82112bc647e45c58389135a26cc49a885922a2606a11cc025102e350c42a8d73047121562a88b9884731d2c39f867f201628dc04d879910aa08e44158717186e3c542434d739a86205c012873f0cfe0f24833900b146e35cc9bc4d43902e00947f887470e7e350c0378a631b3e0f2480e4d9f8a96039402885290c2e1c641cd85550132134c244840f2bc6550475b89ad136624d442c95613035350e33f87e121660b54048900b07f61fbc180859e902f3fc433f8d431b3e4a0c29f85cb05a60b54527842b102d367e6cf8a4a9b6304bcab14d9f8b9e10c402884050f01350e5258d2f86723202676d7ed16352f2e5e5810890c7218c58f4ccb95ea2b1463dc5b312a130b66e295128b2b3cfc6168c7b15da2d1c2ca83a3294531ee1548e970d922b92616ca91154a307e1d18f98971f2d54574950f1f312e265918b051a861fca525c73f1a41284e5898f9915b917d64928935172e26b42fa87f30b29256e31b83af159121e643c8773102626e462d86c911471fcc5524879968e2b3c84f92b28f3f3b8ca0d89108cb716d4bce43d58c4e2ca2156c6271531061e6c29149030e1fccaf589ad136637b442c82ad0ee62b945678a1315390ee63b9909e830f2d1c2ca8def07a904d639f9460804b1d1c39f806b0e3200940c3941f048204d4963418796aa2ba455d8135a16a3a0a012c0130e8e1cfc035874b0e3219fc09a8b5516ae2d4c5748abb030e3a0c19585410cb6269c60e8c2127ca53fc5cc9015004904d609a83b88afb171456d43b980261d1c035874b0e3200cc4ad8b1116b22d6c5758b4514962af42a3877301ba0dfc71692671a5e15f431083a115aa0c4cb05879f1a36024209ac0130e8e01ac3a58ff10e324cac32d813511460ee42e5943d10f10ee600983b9168e2d2480393e72a56339a1dcc5411a1a004cbab85411a1a37a45c79800826b1d2c035865b2656150400987471fe2026c5c48d0d08ae307c32b97e30a821d2c035865b1fe24cac69a813501222e6408d80130e3230b45728b49156e2b3c1dc93aa985b15043a5806b0cb63fc49958d35026a02445cc811b1a1a004c38c9801171e2b046c293aa983f15042e593c1183e42cca744b8f8ee615046868b8f1372316c74191d0971f15044088b8f0c4234d443c8135099a2e640484b898e32228e5ac8b5b15d6228c5a246dd826a024232dc541095a10ac616454f8a5616ac67691dc86330e6c0b140e181c22b02035c06b063200ca24dd75b012101ae39f849b0c421c64035854f16a61fcc4d38c21002642345ad454f863201ac009873f093618847f887190cfe153c32d8ce70f55196e32d862100261c64a928ce91029196e09b83711e4a004c38c8b8903061b74b09865b003a151c63d81a88dbb060c1b88ccb1bf6007463286dc999717c43b0835f0dba1c5c14c95a897130dc438c836b06d208d43b095a90db9153e7f8849b00d60c6409b87190742153c1b8836b06d20b443b08b6d0dba08d4ad446dd96c636c22a7c73f09361884009806b0632153c38c87f5134e26c4610894f17122aec56085bb0dba20425c4c73f0936188403583190a9e1c6481b47aba6322d5a36ec7ab0cb9153e0098719161e2abc58a83890fea3b1c4d343199fe204dc3a5831880d71d1c39f849b1fe204dc3a5867f16aa2d640358b13063315049958605095a033e3b08cb280d72afc31085bb00d62b5c18c8cb480d704dc03583711e4a1884067406b8c4204dc0358ccb15ae033e168854f28623194b0983271646)) (q (ReplayFast.packedGroup 6 0x15f4aae88e726c25e0247ec8312475239e47e801315c215f4561928b10624d743f48e030b4a239a49ccf5715b524865ee85729227188c45789f491fb244c47e8aef1586311c56f491395ca15f457189130b9e5e0247ecae50afa24842e588fc92434a2c1008aed15de15f4401cbc1100515f656e803315c214b42be8aef0c4e3924555491395ca23f65718cd32f0923562d285cd19f22b7a2bec8fd15c62bb40198ae115ba5514a0288310afa235247ec201251513c6313823884ef413476f909a815b13c413b8870810b154c0198ae1124e0804296855708be1e9c04280ad134e26c447c894f0bc61974a6e83ed09be053e20f88fd0a2d02b65718aed0a5a155c207920308be277c52e8a210fee1fcc12a814f0e32130c03286a112021a0c340841f015a003c33090bb0f0102161008aed0a5a155c901855313be29747d8841511aa351c732917510ca22444858085122e33fa042c52d0bce178c7468127010a126246acadd0a5a26b44d88935129e155c20c8adb0cc2231e313862315de313c56f48a381a20d1a276ce650072219427691eb10251dee3bd83b1102521e6319866090c703ac8bd485595c620ce35f8ae4902f1724972412d808a04b41a347fb905a209a3d9c1330fc11e7e64985588f0300ac5cd40ff85de03fa3bfc91d17111d2e4068832818b004c062449d80261272317c62f15c91cd640696028dbf0394a71469b8b662742325c5bd1f9117ee10090568b5b18b493a459581ca53822c7cc470c9515f62a98a328acb0c8c2fd4563862a231a2aac2ef1991152e0be87348a8b008c46a43ef864a27a21e9c6730efd07762d381dc851b16cc3d94229851a08a21a7c549069d0f4609c980e8737298ca7443359c7e51d2179ca6328d50b56729876084d30b444c941338a8609a2072c2d301c902460998090825b04b4048413982720242080c101012104fe09f80908183030404840cd819a0242061c0c3012109a62a28090817f02fc04840e585aa0242064c0c9012102b605680908043008407241438042050a084c0210211007e00f8142820f007c083414794c61f7c179830d03460c2ca04839b0aaa0f442a580130792051c54193b10742078c29f85290aca004c1348335165e2c4455e8aeb06e60b041f743359dd2092c00983d30fca19cc4cb8995134222e461388590b5a3ae419a967327f231447cc8abe84d32c341348ae68aab3fc4713439b8fbe0bcc18583d10a96004c1e48147061a298c54193b128120e8429f839b0aca48442aa861717aa4fe41e986c50af90e6e3ef82f3061a298c54193b1061650241e483a103c614fc1cd8bd50ac615942becb11157a3e3c57545659c0a01ba2b1cccf0a4b1b149c14477826a389a179ca630a961f7c009810305e60f2493c81a3264e3bd2179c4770b1e14fc3f7852905e65a4c5558deb15b90bce081854b0026051c9118a630a7e14944158d1b26fa0bcc1e9452594c614fc1d094090a4a51241998f99157e2f545b94525955e0c9c5b88bd5142511de2c7853f0fde040c2a4854b0fbe2c4455e852508ee2baa292c01305de0f24515869a88ef0c9406e8013165e0dcc16082e711a230bc8b243d3956e2d14585935b292e2b92179c6c51241061e04d80970caa0bca09ac747026a05be38c8747004a038406d818716262c1c58287f30c4605ba0c3c18703821fcc4d68935123a40bc83b41c19662188c591418782761fcc55f919d164505be9eb8d008277338c4d840db81c204140128ff102921d2c3a3873f0cfe04ec06d8cd30b9a052409d806f11be014c19b86170736011caa087e1057a0b540728555012e0adc10981af064a30aa09dca0716aa29245428abf16622c4c29685bd22ca24bc613888f10b2252c3da83251c66392433385cd19a605bc312851315ae390429240db81c2041439f8719030e04ec06d87f3236248da0c3c1050cfe1c6439f8747004a03840c3824d178207b45858aaf14522b1c23b87f3057e0f4c4d389b301a6216436f8d7f15ba20fc6b580ce830f01bc65d87e1057a061c55781c122fd061e49589c682775ef43f940e1820a00943a4873f0cfe0ca4070813b0b962edc669842b17ba307494191a5093904ee082813b19a61694070867f11be0ca401287470e7e1c646d78b990fc20b54048842b0d4a06bc2b185950a66188c0c391b516022ab456d832513f1061e4a6894b19ae316c75b94da8277041419480250e8e1cfc38c813b0b4a36bc2b181870b29158e5918ab115e614548bf41878a66188c6168cd7129a46d4665413b8e7e1d1c0128daf01c23fc4527842b020a0ca406791992a8204ec5648af315be0e8c6c8413b92720bf4570857d0a662542070c105065200943a58ff10e8e1cfc38c867f0a7e15142a1809103861a942b085650ac6334c3f7831301c236bcbf185290276061a2cac86f1651061e5598aa9155a2ac42e28950827736bc02987df02760e6caa085550fea025c4d689b3056e37b442c820d03a224e49379225292504ee2ca82370f322e9c0d683a103a22e2c4d689b11bda253c9108f5715890386082867f0a8a150c04881c30d4a15843f78cd30a7e14a419480250e8e1cfc38c868b0276061c56089a901c1061e3c08ab115922c7c1d781868f031e0431b8d9915651e06b0189bb1372335c62d8c2d0b6a2e2c556413b96aa2d745a38b311602) (q (ReplayFast.packedGroup 6 0x35ac687895703de35dc9ae82ae83df07bc5154723a8862cda0f7c723146e255c3f885b3149614fc0f78d81063a16941c482bf18a51c8e2de895683df255c0f782af8b7a28da0f7c07114663cf43f88d6b1a1e255c2d28a2b064a0e24391880d182230dc3d3871926c2422c0dc85b3010a292c0f78d5d0c4e337c7168c4f134e1df43c487870cc6308451e8a790a2e35cc5ca41ef85a22fd40f7943d078a089c1b7894720d907be039853f07124d8c5ff961905e610f40819273003a15cc66f82af08d626b44d987cb12ca21643b583e703de1aea4abc07114663cf43f88d6b1a1e30dc56d8a3726ba173c6bb8bb312ae1b5c67b86210c66189c3188bff2c3235746cc8103145600741c4826f08ba337c537811b136603640a84d998fe235ac6878f3d00e228cc56d8a3726ba35dc5d98cf70c4e357431085cf1de533de0388a330fe235ac6878f3d26ba35dc3308c4f8e4630dc4a5894918b630844db8d73021e313c53749579456142456d8a37176614fc3f88d6b1a1e3cf40388a3326ba35dc2e7872319ee30dc4ab86210c4e4d8c6ae846b038a33ee84a857292af32f43328a3d14f2252c4a4895318b6308442c8f0f1ae6043c4ab4bb38fe235ac6878f3d15b628dc6cc807114664d746bb8723149633ec6238d8126c2422c6cf8509197a2eca6cfc7f11ad6343c79e807114662b6c51b935d1b3235dc5258c471b024d842e78a2b071201448458cfb0e32121c91f85030f960a7490389f09b331fc46b58d0f00e230545194adb8fe235ac687855300662b6c6ae46398a6618e407985849b0f0f9c14e87cc9ad7171c3f88d6b1aee004c6ae8e190c521fc46b58d77002635746cc807119ee30dc79e87a7066638643f28625133e2684537894f10b201f4333824f1b0d36661c687f71b1b26b46bec8351a8535ce1d98f089ad730dc67b87230d7e2cdc3958a3514e2350c4ca8c211bba265c62d96231dcd350e2e38dd68daf114477840718fe2117c03886d71a1d33be26a924a98a71fc46c095fb18a52ece3618b36817b20c4ac3899b003101c60388a2b0fe202f46ae8f3d0b8a337c4d8894f0cc2189c7308d7680e31fc405e8d5d00e2292c2d285cb146e2b6e6e78a2a817b01c4525845f006602f4180c5cb176d02f60388a4b08be02f401985cb0fde2f743f880130a8e334c18083030372021446f84012496040479681ab06cd02f6019801300e2292c22f80bd19de1c8a038c7f100e2360456d8d5d0026311c6bb4adb8a661fc40388d810e46110c6088ebf12665874515407194561c8c3608b371a860cdc2da84430af21fc40388bb315b602146bb82d113252ece03880850e46110c79e87f1002620c41e48d5d26422eca6a1c45f180133ee79e87f1106218b46bb4cef8d9e422a665c64f1b5933263cb87c899270afc6348d1e98a337844d34c4f9e1e28aa61bc7370e522cda5d9c5af14412e9e145801c971316c478e4a218a661d7e93d858288bb00cc2a0928e86ff1924322801c80e31fc45c48a2121160dfc1608ba71aba1fdc61589ad0376233c3f88a2105823cf419f895f08ba1d7c41880711c06292a5d3cb891737004c0dc4723966a1c8c5a04b898fe20cfc5d38d771736292c5c48d5d0066172c6698802974f1fc40098d5d06fe0b045c48ba714952e261928b88974f1fc40098d5d0fee26b42998c1111752e6e316833f1fa654da5c4cf3d0fe20cfc5c48a330b8a296c51b85cb1cc21fbc6bb833710052e261bf82c1067e47d45c480dd146d2e2679e87f126ba4d844018d7680e328ac160833f0a6630440384adb8c5a3e6c0098d76934b0b244d24a9188be1b5e36b94fc94df29bc59b8739250d29be3958723231d19063208ed694972c743918b18946f2c343918b0894672bec3918af694432884197908a945745ac55a4a21865e2a924f4c9e902f2007a4f4d52d02f2050a4f2c755191118f631e83b31029274604292a492a306bc61548d589fa41ba463cef725c91f160688c2b0afb06bc68344f182fe041a042c57d006602144a689351d7102162be803315c202143d38add0b7a13c457787c511aa1fa44168aed118e24d44d69544918f15f40198eb889e3189c63984f0810b2ba42be803315c22b743e288c70b7a02123e2d44f15b615f456e85b900662b841008aed1b9e2aaa2bec7c515222b942be8efe927304045ee457d92721f142be85cf182a10c40288489090a142427a82bb26ba0dec3e18aef2c2e32243418d3d05e6134e3108cbe857710c426982bb19121aa403b906892732b943e28a9128d21f145488ae512724d7477f4939955608045768ae50f8a2a4456181d3158636142bf47c58f8a274456f80c70b962bb449c8ae91cc2200c577493992a22aac4e88adf018e2bb4aa0857d0f8a4a441898ac30fee30ac3ba89b1035e03444a78d07127127463e28ac3188e2bbc0098ae1138f14cc63d49518f8a2b0c3f58c5515be271c4188950938f3204a274951988e2bba3e2c57d15ca334c19b93612476172c56d805315be110c4a88aef0c5a271c3ee80e508561a840b78ae71dce1b1c4dd8ae912ca1f1476c8c94938f172c56f8aef0c5a2b9456d84430b4a15f44c98ae701c219fc35085610fc1264e77389bb19ae25942c48cef1929255e1928b8b272a093c1d88ba492a32b9400988fd15c22ba4473d1b51c7627d22becae515c6) (ReplayFast.packedGroup 6 0x21344348897108e0fb48f446578fee2d722c0ce3f02c2057435b84ad068d10e601186871445077e133815d00f1067e33f86a30872150415281df0a82004c3f0819f0182434c62b42a581ca1f820efc5cb03be0a9433f86a32f6610e404284a50026160432b8de306560c3a32bc1c3038e01e436e95fe8b0319fc35197b30956004c32b80ab1a89077e33f8c8900a61a8cbd984a5095610e42a08553002620e43f3860b2e1a1f848e5880b0c42195c15e80e5033e077c039871103921dac78c81d10b021acc37645819782361440c89c11be221642c049839c7e04fc302968b13fd256e408895b10250ab684986bd213d0aa675481f10c4e22c20f8c627165906de0db80330f1906de15685f5298200cc87e95e3049606dc550952f161e2cb45a5829f01ba14b41c48cdf23ea26b416288cf03e20fba0dbc2a9130606dc6b58b0a930735ac59442a99ad62d020dbce4f136621644d388f9184226bc4c189ad119e1c7429683891ad6028454e89f714720aa42b290a907de44c46f591470f6e0ec40db8ca51c751e360b7867f0d461e34350495b92b6342a45bcf8d116d2e46055809b24351e364e4842f084a288a156c5f500661e3465882ad151a2e447244cb19476530465889351b021b246078f4e996325344dd8cb11022189c6ae4cb1965231be2de8cb094a73a9454c4a3b8cfe41343a389c90d4240fc38a40a9937e253c4dd8cd7126a36242d38c6f243e412c63b80a91f4522de9eb8b7e8f8b3e3433045f59f8655b43e284e50cfe17d435186a1084a10bc45b89c90066288a2facfc30f8a17d427248b78cfe28ec3d647c5958208045ae8fc32ada2a9c19187c5116e337a3e2c20116ba294c56c82bf0f89294e6408431182a173c1008b5d07124d942428a5309120344284851d0f86322435486831a7a06bc17982ed0c4223444a786629cd30b445298489212a14745fb8269078e0072729c7610fc1377e2d9894d12a6335c42c80350c7245ec3df96089bb710ac0674dc7995e2d5a6d8c32f022d313e29f85cb26c6167c0c08c4e8cfb19f456c49d591be0b447a28133046e288c71389d499df09743894b8f82f6007a511c7110e2a13fc25749d59e5a23761b383c7078a00723e2c389062a1f143ba467d857e22e2272c67d09c922de51189ac89cb2d5cbf987ad1fc22a9c56084e5135a24d4bfc8e0513aa31323d6c83918291ba602882ba81df03cc0778b8489cb13945ae867d96ae5fcc358946e89cb2d447278b56876b4314aa48932860b309c49a894b135a1fcc3da42d98a7e172c7588cef0ae5043608694c10ed60ed42728dc7105a1fec1d083050eda19f4701859105b2021233ec10d060a1db458e810d29820ed43b584e51b8e2364310882d0fd219f42e786e9233a43b233ec10d29820ed4182876d00262cac299876b09ca371c46c8621105a1fac33e86c90d3622da182d4c1021a0ed40098b290ed613946e387fb074220b48768305018a16445678ddf16350c1687694c1021a0ed43b584e51b8e20b43f485a50ff60e8446c8621010a4fec7c788f51616253c2e7830489cb530408683b521da04343d684e51c9d1eb655c8cdf09cb0c944d889b3129e21643b58389272a0f9c1d087ad10561884331410da9821dac5ab8ddb16aa2aec729810d19be26b44d88851126a253c9308b0f18aa172c29f8b8f066e4d949bb88df0c4219a433086630b8a142457e84890576103ca0a8db116710436a608b571ca61dac6ed8b55157629f45208ad3057e0c5c46e83891256337c6158c97161e26b44d889b3074231546f6894f10b220ac19c8d7f0c4207b4330866314ae043427291451181394e3b58ddb002636ba71dc86b1bb2225c09385ea9c3f19cc9464e178a5a26226edc82d0fd21fec1d087eb00262cb455d8e17163e37841e48337010a2d0cbb485cf1bb62bf270bc7fb074220b42c88e0327f137ae1d993949bc32cb46f08b1e8dd31ba45854305860a1db4b464de9965a2c7c55d8de195a6377e7a48ba8977b2acc5548ba91bbe2ef26edc9f52f4624ea5c7cb8f1575371e5a38b550eda2d3a6dac2d11c62150446f90b3076e04fc134860523020074a3d8e9297871b8457a49ff93fe37ec300860509fa00724ffc13d178518ee3ef856e874f046c2f5429f86460a7c1d88785074d07c653e89ff148206dc191833f19be269c4d98c2111f2216431e863b03e2451a31dcdd90bd6178c093863b1f2536c634b81bb19a62a822dac5b51e6936b684a8bf6971f02141c487f106262e3c3fb8337136627e4550885921b50aee21885cf0912121427a82ba9b3f110c2da8f7498f710ac3534c3998720bb249fc623127d0c3e546830f201d164641288270796332a187c339155216440198ab3061e367c5568e0518f62ac26cfd03b151916465468339156e32042c84d99951a1b2455d4d81965a459455d4d6b87125c8c3648f011ad62a526bbc6bd259135ae4d689350d922e448174d5d8d922cb267bc6810201314e93492730735313e97e974b086e15ca61bc2bf075e40b45c54bc782ba0daa47bc0cd11ed196e32d8b00976724645cac8f112892bee3678a9695b75b4c5624a6f95f63c0457e4a4b956e2ca452d8b0a946f2a3454c8a5b152928ce57a8aad14b62bc2515d23b1a41255e06e8b06928f074c65642af8f2a07be5e3882880e301c45198f3d0fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x209c3e490e309ee2e9a003d061038e3ad2002c0a3146214cc01f803d008218dc2c58937117e259c4cf8c95147a001452286c50d961afc5208a25146a19fc39f8c89143228a419391dc800b010401f80a3146214cc01e86370b1624dc4b38c9519ae26ec499891718b602040048007000a270c71a8a41040229242f185e70ac61fcc3fb87390e6e05340084563814628c4299803d008218dc2c58cd7137624dc4b38e3514820804524803f192a24cc48b8c5b138601543f987f70bc6179c12a84bd029a1cea051c013149a18b40518cd7129a216a051c013149a18b401e80410b661622050c3cd06d20d9c03e8ee302721a140978b930e1e201c416878f045e028484d8b6a81432e4c03c868509aa01fe3508b6a80fb08dc1178139025e128c03c407b812e026446e891080b32cb41008b2e80af268cad3871080530154014803b1749015631d8a81110a29b40198e8f0a820284534807b00fa015c03f805500b23dc42b18a510146187c2d98cbd0e5e29e462383a914b229749b082d114c232cc360918e910b0284534807b00fa015c03f805500b23dc431d8a810ac6294405185330c3e1a6c33185b314b22534489893514c24d84532916514a91cce2d78912814301ec03e805700fe015402c8f710c762a042b18a5101422a1410080310e6502864428a5506260e2405048858c762a0462a863b1502158c5288a65113629842dc88852cb229c44a5803118b62a1466f8a54913718ec7028a80910b01ec03e805700fe015402c86c11ee11cce8c786bd14f91cbe051861f1e4221fa37acc3110211ae62e484311dee293a358c7db14c619f60cd86a28cdf3bdc81e4657812201e231dc5c706661f944cf894f2cb1187e311862d1d1d17d607284230c75158e03d807d00ae01fc02a80591ee2158c3668a808ac701ec03e805700fe015402c8f710ac62a1410086c914f9158e52a8389064602867dd80a08a17108c2b744e581a61bb2171cb3f1ec2034e17180d309ca2d5c2fa8b490a162cfc19497568a172d24069915285c70b8c2fa872f0fdd034e10080d3162a00cc39986f481a70b8c0698ac10a16012c5e9450b8bea1ae456c82bf04022d741718389064a034c5a887a703da282c5268a8916661ac430f86570b1e325c61580d9136226cc59283ab075a216429f83e71afe15cc1558dd9081e230446188711746142c394889a81a717d41008b5d0f4e07b45058a4d0ac62ccc30f8ac101a60c9435c838919be325c56c89a7136636141d5858f057e21645928c2b07ce31546bf82ab1352230446281b50cde3eb433e46b181a2187e10085f516ba2b0435c877515b1158e171804b0a8215c4068861f15de2b042fa86b90ac62b6230fc04b1b6a0b8c2a0857115b20c74068804b04022d748588ac1212a0edc1c48605135612b464f8e5311e229ec74942e39692187c2e78b030bea2b0417186b922ed187e2fa8b150c3e17343588d930deb1bd4560461f95822c0c2fa85d10c3e252c5c08c5b00622ee230fcb03162a00cc39986f504023d72171cb4915b216945058a890aa6172c2e78d17160610fc4a488ef119622141718d41128a2d74577820109ca371c3108d3b1f190b8e56c83170bea07b45268a89051a35fc49e82e30c3e0f9c1d583ad0112232436382aa986b12b43b0443f888603d418b8b9719aa49bc75f843f1b3e30d4b6d4b85948a280c5c24de38cfe1e3c3884a758d8a2cb22b0c42b0ac20a924f2c1af1a81157e221899284b74434587404b8026012c5ab825b2295012e01980130c1a15041008b5d0abe27942e78c8106262b041c48bad00962c9453a8d85192d29d61c4876103420e8464b41a1a656575c8a680a517fd012e2a0860d13ca173c00985f50abe4cac6408bad04022d74560838906260acc56c825b167e15e42d980f505fa187c57783a10ec21f848a6813f0d0e06840d38b51041a586c0258a74975b108c553d2690ae52796009825b2851157e00985f50abe00cc35c8ac08abf00cc12d80130bea2d5c59f93612efd096e00989e504b6157c2fa8cd3154e139433f80250d42159c0194aa780262a9c56085f50d725eea553c0130bea00cc168854119662b0435c84e48abf157c12d801316b62a9c6f1932b038e1aa45a484310d962c0a553c25b00261bb45ad8b5d1bd607d46fa860d135a3c7c58a455f80262a9c009902084b7157c5d6960f0c22004c71d8e83038e096c13387dd0d02512c746c13f06d927960098b4913ca2d743058bad0c2238ec01981c71d2a2d6a4f2c01313ca1a0c33f8e8d0bea3c9c01984e503ea4cac30481c705661aa42188053041a07ac04d82970a420c82746c0131bd62d6c7468e2e8b83170458a4e8d932e316c0098cdf158127964f280131d1a3a5c01984e5265600948014e9780261bb2746c01328dd279600987f11bd6279458a80331d1a2d6a74ac6cd154d27960098b4926562794130916c9d1b2b045ae820710ad3a0e5d6855f1ed10986995860d04c139fe3b0836c9c77157c63186a89bd7004c1928ac08abf004c56080130c1600cc5ad8b150b76103c6f5855f184e265ca9287e49bd7004c30580dd16290cd671f8335068618126f1c0131582004c0198b5b162a2d746b5c5bb1acd32c628786250cb9315e211810095431f5c2f347ab8c521982398c6b726721cc2376c7ab16b51adeb4d88048d67) (ReplayFast.packedGroup 6 0x1c1c00e439d8ea61aa21bfca0b13ee1df44fd42258d7e212a035c4e7044a008c09e854100d61fc4305806d0a7a34d419a84a1275e0e74544933f0eb2202a035c4e7044a008c035813d012e004c2c081c510a618849d7837f1372316cb328de490a7025c09e84e70b02071400980d300d608942a08d350c0e183420588df02123794b3289a7031206141d08c7486ff004cb0680d2838b15041bf81c526c51606273806b044a04f404b85410b020dfc30381c50816237c04b837f0026311473980eb0b4a2a046eb8997132a316c5cb9665157e1a7c4294a8195aa2d6455e95931d35139e112854109ce12b4342853d265608bca5d826b231916061128023027a025c2c082d10e0f0f1c3714581802601ac82d85810e0e4fac3764707acca26b441a8a3f0fc91bb655f869f16462d7440a8c231e6516065ad8a7116b2343cac995c719cd089609e85811a6a182c3b095ff229a004c5408837044a08bc03d826300ce0f1c0bf85410c0e01ac85887e1068e1c1c2b487c90b3a1bb42d58e74950304f42c08d350c1657fc0098761229a0894117807b06e20f1c0bf83a10a82034c1eb90b1068e03442b480b90fee269c6108815099a338421f4581844a1d842a081830302575c2c0853c844b15043b08099044a060c09e836f07a206ac3f0409381262d32035c541150201ac5424581827a0da48a684a52ac6160403c406b952601ac5cf89e1045e4caa549c42b0d0204f47b495ff1513008c04b8541265608ec29e8575231a128499f8e24950b3a8c06783d0950304f40c195ff0a822a14540813d030657fc0bf8541290a10ac035876121de0d1a542c13d030634d4aff85410ada2a0604c8f6927861a041124a7d8d021a0c7464a7b9c7e04fc302483f907e205253cd2bd068d29ce395872910c929c659093db0c46004c59749ff8a8227fa536d44d10c929ae2c285a7075e17e2534cd49163529966238af28e5f2eec3974a61870e0f8252fcab10a662aca52ec2010fe22d0c3358a4894b30b2451a4a5596362bec5794a518d9e2bd2526c84110c9292659c8201167916d6438886485f32ac455985b5155903d693682bf01ea2ed433587d9123230cc49982f91b3e074c549443f96461dd455842ada59e18dc1568b2c80ab015421f473b80aa2e12359c0550e75001600280550d6502a600280a8948b01546ef40ef800a01540774a4380aa00146ec40ad80aa00140564781800a01543c044ed800a01542764a41800a30f251ec0551f7d287e02a8a1e9473001402a91908457015411542eb800a01541754a35800a3ea2518c0052e5528b600280551c81217e002885e9453001402a8d4a84a301540028250944b001402a8faa943b001402a91ea943301540028e06942b015499749c3800a015494b49ab800a3eb2271c00509c526a602a8a5e92c3001482c493b800a40ca49bc00500aa4122488c00500aa415246dc0051ef5210e0028842917f01540028ff8908f00144234841800a210244dc00500aa2e0a43ac00500aa21d2438c055000a21c2427c00500aa213a435c00500aa21aa044c00500aa0222426c055109921b602a886c80cb0154032486980aa21a2442c0551745219602a886490cf0014539483f800a3e8a397c005107d1bce02a800510cd18ee02a8bce8c3f01545c345ab988e4b3a2c5cc471561162650792928ac706e404244f1937626fc66b894f1cf2367c5a1427794862d1a08bc693099610e206dc0db1689045618684f1061104468238b1e81b72bac55197c915a9028ea848aea80831c5c27e8bbe807f2bac56f854f15b900f64f4859e80772b34004c6bf159d001651c8005145a01040048e03145200fc01d803d189a1fac3f48a25062616943678a152476287450c82bf022902064138825281a332a020ca45066600ec01e85c712c21f92004c009143100462e49072801300245228011149a1b14520882f1492337c4d68835001241c45224011808200fc0048a45064e1afc51a880d106e004450e8a6b057e235c46d8ded1866327c4b389bb1342325492b8857147a28c4514860b04ed004640680091076291435f8a35000a00445149333010228f4659837b08560392040c009148a00fc0208c9512ce2674838401180122914193803d10ae267c1788e328013002451a80811432028c0048a35040229245268005145a00f436086c3144a285470283370021028e0048a351062020635e8a408013002450a80a3001202044068a15000a28b401f80410d9229040dc80850222325451e80db06f6000c4e4867f0e221c543c883fd2436151c0674111943229247b789628103002450a82010101028e526883101031b245204009943200145168009149a0204514803122ae2922040c031149200f42e58cd300233a8450e4009800a28b40188a49007600f400988311462290450c8cdf064a26b44d889351112253c8b28111022e3d5c51480d10b4a41f45124005807a01040518a310a66001452680090c46162c4998c5b002220b45248cdf143100460518a310a6600f402080090c46162c49d8c33111e00ec3f485a5002236c450a40118fd60c4c91d8a6b1431002652280a31462002452480410b62188c5108a1880131afc51a86cd142a1b2c51286c5148200145268579007e01044178751100a4b9c3348007145216ac379893712ce1aec3b588252012)) (q (ReplayFast.packedGroup 6 0x645938485002e2c1c02c8ab3040248ec5988e030fd22b2c58b85a50712163c17e82af0c42388202ccab3002e2c1c02c820110622cc4069838919be26c44d9894f10b23cc4685833719a631542d287c48abf14fc2e5922f149e187202ccb2d003222c200bcab30b7a037400c8b270fc6005c57a8ffd19822cc43698058890b1b4c5964017890a2cc406e855300322c9c192855f125e309c4478c4110b2252c8d185bf162e247400b8acb247620b47c68f76802f0c9406e80168b7f0c943f1805913de3ca47028879066e2b2c68589690cce298446d455f864a1f8c2428b3100b2117c00c8b2703da27bc8a88b171e52381419b8a311a1623cc4a689bb0cce3a2c409448581ba33048a88559162e1f5c7028313133104167b486a1091204146958764820b1a8424484850e92428200cc0191565015633f80e10d461a840e1842b0ec21eca00cc05501a600644168b31020a2b2c15f892b160e0c541c48831165a157c4a78cdf135a233c8808cf101a206bc6838f5715e9157e1c48942820b01540698019105a2cc40828b170b7e0154069801910622cb42e58cd31532014415d8bc2820b041458385790fc62ca42af8af51d0e15f664093651a79157e00c805501a620c47e2410580320154069882d0abd01be44284e280ab15f400c8055101a20e40378a99065e2cc45948ab3071206e4042886f05a2041459596a107422354341869912124184528490993924a7a34cc6810d061f6c0fa86991cb602442ba806706d1235602a806f101a2ca40dc808516622a64559886f020a2cac46a87191716269c6108dbd1dce2c5c848881714a12356594806f1532322452841058cfe04144ea486f9596342c0e9857e8afb01545988b0722ae2aca037cab300de2c1c02a855fa2ae2cc2037c57d15ea0154598880d00de0cdc6698c550b4a2acc58b8f8d07123f8c1d083f71a360b440998cb31656157c594406f8afa01545988ab315960c7468582bf2f322c5c03785cb205a337a2bec05516622acc192886f15960afc3ba8b6701a215f44ab486f9566015459893610b7f455c58340558fc60164406805500622a645e182a38062080437481b680ab2ca455987e300b216fc3f18059162e20347c680551596334c3638e87233a2c1a02acc47162d00663f1801901a6015417783af165221bc02c82a30ee600c44098d5517c22aca437c01901a601545988ab32f321dd458b8e0312ad0a8e54c87e30d92016202acb29159648ec00c8055166208046fa8af50fc61b1c02c4055959648ec55987e915321f8c8ab8b0712123a1a00cc05510de080459882af06f2006458b8e03160e1fdc4d6893524c22aca00cc86f04022cc402a82af06f21fac1898e610b4a006459587e313de0bf4565923b15322acc160892b20d62c1c44388f112963a1c68c89f1223a1efc49e80d9054621c44328a730a2245fa157c0852b0e0abc412486f965221bc02a882510520a6400c87a107422c5c46a8acb0c6a35545598e9b1a5a2cc43d48b0680ab2ca43108a531aba01546268ccb0c9e5c7202ace610b4a2b2c4f78b171c0e2bd4559805500b53576594886f162e2cb43f187e91aaa2accc0286c71d0e2c1a437cb2d189a21ba529cb290c4248ec54c8a53010a3574712c3c9104e1414a05936f030238760be8e1a94a723541008e61166216948708ab291ab48ec52940198cfe2ca40b78019247641e454c83d911aa1e3c6ae43d983ee33941ec401982de2ca47fb8b310cfe2b2c70e8081189a36dc3cd878f15ea332c00c8b2d105202141d083791b21387658b8ff71662387441288290f322e0c1e682fd010938760b78b290cfe188446a878f165a21bc703cb17182a2c1c9eb89d891ab209c46a870e9beb30540db43d99b4a20941ec8828916322c45934def8e7e1c3c27987c69bd74bbc5974de1930e1d826efc09b012e19526ecc7711485371e43a88a903b536ee1978db1270a04626cfc21d0432290a6afcac505fa2bca301c6210c063e325edceb117b62f726a5c90510e93526032890087b30f643cc83ce822b0b4c08a4d3f8a06116a69ec431090a122427a8d3d080a4b9269dc67f02de033cbd986a29a2f5d1c58d4a9395261262485c90b10c933be2d98c2c99c333bc97543d99e960f6265cc4311a1a101477b8050995f463432c46e9818e08043744ca1994210ac1804ca78bf620b41008b831abe438a650c53f06022e6449c4c45874a290a61ed283164130ce3098eb5100234fa003c615000d2f4e86c86b9000f318c0034bcf8b921b5a5dcc64f2c311d660e98758976b026c3ca92ae974f01dc70e4ba587924eb44e6469b8a2a1a6a5d1ccb9163d2e1e6578af2931b2c9c5d48acc8ebb0b44631875d0ffe26340488ca0970b52fcb38458b8b162aa25c1c655003a52444144b819d6a159cafa45878b0e2aa25abcabb2a1e378259fcfc701091a6e62380d30d36004c7cd47578c261d5c216962a95f718843138dbb165d2a4e486889a9513311c4e380d300262c9a540ce5d12d6329c290439d88660e7226fc6630cc212e426f85c5110a58d24fdc08911920aaa429cb1f165a271c56947cf9652271c5674759a4ae37bc8cf4753886213642688ea720c102e673080b8879f0f3c3e746a7841e1a9a383c67f19111606b2a8ac0866b04fc19a4093821a024a29ec00709cf3bdc94244a185a2) (ReplayFast.packedGroup 6 0x3814189833726ca2a9455f82bb162614b42de8e4922ca0374310892f05e6223c42c82d302264d4c80080eb07420dc41b983111dea2bb23dac05504461ed42bec5cf0af91ed65918013002e14cc3da47c580aa004c00b883126ba31347d387b59626070432d477f895e1c4a111c0550026203411185cd0b9e07045898d930cb7392455f4223967a2d1c7308c7e81970f247be40559602032c02a8222809b01346d840558cb601545898013002e2d1c55f9165125e309c620894b0f6a23f405e8ad7010a0dcc68f465b8026005c02a8b130a5a2c042dc81c129b624cc61396e680ab004c00b87c5164614cc0e08b010b8a536c5a3893319ae25343bf923b15ae2afc15f865b15da01544c48b4e8f8b208c701477f8026005c41891b516a91d1619281ed08be004c00b8b130b7a14b472480dd22ca070431286290f3e24bc702804f10b20cdc42e8ad712d221c2396cb59169a2d4c5a286730eda2faa2b0cddf1055153604b83cd0dc511763408e5087ab1f7449e419f804a02ac7c688311746067c1ec86c90e5d067e05580170c46067a1abc15513d1067e055819f1f360d5c1ea867f02de1a8483b840f19be26b449a88cf1a82133466985610b4a4ee458243d586ae02ac00b86250c5200947c68831163e27ac39788b10e3a1fcc4d689af119e25c47aa849120ee0c94c09839114590d5e01280ab1f1a20c458f819f1f3606bc16a88b10e3a02ac7c6819f1f3606bc16a88b1004a20c408680170c4a18a458f872f0fe627ac0f689af136625c442c8f552d62063c2488247037e227c452887110da0a8413d838d07c50b5633f816f0d45067e05580170c4602ac0128f8d10622c7c35e872e815702ac266819f0efe0212055c19f010a2e6c0198337004a1fc4009883901a6067c04283a90c4215049b080531a220b541ab867f0d0a532c83b80530026034c7b78f8713721d14159881304261dac055943b256e1c4a1abd0b3010a004c06986210fc20a942a684ad20ee046c7b3876b08c10b5600980d311624f9c8ec89b91ede41da0cfc01301a600943f888390c4200cc0358541033e22c416a82d111be0d5c1ea845d1b720cdca6a81a7061613fc1d0860718ea04fc4d386810e59117631080250fe2004c41c80d30066067c1ab82d507aa150446f83d900a21f1467543d580661504035808b25b6181c27f845c86af00943f880131072034c019819f05aa0d5c1ec805107aa1f1618987e70f8a4f9c69e86c327d11f1683b838907b221bc45843d580660b5401287f1002620e4069819f06ae150446f83d5034e04521eac2d10c420f54aff914d074241dc66f8c75134d0f56168808b00290d5e019854111be0b44458806b0026034c310833726c2535402983d501160c2c1d0835706c631d453e89a70e5b351c9f443d58a82181caff84f328750b5600980d327ce004c06984cd075e00943f888390066067c458872d23b1067e2a0806b0c424dac7ff90b10e8a08bcb2382d50e2604fc2559077229a337c00e83a1135a09a46f684cd18e21dd407588a2804b1884012819f116233947c687c5010a00cc3f485cf07a91f160cf88b1004a1f143108ce52a351f16266877fa0ee1dde7b79820833f0094310819f0eee1dfc7c689430f8a021426682c706f2005c1ec831b0e5e19cc63388d711c60d342ee894692870e84414477f833e0f6400980d30fd24f9c01985cf0d9e596a3bbc19f07b21ddc3f4824b0b9e41dc1c4877f10df004c069965b10de1504009862127ce06e4b50808507420b443f08ea3127b1a0409f963e90df1b6c9f4477f8c423e340fb8085002e1ddc3f4819f04960bbc1ec8f6f110e173c2d288d50c5218947cc8af3074a013443747778c4200cc7c6801703ee55144d6893511aa41dc8b28b04833f067c00980d3247613341d794b30e5b13341d794b520ed067e01286211f1a067c3e28084833f48ec26683a30fd60c4c7cc40258efe0f6491d8025033e004c396877709991dfe0cf872f00261fc43648dae8e5f235458d43d991aa2a5a0cfc0250dca04343bf80850e5a4a8c0694025916223543bf819f1f1a4b3c0128032833f22c446a8b1b0efe02141bc872d0c42004c41483d9002e0e842668d1d1b4626b44d99077119e37b442c8315013e4eac6159201016217743978bb2804b00940cf477f8e5a1dfc00980d300661fa42e7965b27ca034c36393e68eff18847c68829104a07dc1e684cd17061e644588777802e1fc45d188d513d62c6c3398d230d161fa42d28777123a1dfc49e86c7050e4a340598491092a29623bbcc150eed24f6582891d136922c646a8b1c8e5b1c643108ba30e3a1cb446a8b1d163222c433f86a30d4224f47c688252f661e6490d493d833e00ca46ac62d0c46034c00980169163188458e8b1911623e344148825079a1e645c148b18066150416a8cb28f7f01343df886f890a36ea3e2c829104a0f343ca8b8287ab01ac2a0936b21623ffc3a2822f2c8e0b543898e8d256e5dba0f8c3d503e11d962a0860b150e04dc8b18c3513fd0f563b983d48e934b8c22b85030e1d1a6630a805c828b184c75a860b267e05145f945bf8fb615c22c7c51f091112164408874855f055413440198b9e0b447a2853f0b2a42cc22982f30202196404b83c71c39005e00b8a9900322c9c3618b2880b32f6c9174017802e2c1c02c8c1515ea))) (q (q (ReplayFast.packedGroup 6 0x36fc4cd8ccb03dd126615f8eb3017a2b3a226c8310026005c3348c1119ca1e3c3108ccb0b22020441382912a821c6438b87f90916444a184c0a90026005c182c52d2f810bde0db80470152004c00b852d156e2ad435e8abb106202f46269291155a16e4bd841b7808e067c2a993d702762aa44ec8ab0827702a40098ec9002d039e4c68b18808f039c02380a9033e004c00b852d036e252c09d41b786e2004c00b89170bce046c4e695408277067c6fe40e7808e067c09d40478152011c730804701ce334c0548013002e14b444789ad126a36047a792612f55011e07380a90026005c29687f10b9a06dc418804705ee3452023c2d1008e113449842f7815206dc41885cd01ce004c00b852d05ee0f24b7789ad136224d44a7902f1ec50bde0db87e7015220c42e680e70026005c3f8830b0612040c2c981e5003a4de40389665060a26c44f6894f1eae3fd20dbc0a9036e502c4cd8e4a836f039c054907900e2173490780a90026005c2968d9b205d041633f816f2f860b52073c55301ce0c4c7028cbb0975039e2de81b70152004c00b852d0aa61fc424c82d10792039c0a380510976173417b85450fb604142078557126a26b4adf454581520f241688013002e3a8c46f82f30d0218846658101068e0c4408d828f2242264433844bb836e02a400980171b9e483a0a3c3c905a20cdc7028545028e0c2c67b88de893306dc05480130aa60214aa28a4b135a24d46c08499066e48ec7028a0c893302a40098553010a292c3648a36836f15e417780a90026005c47e88311cc231343f585a5062604440428553146e28ccaa09545135a26c44d98889129e216471087ab0c4a1efa088c831022104ee09d87f68153034c2fe80170c4e420c29680a9082206dc345849919be0e244d689a71c5a24d461088f9136e18f42f185e709d621d443588ff112e1ed46e487c50ab912663139083010a37fc1bac2d1102a20441d0876b1f723df439f837b0cfe32cc3888b7b019a08d40648e1a836f034c2fe80170c4e06dc4eb8ab5156e04ec732964f22ea2214069862706ea196c3c38276836f104406985fd002e189c841808505a206da1bac0d30c4e38020dbc6270a5a1fc466f8389135a269c7168935184223e440a89b70c7a178c2f391e1074213ac08d8f2d10e2226c8a688fb1922243403c87b5029237242ae81270b720fb425d82c5083e441424c40a98822154c411819f0066005c48e80a9036e26e4aaf8c5b122e0b443fb85e706e2477a0dbc823033e154c019891d01a6204482f8cdf0aa600cc4d689351b021dcc7a740a981a6208c2a98033033e0e84a0789bb137226fc49a8c5b129e36049a68df7036e4a4c05492ce836f034c3f885531046067c1d0940f006626ec49a8d811372316c9a6886f08220dd40db486f937e253c6fb8af301522ab2411c823134e30844d6893501a6154c01980171b0214b43138e351e9d208e4378553104606dc447ccdf2525208e2a98cbb03fe208c57e486f8822034c2a983371c0a32ec01980170c4e208c57c8afd155a1dcc65491649047034c2a98033002e189c2968823124e3602411cdf7129a24d47f78f4e8f8b0fb425d85b9083d1ed6058814b024d1e3609486779922226a32dc0d30c4e37fa269c64b0cc510462a98033002e134c20880d289a7154c019801701a6105e3138aa91bfe495a208ccdf18a23a7a1bac83924750bde009878c822338940fb40ed8746154c65d831d1f32015408880ed138e3e3c0188ab082230c741d18f9900aa0804163852d15fa04440188b392f622d0a076c5531976104457b8af913c60c741d182c705de14b43358adb117a32b446b88f1129630bc0ec81d705ee0f843d58cb101da0dd41bb891088230e8c163852d1eae36444a6894f06ea0ddc49a85570ab230343dd8411082e03544348847166a19dc45e425b95762ab45578ab5125a1eea05ccb0f04b614b46344055817200cc02a8e0f1626196c00b42d39372245c4dd89350ab2052c2f342778c7a26dc44d40b984ee134c16985cb01710b4e13b82d28e8b3544117813f0e2609a4255801c84ef09dc59e8b470e8a173c668474584ee2cf45a38cd31851192e65288712c51134e5aa82772185123e2748bbe84ef09dc59184d3160201545ae93eb0b5e3794247864b0a822d1cafb874505a232cc5a78993066e5cf23a2c27700aa4fac5ae808529923d644e0885921ed192e02a801716ba09dc5918abf217a2bb4299848f1bca134c58085af27d62d1ca6d8cd7137636f45a7867f026a2752247c05504ee2c8c2698b010b5e4fac45796b284ef123c55284d304ed123e3258055091e0cdc62a8b130066005c707865b8a5a196a247c0550172172c247464b96aa5f8c269c0550e8a313441c8055157e134c58987b5081e00cc707864a8f6b015426987450f6a38149b28b5d06f63fec0198b5f0a12383c65f44d380aa1d142e687b51c0a4d945ae853f08622de45cc8ffb16be0bcc28484d28f6b1d142e680b88e8b01549f587450b9e00cc589891d0cb51d1602a93eb05a62c8c3f79365157e34f48ce8b1285a7379402ac013002e0b4c56b805503820e4c59142238b9e32e202ac2d3044601540098e050b9a1d1429f8431207a157c3a983388e8b0154626883116aa1ed43a28abe8f6b015462688312bc50b4e11180550026005c3e28b550f6a) (ReplayFast.packedGroup 6 0x17243a243c381120f0a3a2c1a515aa133470c46d78c6a34ca32dc1a52a2913ae0d28ad5159e13ac3658ac489d72b3c2d284eb034a2b5433f870089d7196c4cb8c5b09d62b340d286bf15a913ae2758c888cb7069456a8d05155113ae38c87470fe62b5a0d2c4eb159e06945478d2f108913ae0d28acf151e2b1c0238ad704021b2456943298c161d943ff89e0834b13ac1948ad70cb6172c0d28ac515521b5c12641a589d614fc2e58ad719022aa41268013034a40f421887530abd196e1948ad7099a196c56446d786522b5caf089b11cc2253c7ab8ad28d3347d406890728cb716cc710838915510ca62758201018e133456485b3065225040098ad918e61cd2194caa909d6031c56485b3099a08045698acf13b62f04330894d1292233c66b8c21185a16142c18c150b9e111c222882d15b239c49988fe9002e0ca407790d3159a034401344eb958e00cc0238acb15ae14b42758ac5155239243138f29099913ae56380331596011c56b820115a614b47ab894d126a5c1a130ccdf16fa0e2461589f905da1f5c16185e70bc638b40a584eb04c106960238ac726ba39d206dc63515d6004c5978e8106e21a6475a824304c6099c06d9321168a196c5a686730306069401b91c1003a4c7c0b28b210a662af41608a031b2e22ec48a88bf215e31142f141a58f921e5c4b5906120b62b540098b2f157a2cec3468aa31c1207440f581a7195a06942998c3c8d1b312cb6b465b8f1e209a06dceb504ce097413186990c2a18d474080130cb6511c06d878f19c24c2c2058d288cb70f3c0c1d58b17a9036e5a683a10d32511c664801d24c6060c32d8b450ce6416c56a8aeb1f16036c0e88e088cb7004c59785290a662c842ce85c912d518d699c93368bfb0f341e5801d0f2a1d045ea84fd0e260d5440345bda75e38dc18845b99c2e2c420ecc1d907560bd22c9c9a110b20eb41f0431795aa2bac5888b2f157a0c5c52d457f9fae26822a2c79b19951276009849d1616303c0238b47105a2d0c2a28c4d006244222a2c72f1c922ada24ecb43093a20b43d48c1515f23d5c4a68ded0dc22a74018923b14d112760098b47008e2c2c24e85a50b66171458d8af90a7e1fbc686843116f24b945278ba70c3a1a0c8b9875303930724830449d9686011c585849d0cc2199c7ab8621033e142457c85cb0a7e2ffc36b907325ca1a0ca82449d9296316c24cccdf156d11e634187dd1392072453e8ba688e715d40688a4688c749c45a3444d8922178a217c99f129e21e20d9c4d10f8d023e2e493ca80c33d640478061002d023e40a88112a66583416883a1006615040d9842f049a0cdcbba85cb1a36023c18541b390222054a99960d05a20e843f88dad19be26c44a789ad10a220448838815076626dc1c48e210cc617142d2864b2e8a15cc25f8431036510be54e8ee7153d0b560698cdf135a233c3f88cdd049a06e404282d504960e2400b8061102a0e8412582f7057a0b448098a1680c3034c66f89b310b226c44a789ad10a220443b58815076626dc1c49575220e0dfc21788711182002c02f80610292295c710866307ce14243258463053a4e2c0d9d74300e230440dd8696801709dc6488cdf1362253c4d388f9135a233c40a83b30712098400582c3024e0b942f481b309bd10be08787831681098666f89a711f220541d989b7071209dc43a8c911356179c3da826085ef36b42b882f70ae50b5612580d30fe20e2429487df0a8204cc00b81b9010a388c40a88110c7a0e8466f89a711f2178c8f085e709d6046c13b95ab19220e7c3da814904c347d41628126849b034c1c4804719a609343ed87df06121ecc84882d5010a388cbf5960c849b034c3f88389008e334c184824d085e18840cf8e730b3a2edc02c83fb01d61354750843714ee0984545442f9c460e240698cdd158a1714710430980662b1c6429276849b334c069824d033e337c4d389b11842253c66e885b159109363f88cd301a60e24401820d01a61fc46698803049a1d8418483a109d20f5c0528bf51de61884673871900e20e6e0e39060814b007432c859d25fa02942b8857319e637ea106c24d0ec21fa441c8cd3065242c4184977b09d20f5c00e8fff056208d4217932926da08343e5847308f20e6c2b9442f9d1a37ec657952d0b390c2629f8dad0ae215cc0d082f789aa18740ab8bc485ab034c19f81b91ede334c4dc8f50852b0b44035854121623ffc6da8f451e4e1d1499542618856150402980d3100601645ee8761019e098499580a503421a7415981c5052a0832164c433085610c429f801301c219fc3f0874909390a1e11b8ee31e5a10e2102cb77019d06de1d996a082770ebc2bf4105908e243a07ec0570e1e027410940a99966409c531408d906218d407e90de808f011c0548013002e14b42a981b705ee04ec55b808d106212ec6269291020a2ae44c488f1246d023609d8abb008e2aa455b89d705ee1a2c0db80a90026005c29685bd0612117c7028339011a2ae4a4c8673050e26d44d388b90922125416482cb146902361268e050b9a004c0b7867f05aa1a840e18205085e298c04692e31a750c2609d920e85ef011c17b8499089a2b3c15f8389062a0c243468c2a889b011c17b844d093219ac5f38308893355f4495444d85ee06dc02380a90026005c296844d09320c2225dc83103df)) (q (ReplayFast.packedGroup 6 0x26e449a8917128a14645c98bab0ab2179c068811b02c514664058395267e486492c8519093e11ec6bd49458fe225124a3c5d119a5251609a867f28fe1a824a1c82d0d6e0312431c147066e00cc06987ef0b4a32141008b0f16161dcc5bf414780aa011c4318033028e2c244f38017066e044458580d3190a1fbc2d28d012c9e1fdc8ba838d110a31cc4a0d12b04ed218e02a80472a06051e02a80470066005c19b82d10fc6334c4a085a50fee26b466b8943114a0f240a3830b10c62c124a1c055008e00cc6428cd30b4a01547108941808e194249ec0d3002e189c100810d102211be4df894f08de034a498c52d1d5e2ada016c02b005a0bb230ac0230a861ecc200840ba4d215d203dc06d018a3e3410087e3114a24c4aba89b912da245c329861b021a0b4440086150c26051409987b30d12101c205807b1bf6128428385230b9e2eb203dc0170236050c2f3807b0a66085458f8b1d17e22c62498c201124d0316100882d0189249e3f587e9066e173c68a48ff945a0c541f38969070a16d2454c08515d522960698b5a892312542488a4c90f33ad42854327864e46ba42ec2b304d9208e1c382e68f8f397c47f83711db91d964428d52802f2acc00b876516610fde39f867f191207c638792b70f8d06563438d68815326a41628926802f005c5978b290d7e005c59783f71566208c4ca8c211ae62ca46ee810f10ea22a444d890d10e2217443c899f05e226744b3899712da0c9c0ca8ae1101a2c9c45286211f1a07c44098d0b075e02a459586730d9a076c64a86cb0d8a10f457a804f165a4e3466289570231076e0ed8193001e35e2054c2d10e8e02a20f8c3f7164e22944068f8d002e2cbc5598823132a30846b98b291bba043c43888c1134221645cb8997193e065457083270ed6203c3b9877d03e22cac3a8867f0e2208dc53188df15960afc5dd920112a922965948ab310462654610819515c2005c59783f7102a204477386c50742342c3b58b2b165a0b44bf587410cfe1c445b0807d06d221be78d933e9047005c597832710ae3ccc3f28b07162e170c4378af515322f4c41143f787ee2aca23bc47702650fde594876516622ccc1fb8930892f1a0463d4105820a125a1fbc6e5002e2cbc1fb8ae1114a0afc3628acb165a0f2441791c103de16f441348a58ce6005c59783f715c20c9c53a8017165e20bc0f78b17114a1b5e41786d692631d945988017165e0fdc5708b33165617f453a48a18e621ff4450490f90162286445822f1d6917f63c7882f0bfa209a422c2c5108d1d9600b8b2f0c6b081c838462b94c608dc71345938ce24ddc11a8cca88ef005c59785c708ee2cc448787e50eca265a23bc017165e171c99984771656164c599862b132a2282315cc211b7a2ca22c9c5930c55051630a81448b27005c5978845266620bc5598d330c6a164a422c017165e4ccc7998ab288ef005c5978879108a11dc450c90f0fc9211634380231ca624c223bc995127a21143f888a1165214a455983f715c208dca0b83c908ee2b2c59382bf2de1211643c8017165e243c42287e490f3005c2e38b2e908b2cc400b8b2f1652211443c89a110b22cc4487893d11420e844a08c0915c125063438023002e08dca0b87991c4e0104412873f107921164228b2712823a8c5704941932e41ac559493d91420e845948687002e2cbc5998931046e243c3628b2d127a25044ca8c2110261dac388873f10f125064878017165e1f942d285c30d7e2bd49728b26927b4ccc2e38c7891432ca400b8b2f10f22284498c19515c122864508b29002e2cbc7be878f14e922863438023032a2b847be8ee32ac6055400f8ff10cae3d2c219837a8ecb3dbc559439182aa007a0dfc17d0a9906561fb8ab282531b0c6e340d787460dcc15f8997132a327c4718b9713ba363c61f82e7032a0d3406b81670252246444a852f108d017e1c4805f07223c1c52b82c3118622840df450b8266142c3b2492d85a223741abc35706dd249e29b89188caf588451140c1826601d4219857524d24254060836880fb08d4117807d003a127c97086568c5718ac596490f802e0ccc59748ff905e1d446d4922909aa4cfa07bc0f71351231e33f88c691fb0d9c1b7839713d123ae1688293052e09a41b383570621228e1ab836687ef18ac1b9833f002e2cbc19388a316660fdc3c6c8bf1cda3d6464d83e101630dcc16088f311e2233c47182e70696427413e816b0162052c3c648bf86e60c9c5fe48a3965a005c59788a30c4241c44cb89a11ede21645988945113e2b2a452d1c5160d18ae00b8dea8b272b844cb8f6f1662268442c8995172e327c1b98017165e0c9c16087a711461884452889f15962ca41d1859303b21b34315920113f60f7a458c8c10555229600b8b2f064e2b841b989a110b22ccc1fb83e09047208c59348a3802e3864597489fa3822f541e745bd87920b443ca9053131e05f42de48798d7e2c9a437c0172055211600b8b2f10471afc594480385ae59f218bcbc1142623ac0238ee9062d1fe65898d6716210c5e5e095411aca0c5a3e2c9ad134e37b4610881530051efe84a81df06d91e6e3108f871f1913fe38a87111e9613fc53f47878d06328a396d5c70e591d96099856f0ae210b472d80788e9301ac4f08761027e0dbc8c0823500390ca6398860b06521d844c1465b8cb6) (q (ReplayFast.packedGroup 6 0x6ec00a80eb01160114a82809d04d200742ba876b093e133c28341bb84025dd4237407b80060b443d982010d1201ec30a83972e2104d6669800b00aa00b4070838b023f000c16887b3026608049b085cf039621e4039811f175a1a2208fc3950e9e08bc1368b8505710386005805500060384374857c81c3002c02a820105a2000c016813319661ecc34087a901a632847c6920f01c255d419b97750fde26ec3ae8b81119e202c99f8433064a11ca070c00b026900b6005805500060b440a2802d01c22f5c29f8223023e04d61c5805481c300b4001800b00aa0384063811f866e0452070c00b00c100b600581e3005a018602a820121ae4fbc524402d8016000c1688055034e1f8429f86530346066c0a2802304024cf401682232686186c22c87ff0eb6237429184b50a0d00b600182d101c219fc3d9823709fd006629f82d11e8a42c4080400b81a6018400582a900324b3c2d986611296316c447401980061fc4545800b80c2034c00b800305a20cfc00c800b0b96189c06980711c7226e440882d51f71002e0388ce9033e01c40698017102a0e843f9800b135a03ac66b801701a62044016929d22f6169416a400b833e01c4069830b066e1fcc4d689a71362233c4a7800a803301843f8800305a23d1409a89d50d0e0064796811f085a43e426789390ca611640dd836706d208d4a9697fe83770f1c1e281ba823f006400187f1026a27543ed82d11e8a073c08f856f05ee2edc26884cb078e0f1432984590375047e3f881cf00323cb4001813513aa1a1c3ed82d11e8a01842e5865308b2014c1308575212a36b4134836d078e00743868709023d098600185cb00ee0b447a284d1099615a41308347056a0cdc3f38e5c856b0b4400a830b247649641b187c10e250986045804504d206ee7ff85070039006600187f1026a275434387db05a2034c00c819f0376073c5d785a504c2014c15a85750c3a055c0b083690742322a15ac00305a23d1472d950500f2005411782b30f7e084a130c003175e0b447a283370fce25ac5408263174e08bc1b680bf0ae9073e0018c810b9e4d9473441bb80061fc409a89d50fb60b447a28061086e32049b085cf26ca0bdc1e383c51ffe007428e84870f964b8c17d82b48033000c1688f450fe2006449c855e826b018400182d11e8a1fc438c87431aa21fcc4d38c21026a00644e7855e826b000c1688f4501a6067cbf588150f6602441d0870306dd047e28d850680c31fc4001806101c219fc4ea40618fe2000c03087ad107228aa030c7f1000601842188c810b9e4d9469e8ffb0a3e157a030c0d3002e189c0018061066e1fbc62a85a51c9a047a030c00300c2172c1808bdd01d604d44dd89b91112316c66f8a8d155a01362e2804c826b034c00b862700060b541ba406181a6005c313824b023e388c030411f956e0dd460982f8805b2c6cba38ab11c522e2a005c8f91842092c005885b1561002e1c4802d04c2047c54d8b19166e14cc005411f8376216c54b409d802e10d46ca4003826a01540e780d3023e02740238a9513ce00cc00b8c85155e0c8c66f89a71366308447c885904c20bcc0d7959d161e000c58441cf826a0154023809d02222c3c0e789b310b22abc179c0470712547a0e7c0470363337c557411f813a04d402a8047152a047c0d88111161d06c60238380823f04d401980d300aa011c64280d3008e4aa43288e2c80173bec66f83890646269c7168c2111f21e0c00585e70bc6098413b811f092a06c44214135839e04d4100810d0066031445b80d2826b00cc0e7891d040202741798135080a1fec0698f8d27ae504c5bf8e4920bd101604e8033123a08041d083c901a63e3440a89bb126a0ee4a15847c826b0bcc09a809d0066073c210851903d20bcc168805108f610143f083c71d7a007427c848709060ffc0648d25002a1f9c35b4519878a23aa23dc6fb0d0a027402881cf27ae1dac019842105e608040f4840507420f1c1e48ebd003a034c7c684f91032120c4dd89c1081e349449a885910160dc49dc981a880b0b442028310884315448594405806623ac04e8051039e0804168808b11fa558c1b4870908f64cfc3f080c924460ffc21084051e961f9c0fb447d9b022c3a23dc09d00660b4447e8c3b046a07a2183d55b16150bce04e80331475073e04e8033039e28ec06281cf040202741518d20839f080404e8033002e073c08680c501a6189c36a8931102226ec49a8d771b01073e09a85cd0402027401981cf060e237c858868505e604042ca845308f6025c1e381391c3511ee0218659105a3692183c2010c56298c11b81952972045c47589430f45073e3a78bab039e11ec3ed8a630a9208dc4018ee3297219c418384530b423d34020447b97562e4c16888df2162051e342870301220db209ac2011a2a027601983372eea051c10085e5128624f409a80311c0a014c2378a87101601cc04e925888df0e5490c9258826b051c3f885e50066250c49e82d1128e218c2378cb320ce04d433f8edb019111be0a3894710c6022c2f28033128624f466982012eea0cdc00b82d108de0e8468d8f1306d20adc92c933f175611ec23e85191af6010c251804488df034c237940e90c7051c4a385e5128600cc7c6893d19a6169400b88630a5a034c1009775066e0b4418583a1078e503ca6a80a71376) (ReplayFast.packedGroup 6 0xc005836106c605ec7a2805b026604fc05f87b3012232cc00f80e1014a02ac5c9861309d21dfa052c00b06c6016c09983611e8a02fc3d98cb3000605ec00f80e1012204fc052861d093e4c6c38940e18b7e15d42e79038814b000c005836306c23d1402d8133027e02fc048817b003e029402a8cb3034a022c06980e10e261c6494982a9141d02966a88713014a0386257921b099615d2052c4e909fa2f9202dc00b06c642c42a083611e8a1a1c5c78075144605ec001801f177e01042748ce501560382005c00b00b642c434382371e4a029421c8195281a389ca0b8f2d04021e8a052c05b1e4a2eac38c8371216214fc11b86870046002c1d0857b014a505c3cc804119ca03860b792dc814b01540cf8ce701a5016e001813300b63d14342835f014a172c1eb801f0e2e0ff42018a4f18a615ca052c05b1e8a0d7c1a9868500160e8400180a504021cc40558f8d1bd213a407087fd281a3512070c0ab01a6000c40a89bf129e26ec6f681a5150e426c03998090cc2169443c86d314c9029602d8f4506be1a14005800300aa029438b87150ed6007c38c83cd01a633a44ad40a580b604cc00583a109460ff4254808b175e034c02a85a5033e322a045c3cd0796010a02dc13300160e840018761019e394c02d870d06da0294088808b1e5a12bc27e8ce501c104461b8813300060694100873101564cfc40080d30992503c2ba8bc1137603442c588cf1e6d02963b081331ca6016c386836d014a1cc499f8801099248ba052c5cb0ec204cc729805b0e1a0db4005808b1e5a0f2c66592e30b35016e0998e53019e1d8400583a1000602941e683cb003a02ac02d88311042038602a81a501c20344a82877517fe2ac483b8a5f07b9038602a8133034a0d1c07580e11b5e3a6c8b740e197720b6202dc0a5079a0f2c00e805b0266394c3b080030b22209427b80e106da08bc3818111093615a43f441118266042c1a38e5b00f2136c2b587e881c3029405583cd00b61d84099800306aa1c4c2bd8e5b093502ae4168730814b016c0998e530ec2000c274808b2cc63ad4052801d02fe523472d8b93150e0d5438940a5852237ec5d587128117000c27481330ec2002c1d080550116172c1eb80a48117034c0cf87c519be162a02dc1331ca61d841d080030ed61c2400f836d079a3d2c1b880d30402499c02a402d8b963b5200fc76f1ba1002e03580130742000c27483db1ba2007c69a854121620ca403580130006195402c85cb0015007e00980d30a8242c4194805500064cacb2381a906e2019c3fb8f89134e17c46108815033e172c2cd909900170834697400385a2000c00580130a8201ac069801f1e8a36d48598cb326560a5409f822f229a09a41b683a1003a0dc463292931fc64b3a00fc01f011600b200fc08b001601b402a82d1000615043f0801301a6328402d83a1003e31d45d0920e80b71a04341813f0dc6377c1ea401f8016004c036805500060b442a087e1003e022c02d8ca10d021a0c09f80d300d60e841e2830318ea00741a389a7230215b472d81f50fee1aa41b884788117016c9b2800b00da0b4400185410fc2173c5fa8073175a022c3419073027e36b469e83c50389022e070800b00da015400980030b9e2fd403980ab24e60b442a087e10b7e59944d789710356069c0c580710486007c33480d300d60cfc1b795d706220d9c045837104c65864af980430ed609bc71686330c62226c45982210de21c8a070c00b00da0154009805b0006173c05585412cca269c610936501a60e84a5c83031f0616740cf88148157000c2e7800b0a822fd40398bad2ce9016e0018c810006002c16885410fc2007c01686830d0233ac3f795050fd6016c2b3833480b7002c16880030a821f8400f806d002615d4306883903ea1aa4ae68478805b300400fc00b00da015400980d300060cdc00f83a10fde31542d280ab18ea016a00fd775066e002c16880030a821f840358d1b06161b8c09f8407296e022a005c2d100160f2400f83372eea4f34185802d0dc627a4062c07302aa3e52016c02d00aa002c1e482d1003e0cdc1858003279a04cc7a280192a5a54140cf89cd06e203140228570818b0dc40b0861d09aa15cc022c5a51c4100b6005802d0005007e0058003003e00b641687310189007e00f802d00162e9c04e83c905a219c44e6815713d24204188401f805a002c08883c900060b440a28ba7008a02744e6854b02ae007a04ec161073d01167718687046e300a016c00b0792250c016804500f73b8cab181550af60a1a022c00300160b440168943079204cc3d98cb31b5a0bdc75885750b9e061c92581e91e5a2e92016c00b0792000c168802d0f66011403d8101080248ba03dc08b06de45343718ebb0ac10116005800305a21ecc099894307920c2c6d682f71d6215d43f3840103ee209c1e89052805b002c08883c905a200b41888a831dea386c0aa854b003d00b6005894302220f2400182d11b5a00b47588106805b4edc0c09376802b068c1ab8ef480170384016800b00aa0804069800305a204d42d285cb1f1a01ec00a8eb51e260e84639940e802b000c005805505a200b407081350b9601ec7a2811f0f6604cc00a8a871016396c0f98574802b000c09a85cb0016015401680e1023e0b4403d8f4508b21cc43f380530ca6169409980d3267e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de202dc0450dfa015c01e876b000606948b1812f0ede3ffc0698f8d102226ec66b83af01ce29943698de880af42c4022800b0006061c7a280570dfe1bf41b5826b00ce2eac02d8427085601e43b481cd02ba1e4c3dc87bd0ae207ac23a87ea80b715d40ae926880af002c02281871e8a42c402b80e100b615cc2ba80f500ea1cc202dc42700b601e207ac5cf014a00f47a280450ace18742518d3f1bc103860058045030e015c93440a582222e7a03ac8011d6a08bc1b54057801601140c38685216200f4001805702ba057c0ac836b0e92202c5e5870b01c2108c215856b00ea01540cf876b014a0692070c00b008a061c7a2803d1bc2293c281813480af002c022818700ae0ff438586430ae9015e039800b008a061c7a28685216200f400181a50e2a54040888359002e015c2e7805301c202ac3b7878f0f32015422d819f0bde261c4d1856702c605dc07a882881c300f40058045030e1a1402b85a521621c54088876b01a63e345bf4057a162002c02281870d0a1c540888073007a1dac00181a5149e15c410284231d6a056c02a819f00ae01d4052c0d30ca606147ff8811259e13c47fa40758ede129c3f44057807a000c084403d808a002c001853f216200f402b8091030d015e29f85cb149e01d40bd403d80ae14fc8588045001600f403c802d014a03840c3c7611c2a394a070c53f007a01e4934802c814b02fc7a286850946560a01ec0570a7e42c42e5800b045e00f42b78eb101c2016e3ee876107fa52ea01ec00b0a7e172c02b803d072a08bc03b805b229a1d845cf861c80b7002c29f85cb00ae00f41ca822f00ee42c41ad80a50c3900f6117836706d61f743b094bb173e100c01e40578a7e172c022800b0df6047c37f936d1ca60dac02b8079172641b467d85cb0a7e0fec2cd85f3174d015e039864303a9011600580031efa04cc02d822f008a1f743b080570b9603f408f8079149e05ee211842b02df0fec627411f89b2135a07ec70f16f6128c527807880af016c022836506b21d843ee800b1efa044411a822f0266000c07e870f16f61a8425184a900ae01e40218a4f0b9e2f2c4878055033e047c329818502b605642ba411f802e014c00181a5104e20c407ac7e7056e36bc109979f061e14cc07a87ce81fb016c022836506b21d843ee800b1efa044411a81330006047c02180fd07f605bc3fd88a11726194c2ba8159179606120b7c0450ec203f41fd805b023e1f740058f7d022204cc08581358b9e116a07ec05b046a047c02187050e3201141b287610fba002c7be8111045e04cc00185ef130e108c213807901fa015464781350ace056c5e587e9030a20c43294135979604d43f48571106205643298184826b16940cf8dc281fb01143b0805b0e0a17bc1178987084e01e42118235023e010c1b283590fba002c7be81110266000c3f882010ff61cc445086531796014c0c281590ae21f9c07e8060823f047c38c80450ec2016c117800b1efa04cc00181a5026a0fec280857510563ad40698055033e4aca09ac05b0e0a01143b087dd00163df408885ef130e108c21381350fe2323c0b78831104d05be06980170e32194c28387f30a121f0c4d887e9129e1694940413580aa08043fd865328c9047e02d8705008a0d643b087dd00163df40888235045e04cc001811f0fe208043fd873111421d1c3a682b70ca6015c09a89870a0e108c2914135889e0fec029856f2d221f9c1048060823f016c3828719008a1d843ee800b1efa04440998003034a015408f8a2f1eca20ac069816f055a162208fc05501a21c643ee8017034a3dac0af8135023e10fa09ac9870ad61fa441887c30ca6141a08fc43d07f614042b7882b0b4a034c7378f04821715bc5d784d909961c3a022c00b1efa016c11781330f6632cc08f8369008a042c2b7850b24963cb40058f7d0f66000c0228f4500b608bc085850b00b2116409985712a0a396c659856f2496133c08f870d022208d43fd86530312141c0c280428217002c7be8045023e0da402d80030f665a443868669026632cc0888017046a06942d285cb0b9e014c08582010ff61cc490c89a301a6180c3f382090e6a47c487e89bb137e0afc45d894f0a662e1a085c00b1efa3d1408f813302162fdc1a3410b8b9601540cf800b0006169408581811056034c001925503490116005811f06d20dc47be813300b608bc0b08eb500f2015426a8135005a15cc0cf8044826b016c005822f1d6a2fdc08fc05b0006002c7be87b32d221c34334813319663d140888017046a08bc0d28091017e04e403c801d005a268c09a8eb509aa134402a819f0ae616942e7811e826b002c7be87b3000604cc7a280bf00b608bc0488079005a32cc1ae89a3046a04e400e96910e1a1c0c3348111002e06942df880b0aea16942e78055099e067c08fc05308b2141c329882710621f9c15b8daf04125e7c187853303c230b2088c235045e01ac9b5932b003a13f48c08a7b06ca38c202dc00b1efa016c05287dd2eee1d82052cf45027e0dba02dc00b1efa016c05280e19e8a02fc1b740a580b6002c3b09269212a2f1a02dc0a500b61364265871280b7002c052864300b502960058f7d026615c42ba85cf1bb640e202dc00b1efa04cc03c805b1ca64c2cbeb8a2f0c3a15d202dc00b00f23df409987dd0cfe3c4c30e80e08017) (ReplayFast.packedGroup 6 0x16c15f8c7100020c540338b1b03b2298479883c1070a236c65f4067867e000c0d2800b008a01540368017008620347c6853300ce016e1008043241e43f455a80070445011602289b918b6337c00180430b15015e3e78b1a808b000c021800b033e5832021c05b0b96002c02180570402015403884bb01a6011400181a51802497400b8ef30c424aca02dc04300ae080402a804700b5015e022804314cd011602b8043008a4a4a02bc0450086015c00580c700aa01c400181a509764a7406987632bd5011602b80c700aa172c02284bb04990116021800b179a005c02b80c700aa000c0d282bf00e2172c29f83150712011486380d10ae600b402b80c70b9614fc5dc842301161d8417b405780ae010c02dcb09161600cc00b8ecf0086002c00181a5040212ec02a80d300e2497202bc04700aa17941008033002e002c0218c110006069402b880d105a3ca4404837104b6005c2968c9280af0084069404380b6015c02180031a42080425d805508225fda02dc0570086000c3f1803100aa011c5858aaf15e20e2418488a5017a514a02bc0430066005c0058003034a38142e6831300ae00c402a804713ce2c3458593f5155e0afc1268389017a1fdc6158775021a2c3c4d880d9192e2fac38e894f075a0eac12385db11b6198a02bce0500060ce2021c043085614fc2e58a4f154d010e29f8ea30085011600180d30b9614fc00581a5186e4a74795404380861d842e5853f00160114a82857100ae01cc0b0897680af0114a82805700063b942e580c71ced015e022853f2a0a004402985cb0ae215cc02187610016000c3f781a1038a1eccbbd828b0d3a42aa022c0430ec2172c29f800b00062ffc2cf83470a02396c22b8c810dd201140098bf50f5a34bc3aa839a808b40f45d3861d0ea6047c0e440438b9614fc02180bf2a5a004449040438a7e3a8a016c5cb0a7e00b42b9816f086d0086019804700aa0804005810d000606941d78813137e253c6378016803f080402a400b8016007c02a80470042010c25d8b0f13ce00cc00b8003034a0cfc55782bf19be0e2418a8775135a269c4d889b3185637b44b288f9129e216458581d9008a012c1d080570c421894415887511361dac4828c910f6a016c03587d30a72187c35d86c707e501ae45d85eb03220fe4423405b9bda0c5415f853b015e22ec356926e80af0c549c0866280973cc45574045875a325a021c00b003e01540238033123a067c00181a507ba2c12010c01f00aa011c0058033000606940698c8519ba26e462d81b0803f002c022804301a6000c01082010096007c40585e50e6a26ec01982011bda034c00181a5067e43f400b80671b4214b4ade8c0e803f012c00580450086034c001801f14c600841008371072e015c39a89b9122e26ec01980170006016c08d912106122aba02dcded0ec2298c074834701d6000c0d283af17de247c2fc4057a67e1a142518e470fc1010e416859100861514414404b8fc6188402580571149012e00580330c4e005a022c05b001601142f286b7105a034c019891d002e000c0d2833f00ce105c557404580b6002c00181a500960112033c2bf062a33745f78bb11be626ec4dc8001032e233c48b85e70bc602d40b383f9108e22543da8823024d012e02d800b00660804001804b1b31016e00580330c423e3402bc8d9105a010c414404b8402069415f803d105a012a01ec01701a600f433a89b90e69012e3f88ff700c1008600580210d6e17943f8874700c101167d28b0a80871e64045402180420af40058033105a000c3a38201009500864168bab0006008437f8d8a8043007c5d58b9300861f84531882d0e8e0804005803300060084274804501220da2021c7dd028d00863fe8b930e8e2eac00f800b004208d4021812f00ae1d84729836901860c6202bc82d040200cc001804514c61f8415e804b802e034c31381a50e6a26ec49a847d10e624d400b852d11763f3c1dc83150d5a37ca022c3e9034a00f415f91b72af900f67c6891d01a6069439a93d7178226ec49a88891bda335c1dc906304e6467c2c28cd90c7500860058033002e20b40698003034a1ff45c98bab177e32bc38b848b0812100c3f0802106d6046ca33891d1f1a17b448b89b919b900861b0803d02ea008201ec0a7004300840b1401f801600cc00180230d0e08dc01e8bab17263b8c7928157025e1adc416801f091d00f60058033046e005c08b8805105a034c313800b0066005c11b8117100a20b40698693091642c471381950a521a1c10097eb1372245c2f6811b2be2558a005c003001601143b5803d009614a42a0847702663b8cab181550236015c0558b9301a64244349895b091642b44dc40578016012c099854100f5012e02290b100ae012c09c876f01a63ffc067803d000616ac0d2404b80ae002c7a2868506ca012c38a83fd00b6190c851405b80ae3d141b2868500961c541fe84a3091642c4052811b0816005c01e80450ed6187405580d31f1a17a491888108097015c7a28365007a01143b5800b0e32016c32184d9172601540cf861d1c56012a02dc05700b615d40a9926880b71c648588427084610acad3805b1726354403c826500ce49a42b8406780aa015c858803d008a1dac005819f00ce01d40359053076d01d602a814302fa1fcc41489a718c2034a033c0530fce)) (q (ReplayFast.packedGroup 6 0x15c0238055004200c419b85530066009400180af105a011202bc057161601d402c8057004200940018085156e12741b9832500b65474655895e80eb015c010800301a654ac030cab7004a000c9fd88f311e2233c7b78055018e014401e82bb12bd016602b80251685015e010802500b2015c587805b8b96334a02bc6c700ad0116022808b0281016602b845f00c1015e01080570b96334c02c805b00060154aa080250fee26cc42c915b0d7a56ba030c03d0041016e01280210b96334c02882bb0079016601080c70b96375403a4057804200945878af10b9a334cbfa402180424f5c00180850066015c0698f8d1eb5015e010805700b20cdc669923b0ba220b403d4059a7ae000c0428033123a092c02c8003004a0e3cbb44059858203741b9913880af0084557804700aa015c4168013002e48ec5468003010a2ac4295907713ae2adc6fe894d148a0b346ac4057a0ee00845578003010a034c6ff8f5880430094010936100ae47e40108337004a000c04287e300b25c0c58f805b114a004c6e58dae80b70ea47f1405980424d8419b805b00b21faa02dc05700424d8406986c70006021457995391fc90166055882d00aa067c7264057804a2d0c55b802126c200943f180ab0e5e2be402c8515114a127402b892680b3000c0428b1b2a563f9202bc003010a20b47ea8054805b28942f440218042009487e4021804223540288003010a0164009801700ae00b4299805b153a2a6c2d9866b1f7a365a02cc003010a034c7ac8fdd167d00b60108051004a000c0428013002e015c299805b005a2d0c4fe8b38805b000c0428373200223c47b78060804301440128003010a1f8c58d8ab1152e2c7c0108373114a400402b88f300b6233c50d8b18804b000c1008055005a0094069808d016a06949488bc100b2172c07f824d246d01660018085033e01642c540b581a6000c02a9541010a334c9b085a50b96067c05a89d7156e2ab455885810752336c22189b9137e244c3eb85370b5a316c471894f01e60e0c262834d202229b205ac00300b20212046c02500eb000c2b14025805a080402a8003010a004c00b935d106239842d285cb00ae48ec0d28d5f011a007c2998443004a161a016c20100aa000c04287e30066005c05a88a51cc2080402a8033000602143f18017016a229403a80671062173491d802c816b189c84140af98aa020a055c5b30b8a2bca052c013002d023617e8b1a80cf015403380471fe5022e3f690790ba1020e019801701a6189c65d800318e608e203dc0551c0a01d6001808518d626c44a793d7033e1982036c6f11b3e1bba035c0551e7e06940018c1f0109019e02a804700060214a868a1280b3388c7ac4021804242a2012c013002e14cc100883100aa00943af40578006021402b872f153a2c6c57c8ab70b5e01645a1820121c2015202cc7a70db6127459a405794aa004c00b81ff00ae004c399801680af188c001808515fa2ab410083730b66388402a4045800634da021c003010a0dcc16080b8807b3484016c00304020154023802d1616172c73080d32a56000c55b8fbb27f500b61008055005a000c04285cb1cc206e2016c0472e7500863b9953c803f0bbc010801f05de008495d85cb00b200f4016856d176d00f62e582c90601008601085cb1baa00f402a8003010a2e740018085074601542e58bb725ae5dc45ee403d8b963982010c003010a2bcca4d820100aa1ddc558401f80063394418878f011a36dc1fb88270a7e172c6658291051640e483d8a4f1aa1002e0ce8a048007008402280330006011c02a8201007a1af400f4003808a007c585800304023b3a001c00b003e1a2c02a8071008a3a6402a80430066247400181a52f962aba022c06b008a010c3f1805715e6019c9ae88a480d70114021820100aa067c005801f0d1601c400187e300ce2294009801726ba14cc3f98efd19dd019e0228043040201540cf800b003e1a2c0388003034a0ebc67383890b15015e00f86c10041011600f868b00162f3401086bd007b010c00188528043010c58d8003034a008462380d28043010c58d800300261f3a00fc04300061f8c01088a50026015c00f820100aa010c3f18021114a20c40128013002e000c0d28e610b4a0e4c1008055008620c401286611296316c66f8ab0803f007c3f18021114a004c021803d008a019c58f8ced0d8e2bcc02185cf044632042188ef70ea62eba033c7e30042229400980170006271c0d2405b8b9e34f2022c043000606945448b18807b004c00b80430016000c0d285fb105a0e843d48de9163214cc60a869b15ed007e3f18021114a004c021800b0006069400f803d008a011c02a85fb0742016c60889f316322ad47cd957d062a286202dc04700aa000c0218013001617ec1d08de9194e1374416891d034a020c95f86c90006010c00581a507b22a5c5468a9f13a6169c15f8673123228f2022c7e30042229402180131f3e2c1448e800307ba069201ec7e3004222940218013002e000c0d2820100aa011c4e38b04803f2c2c59a8047003e1272010c0030086002c0d2880d075e011402a820100da503c7c689bb126a37b466b805b123a09cc5358021007a3d3c9fe402180b6000c0d282bf00422aba02dc0430016011400181a5075e0154100940f138221644dd8ded00da37a44068f8d021a) (ReplayFast.packedGroup 6 0x10c1e482d10026005404b802506222a0c147836706de23dc0aa8142804b005404d83c9002624b414993770c4238640124033906a38ba012c00300860054009809b079224b4118802502020a4c9bb862116b2343c71c894b1bfa198c3308b110a122f3c7a04025802a004c04d83c9125a0a4c03a401580060b441e480330026011c02d81ab0fc200540218faf05a2004c1e48033008e016c0d587e1002a010c4e24015802a01544e640158792346c91181f726ee1dac18982d10026005402d81ab042a067402183710096040c2a880592666009403885b71cad01660018b59169a4cd459d404b8006012a02ac0030792488c0fb937705a2004c00a805b035606740bc804b90925062023c6e300c2228a019c04307920b440098311008e078c37180330a9623dc062814280670b441e4804306160c440f1804b03fa00cc9d78ccb0b7a019c32a404b8ece3c44b9b403380060b441e4830b0626010c19f82ef26ee1dac3ca801d02ca00cc03887f3135a20d471795c70006004c00b880d16b22d3459d8d0f168a1fd499a89af192e25c413d83d30785011e00184710087000c02582d107920c4402a8ef50ce20a3c788823b00ee01cc12c806b001608544e6830b0626011c2a586a90d46010c396801d0fb6141428185a300b210c45b780830712483a02cc00316c60162035c2d107920c440f4864d0fb61a04542801d0f2a4ddc033c4f70f95015616883c900960c4402a81a3051e0d74371405585a20f241b781550af6000c03382d107920dbc0aa837100960c2c1898311008e004c02a8cc303c607e42a5839f00861aa40a1801d0a0a140c20780cd0b4601ac1cd8b6f0107000ca1087e5132e316c4708a6e80d7000c4068d9316c6359400193dc80ab019c02582d107920dbc18880130a960154a9d800305a20f2441e931c80cf0b441e4836f02aa012c1888047002607d4033806b010607a466580230336015435480990d62168c2ce846d08ad020e023804b00ce05540fa82d107920c4404d8a83052e0a2453189090f961aa426780830a4211ac2cf4083899e3de4290406b85a20f24188806b00f707a414b80759bbe4dda035c2d107920c44341867c80cf000c0aa81f502360dc416883c906160c440098cc303c607e4354839f081e019c51f806b02660e6c2ea82f680d7004c00b880d1b261fdc4d689a7126a23e42ab8f9f0bcd019e6658a630b3a4ddc2d1846d0f2a272a025c3c905a2004c025835706cd012e02583c905a2004c030829326ee377c08085970d02237a030c6e3047601cc4f4404b87920b44009805b0462012a02dd3c500a901663f2899718b656fa025c00300964ddc0fb80590206212400e4059808e012c9bb805705a2004c1e4801524f20c4c07580590fca265c4ca8c5b19aa018402d8b1c80c303ac009917b002d016e07580130fee393c1b888a7139a1e540bc801c80b3000c0098017164229c44578f9080af000c51f404b8302332c0834047808e4ddc00186211c322d62023c04707920b44025805700b247ec3714059802627a403981551d7619c202bc00316b20f24168831114fe1e54892404b808e0f241688013009601561b3839106dd012e0238b47052600743ca800328bd011e1e480130132025c023818102f224b49bb96c50942002c0d593b70f721a8a023c3c905a20c440239377275e05f471b404780060b441e4831116b2011c1e881e32031011e04c82d1004606fcb6283c906160c4404b87a103d21ee40fc80250d520fec7c240458e2201f43874043800620f4413403d909e25fa019cb3d000650e45ac4031846a0f14864402580062d6400981c11c3100860018a0315d62d3409281210921007e0018abd219a2d62001c03d004a007c001808500421f8c01988a500262d5c0188373034a0e8cb9f8f3111e223d47b7894f00aa20b460a8f5715e500f601081a50062000c042803d1bda0e8c742403d800600c40428021034a0e8c8204033806200840d28315000602141b983a30066189c3188f311e720112019c01f00660084001874a806700c40018fe7010900c601081a5063a00840d2801f000602141d180310b16034a018c01f1562000c010929100262ef200fc03d0066007c010803100cd00f601e80251a4100ce0108057008e20b46898047003e00cc00b802500962aec52e80428097000c0108085003e012c0198017034a00f40768f22808f000c042801f004201540238b8c80af007c01e80250105012e00f803d004a00cc1084045816239b200fc03d0af200840d28025008a007c60e8003010a00840d28045007a15e400f81b8808b00840d28003010a0e8c030403d8096380c0228021007a20b4035404b808a00f42e6804b1baa0152025c021034a000c04283a3004a011c5878aaf0aca2a52022c003010a00f440680211e52015402395410fee26cc42c80452a1a012a022c003007a203479480552a821fdc4d98859135a37b446785cd00424a440d280850a7e32041899237180a0b9c0d783a32442363c7bf80d103a203ac14e857317f2302a01ec003010a06e401e8025183900f601080031b0a00cc01e831705465e5201ec0250006038c01080d3010a36149488033002e189ca7f89c110b218bc29a87730cd614b4950402180060214010803d0b9a334c0dc803d00ae011c02a8021105a313201ec021007a))) (q (q (ReplayFast.packedGroup 6 0x191400b41bf895a005a0ddc4a5002d06c671f80168353151c00b402b8a82005a002c02b0009069e3118a2081f314b416940f781f203da0d2c7530cdd068e33f8dee83430b445d2419f86361d620cec5431759065e425806a83230a6c041414f897e053a0c1c52d089904b6072812c81df0004077402f805e28e2047c579011d060629f881682ff0b4446e417d8d064d5a0bdc5c7012d004629f801082f3224c05c41778c2644ba0a2c2d7028905d62e3808082df5c54058416bab7202c20b3c333016105962e3806a82c72dc4041415b96e602020accd030171055e303801682a7140c53f87a505320c420a3c5a309ea342422b41438d8e022a0a0c6810d06040209cc09b026b01d4097c6c9017904965aa941f012d000e0018c7c823f000c34640db8006036a08bc0031fb5044600185b8821b000c3fc410b800629c2084c00315f5041e00185768147000c05140ff80061cea01fc003007d01fe001807e81fb000c85c40f58006343a079c0032c6d03b600196d681d3000cb9640e78006564a071c00316d10386001945881a7000ca0e40cf80061b7a066c00327b1031e0018f40818b000c69840c380060cf205ec003154502e60018a02816b000c41d40b180062d32057c0030675029e0018ad48137000c5a94099800620da04bc00316b10236001883c8117000c57f408580062c82041c003162102060018abc80eb000c5a2406b80062cea033c00316d5012e0018b11009626b449a800316b2498455e404b800608f45ac40479ae626dc438403b8006571a018c5e30bd605ac95640138026005c02580670062011c01d8003147e2d6453895c71c4100ee01d82da808f000c5a28b1b0077188c70c4031808e00c401d8067009653d403a8997044a012c033803b29ea01d44cb806a80eb316c24c8c5b1f9a1fda035d071156d011e0258067007653d4bfd89971a8500ee00180670096004c00b87a716b22cecae38c5911e200ec83c8031008d00ee00195c70fee26b44678abd168a19ac56a82bf00ea22ea018c03b0f1e4ddc0188cca8077000c01d806700961e3c009801700d602044158621010608d444587110e260dc43ee848b1ade046c2f48915136227143fb8b588107000c040878f0096019c4158621007627145ac8aeb154631ac1bc89b11366253c42c8663238e27c2040c06b013600ec3c780130796503414594770d0a12bc26387ca80d71e3c665882b00d6020400e817f0076004c04192e300ee131c95740838f1e20ac7a3803b0e1e1c4c97587db1aae096468487ca810300ec3c784fb09ea1c4c3e58259176901ae001878f199620ac1d0803b00ce01ac0ca93771e8e298c2cd85a301d60204342952d061e406c04185070a3a175c74d84ea810702043ee803b0f1e13cc38687cb2bde2ed2040c03b0f1e1c3cbeb808080d7332c3c7882b00ce012c035408189e62ed2035c3a1138a01660018aa3065e01aa01dc03b0e32019c0258059010253d40408d8d0fe502060018a3f16b22bac53896f880b3000c033804b111a000c02580670e3200ec3c7805920f21fcc4d688351a86011e0238aea80b3000c04083a110561884a6c8e391c3223c402c4081978201ac2e38bc1010601aa03ec5710aea17244e7406b80062d647cc8aea80b3191c575404180063ba201dc7431aa21c64025878f00b202045e481ef00d61f0c03e803b010a3d1c00e80411efa08d43ee868501220dba042c0031792193c04296191e8102162d295a108a60d3c21d40418b4a1e3c5e4806700263d1c00e8233105608d4020871708060ff423f810b2b41020602c85c70e32019c0258081010753d401dcd6316ea00ea040c0590b8e1c64025878f0026005c16893770792188403e87f3135a335c41a87e506260c2c0758f91130901f60338059009653d202cc0031aa21c64033804b0f1e1e9c5ac8b3b0fe626b44d988cf10b201f4698805880fb000c00980170a662c84035807580062b5450195c7157a416c62f8d4100e306d40de89ab19190166001806716b21c646a8878f251a01640358ad5057e2af2035d3770b260abc66540598006019c5ac871900264a3400b87f31362253c4d388f9135a335c19f8d5102921b945908a7100b2179c05d8b4500ae19742c184b9088a197a033c7411b5220bc92287410bfa1e3c00981610732098c12e818326161a14694932c80c3000cb418b448097000c3c7873f00d6065433f97d700ce012c64481330baa03f4067404b8f1e19fc39f870f00d617f4025819500fa08d4009861700c220ac1e6835506be00740538cb30952127c06181630cad0186009867f0f1e1cfc38784fd00c101ae33f878f0e7e1c3c02580130d462e441bd40678e7e1e3c33f8081105e1c3c025801300ce20acbc6806b07920f340ca836306aa0d7c00e80a714c64a0c25484fb093e168c30b865725fa058a035c78f00ce20acbc6873f0cfe31b402540678e7e1e3c33f870f0026193c030d21b06f5016e1c48c97237e388202cc0030026005c590853314e2178a02ac2290f95012e39f8de2808f000c55e82c1105e1e3c5ac95c700261fdc4d388f9135a233c62c894b11e2280c3d38017008e007c192892b22620df431083a5185647d41f38d7f1622137c87080d10bc616947a085290a7241cc59d8a27036a0aac42388c4808f000c4159377047d0096211840c802b) (ReplayFast.packedGroup 6 0x8e63f887d70faa548c119c2bf115200540534231806e04e2102d6b70ab200142ab41cf905e227c2de8e3c836701944bc873c8327046c00a88a50006038208ac5a50082031c81280568227000c71640e18fae189c83a8810816704fc0e786810fc1008608987d701c2008405880b3114a1c9c3928115010211a4094414d839601e2095cd731936226a094d1d900e9045645285530fae010404082c500530ecc1d88e490052189c3188677025500a606e832507660ec4724902f0f3e18c44978029070e0542089c0210aa602c405988a50e4e1c9405c8075025214c42958115075e0ec41d980410102053419280dd110e26e4089810f090a03ea08ac0b10166229403a91d9137624d446780210aa602c439387250172010408a8080825302cc452807501c2008405887270cda22ec4dd91d9114a02c403a80031fd618c4319862d0cda24644b188bb12de05cc1d783b1113621d44598905025208840c9800f192a1b042244129913624343368be31af2003c1f88129192905ce313852d1fd505366138c9f022b037419289dd1bf2009c43286951276156a070c021016202cc393872501c2229431886330c4e021c058866d01720ea403a800323b226ec4dc88bb196e238c4b68531022a087410f80fe822b0d2c6bc83771215040e0e481c1003903d6296939281c302c4059802100ea22946ff8ee6810f0b0404040218d1603d404180b10166229408a8719004200ac0e6880b06e2021c45483a900ea47644dc88e3029a15d42b8810301c2005a0a6c8a511520ea4058807523b226e447183710056048408e856f029a07dc27e81730b921b0404541738c42169445283a9016201d48ec89c110b2377c3d283e3238e32f20a6c37101c3046c070412183fa534c00b411d86863a24aa981f682070d0c87c94ef03ee3de40aa8eac810f07344058371267e229404383a10206039a012c1cd005602c4083817700ea00947734107816202146de807482070b440e6802b0206041c04241098dc6377c0fb4107816219b403a80031b7a1b044dc808b12da1d5c216848b0aea1be484a8ed0820705dc078c08b0d8201d2043c081064a02c4452802dad4201d2012c621021207dc2649095020d008634580f5010602c405988a50e4e1c9438d80b90e32189c01088a9005a00941378087076220644dd89b9137e27046f68917129e2164078801d0cc619842d280c70b8a015c3b2853f02ee4cfc4058145023a040c9d7859c81e3229431383b1103226e448b89c110b226fc4a789bb1bda22a404180870172198c33085090b4a031c2e2805702ee1d94229933f10160514078811d814e2f041f083e5029a2a8477c40f18a7e237c2cf8101080211fa012c02d0d1603d4041802101662294058866d01e222a4058849309ba189c4088cbf1372143448b896d0116178c2f486f90a5214cc08d8215010a05dc99f820506da1f743b08451004903c60168021115202cc452862701621c9c392871b017201d477389bf1382253c3308cbf0d821d9428b891b10e2047409083b302e603c405341218c4e3b9c4dc8917017232fc36087650a2e246c438811d0bce14cc0428529011616944e082d102420e84079817301d633f2090c6271dce26e448b89bb12ca270405c8cbf0d821d9428b891b120621c41d9811d02e617a42f380eb092a14cc2249089192900b605980031149008605988a5036602cc45280b901621c943938021122e189c090402192da245c05988a50c4e02c439387250cda02e401680b301621c9c33686eb114a189c1d488e30462245c19f85e700424a82118c7d70bc20d42016c6f90bc6087c29c802c82431e0c3c286e70bd2048c09085b4836726e46d540b38d16045407a8719105e02cc0418d3301b6369a059c55300820294345852d016203d408a882f0cda06cc0598085006e07bc051868f2f0d06ce0528553105e1c646d38da902c206cc10440b38b4e1a2c05881150e4e1c94336857902161e5c3ca801d0462029429980b10172309c48b891901aa36cc2ab9121057a22a405987810236062c2a642318b4e15e40858cfe804322a4166802081ab245c06a822b892a178a112c445082a0ed206ac917123244841668a24805f035401741158162026c38d806a81930454064830c808702c438e809a8063020455b803125a500de417889f006e332a018c15b0062029402187511cbe21f4740816100f2082413390611865010e0408333157e5fec4cb822480632adc0ad8013157202044eb80a5067e08cc55f8333008608c455487290e5605d45ba8997132a267c62d8b97129e1fdc1c68a730456221444880310fae26ac0ec81d705ea0eb444d86250cc100c648b89a513120b2c248803084671e9c3458081105e1b5c19981ef02ea2abc55890770fca153c223844319ea267c222894f029e1972118c081157e0ccc3f989ad045320d4112c1750fc9088e29688ac80631f5c018421380ae19820d1c791034501160ca8044842301cca78420d8bb21872104c5d90c3108162ec84b28403176425741ff8bb2194a00bc605002d07f62ff801683ef180400b41f3a9ee005a09fc13f002d07ae36e801683d3182400b41e18c1a005a0eac611002d04c6098801683a317cc00b4137826e005a09ec13d002d073e2fb8016839b182c00b41cb8c1e005a0e4c649002d071625580168383)) (q (ReplayFast.packedGroup 6 0x7bc5e0804d00b60202026c7970f2a207c542801c803f14fc0358173012e1e9c05c8015115231ac4d689b11366233c4a78859009a07b401680cd010203940808cc31996167400f85a5064a017c1d290e100de199a026c097115231ac4d6888906f202f40408323185606bc83084970116039400f80c3140201320b9c82f10fa036c72f40e98f4e02c403a8673004a22940528023004201ac0e18097105e21f472f8161041203a40f78e8081d3020c2968075010a042c07493d702e645744a68e7b1a9e110c223814e8387008c01288a50102029404180b100ea19cc1824173a7ae5e1a060c3ff12b9016605c8085021620fa012c0250106008c010806b01621c6403a800300b205cc0e18193043a025c39587290106000c0588075032601ac0b9821d012e0104060421d835219cc40681b3016a0334102862102063b9c15889b912da074410e81d50396200403c81c7044e217210ec80b002e4cfc245845d098e1be43b087cb042a0a641b741d183a204fc40586812d0e4cfa102c0cd03f204dc09f868108ba1a8432684d503f907e60fb815703aa072c22e84b12e4a01e427982b30641070e4548023004a01640f680b100ea19cc0018083017239b41d489bb1372270445d88e310b207940e187b107c507961b9808083870d2c10e8249043e24ec4608c5c82e702c403a8173010501660018075004a020c0588023004201ac02c88a9032605340b981a905a2237c7518681028204fc0d081f70382040c07993a4834306dc0d08f2e829b02f440680a701ce05320dbc1a905a2237c75180b31bf61284081938d02ae114c84c41b3a67a201c0d0c1cb267d064e042810b2aed05360e980a71e7e37c202cc025000600847368059137e13044a780410ccd016605e80b91cda0ea44e0885900b104a636780bc819b1a0c5ec402d8d023952012c081019a025c058880d0046008403580b90e320c940a6802d1152064c12781291e620e84073802505a226ec4dc80750006233c4b68673033635c40d9419b896e08147604129819a025c058802100d6053405c8719025200a426081cd0c4e000c65f4193805a22a406680970e3223bc6108025816201d47d081cd004a4d02016c0b1064a00b20a6c325101a1e9c05a87a9115200b61d483730059033605887290e5600840358023010e0302064cee700e9030605c808100760c947108c9723ea18cc31883b101b216d2043c0c700ae0044068808100760c948fa4059865e093c9a98c0907c20ddc0d9402986e20e244058096804702c43eb8023114a00a404381b91152030404082bf014e014405e802100d602e402c85090192025c3d480b500ea1e9c09480cd0b4a305c0634129870a0e1c0d940cd865e5a840db83b1019a25244778661049e138c491873c819b3084367864a8193020419780b90e3a00ec14f8cdf192e26b44d389b3076622246108859194a192c1f3889b0b8a287a02cc1b91152030c4528003197e042c848805911bd030638c84b7098212f43948097267e202c0e686270cc642ec2f14029810e02f41978023004202c40418041010206e406e80c1005213042618c988183094c12a8ccd049d00a64529157058a1f5c0148128810f0324043808322ae0202043c02100d60324021808700461fc404c81ed114a1f5c15e80b10e32020401d82bf05860b1419280a7019a070c0e3814d073e01e403a96a107420da406081930165053609987290e561c7405c814914e621b442088c907d2295c72d809111e60d1c66b80eb0202021408580570b090336058849720c21a8c1ce80750d0625acb5082b305620e8403c80910dc50326011802100d61c6404b80c9010e22943d480b501020afc05380cd20c21a8c1ce808b00ea4cfc40581cd17021ccc0428141277d033604083250162070c0e381331d6a202c99f843308e601d44658c211f420092064c021012e008c45287d7057a01ac05c87190106010404082c1057e0c9406e88a9014e03240d781c7029a033440587a706e24cfc17684b711a2327c61788f12d6e093c0d9414d9c92189c07ac1d5029903260408083114a032499f880b2f16392408586271a4e1aa435181a9084a1a0c0a080cf827e0d1a064c8a51c92188408586270352072c46f8bd703ee1a0409f407b827e005a011c023014e0afc0404059828233aa011c0c9014a01ec312862900461f5c05880cf0fe2005402c88a9059e0b3463583a5068a03fc4d3849511f217aa067c231012d032603d862100460294010806b0192020c020808122ca08e46138097129600dc33387af01350326043853f002a237c9bb8bd3271a140c6ab407b80460af4010806b0e3201ec29f8081058222a400a88df079205041858311018607e45e986a9277e10cc2b3934080f70294041804100f5008e052802100d61c6408580570046020c03dc0f501ba0202011c0850216015c11e82bd010e1b5c040809b057e029c1e480230fc22f5c34080750d8e022c064807b0a7a079484a86e281930f243d481a10622033c1cb8801222e139a011c1332686008c0cd81c301860322043c087115108f60528097138e38840538379002a22a211dcdbd18264bea102c215267e0d9a094c097114a1f5c05c871905820b0c16282050f4e04a40d989bb126a5ada102c8a9114a026c05a80cd11a6201c4dd89b9267e24d448b82050395) (q (ReplayFast.packedGroup 6 0x5dc99f85c9189220441d0876b00e622840ae407382ee4cfc2e4960d05a2237c1b381ab10f201cc0ce868882db05c419980f108be171c0ff87e5132a30846248e4504f205b43988287016a05743a0880b267e0e5c0c2c42d0a3e06240c2857482db1f944ca8cd51842265c48b822b1a2e0a0c4078cd51842245c2998f0502da18fc43a8905050213bc35a8b6506fe44f4054428187e2178a115c80f15622ae46de822a84f30ccc2e387e5132a30846248e450506203c66a8997122e03c422f827902f2564414085331e0a05b489e863f011225f414886e50e6202d43d3828d0f150a46ad29589045714cc115809e851b19ac054417181e2073414781710b9209be86a826f0ae105c6078828d1c31042614781cd02e24cfc1cb842d0aea4254939810882e307340b8813706d10a3e0e68731016a1d044058285267d0a360e6862103ee04dc0b88395267e10b43cd428baaa226ea144c081010a01ac45482c1075203149214287839a3ad41ca833318623914624876b07422282142c1bb002e08e611c813d1ffd03c6a5480f085033374564427b956218dc2c0418590160e5c99f90950ad6445c1348d7b093e00741e3818484f3163417f42738cfe1d1c03f415d82ba15c474881330c6e5faa0aed09504e605741ca927310f109ce5438f2500e621e2137d09504c109b684a81f684d70ea4a93953684cb52cca9b411d805604742b842598fca267c4a7825884c3005c1a181f684bb35f44dd4171901205c4405425984b2084a123c24709c904760158121023a15ba12dc7d70bd5096631186271649094e3139536849f1a9c2ba407d8a7e01f2126c08500ae14cc085979c847b08f405e417180ba02d2078c0f100d505b60b8816c843301e475a857102ba202a0bec5c90a7e40f4218801117a6089c46386b902fa003c0c0809703ea1a04830839b2a0a01e42ce851f0b1e188410197a70f961dac40e8e2b1149030e1d4881b018626e410c896d2d61092e16088a884933e84452424798920734015880d016a306c402880904d607f40fb8bdf2e1508fe0e281fc847b074c03a4239826e08c47b6813e846306fc342870e844f231c005421f8fba1a1409f836c841f43c478741fb8e1e5f5c0dd807883cb06ec0fe41398ed64c2a069c137002d027e29985b1238626dc32084ef1c22352a03bc6c90d8a02f2030c139001710c477b807700c2001c02b856f09ce03440058c890d4a1c64631875b212a06bc0ef8149013e034c058807501360204042810b0ce61db405c81e5014a14cc0fd88a9139a196c6e29115051907ee1b9828105da01b45f488ca83cb02d440440d3813e018400384e7001610c435281af01a201dc77b815b00ae1f944cb8c9f05d20af43f0409fa7fe027a005c00b0666027a005c061000e1e1c27386811cb6318c405837108621aa40d780d100ee015c0058c3902b5002e03080070f0e139c3408e5b18c63bdc03b84310162026c0408085021611cc4658c2119aa353445280a500162ea43a2409f864a0202030cef7043e4b9403b809f03ca018403b809f03ca10c42e380d30fca0e6c10741e583ca2292030c3130f0e1a0477b821f20e654143ee80771a7a2db418681fb20c21c641138997284a3bac3628060844f316c19687f3157d087e04f80770862169427281e501a60e6ca12820f89ca2654610879b2ae9034e27281e50e32034c6eb41e58162026c04b810b1df5034e2728997132a316c61087f327d655d204fc0a500ee00c409280d303ca027c299934a83cb2d045a1871d08c5027e06981c300ee00c410792ff002a25ec04f81e4841f0afc4bd81e593121b144cb8eeb0fc9034e03b8031024a0294058800f00ea0214339853301a60054be580a681a701dc042853300ea02c4339809f230e034a0e1c3250061027e16089d0813b2b5c00a8aec80ef3bdc2e487870022060434095050b3a18845e98077298220444dc8c5b2b7e049203bcbd31dee17243c3801103021a04a82859d017e10c43ee90d501a21ae404e84e5014a00c4665820d198601dc7968bc112ee4a4404f8124813b2f4c77b85c90f0e00440c086812a0a167405f87dd01a210c486a8719001e0e6c354809d035e1394199803112ee332c661929105d2327c0a5c9971c5d04d699f8368825f07946634101827e07da06aca630109030e29683a9103626e448b818301a9019608d836c804b06a446f4021877e21c200fc06b019a1a8c3ed87dd0d020d1a007c719004201ac01288a5014a01d400f80430136025c00780650116002c05380c3000e04ba061d0d9138e0212005c431026a1e1c003853d191200b4354880b212a1f74a82820f19860f24005836e810f0394061955680cb007c011405f9016016e1078574801f01d400f809b001e050a011c0750d8e026a007c45f004a22940108023014a02c403a801f01361c8438f80830222258c02086730a5a22ec4b788bd122a22e4492876d01725e1c2ac804d0c52189402d800d001e12541f585eb0df21aec0a582791221016e05c841f1202019406f8080809b14b42f19121092a107c0a58d48803f02c403a8673004a22940528023004201ac0748173012e007c04285331172269c66f8080803f0094452802100d603a40b9809701621ca439580230e3201ac00f8173012e2f04043804d092e020401d8950809b029c14288a90a7e) (ReplayFast.packedGroup 6 0x22a404f808080ab0004014867f0e8e0064452808100ea015402e853f11be029c15f819f017a413435081c708663ad4293405d8032229401480550c4e000403a8747011602144fa8cd7137601b202ac02b051d00a600c88a50102003c058802911520b041d48075000639b43398461137a26ec45d811b091614a42f081cd002d00a600c88a500021ea405a80b100ea022c3a880291f4226fc4a78627018e1982014c001003201d40018029016208740944029816219cc0078085021636f411d89b90a5214cc4b681cd0d9e1bbc05e848b005a033403d401980320004014843100aa09cc00080190052015402e800b0a4901760058cce80ab21f472f87511d6a099c8304029a47a0064000802900aa4bb429f882f10fa397c4cd8eb50c26099c1318521092e1f3422b87971996007404a91c080ab00043a892ec8053006419980010b8e1f944ca8cd500aa2bf40148b1e80ab21f472f8751186500ce1d180be805302944fa83308033000400c8751005200cc2188c8920c21f6c02f8007289606e422a8e18806700cc755947080670ccc03e947100520734015800100321d4440580331d0220144ca8c2100ba18840e48103038254dc7ff85210cfe015202ec02b03ee07f40aa90992472168a019c3330b8e1f944cb899511c630840198f592dfd00a600080190ea20ccc014805d191241843ee80730b8e0962039c01102ee2f4c4e487be80bb51c40008333003200a403e899518421d44313881100ba01ca03ec0c70fc901ce03980290c4e2044365974480e700a4313833315f2170c65a406d9c8a0176054876b10dd016e1618844805300a400080190ea20ccc0e6802b10160dc499f84330aea15bc06885a5187206bc1ce402986662b040ba80291556016c6188daa80b700a400080190ea20734015880b210e10c402d90608053000400c875102ea2b0419980290c4e42145568c890cfe4a7437a4029800200643a88ab715820ccc0e6802b051e202c55c83710d962ab464480290fba04241d096a08033000427280b5003213843d4800b02b60cac120952e8033000427280b50f52174c1d4825d048d000600080a50062006403980b900d622a416080750cd601f4033882f0026227c01b8d33001e02c4310808501b614cc6d389191176017402b893311ca25bc0a48f0301821abc03640c182465afa03ec0730002006403380a7115202944178d3301b63a046d38e7d049a14fc03e85710aea172492580c080e70004062800101920ccc052807301e200dc03340f180020294018801901923044571848101e2265c0cb40f18582238c48c909d0bba3862064c333003200040628031182238bc4cb8c9f183220cc01886d90582029464f8919064e35b40da89ab1c5e23141b9899f1342253c42c911d14ae0f841d288750a1e189433140c58026019a05fc3730afe1f92039c5c70fca267c4a78cf91631006600086d700cd0006171801901e2117c039802b0a7e0a24848800080e70064039808111520ea405f8627205102fe07880c50b9201cc040801911520ea40e6857101a202fc31088151376233c73140bf839a435421185c90ae204740bb81f70236500c05f879d02621184343822d027103160398081003222a404fc37307523f8c042407384ba006404f862700e5027e06280f1013e17240e68571003203244dd88cf0666034400c92c11c1a2152064c1030c42073486a84230b9215c408e88151ea20e842ca85f5216616649d18086818b03c404f81cd0b9209b42b8409f86660064078845f0b8e1f944cb8995193e308466a80c504f631247228c19299a0a0c40789171eb218f456f93b50a6644f4140828d013d031619985c70fca265c00c89951842238c0e6803300e72054032d4cd0d7e54aa019c62120ee549c0fb83a92cc100661718019212204cc01585290fb603c422f8001010201ac01987312fd608dc05a89b90e82031448b86931ba6029c24594b90bda046cab1403381e2117c00c9091000201ac04080b9005604cc0c587df0a521f6c2a9800f016203f45d880a700ea000c7738feb137626e4162885112da1b0c37886ef017a085424a81e3035a21040d788fb295500060158133031614a419993330b8e1f944cb8995122e308466a863f136e20443208f051f22226c43a82810002210c48280b708961ad448c4029851e019200cc2e301e200cc035802902ee172499f80730e620a3c05a86270e8201d410c822f015226ec4e08ded10b203240bf801911990326121866b0f4e189c04080b91782039c05382bf1b422ec40ec86c303ae26ac46289548153205440883a10ed6243a039c0f1005205dc99f85c90066003c05880fd00ca189c06489bb137227044678ded12da216403982d100061bc410a836d02fe425422985710ae6302c0a28c5680e7189c058800f010202e45e080e7014e298415f8da11762480429d80750006075c24889bc80cb17240e6826e805300cc0358081017203c4042810b00e61cc414780b503fe14cc3a08107137626e44e08cd72282245c42c80c5014e0b4403a866b00ca00a402b86391e623c141d880a880cb1cc475a88010bce08bc03240c5818a2ec2083c731016a1d0440a88112fd60e84073876b05a2243c789933f072e20040c2887880e700cc08389bf129e042c1094033866601cc01989ba80e705c431380f102da))))) (q (q (q (ReplayFast.packedGroup 6 0xbc9f383330fca37344ca8c211b0626dc077404f807a19cc5a4802f007a0ccc3f289a110b226545cb8c21132e327c04f867b0ce61f54b068acf156e55ac6b98631235229849008936807b00bc013803d009e02dc03d8aef1582430484b40b7809e00bc59280b7009e00bc01e8b49164a01f401383330fca265466a80db0b522c0c74a8751019a02ec0d893af03a21954829851d09fa1f2c00b82b301e902de86083332389013e01e8027009e0ccc3f28995184201eca9b8621012606e49794093835201f4013875101261f7407286a10852117432681d503f9024e0d4807d004e1d440fc807b17321f843408141271a051c0f581f302a61f2c1598ead00f2072c405407b83522e6416888df0d02050409f807b000e040c1e293a480f701ec40081b6809f00bc013807d00020ccc3f289951842013c3f28997184e024c4ca8cd51842035c4db8ee7102235cc58d8307156e1e0c8e2854f016e226c16180dd1481035e31093e7017618b4138404f84d6099201ec02f004e01f40278a0b15b20c7c7698ac1007a03c406b8aee81e32d2456c8ed3132e327c74a80e180f606a43a88205019a040c0e880e1101637ec0ea81cb0fba1932070c371100233c4130900c807b2d2456c8ed3132a2e5c18f82bf03b233545058751164a077401e807b01c212342a785a9088a03dc5818a2903160e840d880f10fc21a0409f86e306d2377c400800681e31f7476d876081c32d2406dc6211d2a02ee3a88205019a06c2027c3330fca2654610960d0c6618c404f8027005e013c03e875100da2b3c3be8c87043a1b34547406d8fca268442c8995172e30844cb8c9f184e0ebc9058d7510262adc3c282bf244229849008911031a310a027c04f05165832027c4cd27ce3b4c6118d74805f00bc0008b15004e2c2c19980570fca26546108ee71b7a188458281a911be2e6434081a1000d00be0008b15158e0ebc18f87e520a22652013c0010082013c0008083004e2294035807d01d21e9c2968627016202e403a80031f423fac36080e1137626e44df80f9017624d44b6894f1f62155c1e996b10f56197420a87650332085c07f40278002010402788a5000601d403580b10002020c017852f0a5614c403682ef010202e419280dd01b6009c7738cbd137624d444488cf0d860464233885e804f18c4319802681b70ec436191d913761b04518402781ba0c9443580ff1106009c07d923280db000404188a500fa1e9c07380950d8626ec4e08ded10b2029c3eb80b9178237c40ec802303ae2584461402f809e2294001807500d603f4058807d000203a404180db0af206a404080f105de02e4082802f1dce26ec4dc89351112233c03686c30201041606e89191172221c49288cb0d86156c080c41910bd00be31986310c420c941618101076247644de96a11376122c1c38935005e07f2080c2c3058a21d407f8881082a03ec03688871c6503c645280a71f6a0252017c1d50396155c2ac8079048600ba06dc0b9010a042c0c98d391b7a336405b89bb137224d466b896d1f624314b5886ef088a0664082404f809e384a061c52d018626ec4dc89bf126a245c4a785570bc619741f6849308ca053a061c52d102218f47ac878304ee1984648894d129624d405fc9170ab21ed4890404f80020a6c6f38001009e02fc14d40c19ae6192c33240bf99c6267a027c6330c620004199829b0b76215c4ca899f18420bc405f8b35156a377443a886115221b340279580817f000403e87a7066618c4319829b01863044060952910ae265461088130d7e0ec443a83a110ae265c4b68c9f184e16ec4fb952b156e0b44054819b017e3dc2060c3330c66203ca948785143a0302061c857132a30840618b37166a35d456640c38186036c35f956a81db0ebc380956a81b7036c56683491025036e61280c98d7e3b4c56740c19182030442b40c3aa52203c319877d0f0a287456788c1063e3b4c060c9a110b21b6401140bf864e1c9c3eb805b082a01b205ac1cb03c901f603e80b511da019a054d69f2d6d027e0bc89d6812705644f5407d816a1394000807d010602c4049807500ce02a44dd8935119e02040979165013d02a61248e6d013f01ec454409581ce204a03ecd43132a308403384e5298202d4736807d1ac201ec120407d96962d0c5748fa100f74cf40d981d518c501ce0588673001e02e4061406d92b2309c48c96510d2d01861608373223e35b202fc0010535017629696b680af2b7455792a9075222fcb084055a352094201ed48315dd00ae000816280532bbc82684411581008e1f2925b07c1006601e878a800f06c40804001800e00640008173004600ac0304023800e0064045800102e6008a003c0010052001c015c7470e0d001e00c8001005201d44528081001e02c40018673005622a416083a908c239b44de89bb037222ec2458ef7000e139c2f0812080570064000802900ea22943d480b50ea2331483087dd00e60214085805718e636f2014c019114a020400080290e8e19fc02a88a905820dcc1d4802b1b5626e4471834b042a1c546e9802d0d4210cc100402b8032020402a88a906e60b04000802909c202d433f8747114a0734015909b1d02093c215805d00be0a9405e8075075203b40a688d70ed6238c9aa405f8cfe1d1c326904d019a07acbd981f7256e4dd4081405d914a) (ReplayFast.packedGroup 6 0x240188025166a1eac0338013113e2cdc60886212ce6024c4c4402580be0ccc3f2899519aa265c0048067000e00c461380a500ba30342968013006e227c74c81cf0c42246416082c52cba2b943dd822510cd002600380c5000e029400080090a5a0642004c007006200040048025057e304448c8997004d002600380a500022034018800900aa00ca004cd9306661f944cb8c11123255f415f800880ab0ccc3f28997009f309c8b240338666001c0188001158e2c240198add00521b42017c1bd070a33c2014c82f03dd008e0008040803f0c7c3f2899f129e24fc58240078002001c017800100820ccc003807d003e1d0400087e5132e309c0118b150a5a155c2078e9d05c5008e00083330fca26546108023000e01f400f87410dca1e9c014867f0c4e312440883a10ed63c6c027803d0175013e1688045026900a619987e5132a30846d587a70dca00a414d403d8c4e14b44cb8995133e10bc61389171842270c4a7801b0aae178c4db912b07da2a4a014c6270a5a26542178c210051008e0038001004600be45280831d860202011cbc1003e008c003807d000200f400f800700fa1b943d3800100822f043f28995184200bc31e852d0c4e270c6d580b6807b2c542e0852d10ae265c6138a110aad00a605b89c2804f3b4c0c84023800e000401188a50106370405340239c320b8c3138007803e01f400080070046015401481b9004e22a2014c029007a015433f8741019a460c82686a10362399cbd981c7084a19340e281d503d6202c02781df007f04b432a4027800201f400f8007004601541998029007a171c3f2899f129e265466a8c21132e327c6138aef1556549c56f91cf15ca3fa4013403d835232ca014c0550cfe1d0407281bf2f664132013cadd01522b944ef93f115be00fc00d81dd088a226c43a805b209a22140d791ac8047007c003867f00fa1d04000803d004602045e088a5014e22a41b9832b019a460c82686a10362399c0d781c7084a193449481eb1196013c6108c828047000403e801f0e82001c01e80230372413406681b1038e460c33f86a1084a399c32681eb009e18846c2802715b217040148bd11bad009e1998f59137622fc114402386664a446c2807d0f4e00045778ac315ba3b4c4ca8c21172e2b9436681d90033337476989a110b2008a003c01f00fa000400388a50106006402a80268033001c45280e701022f0400c803d11520dcc5fe8814807b01f400f874100b2007c03e874104724cfc79281b100ca00f464e8235043e503201ed33f06d608bc01e880a8033001c0538081057e2f04073806b0002020c45280b9003e01f43d38621021618c43198061035201d433580651152047c1b9801911ca23cc4dd834b07be39b413e8245015a22c2032c74104724cfc0278157045e06fc73f40618c42042c0d480b4803337b445d8a150aa9001e171807d003e001c02a806500fa007c00380550dca017c2dd801904be265c4ca8c9f11c630840f383bb025622cc03092d28033017c2dd807d003e001c02a87a715ca0ccc37287e5132a268461088591cda326c1de820b003101563a0823900aa01660e581bb050a1a4c0d8405584d20b4499f8f2506d20db40d883c7045e007403c81c503aa034a027c0b503ee00f60ea8078804b16ec5634007800e16ec0008190800f0b8c00f86e500fa1e9c00080071b0a064419992910fca26545cb8c21132e238c64f809f190e35cc64d80250f12226c0f388b30d56018448c8aa9142a0bd2011c6310c6602244648022800f007c03e83330fca265461080ed0e82204c40a876b0c4208c40ca800703aa072c03c81fb267e08bc10f4025966a2b3c57280c9063e0b1c6ad89950c6630845cb8054803f000402080250162000404188a50172007c313852d010201d40018fa100e63fac4dc89bf0126253c3d5401f804a22940008083003e009e45483a91f1e020200fc01f004a02c4452807d000203a404180270d1601d4001807b0ce602140858dbd0a5626ec4dc823b19b224d44b686ef17f6362200fc02500fa009c3a8868b01ce029c01e89bb1372233c6f688e3009e22a40518081178206e41b9909d1b1e0b94173811b01d606bc068801e809f009c03e8025014e229401e89bb1bda233c0738001010602046d0823d057e1a2c0708058807b00944528003012900960008041004a000401e804f162a2d446f3852d132e2d248608988809f00f4012807d004e1e9c00080bb017e1f94345804f02cd02fe4ca8c2104a502ee56e825d1b5500f66eb803d004a000458a8997184e45945604093922e14b42f18093092a016c44a403d867e009403e80270d161e9c01e804f16820a2c05bc627128218f46488cff012714b461380be809f189c061403d804a000431392a905162042017d257158d00960008041004a2d44017803d15ce531c02794d7102a188404981b8809f2b9c45f8ab8807b00bc013807b004a2d4458e862d1c3100be0128001161a2d4403e87a72ae22b440b78ed3132a26846108b9710b200bc5738c87193635cc1638f0d10e2006436688c1004500be012807d16a20004586957115a23b4c4ca8c2110fe2c744cb8c9f004e2d0455c80e104fd009601e8673009e00940178b4915ca2adc0dc952b117e306c0494025809e00f43348025005f00f43398b49007a19cc58d86790cf6)) (q (ReplayFast.packedGroup 6 0x13a019c73f19660334099401780ce00dc032801700d6004c07e96651366216405280650026003c0408025251a1e9c05c80750d8600ec0388c2a802f00dc071807b006e2294035801f0f4e019401d8081017201d436180171372270462d8859227e030c4618a56802f01940408047021602142d98e4c800b04cc1688033004602848a6836900f205840028017037e071401f40479ae601d408786c30d8219ac032803b0102154c06480c5171626b442880470162000c7d091d917da4cd41d8841d11361a5c45981bd036a0882023c081019222a429f80bd0f4e011c31086270066008c0fb815703c206fc6a880790ec2453415983a11cd61f22023c08100ca2e2c4d988591362253c6b9803b136e011c4608a5700c6134a062c0c9115214fc03280b9001e1a4406286210c4e00cc01181f702ae07840df81c5185601e43b082bf229a03cc05340c9a19e0192062c7370e721c646b9810f1fd22044023889b0ed62194061820f1366142442c8d86818744fcb278f0f1109008678586f31022204c31880208003000410640bf80020492025c001009502ee000817a802b000400a40b580020432056c0010dd902a600095f68147000434f40a180022fda04ec001293902660008f2c812f00049f5409380022d7a046c0011e5d01fe0008a0680fb00045a7407b80020262039c00115ad0196000809680c3000455f405f8002023202ec0011625016e0008b5480b300045a3405580022d72027c001160101360008b22808b00045524037806e2ad4022899702ca1f92022c0011ede2cf201bc6bf156e052c0008f6f168d00ce0f48743050900be0008997132a2464b3982bf013900ae10387e48053000457694c906e61e3200fc001003e012a013d1570105007e00f832d2581007e14d80012582007c6b58b3c803f16ec3f2899718b64b0466f801e804b00041608232804704dc6a88238803f0004a1c400d8022022a004c1a902060012003c1bf02ad001611f81f7027a0072000c023000e00c400f8005005e029c15f80a5002602c40048e5f06e21d440008083005601d2002c01f0002001c0128005001a0294018808311520c941b982c10a5a009a006c075001219fc3a380070136000404180a505a20f246598f13001a0e5c350898b28c6022c3498c0701a9003616889cd01421dbc0224005800e00c400f800511520dcc16080a50002020c29681c3004d001600380a5003e02c4007800101060094177809b0a5a0024018880d067e00dc00288f112961eac65881c3001a0a9c1ef83c30506085c01480a50162003c29681172daa1bc2014c7d50de225bc4ba89352f9a095a006c00d0002001c0528031003e020c04d8025067e0024002898112961eac6588037009a013c058800f0a5a02e433d80591172063c935400d8002001c0528031003e020c04d8025067e0024002898112961eac658868b006e013402783c905a202c405c8029001a31dc492892f00ea2fa462086730eda066c1754029816200a433c8032809f1f5416282c30065013605280b1001e017406f8661124a24bc5f481510bbe3d5403a40338162003c29680b9006500163458083006e02c4052852d184e156400282a7009e0b7402683e721d21eaa026c2c3067e02c405280b901261894026404f814a044403a404d814a14b4613855918ee25b419f80b1001e02e43ea82e1012621dc310821726ee03fc3b584950ddd0016052852d184e15642ab805d12da245c01b83c905a20cfc058800f017200140c5804f0c521eac0c185e712a6013408d816910b21b8437183e1017a0c4c721404f8cf6029402a821504360dbc52183a6806f0294058800f01720dc41c38385139a19c408d8215006e252c3d5804f014a02c4007852d0172045c02cc89d12e201563788dd90ded013e29682c505860b7c24885591f2e096a01bc33f014a245c4b68005224219ec31096cf0de1009e06e9138804b2f0400f80a70136009c478894b003e001c0528001010632c43d580310a5a0afc01280b911fe144c33340278012001c00f80270e8e19fc0528001010614b46138557081e01fa013c01f000e00c405280010106009c0534033892200a401985130826411449a889880672214426889b112e1dc409386ef12e617aa014c0b1001e02e442380ff10d20a843b885130f6d00162968c270ab2155c63b89170052411400240278162045c01340298a5a309c48b8c770ab2211c248889523d1009e2968f42803f009c0178009000e397c43e81610ea2004c0188333014a000410487e5013e3a044cb899f067e00a464f894f003e1eac3e382bf15a21334049401f803e2b1a017c009000e397c43e81610026029400080370412073c740402b8a5a19ccbc387d9081e3104bf386a8804f001c01880a506661f944cb804f005500260038031014a0004004802f27ae019c0098037005202c405388a9004e2e52017c00900d6000404180070062029403387a7002603a40588033129601545e0802e80ab00240008083000e019c0188037010a042c8ce402f80ea14b4360866b0172029c15f889d0fb20094bc389711882106c1e9802f0eca199a019c009000e019c00980b100ea00c40528001004e00dc0e7824b0221009e03a80a7057e0442012c0df070e44e2004c0010082001c05283330fca265c613805f181a14b44cf894f132a) (ReplayFast.packedGroup 5 0x5041e78001061606940434005857a3acc75189768007000c0258003000e000c00283f5007216ec01040058006012c0018005000f015456085c11acd00163d38003000a0cfc0f680410fca265c4ce8995133e309c4b68967184233544a78007004201fc02c810f016e37746b9889b0112213c48688ab120e00642bc800900fa024c339806d1dce076c64a86cb14120fcc2ab40098f4e1f944cb8995184233544cf894f1bba006419f80b700f607b400b80230346002200ccc27009a025c04e85a900360302004c7e5132a30846ee833f016e0024051801900e5002616882690012007404683c706d100863f2899f129e2654610899718b6309c00b868b0f4e417443d842f0fee0d0412a8e6509da49943594007816a2aba002c00500421f944cb899518b630840308253000d00862dd8056800b1b9402087e5132e316c0308005007a001eaa28028800b3dbc02e4003802e001c0328081114a01d400180bd037222a401d807b005a029c01980850042021404080650cfe1cfc64483f7011602ac3c88793088603cc0d380232ac60012019c2d100ca14fc0248cb30c4e044a016c1d30275000e03a88a500ca03244548003010a00cc010c0b1001e3edc6de400380f601d445280650a7e05f401080b1001e000c3398b8b1e5626bc4d3897118421bbc773809509161884168815703fa3a8c05940218e7e0dec016843300c5001e01a9023006a06e400b92f30042171c3f289951842171c003804f008a359c55b400780f6001c09990912fd5008601a81b925e6005c717853f00f626546108007008e008402c807d1aea3e84024807280432654610899718b620d4035804900e2027c04895690d96008455b4091a3e62ae2038c16b0b8655a2035c9951842265c62d8627102256ec7dc837f0de65d142e1842e80930b4429f88df1d461a040a08087019d011e29f84310b9200440c08a4f24e6445c340859d010e1884b06400787ee1dac40888130c42189c1d08023000e061a022c6cd153e36f454b403980b21b3402240219e1e2d045678049007200844324035802e01ec023803515822ac45c4876b07ee3ee201ac5c70fca265c62d803519be015201ac0470b8e1f944ca8cd51842005c035863500b202a40268097009e00d40568071005100ce39f8033005a1d82038c2d1006501ae02385c70fca26546108997002e10c41bd8f6f009f016404b8ee700f9011e03d8017008e013c8434061aa8a0182027c01700f6011c027803f00b1018e3b0853f0cfe1cfc0f8864d019a3ffc0488e5b14f1013e00b807b008e031c6b340478862172404786b903ea0e6c83080790b1e080cbd3403f8d96))) (q (q (ReplayFast.packedGroup 4 0xb60008333006e006caa1401d8002007458f4029a0be3674558401d8666171c3f2899718b6405c4ca8c2113d63c3c3bd8d730039008e04080650002010c05880251c3d008604280a500ca3bdc64480190e32029c71c87d0803b46e444d90ff1109006e2e48226803323a400a4013842201e2007c5250002333a004c00116e5001600080be8007000402c86c500b500060018081064a0002001c33300030004032803b0006004c00780b10062009405280750ce60014042853322bd00160018013000202c403a8673001e00c401280a5002e019401d80b90fe6088c86389b11366020c06880d91856325c4a7885900220f9c6bf808b018e09d403486610a2201ba000c0030062004c00085c70fca359c052804d00fa01642998673005d000600180310026029400b800500fa016405d86730fca00bc4cf852d05e2017401f801100020344ac24005800600c400280078082359a002c0030062029400b800500a20004063802a800317240088431011e057c244851f0001001600b80030026001c057853f0062001402980c70fca265c62d8c9f2ff6578475189e52555001600b853f000600c400980a50b92004404786b9071242540fa80010d320e6c04c8004800f14fc05280152ff6265c3f285a5018e045400892e51772057c3ee86810d06) (ReplayFast.packedGroup 3 0xc402f801720f200948fa86c701a20032002c003000a00c2003c2d1002a0f240528f45003204cc0658ee32ac61e6404c81550402004a001c00109ca000c03280810076026c03a8773000e029c0738e0a800f0004272800301c60194040802700ea019401d8081000203244548009000e00ca004c00101361dcc032803b021638b2003c09b0036050a001c3330012000c00380410055001e00084e50666001c004800f005a171c00e87e5132a30849b340078002139400385c706661f944ca8c21000a000401440058c6a0012003c011000202fc000800702b500460168001066600dcaa1808f0022057c9349273010d)) (q (ReplayFast.packedGroup 2 0x2140328031000e020cbf88cde800f000c05280050012021429980750002026c0328031002e001c47380231152022c33f89f908623962004c00500ca00ec00180310012007c0418cdf135a24d446780a500ca14b41f780dd221a06bc2ae8025081e4622004c00300620c9400280750002026c032803b0006) (q (ReplayFast.packedGroup 1 0x1d4000809b0006019c3638077011605f400580090cfe0082004c005000600c40038065014e0afc0428bc1232e22a2003c00300620c9400180050012) (ReplayFast.packedGroup 0 0x18031000e001403280a7000222d40414001800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307651 : (runProg 6 (evenMask 217) (s2307651,get4 s2307651 0) p2307651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h12 h32 h46 h48 h52 h58 h59 h61 h64 h76 h90 h115 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,Z3932,Z988,Z988⟩,(R u65 Z1676 65),(R Z2325 u125 125)⟩,⟨⟨(R u7 Z294 7),Z3425,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,(R u121 Z2522 121)⟩,⟨⟨Z516,Z3641,Z516,Z516⟩,⟨Z1351,Z4111,Z1351,Z1351⟩,(R u71 Z2002 71),Z2732⟩,⟨⟨(R u71 Z730 71),Z3827,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2188,Z2819⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),Z3951,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3489,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u32 Z1172 32),Z4044,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1883,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,⟨(R u12 Z1385 12),Z4129,(R u12 Z1385 12),(R u12 Z1385 12)⟩,(R Z2059 u112 112),Z2757⟩,⟨⟨(R u65 Z828 65),Z3864,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,(R Z2221 u123 123),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1056 u69 69),Z3971,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1751,Z2401⟩,⟨⟨(R u65 Z402 65),Z3545,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1223 57),(R Z4062 u90 90),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),(R u52 Z2650 52)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1431,(R Z4153 u115 115),Z1431,Z1431⟩,(R u121 Z2096 121),Z2781⟩,⟨⟨Z872,Z3886,Z872,Z872⟩,Z1553,(R u12 Z2239 12),Z2894⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3353,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1095 70),Z3991,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R (R u48 (R (R Z2458 u16 16) u46 46) 48) u64 64)⟩,⟨⟨Z454,Z3589,Z454,Z454⟩,⟨Z1277,Z4081,Z1277,Z1277⟩,(R u7 Z1965 7),(R u52 Z2666 52)⟩,⟨⟨(R u70 Z679 70),Z3784,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,Z2145,Z2801⟩,⟨⟨Z925,Z3912,Z925,Z925⟩,(R (R u32 (R Z1610 u16 16) 32) u64 64),Z2294,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3207 u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,Z3936,Z998,Z998⟩,(R u65 Z1684 65),Z2360⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3434,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),Z4013,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1851 u116 116),(R Z2537 u115 115)⟩,⟨⟨(R Z524 u76 76),Z3656,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1370 u123 123),Z4116,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2011,Z2739⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3835,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R u32 Z1494 32),(R Z2195 u59 59),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1034,Z3957,Z1034,Z1034⟩,Z1725,(R u48 Z2386 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u32 Z1181 32),(R Z4048 u90 90),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1890,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3710,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u12 Z1389 12),(R Z4134 u115 115),(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2064,Z2761⟩,⟨⟨(R u65 Z835 65),Z3874,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1538 32),Z2225,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),Z3975,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1768,Z2421⟩,⟨⟨(R u65 Z409 65),Z3550,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1231 57),Z4067,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),(R u52 Z2654 52)⟩,⟨⟨Z633,Z3758,Z633,Z633⟩,⟨Z1449,(R Z4157 u115 115),Z1449,Z1449⟩,(R u121 Z2104 121),Z2785⟩,⟨⟨(R Z892 u90 90),Z3898,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1573,Z2251,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z3995,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1821,Z2488⟩,⟨⟨(R (R Z473 u76 76) u90 90),Z3602,(R (R Z473 u76 76) u90 90),(R (R Z473 u76 76) u90 90)⟩,⟨(R Z1293 u58 58),Z4086,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),Z2706⟩,⟨⟨(R u7 Z700 7),Z3799,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2156,Z2805⟩,⟨⟨(R Z947 u115 115),Z3918,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1640,(R (R Z2300 u46 46) u61 61),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1002 u116 116),Z3941,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1695,Z2365⟩,⟨⟨(R u71 Z308 71),Z3441,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1150 71),Z4034,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1860,(R u52 Z2554 52)⟩,⟨⟨(R (R u12 Z548 12) u16 16),Z3666,(R (R u12 Z548 12) u16 16),(R (R u12 Z548 12) u16 16)⟩,⟨(R Z1374 u123 123),Z4120,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u48 Z2022 48),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3841,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2201,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3295,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,Z3961,Z1041,Z1041⟩,Z1733,(R u48 Z2390 48)⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1196,(R Z4053 u90 90),Z1196,Z1196⟩,(R Z1901 u69 69),(R u52 Z2601 52)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨(R u32 Z1393 32),Z4138,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2074 57),Z2766⟩,⟨⟨Z847,Z3878,Z847,Z847⟩,(R u32 Z1543 32),(R u48 Z2229 48),(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3331,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1074 6),Z3981,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2427⟩,⟨⟨Z421,Z3569,Z421,Z421⟩,⟨(R u121 Z1255 121),Z4072,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1946 70),(R u52 Z2658 52)⟩,⟨⟨(R (R Z656 u16 16) u46 46),Z3763,(R (R Z656 u16 16) u46 46),(R (R Z656 u16 16) u46 46)⟩,⟨(R Z1454 u61 61),Z4161,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2112,Z2790⟩,⟨⟨Z898,Z3902,Z898,Z898⟩,Z1579,(R (R Z2271 u76 76) u112 112),(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3382,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1113 7),Z4001,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1830,(R u57 Z2497 57)⟩,⟨⟨(R u12 Z480 12),Z3615,(R u12 Z480 12),(R u12 Z480 12)⟩,⟨Z1336,Z4102,Z1336,Z1336⟩,(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R Z2166 u122 122),Z2810⟩,⟨⟨(R u52 Z964 52),Z3922,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1653 1),Z2304,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3236 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,(R Z3947 u90 90),Z1013,Z1013⟩,Z1707,(R Z2377 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3458,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2573⟩,⟨⟨(R (R u12 Z553 12) u16 16),Z3677,(R (R u12 Z553 12) u16 16),(R (R u12 Z553 12) u16 16)⟩,⟨Z1379,Z4125,Z1379,Z1379⟩,Z2038,Z2753⟩,⟨⟨(R u1 Z809 1),Z3860,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1528 u90 90) u96 96),Z2214,Z2846⟩⟩,⟨⟨⟨Z88,(R (R Z3314 u96 96) u112 112),Z88,Z88⟩,⟨(R Z1051 u69 69),(R Z3967 u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1743,Z2395⟩,⟨⟨(R u1 Z383 1),Z3528,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1214 u96 96),(R Z4058 u90 90),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,⟨(R (R (R Z1422 u76 76) u90 90) u96 96),Z4149,(R (R (R Z1422 u76 76) u90 90) u96 96),(R (R (R Z1422 u76 76) u90 90) u96 96)⟩,(R u57 Z2081 57),Z2771⟩,⟨⟨Z858,Z3882,Z858,Z858⟩,Z1547,(R u48 Z2234 48),Z2887⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3339,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1086 70),Z3985,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1796 u115 115),(R Z2432 u112 112)⟩,⟨⟨(R u12 Z433 12),Z3575,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R u121 Z1261 121),Z4076,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1459,Z4165,Z1459,Z1459⟩,(R (R Z2140 u46 46) u58 58),Z2794⟩,⟨⟨Z916,(R Z3908 u90 90),Z916,Z916⟩,(R Z1584 u96 96),Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3388,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1122 7),Z4005,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1838,(R u57 Z2505 57)⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,⟨(R Z1346 u59 59),(R Z4107 u115 115),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),Z2170,Z2814⟩,⟨⟨Z979,(R Z3928 u115 115),Z979,Z979⟩,(R u1 Z1659 1),Z2311,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3204,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z3933,Z989,Z989⟩,(R u65 Z1679 65),(R Z2326 u125 125)⟩,⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1848 u116 116),(R u121 Z2523 121)⟩,⟨⟨Z519,Z3642,Z519,Z519⟩,⟨Z1354,Z4112,Z1354,Z1354⟩,(R u71 Z2003 71),Z2733⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R Z2191 u59 59),Z2820⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z3952,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,(R u48 Z2383 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u32 Z1174 32),Z4045,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1884,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z596,Z3701,Z596,Z596⟩,⟨(R u32 Z1386 32),Z4130,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R Z2061 u112 112),Z2758⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1535 32),(R Z2222 u123 123),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z3972,Z1057,Z1057⟩,Z1754,Z2408⟩,⟨⟨(R u65 Z403 65),Z3546,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1225 57),Z4063,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),(R u52 Z2651 52)⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1434,(R Z4154 u115 115),Z1434,Z1434⟩,(R u121 Z2098 121),Z2782⟩,⟨⟨Z875,Z3895,Z875,Z875⟩,Z1560,(R u48 Z2240 48),Z2899⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3357,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1097 70),Z3992,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1810,(R (R u48 (R (R Z2459 u16 16) u46 46) 48) u64 64)⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3591,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,⟨Z1286,Z4083,Z1286,Z1286⟩,(R u7 Z1967 7),(R u52 Z2673 52)⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,Z1468,Z2148,Z2802⟩,⟨⟨Z926,Z3915,Z926,Z926⟩,(R (R u32 (R Z1611 u16 16) 32) u64 64),(R (R Z2297 u46 46) u61 61),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3209 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z999 u116 116),Z3937,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1685 65),Z2361⟩,⟨⟨(R u71 Z301 71),Z3436,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),Z4014,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2541⟩,⟨⟨(R Z525 u76 76),Z3661,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1371 u123 123),(R Z4117 u115 115),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u48 Z2013 48),Z2742⟩,⟨⟨Z792,Z3837,Z792,Z792⟩,(R u32 Z1496 32),(R Z2196 u59 59),Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1035,Z3958,Z1035,Z1035⟩,Z1727,(R u48 Z2387 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3505,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1186,(R Z4049 u90 90),Z1186,Z1186⟩,Z1892,(R u52 Z2595 52)⟩,⟨⟨(R Z606 u5 5),Z3712,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1390,Z4135,Z1390,Z1390⟩,(R u57 Z2067 57),Z2762⟩,⟨⟨(R u65 Z837 65),Z3875,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1539 32),Z2226,(R u52 Z2865 52)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1769,Z2422⟩,⟨⟨(R u65 Z411 65),Z3563,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1232 57),Z4068,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z638 6),Z3759,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1450 u61 61),Z4158,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2106 121),Z2786⟩,⟨⟨(R Z895 u90 90),Z3899,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1575,Z2252,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z3996,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3611,Z474,Z474⟩,⟨(R Z1294 u58 58),Z4087,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),Z2710⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2158,Z2806⟩,⟨⟨(R Z950 u115 115),Z3919,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1644 1),(R (R Z2301 u46 46) u61 61),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1003 u116 116),Z3942,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1698,Z2372⟩,⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,(R u52 Z2557 52)⟩,⟨⟨(R (R u12 Z550 12) u16 16),Z3670,(R (R u12 Z550 12) u16 16),(R (R u12 Z550 12) u16 16)⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u48 Z2025 48),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,Z2203,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3301,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1043,Z3962,Z1043,Z1043⟩,Z1736,(R u48 Z2392 48)⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1202,(R Z4054 u90 90),Z1202,Z1202⟩,(R Z1902 u69 69),(R u52 Z2604 52)⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,⟨(R u32 (R u12 Z1394 12) 32),Z4139,(R u32 (R u12 Z1394 12) 32),(R u32 (R u12 Z1394 12) 32)⟩,(R u57 Z2076 57),Z2767⟩,⟨⟨Z850,Z3879,Z850,Z850⟩,(R u32 Z1544 32),(R u48 (R u12 Z2230 12) 48),Z2875⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3333,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1076 6),Z3982,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,(R Z2429 u112 112)⟩,⟨⟨(R u12 Z424 12),Z3570,(R u12 Z424 12),(R u12 Z424 12)⟩,⟨(R u121 Z1257 121),Z4073,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1947 70),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z664 70),Z3764,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1455,Z4162,Z1455,Z1455⟩,Z2117,Z2791⟩,⟨⟨Z907,Z3905,Z907,Z907⟩,(R Z1581 u96 96),(R (R Z2272 u76 76) u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1832,(R u57 Z2499 57)⟩,⟨⟨(R u12 Z481 12),Z3616,(R u12 Z481 12),(R u12 Z481 12)⟩,⟨Z1339,Z4103,Z1339,Z1339⟩,(R u71 Z1988 71),Z2723⟩,⟨⟨(R Z709 u16 16),Z3808,(R Z709 u16 16),(R Z709 u16 16)⟩,(R u32 Z1482 32),(R Z2167 u122 122),Z2811⟩,⟨⟨(R u52 Z967 52),Z3925,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u1 Z1655 1),Z2306,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3237 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1017,(R Z3948 u90 90),Z1017,Z1017⟩,Z1710,(R Z2378 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3462,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,Z1879,Z2574⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,⟨(R u32 Z1380 32),(R Z4126 u115 115),(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2040,Z2754⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1529 u90 90) u96 96),(R Z2217 u123 123),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3315 u96 96) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),(R Z3968 u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2396⟩,⟨⟨(R u1 Z385 1),Z3531,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1215 u96 96),(R Z4059 u90 90),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,⟨(R (R (R Z1424 u76 76) u90 90) u96 96),Z4150,(R (R (R Z1424 u76 76) u90 90) u96 96),(R (R (R Z1424 u76 76) u90 90) u96 96)⟩,(R u57 Z2083 57),Z2776⟩,⟨⟨Z860,Z3883,Z860,Z860⟩,Z1549,(R u48 Z2235 48),Z2888⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3341,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1089 70),Z3986,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1797 u115 115),(R Z2433 u112 112)⟩,⟨⟨(R u12 Z434 12),Z3577,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R Z1263 u90 90),Z4078,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1952,(R u52 Z2663 52)⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1460,Z4166,Z1460,Z1460⟩,(R Z2141 u58 58),Z2796⟩,⟨⟨Z919,Z3909,Z919,Z919⟩,(R Z1585 u96 96),Z2287,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3390,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1124 7),Z4006,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1840,(R u57 Z2506 57)⟩,⟨⟨Z500,Z3632,Z500,Z500⟩,⟨(R Z1347 u59 59),Z4108,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),Z2727⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2181,Z2815⟩,⟨⟨Z980,Z3929,Z980,Z980⟩,(R u65 Z1670 65),Z2315,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3205 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z3934,Z991,Z991⟩,(R u65 Z1681 65),(R Z2327 u125 125)⟩,⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1132,Z4011,Z1132,Z1132⟩,(R Z1849 u116 116),(R u121 Z2531 121)⟩,⟨⟨(R Z521 u76 76),Z3645,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1360,Z4113,Z1360,Z1360⟩,(R u71 Z2004 71),Z2736⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,(R u32 Z1492 32),(R Z2193 u59 59),Z2821⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3258 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1031,Z3955,Z1031,Z1031⟩,Z1722,(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1176,Z4046,Z1176,Z1176⟩,Z1886,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z599,Z3707,Z599,Z599⟩,⟨(R u32 (R u12 Z1387 12) 32),Z4131,(R u32 (R u12 Z1387 12) 32),(R u32 (R u12 Z1387 12) 32)⟩,(R Z2062 u112 112),Z2759⟩,⟨⟨(R u65 Z832 65),Z3868,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1536 32),Z2223,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z3973,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2419⟩,⟨⟨(R u65 Z405 65),Z3547,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1226 57),Z4065,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1926 u46 46),(R u52 Z2652 52)⟩,⟨⟨(R Z631 u69 69),Z3754,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1440,(R Z4155 u115 115),Z1440,Z1440⟩,(R u121 Z2100 121),Z2783⟩,⟨⟨Z878,Z3896,Z878,Z878⟩,Z1571,(R u48 (R u12 Z2241 12) 48),Z2900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),Z3993,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u52 Z1811 52),(R (R u48 (R Z2460 u16 16) 48) u64 64)⟩,⟨⟨(R (R Z471 u76 76) u90 90),Z3593,(R (R Z471 u76 76) u90 90),(R (R Z471 u76 76) u90 90)⟩,⟨(R Z1291 u58 58),(R Z4084 u115 115),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,Z1471,Z2152,Z2803⟩,⟨⟨Z929,Z3916,Z929,Z929⟩,(R (R u32 (R Z1612 u16 16) 32) u64 64),(R Z2298 u46 46),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1000 u116 116),Z3938,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1687,Z2362⟩,⟨⟨(R u71 Z302 71),Z3437,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1146 71),(R Z4032 u90 90),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1853,(R u52 Z2545 52)⟩,⟨⟨(R u12 Z531 12),Z3663,(R u12 Z531 12),(R u12 Z531 12)⟩,⟨(R Z1372 u123 123),Z4118,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u48 Z2016 48),Z2745⟩,⟨⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),Z2197,Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3291,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,Z3959,Z1037,Z1037⟩,Z1730,(R u48 Z2388 48)⟩,⟨⟨Z368,Z3508,Z368,Z368⟩,⟨Z1190,(R Z4051 u90 90),Z1190,Z1190⟩,Z1895,(R u52 Z2598 52)⟩,⟨⟨Z607,Z3713,Z607,Z607⟩,⟨(R u12 Z1391 12),Z4136,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u57 Z2070 57),Z2764⟩,⟨⟨Z840,Z3876,Z840,Z840⟩,(R u32 Z1540 32),(R u12 Z2227 12),Z2869⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3327,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u6 Z1071 6),Z3977,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1772,Z2424⟩,⟨⟨(R u65 Z412 65),Z3564,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1234 57),Z4070,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z641 6),Z3760,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1451 u61 61),Z4159,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2107 121),Z2787⟩,⟨⟨(R Z896 u90 90),Z3900,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1576,Z2257,Z2909⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3378,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z3997,Z1105,Z1105⟩,Z1827,(R u57 Z2493 57)⟩,⟨⟨(R u12 Z477 12),Z3613,(R u12 Z477 12),(R u12 Z477 12)⟩,⟨(R Z1295 u58 58),Z4088,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),Z2713⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2161,Z2807⟩,⟨⟨Z951,Z3920,Z951,Z951⟩,(R u1 Z1647 1),(R Z2302 u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z3945,Z1004,Z1004⟩,Z1701,Z2374⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,Z2560⟩,⟨⟨(R u12 Z551 12),Z3672,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u32 Z1376 32),Z4122,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u48 Z2028 48),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2205,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3312 u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,Z3965,Z1045,Z1045⟩,Z1741,Z2393⟩,⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1210 u96 96),(R Z4056 u90 90),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1903 u69 69),Z2606⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,⟨(R u12 Z1395 12),(R Z4147 u115 115),(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u57 Z2078 57),Z2768⟩,⟨⟨Z854,Z3880,Z854,Z854⟩,Z1545,(R u12 Z2232 12),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3335,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1077 6),(R Z3983 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,(R Z2430 u112 112)⟩,⟨⟨(R u12 Z425 12),Z3572,(R u12 Z425 12),(R u12 Z425 12)⟩,⟨(R u121 Z1258 121),Z4074,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1949 70),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z667 70),Z3773,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1456,Z4163,Z1456,Z1456⟩,Z2121,Z2792⟩,⟨⟨Z909,Z3906,Z909,Z909⟩,(R Z1582 u96 96),(R (R Z2274 u76 76) u112 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1118 7),(R Z4003 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1834,(R u57 Z2502 57)⟩,⟨⟨(R u12 Z484 12),Z3618,(R u12 Z484 12),(R u12 Z484 12)⟩,⟨(R Z1344 u59 59),Z4104,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3809,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),(R Z2168 u122 122),Z2812⟩,⟨⟨Z972,Z3926,Z972,Z972⟩,(R u1 Z1656 1),Z2307,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3245,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z3949,Z1019,Z1019⟩,Z1715,(R Z2379 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3467,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1163,(R Z4042 u115 115),Z1163,Z1163⟩,Z1880,Z2577⟩,⟨⟨Z584,Z3690,Z584,Z584⟩,⟨(R u32 (R u12 Z1381 12) 32),Z4127,(R u32 (R u12 Z1381 12) 32),(R u32 (R u12 Z1381 12) 32)⟩,Z2043,Z2755⟩,⟨⟨(R u65 Z824 65),Z3862,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1530 u90 90) u96 96),(R Z2219 u123 123),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3316 u96 96) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1054 u69 69),Z3969,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2398⟩,⟨⟨(R u65 Z396 65),Z3534,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1216,(R Z4060 u90 90),Z1216,Z1216⟩,(R u6 Z1915 6),(R u52 Z2648 52)⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,⟨(R (R (R Z1427 u76 76) u90 90) u96 96),Z4151,(R (R (R Z1427 u76 76) u90 90) u96 96),(R (R (R Z1427 u76 76) u90 90) u96 96)⟩,Z2086,Z2779⟩,⟨⟨Z863,Z3884,Z863,Z863⟩,Z1550,(R u48 (R u12 Z2236 12) 48),Z2889⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3351,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1798 u115 115),(R (R u48 (R Z2456 u46 46) 48) u64 64)⟩,⟨⟨(R u12 Z437 12),Z3578,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1272,Z4079,Z1272,Z1272⟩,Z1958,(R u52 Z2664 52)⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1462,Z4167,Z1462,Z1462⟩,(R (R Z2142 u46 46) u58 58),Z2797⟩,⟨⟨Z921,Z3910,Z921,Z921⟩,(R u32 Z1589 32),Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1126 7),Z4007,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1843,Z2511⟩,⟨⟨Z512,Z3633,Z512,Z512⟩,⟨Z1349,Z4109,Z1349,Z1349⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2183,Z2817⟩,⟨⟨Z982,Z3930,Z982,Z982⟩,(R u65 Z1673 65),Z2317,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3206 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z994,Z3935,Z994,Z994⟩,(R u65 Z1682 65),(R Z2328 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3433,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),Z4012,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1850 u116 116),(R u121 Z2532 121)⟩,⟨⟨(R Z522 u76 76),Z3651,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1365,Z4114,Z1365,Z1365⟩,Z2005,Z2738⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3833,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R u32 Z1493 32),(R Z2194 u59 59),Z2823⟩⟩,⟨⟨⟨Z35,(R (R Z3259 u123 123) u125 125),Z35,Z35⟩,⟨Z1032,Z3956,Z1032,Z1032⟩,Z1724,(R u48 Z2385 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u32 Z1178 32),Z4047,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3708,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1388 32),Z4133,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R Z2063 u112 112),Z2760⟩,⟨⟨(R u65 Z834 65),Z3873,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1537 32),(R u48 Z2224 48),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z3974,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2420⟩,⟨⟨(R u65 Z408 65),Z3548,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1229 57),Z4066,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),(R u52 Z2653 52)⟩,⟨⟨(R Z632 u69 69),Z3756,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1445,(R Z4156 u115 115),Z1445,Z1445⟩,(R u121 Z2102 121),Z2784⟩,⟨⟨Z884,Z3897,Z884,Z884⟩,Z1572,(R u48 (R u12 Z2242 12) 48),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z3994,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1818 52),(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64)⟩,⟨⟨(R Z472 u90 90),Z3596,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R Z1292 u58 58),Z4085,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),Z2703⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2154,Z2804⟩,⟨⟨Z935,Z3917,Z935,Z935⟩,(R (R u32 (R Z1613 u16 16) 32) u64 64),(R (R Z2299 u46 46) u61 61),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1001 u116 116),Z3939,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1693,Z2363⟩,⟨⟨(R u71 Z303 71),Z3439,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1148 71),Z4033,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1854,(R u52 Z2553 52)⟩,⟨⟨(R u12 Z537 12),Z3665,(R u12 Z537 12),(R u12 Z537 12)⟩,⟨(R Z1373 u123 123),Z4119,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u48 Z2019 48),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2200,Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3292,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z3960,Z1039,Z1039⟩,Z1731,(R u48 Z2389 48)⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1193,(R Z4052 u90 90),Z1193,Z1193⟩,(R Z1900 u69 69),(R u52 Z2600 52)⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,⟨(R u32 (R u12 Z1392 12) 32),Z4137,(R u32 (R u12 Z1392 12) 32),(R u32 (R u12 Z1392 12) 32)⟩,(R u57 Z2072 57),Z2765⟩,⟨⟨Z845,Z3877,Z845,Z845⟩,(R u32 Z1541 32),(R u48 Z2228 48),(R u52 Z2871 52)⟩⟩,⟨⟨⟨Z164,Z3328,Z164,Z164⟩,⟨(R u6 Z1073 6),Z3978,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2425⟩,⟨⟨Z417,Z3566,Z417,Z417⟩,⟨(R u57 Z1235 57),(R Z4071 u115 115),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1453 u61 61),Z4160,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2109 121),Z2788⟩,⟨⟨(R Z897 u90 90),Z3901,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1578,Z2263,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3380,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,Z3998,Z1110,Z1110⟩,Z1829,(R u57 Z2496 57)⟩,⟨⟨(R u12 Z478 12),Z3614,(R u12 Z478 12),(R u12 Z478 12)⟩,⟨Z1322,Z4089,Z1322,Z1322⟩,(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),(R Z2164 u122 122),Z2808⟩,⟨⟨(R u52 Z958 52),Z3921,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u1 Z1650 1),Z2303,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3235 u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,Z3946,Z1008,Z1008⟩,Z1704,(R Z2376 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R (R u12 Z552 12) u16 16),Z3674,(R (R u12 Z552 12) u16 16),(R (R u12 Z552 12) u16 16)⟩,⟨(R u12 Z1378 12),Z4123,(R u12 Z1378 12),(R u12 Z1378 12)⟩,Z2034,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3859,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2209,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3313 u96 96) u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z3966,Z1048,Z1048⟩,Z1742,Z2394⟩,⟨⟨(R u1 Z382 1),Z3522,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1213 u96 96),(R (R Z4057 u90 90) u115 115),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1905,Z2610⟩,⟨⟨Z616,Z3721,Z616,Z616⟩,⟨Z1410,Z4148,Z1410,Z1410⟩,(R u57 Z2080 57),Z2770⟩,⟨⟨Z856,Z3881,Z856,Z856⟩,Z1546,(R u12 Z2233 12),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3337,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1079,(R Z3984 u90 90),Z1079,Z1079⟩,(R Z1795 u115 115),(R Z2431 u112 112)⟩,⟨⟨Z431,Z3574,Z431,Z431⟩,⟨(R u121 Z1260 121),Z4075,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1457,Z4164,Z1457,Z1457⟩,(R (R Z2138 u46 46) u58 58),Z2793⟩,⟨⟨Z913,(R Z3907 u90 90),Z913,Z913⟩,(R Z1583 u96 96),(R (R Z2275 u76 76) u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1120 7),(R Z4004 u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨Z490,Z3619,Z490,Z490⟩,⟨(R Z1345 u59 59),Z4106,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3811,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),(R Z2169 u122 122),Z2813⟩,⟨⟨Z978,(R Z3927 u115 115),Z978,Z978⟩,(R u1 Z1658 1),Z2309,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z3950,Z1022,Z1022⟩,Z1716,(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u32 Z1168 32),Z4043,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1881,Z2586⟩,⟨⟨Z587,Z3691,Z587,Z587⟩,⟨(R u32 Z1382 32),Z4128,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2049,Z2756⟩,⟨⟨(R u65 Z826 65),Z3863,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1533 u90 90) u96 96),(R Z2220 u123 123),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1055 u69 69),Z3970,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2399⟩,⟨⟨(R u65 Z399 65),Z3536,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1220 57),(R Z4061 u90 90),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1918 6),(R u52 Z2649 52)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨Z1428,Z4152,Z1428,Z1428⟩,(R u121 Z2093 121),Z2780⟩,⟨⟨Z868,Z3885,Z868,Z868⟩,Z1552,(R u12 Z2238 12),Z2893⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3352,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1093 70),Z3988,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R u48 (R (R Z2457 u16 16) u46 46) 48)⟩,⟨⟨Z440,Z3579,Z440,Z440⟩,⟨Z1275,Z4080,Z1275,Z1275⟩,(R u7 Z1962 7),(R u52 Z2665 52)⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,(R (R Z2143 u46 46) u58 58),Z2800⟩,⟨⟨Z924,Z3911,Z924,Z924⟩,(R (R u32 Z1609 32) u64 64),Z2291,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1846 u116 116),(R u121 Z2519 121)⟩,⟨⟨Z513,Z3635,Z513,Z513⟩,⟨Z1350,Z4110,Z1350,Z1350⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2185,Z2818⟩,⟨⟨Z985,Z3931,Z985,Z985⟩,(R u65 Z1675 65),(R Z2323 u125 125),Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307651 ok2307651)
