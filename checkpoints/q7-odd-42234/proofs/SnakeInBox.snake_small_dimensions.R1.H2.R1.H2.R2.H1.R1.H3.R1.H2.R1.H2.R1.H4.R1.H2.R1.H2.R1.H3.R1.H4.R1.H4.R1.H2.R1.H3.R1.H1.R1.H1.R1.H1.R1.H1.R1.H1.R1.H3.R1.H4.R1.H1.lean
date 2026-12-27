import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 548883) (lf 3825541145) (lf 141302345490593) (lf 3457347)) (node (lf 1270046982769180699) (lf 8523341871) (lf 1117020816129196200) (lf 3506553)) (node (lf 55528894341157) (lf 128106595131529) (lf 25233924152) (lf 138551887888456)) (node (lf 15906349229) (lf 22817570836) (lf 3227913) (lf 15906349229))) (node (node (lf 647199) (lf 11584834533905444192282) (lf 7181459523) (lf 3539285)) (node (lf 10537361557) (lf 1441185969646010400) (lf 130857655943338) (lf 3539327)) (node (lf 6912548903) (lf 5167996997) (lf 208915598770268) (lf 1884262)) (node (lf 12819226791) (lf 1810635) (lf 3227925) (lf 12819226791))) (node (node (lf 3557007381) (lf 68723570860085) (lf 129757741613220) (lf 3514795)) (node (lf 6375596055) (lf 11953940561512800755778) (lf 139104127590605) (lf 125355600674856)) (node (lf 101716168319113) (lf 15906611405) (lf 210015244632126) (lf 101716168319113)) (node (lf 11363464596172608782372) (lf 16980386013) (lf 3309863) (lf 11363464596172608782372))) (node (node (lf 10330428900450345598996) (lf 851282596235411612) (lf 127558852591782) (lf 3285391)) (node (lf 6509830169) (lf 15436726471) (lf 140203773485287) (lf 139650057355316)) (node (lf 1053944579064430763) (lf 14966972615) (lf 141304291885280) (lf 1053944579064430763)) (node (lf 1515577) (lf 15101321423) (lf 3424567) (lf 1515577)))) (node (node (node (lf 145138219417609) (lf 136901614280873) (lf 141302345375905) (lf 3457353)) (node (lf 102265185861787) (lf 105015844126878) (lf 59930565173291) (lf 3375485)) (node (lf 15369314469) (lf 8560226109437932765320) (lf 141303956185305) (lf 128657893703776)) (node (lf 4228259887) (lf 22952001558) (lf 3260685) (lf 4228259887))) (node (node (lf 1695903) (lf 105015911211163) (lf 1603340847750594628) (lf 3473751)) (node (lf 14832378013) (lf 4765294659) (lf 59930565189677) (lf 123155503644696)) (node (lf 15503532199) (lf 7315529805) (lf 1711436585126035516) (lf 1917034)) (node (lf 3288719401) (lf 1826971) (lf 3490073) (lf 3288719401))) (node (node (lf 12080873621) (lf 4094074909) (lf 61029808136231) (lf 3457381)) (node (lf 12819112095) (lf 15302459589) (lf 1067481769849749676) (lf 136350717116456)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 141304358887647) (lf 8560081976655523119240)) (node (lf 103916265447589) (lf 139103322218701) (lf 3260715) (lf 103916265447589))) (node (node (lf 119307817394325) (lf 1135011022027194524) (lf 128108608659657) (lf 3359091)) (node (lf 123705863938201) (lf 1477220814650114056) (lf 140203773485231) (lf 126456320278586)) (node (lf 7315234859) (lf 53331750395977) (lf 3187075) (lf 7315234859)) (node (lf 8120639541) (lf 17114587343) (lf 3359035) (lf 8120639541)))) (node (node (node (lf 11275534473) (lf 136351858458792) (lf 9445746397716005126304) (lf 3178833)) (node (lf 6241361947) (lf 4228358201) (lf 13355938164155175485482) (lf 3473789)) (node (lf 99517413531813) (lf 1663051) (lf 140754200363224) (lf 139653010145376)) (node (lf 4228243495) (lf 123709622395033) (lf 3211535) (lf 4228243495))) (node (node (lf 1812111379) (lf 103366643761306) (lf 1603340847750348836) (lf 3342685)) (node (lf 8117414157133615939732) (lf 1613893) (lf 68726792429613) (lf 1245208)) (node (lf 1384489) (lf 14027432139) (lf 140754468831452) (lf 2031736)) (node (lf 11879678120) (lf 6510321741) (lf 3244315) (lf 11879678120))) (node (node (lf 204823) (lf 95509714816837451367415836) (lf 1612349146650951718) (lf 3408231)) (node (lf 12819095703) (lf 4899528771) (lf 69826438324327) (lf 109963242962996)) (node (lf 1342130966160048171) (lf 7449731143) (lf 140754603065534) (lf 1342130966160048171)) (node (lf 101167217803412) (lf 6510338127) (lf 3375413) (lf 101167217803412))) (node (node (lf 6789122479188201341064) (lf 516143) (lf 128108608430249) (lf 3506547)) (node (lf 1368229) (lf 128106595147973) (lf 1144045712696983726) (lf 138550948364346)) (node (lf 7315234853) (lf 123709085573321) (lf 3350935) (lf 7315234853)) (node (lf 3825541145) (lf 53332690051105) (lf 3277117) (lf 3825541145)))) (node (node (node (lf 1417373) (lf 11584834534455804051498) (lf 7181475939) (lf 3391829)) (node (lf 4093878293) (lf 4228259873) (lf 131407411765419) (lf 3383707)) (node (lf 1026919682631073957) (lf 15772262603) (lf 1153058409375531192) (lf 136354743648356)) (node (lf 16040468655) (lf 123159866572952) (lf 3326223) (lf 16040468655))) (node (node (lf 29138736029715) (lf 4094124077) (lf 130307497435301) (lf 3375457)) (node (lf 6375612447) (lf 6778560579) (lf 130307900350669) (lf 98967321215016)) (node (lf 10920724719606218129416) (lf 14027432133) (lf 1153060608667254972) (lf 139654620758136)) (node (lf 483379) (lf 8389369933) (lf 3277089) (lf 483379))) (node (node (lf 1245335) (lf 139100906021037) (lf 128108608413863) (lf 3441003)) (node (lf 1318945) (lf 6912860231) (lf 69826438291535) (lf 128654940913716)) (node (lf 12550791339) (lf 14966989007) (lf 141304359002337) (lf 12550791339)) (node (lf 1396149973103820822) (lf 69825498701855) (lf 3506485) (lf 1396149973103820822))) (node (node (lf 7969822190145161576584) (lf 8523341855) (lf 136904835670185) (lf 3408249)) (node (lf 1351717) (lf 119310502125705) (lf 811059) (lf 126457259802696)) (node (lf 11879686309) (lf 123159329751240) (lf 3514795) (lf 11879686309)) (node (lf 3825639449) (lf 1585320401457348640) (lf 3440961) (lf 3825639449))))) (node (node (node (node (lf 17314627602) (lf 8120639529) (lf 123709890961569) (lf 3490115)) (node (lf 10671595675) (lf 8523341855) (lf 1117020815994978472) (lf 3539321)) (node (lf 1315079681447624741) (lf 128107668971721) (lf 25233924152) (lf 139651399532616)) (node (lf 1433647) (lf 186923151294484) (lf 3178765) (lf 1433647))) (node (node (lf 647215) (lf 105016045559979) (lf 1876069) (lf 3359063)) (node (lf 12684861595) (lf 1441185969645944864) (lf 1941613) (lf 92369177608216)) (node (lf 6912598055) (lf 7315497035) (lf 208915598770236) (lf 136354877866086)) (node (lf 16040452263) (lf 1810587) (lf 3277077) (lf 16040452263))) (node (node (lf 10182836931263069331474) (lf 68723570860077) (lf 1892455) (lf 3375461)) (node (lf 6375858207) (lf 125907840344261) (lf 139104127590573) (lf 126455112319016)) (node (lf 128105521160357) (lf 8707854109071898132676) (lf 210015244501054) (lf 128105521160357)) (node (lf 11363464596172608782356) (lf 15101304989) (lf 3457321) (lf 11363464596172608782356))) (node (node (lf 10330428900450345598984) (lf 1135011022429913260) (lf 1071984270166769830) (lf 3309935)) (node (lf 10625756950164884652056) (lf 1646665) (lf 131407411994831) (lf 109963645616186)) (node (lf 1417261) (lf 16040714439) (lf 141304291852512) (lf 1417261)) (node (lf 466997) (lf 17114603743) (lf 3473719) (lf 466997)))) (node (node (node (lf 145140366901257) (lf 136901614280857) (lf 9445746397716005191888) (lf 3490121)) (node (lf 1286173) (lf 139650796044462) (lf 13355938164705535475786) (lf 3391869)) (node (lf 12148121765) (lf 8560262138234951729288) (lf 141303956185273) (lf 1835104)) (node (lf 7449485359) (lf 22951804950) (lf 3293453) (lf 7449485359))) (node (node (lf 1695919) (lf 104466222637226) (lf 1603340847750594596) (lf 3490135)) (node (lf 12684861589) (lf 5033730115) (lf 68726792478797) (lf 125354526933016)) (node (lf 127005338443943) (lf 6241755205) (lf 141304224653533) (lf 136355146301546)) (node (lf 3288703017) (lf 1663131) (lf 3522841) (lf 3288703017))) (node (node (lf 1237015) (lf 8389107765) (lf 1612349146651181126) (lf 3506533)) (node (lf 14966595743) (lf 15302492357) (lf 1135037413930401964) (lf 138549740404776)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 141304358887615) (lf 8560118009301034123400)) (node (lf 103916265447573) (lf 139103322218653) (lf 3309867) (lf 103916265447573))) (node (node (lf 119309428007061) (lf 1564735) (lf 128108608659625) (lf 3391859)) (node (lf 88521290514584) (lf 1477224663142137864) (lf 140203773452495) (lf 128655343566906)) (node (lf 3288703013) (lf 1513254010252525640) (lf 3195139) (lf 3288703013)) (node (lf 466985) (lf 17114587295) (lf 3391803) (lf 466985)))) (node (node (node (lf 13423149193) (lf 136351858360472) (lf 9445746397715736690848) (lf 3211601)) (node (lf 2214830101) (lf 4228358193) (lf 131407546245323) (lf 3506557)) (node (lf 125905692598437) (lf 1486230763086635074) (lf 140754200363192) (lf 126459138850916)) (node (lf 7449468967) (lf 136904298930329) (lf 3244303) (lf 7449468967))) (node (node (lf 1812127763) (lf 104466155389082) (lf 130307766132933) (lf 3162463)) (node (lf 1302559) (lf 4899512387) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 26940786663461) (lf 13758980293) (lf 140754468831420) (lf 2064508)) (node (lf 434227) (lf 8389402717) (lf 3277083) (lf 434227))) (node (node (lf 188435) (lf 103916399665325) (lf 13208364209366475784230) (lf 3424615)) (node (lf 14966579351) (lf 5302198343) (lf 61030076833839) (lf 123157382692916)) (node (lf 12550774955) (lf 7449862223) (lf 140754602934462) (lf 12550774955)) (node (lf 103366241058964) (lf 8523620447) (lf 3391797) (lf 103366241058964))) (node (node (lf 7969714099905612644488) (lf 516127) (lf 136904835899593) (lf 3539315)) (node (lf 1400997) (lf 110514274869385) (lf 1076488969238724782) (lf 139650460008506)) (node (lf 7315365933) (lf 123709085556937) (lf 3416479) (lf 7315365933)) (node (lf 8120639529) (lf 53332689952801) (lf 3350935) (lf 8120639529)))) (node (node (node (lf 1679517) (lf 11584834534455804051482) (lf 6778806339) (lf 3424597)) (node (lf 6241361941) (lf 4094107681) (lf 130857723322570) (lf 3408255)) (node (lf 1368103) (lf 15772278987) (lf 1153058409375531192) (lf 138553766936676)) (node (lf 11745452199) (lf 136354476007576) (lf 3522835) (lf 11745452199))) (node (node (lf 1946329107) (lf 8389107771) (lf 129757943210180) (lf 3408225)) (node (lf 2080595991) (lf 5167980613) (lf 130307900350637) (lf 102265856147496)) (node (lf 128105521160359) (lf 15906513101) (lf 2089087) (lf 139654889193596)) (node (lf 417811) (lf 8389369885) (lf 3178789) (lf 417811))) (node (node (lf 1294487) (lf 139100906021021) (lf 130857454854342) (lf 3309933)) (node (lf 53328528793625) (lf 127007486189767) (lf 69826438291503) (lf 1474612)) (node (lf 15772016811) (lf 16040730831) (lf 141304358969569) (lf 15772016811)) (node (lf 1396146674166186006) (lf 8523604047) (lf 3522869) (lf 1396146674166186006))) (node (node (lf 7969822190145161560200) (lf 8523341883) (lf 1117020816129425608) (lf 3424633)) (node (lf 29140078370853) (lf 119311039013061) (lf 24831082546) (lf 128656283091016)) (node (lf 12685025453) (lf 6241689621) (lf 3547567) (lf 12685025453)) (node (lf 8120639541) (lf 1585320401457250336) (lf 3522881) (lf 8120639541))))) (node (node (node (node (lf 1122313) (lf 8120639513) (lf 141302345474209) (lf 3178821)) (node (lf 12550643867) (lf 140200551866543) (lf 1925227) (lf 3187075)) (node (lf 1315106069726691365) (lf 8560262142083443769540) (lf 25233924152) (lf 125359358771296)) (node (lf 3288719403) (lf 6375923735) (lf 3195149) (lf 3288719403))) (node (node (lf 148439304618014) (lf 105016045559963) (lf 55531981545509) (lf 3408215)) (node (lf 10805813397) (lf 1441185969377509408) (lf 68726792478821) (lf 98966247473176)) (node (lf 1324114368627277863) (lf 5436448837) (lf 208915598639164) (lf 138553901154406)) (node (lf 16040583343) (lf 14832722075) (lf 3375385) (lf 16040583343))) (node (node (lf 99516339658901) (lf 68723570860061) (lf 61029808365639) (lf 3391845)) (node (lf 10805829787) (lf 13691846853) (lf 1135037413930598604) (lf 128654135607336)) (node (lf 128104447385737) (lf 1695823) (lf 1720444884026638398) (lf 128104447385737)) (node (lf 11363446580124630417428) (lf 16980353229) (lf 3522857) (lf 11363446580124630417428))) (node (node (lf 10330428900450345582600) (lf 1135011022429913244) (lf 130857387475110) (lf 3342703)) (node (lf 123705863954589) (lf 44535120453701) (lf 131407411994799) (lf 123157785346106)) (node (lf 3288703019) (lf 16040845519) (lf 141304157634784) (lf 3288703019)) (node (lf 3825639465) (lf 15101321375) (lf 3506487) (lf 3825639465)))) (node (node (node (lf 145140367032329) (lf 136901614182553) (lf 8302034753247350751392) (lf 3195211)) (node (lf 2214830107) (lf 139650796044446) (lf 13355938164705535475754) (lf 3416479)) (node (lf 15369347237) (lf 8560262142083443769480) (lf 141303956054201) (lf 136354475212896)) (node (lf 3154468903) (lf 188022797156374) (lf 3326221) (lf 3154468903))) (node (node (lf 13825851550) (lf 104466222637210) (lf 1603336999258325028) (lf 3539287)) (node (lf 14832345237) (lf 6644359235) (lf 68726792478765) (lf 126454038577176)) (node (lf 15503581351) (lf 7315497029) (lf 141304224653501) (lf 138554169589866)) (node (lf 1369121227842879528) (lf 122060556288154) (lf 3162395) (lf 1369121227842879528))) (node (node (lf 2080579607) (lf 8389107757) (lf 1612349146651181094) (lf 3539301)) (node (lf 10671579287) (lf 125358017413317) (lf 1135037413527748780) (lf 139649252048936)) (node (lf 1400875) (lf 6375989323) (lf 141304358756543) (lf 1400875)) (node (lf 103366442524836) (lf 1135030266232406172) (lf 3260721) (lf 103366442524836))) (node (node (lf 101715631349897) (lf 516155) (lf 136904835915977) (lf 3424627)) (node (lf 123156108132508) (lf 114912455614661) (lf 140203773452463) (lf 1523770)) (node (lf 7315267629) (lf 1513262256791076940) (lf 3219847) (lf 7315267629)) (node (lf 466969) (lf 1144037465621381278) (lf 3440955) (lf 466969)))) (node (node (node (lf 630829) (lf 1531963) (lf 9445746396616225063072) (lf 3342673)) (node (lf 4093911069) (lf 4228358177) (lf 131407546245291) (lf 3539325)) (node (lf 125906229469349) (lf 1486246156383649867) (lf 140754200232120) (lf 128658162139236)) (node (lf 7449600047) (lf 136903761928345) (lf 3260687) (lf 7449600047))) (node (node (lf 10109040946669330530323) (lf 1548349) (lf 130307766132901) (lf 3318163)) (node (lf 2214846491) (lf 55530236715075) (lf 13429788191944845393964) (lf 138548666662936)) (node (lf 10920724719606218145828) (lf 14832738507) (lf 140754468700348) (lf 2080894)) (node (lf 3959857203) (lf 6510321693) (lf 3178785) (lf 3959857203))) (node (node (lf 253975) (lf 103916399665309) (lf 131407277777095) (lf 3457383)) (node (lf 14966841503) (lf 6912811079) (lf 69826438324303) (lf 125356405981236)) (node (lf 15772000427) (lf 14027448523) (lf 140203706269886) (lf 15772000427)) (node (lf 3422871575) (lf 6510338079) (lf 3424565) (lf 3422871575))) (node (node (lf 7969822190145161576596) (lf 1040447) (lf 136904835899561) (lf 3252619)) (node (lf 1400999) (lf 119311039013063) (lf 1144045712696787118) (lf 123158724870216)) (node (lf 12684992683) (lf 114912791199944) (lf 3449251) (lf 12684992683)) (node (lf 8120639513) (lf 53332555735073) (lf 3375425) (lf 8120639513)))) (node (node (node (lf 1679533) (lf 11584834534455803985946) (lf 7181492323) (lf 3473749)) (node (lf 6241624093) (lf 4094042145) (lf 130857723322538) (lf 3441023)) (node (lf 3154452519) (lf 128656686547147) (lf 2072701) (lf 139653278580836)) (node (lf 12819226795) (lf 136354006106264) (lf 3178773) (lf 12819226795))) (node (node (lf 3556941843) (lf 33539064504365) (lf 129757943210148) (lf 3440993)) (node (lf 6375596059) (lf 6778593349) (lf 139104127639757) (lf 109962437656616)) (node (lf 128104447402121) (lf 14832738501) (lf 69826438225983) (lf 128104447402121)) (node (lf 3959840787) (lf 12839492374438441746460) (lf 3227941) (lf 3959840787))) (node (node (lf 1253401) (lf 139100905971885) (lf 130857454854310) (lf 3342701)) (node (lf 6509830175) (lf 13826064583) (lf 13503516619794991923246) (lf 136351522422836)) (node (lf 129205167055019) (lf 13893198023) (lf 141304224751841) (lf 129205167055019)) (node (lf 1396149973103722518) (lf 8523603999) (lf 3359031) (lf 1396149973103722518))) (node (node (lf 1269787) (lf 69823216705583) (lf 1117020816129425576) (lf 3449251)) (node (lf 55528357437477) (lf 128107132035269) (lf 2039929) (lf 1638472)) (node (lf 12684992677) (lf 22817767492) (lf 3383707) (lf 12684992677)) (node (lf 31339638497305) (lf 1585320401323032608) (lf 3547567) (lf 31339638497305))))) (node (node (node (node (lf 40134926082057) (lf 101716973658265) (lf 141302345441441) (lf 3195205)) (node (lf 12550660251) (lf 140200551866527) (lf 61030211084331) (lf 3219847)) (node (lf 12148088997) (lf 7969930299079227113608) (lf 25233924152) (lf 126458870415456)) (node (lf 3288719399) (lf 22952001606) (lf 3244301) (lf 3288719399))) (node (node (lf 1433759) (lf 103916399583387) (lf 59930162274341) (lf 3424599)) (node (lf 12684894365) (lf 1441184869865881632) (lf 59930565189709) (lf 102264782405656)) (node (lf 11745435815) (lf 6241787981) (lf 1711436585126035516) (lf 139653412798566)) (node (lf 8781505959783715651750) (lf 1827019) (lf 3424537) (lf 8781505959783715651750))) (node (node (lf 10470228117) (lf 4094074925) (lf 61029808365607) (lf 3424613)) (node (lf 10805829783) (lf 125358017413317) (lf 1135037413930598572) (lf 1376296)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 1720444884026638398) (lf 6789194545579406164104)) (node (lf 11363464596172608667668) (lf 16980353181) (lf 3162411) (lf 11363464596172608667668))) (node (node (lf 101715631349909) (lf 1135011022429847708) (lf 136904835916005) (lf 3482023)) (node (lf 123705863954585) (lf 1477224663142154308) (lf 140203773485263) (lf 125356808634426)) (node (lf 3020251173) (lf 8781650092566125297862) (lf 3162371) (lf 3020251173)) (node (lf 3825639449) (lf 140202833862863) (lf 3522871) (lf 3825639449)))) (node (node (node (lf 110512261243017) (lf 101716906541208) (lf 9445746397716005191840) (lf 3342667)) (node (lf 1946378261) (lf 139650795946142) (lf 13355929156955920744490) (lf 3441021)) (node (lf 15369412773) (lf 8560262142083443753096) (lf 136904835801273) (lf 138553498501216)) (node (lf 7449468971) (lf 136904298930377) (lf 3162383) (lf 7449468971))) (node (node (lf 1543675923) (lf 855787295844155546) (lf 13134568224772871192612) (lf 3277149)) (node (lf 14832607389) (lf 11880144576919061954627) (lf 68726792429645) (lf 128653061865496)) (node (lf 126455515512999) (lf 7315628109) (lf 141304224522429) (lf 139653681234026)) (node (lf 11879694508) (lf 1810525) (lf 3195163) (lf 11879694508))) (node (node (lf 2080579607) (lf 8389107741) (lf 1612345298024710182) (lf 3359079)) (node (lf 12819095707) (lf 1630279) (lf 1957999) (lf 102266661453876)) (node (lf 1342104577880981547) (lf 6375989319) (lf 140754603065566) (lf 1342104577880981547)) (node (lf 103366442524820) (lf 1826911) (lf 3309873) (lf 103366442524820))) (node (node (lf 119309428072601) (lf 8523341883) (lf 136904835915945) (lf 3473779)) (node (lf 123156108116120) (lf 119310502125765) (lf 1144045712696983758) (lf 136351925076026)) (node (lf 4094009381) (lf 123709085573325) (lf 3227907) (lf 4094009381)) (node (lf 991289) (lf 1843297) (lf 3522875) (lf 991289)))) (node (node (node (lf 147339658756124) (lf 94902964506261946789871642) (lf 6913040483) (lf 3375445)) (node (lf 6241394717) (lf 4228325409) (lf 130307900137643) (lf 3359103)) (node (lf 125906229502117) (lf 13893214411) (lf 136904768684216) (lf 1867876)) (node (lf 11879702695) (lf 136354476007624) (lf 3293455) (lf 11879702695))) (node (node (lf 1220629) (lf 4094124085) (lf 128108474179749) (lf 3342687)) (node (lf 4228128799) (lf 5167947843) (lf 139104127639781) (lf 139648178307096)) (node (lf 10920724719606218145800) (lf 15906480331) (lf 139104060407996) (lf 138555109113976)) (node (lf 3557187603) (lf 68725987057693) (lf 3211553) (lf 3557187603))) (node (node (lf 10604445847) (lf 139100906021045) (lf 131407277777063) (lf 3391851)) (node (lf 8191210140627843104918) (lf 6912794691) (lf 69826438324271) (lf 126455917625396)) (node (lf 129205167038635) (lf 14027448519) (lf 141304359002361) (lf 129205167038635)) (node (lf 1396149973103820838) (lf 69825498701903) (lf 3473717) (lf 1396149973103820838))) (node (node (lf 7969822186296669536392) (lf 8523341871) (lf 128108474212521) (lf 3375481)) (node (lf 11409866916) (lf 128107668906183) (lf 1144045712428351662) (lf 125357748158536)) (node (lf 15906218155) (lf 123159329751244) (lf 3482023) (lf 15906218155)) (node (lf 3825639465) (lf 1585320401457348688) (lf 3408193) (lf 3825639465)))) (node (node (node (lf 13691617436) (lf 11584825526706189451290) (lf 6913024067) (lf 3490133)) (node (lf 10805813403) (lf 1441185969646010416) (lf 129758144315562) (lf 3506559)) (node (lf 56628003282983) (lf 1679437) (lf 68726792364093) (lf 128658296356966)) (node (lf 16040452267) (lf 14967087259) (lf 3195157) (lf 16040452267))) (node (node (lf 3556974613) (lf 33539064504349) (lf 127558718357668) (lf 3490145)) (node (lf 4228112407) (lf 6778626117) (lf 139104127639725) (lf 123156577386536)) (node (lf 128104984289445) (lf 15906480325) (lf 210015244632158) (lf 128104984289445)) (node (lf 1482805) (lf 15101305037) (lf 3162407) (lf 1482805))) (node (node (lf 18143619768341) (lf 139100905971869) (lf 1071984270166769830) (lf 3211631)) (node (lf 6509830173) (lf 15436677319) (lf 13503584176538449985582) (lf 138550545711156)) (node (lf 15772115115) (lf 16040714443) (lf 141304291885304) (lf 15772115115)) (node (lf 1396149972701069334) (lf 12913288357932668928030) (lf 3408183) (lf 1396149972701069334))) (node (node (lf 1270031589472165906) (lf 69823216705567) (lf 1049465172316979368) (lf 3473785)) (node (lf 55528894308389) (lf 128107668906181) (lf 3080313) (lf 136352864600136)) (node (lf 15906218149) (lf 22817767444) (lf 3211529) (lf 15906218149)) (node (lf 66524279119897) (lf 141302345490641) (lf 3391811) (lf 66524279119897))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223442648c78366078c07f88c71125232e18e83ac9193105c20c871e90ff213443f88748f770b5427d87bb0895163e342858e918f1e940e047ef88961fbc21448c589f621fc1c348c38aca153a460c1b5038118761be861d0859017e02f837e917f1294290482b807e20aa3f0c7e106f9186e33e861a905f20bc1be48bd89c2153a323c67d0c8d1ede34486990f6d169e33e85a69177083c28b48b9899e200204ac09507f1219e20e84d110cd179e2fe85e6916f092c0e148b5899e127233dc4ff0cf619f434e8800916709ac2a048b1870e112c32a8628915f221c29f48ad82521172455c46708b9201643d85068f5713fc402837c8c3f187c3d581c28fbf0b543ef48a980a207b443a8275114f220c0ec48a583b21dec0eb45938b26009231cc63907f118fe320863e8f831f0429448a38d1e1492450c2410a49227e3fb824b1135227634a85db0381226e3fd852491331fec29f48978e8a140231dc7bf0c7522560d981c0852b0a541fc489381fe1e42448c80f04ea1512447c4a3085115f62be84fe911b11343ddc7bb0cd5222e13a87f703ae222634e85e18cfa1782443c69d0d2f19f4329457d8cee15f434b87f6910b08dc10d48838c5619042f24505909a07a428248818cee06cc3d8487f8c4a1a34335476f85aa0af41c3876f06f920a641485028aeb0814070850307f215d433d487d846a149243dc7f10ced21e60e187f10ba121de167830890eb01441c44815902a1e4a439c2090a25036e06d83fa90e32054215474189f614163a0850490df0f0429a45fb883210aa2bdc57b0bf521b634b857d0c8610aa435c4d1089521a61e9853e8a4f0ecc1bf87e10a4d1ebe2be87ae8e871d0c427486782421132432c5270e871d0c323486385aa113a430c4d10899217e0eb8133053d0ad615a82d105d12176028885b84da07623d7c1b90f5d21661d9852090af048422747b784ea1eda42ac419094e0afc21448538bba1a642d24851806e0742427c4a50a4521360dc84fa9097155c2984849859e0c241cc484783ae1e5c2f0456b8d0e15aa3b1c763004921160b7816b82d60a7a421c2cf07152106028838a907f06cc0ec483d89a2200241dc03f070120e60fd81b5046e07022c1c583002d20de12581fb106b1f3c29247458e8a19ea419c03f06fd15a615e84288acf15a42b3483185aa0e1a417c7450c3520b627f803f105320a4340482b8d2620a62bc837e8f9f1f3c347482784961492412c03f0385208e29085738ae61a2a331c2bd085218741be44dd804a13742cb86350cc5099619982ca84c7099400c8262904315f434b874e903f0cec19c843a903b0cf4162481b867a0b2a032c1fd000e01923b4c3c70ed1206616d845a902f0f3c3fb48158efe13fa30cc3810c3215ce2b988138cf213fa408c543101f1a743e984fe8c13199c304480d894610ea405c2cf08c9202608d81d6900f09ec3ee48058f5219e2401c17d003d200613a85408fff082c28a47fd8416144a3fdc7a10d111fe61e987f784ea150a3fac3d30fba1fce3cc83868c4f19f431347f18d32188a3f7c64f0c851fb61b783428c6710741a5c2d508950d261a4834a8b331a143194571804a15c42cc47eb8482086a1fac6190d1a18ea175c3f505d51fa612b85368b8b15ec2e247e789b214fa3f2c7a10c851f8e3a185d48fc31d0c30d47df882e112a3eec3d30a851f6e275854e8c731e8431c47d9834200b22bac5750c791dae3b586968faf174c2fb434b869614fa2e9c68d0ba5191634686448b5319042d447978f2e15023eac5dd0beb1a642fa47d38aea19ea2d6c6850b591f4633d867d0bf11f3e2ba867b0a011f3623c87a68f97150c1a985408b5f1a1c2d747c98a061e8c2a14351870e0d4429f47c78afa1a5c2a147c584ae08b22e1c23b0a4915de2bb85c28cd313ec2e886990cd11f0e261801e8f8319e43dfc68d0d151ef63ab85d08f7715cc32847b98efa07022edc57b0bb51ed63da86188f6f1a5c2a047b58ae619e428145798af2187a3d9c6430f6315f43d7c66909f519261c0861d8c92199c30e47ad8c3e1eae32085d88f531a3430c47a78412145a3d2c7750bad1e8e33b87a18d321a5a2c8c5910d2d1e7e10c85e98afa17a22c8c57d0cee14122b6c0250ada16423cec4670a21182e2bc860a8f370b641c38353089515b62b685af00fd1e6631387978cfa1a723bec5050efa174a2e4c5b30cc217223cac1b504820702327c6990c9d1e4e15e842c8f23105c21547818ab60e4c28a4335866a1e023c7c43f087a0cfc162478d86c61e123c5c4ed06c600b23c4c15f09411e1e094846f08c11e160d2802c8f0705641194781866e14c23bfc6450efb1a3433c477b80aa014c3bc45e38bc6195633386548ef3048c3a4c74900051dde01b837e8eeb15dc324477380a207623b8c2bd06f91dbe3b586228edb15cc2e981c28ed715f430b475d800604043ae4769878a007a3b3c25b0ea11d9624e84a103020cdc00f47638b22161600b856d0b09159e2b380028ec301043afc0030ebb005c2b386850b051d6e28281d70eb319dc3abc6990bb91d562ab854e8c2318442c747538cee13fa308c6850c211d4625f84bd003d1d3e13d85408e9b092c291474b857a1bd23a4c0250ad61a1c2c847478b2200923a2c5210e8715d434747418cd21a6433b473f820e074239ec1ef0a05) (ReplayFast.packedGroup 6 0x1f263e486c68f8713043e1499b883a17f24a8c0170c291f263e481f7036a1cc413782370a0219e433b85d30bd61e840e1821b04321f2c2a080bd12a11f263e4873093330c641ba4245848a149202fc6270c36017c1c449978486148a4b4c26f12d126562c0858693270b441c349918baa070a320c3950c81263e3df85de931b10f4220847305891f8e3f188a0931707f4412463b914218ec1fb498988ce145a11ec1f90479217e0fb885e8ccf0e54333498786ba0c724c2c0f3093d257e1da895e93071cac20c8718930308dc486497f829a08624bec11b101525ee1fd832707f11d6609085010eb224822b6c1b50386086c10c803d017a15b24bcc4b70a6d25de197858492eb12dc220423d836a08f24b9c14d093925c6121852302d208624b7c03311b9087610c821d037a01fa3adc1210eb525b60f586b892d708ec4b4c0e10541259e1d985c28177140c33c87bf0b8500ce05d803300fd1df63be81c28f3f06d43cf4965805e0e224b1c4d10e450546244815092c303ec3af479f81f605a43cf85d092bf01041bf4771807a0dfa2fbc6550b2d0d461ed83508bb30f6c3f987e6856f163c15b87468baf008c36d45b58a6a14cc2618768856f160c15b856a85d70f4c1c4402380461c2a046c1f7046e09bc0da85d10bb2174c2f487a10af217dc10d82190a82150c150829f017a063c1a9808d0356163c2da858301c600fc1bf832b070101962ec85a90af2175c304803f000e0af43b882eb00c9257634e861b07020ac421f495b8b1e1d1c2c980030b06253415b402380461cd211ec237047923061ca88c0856f0adc1be49298fa617b233ac5cd02a1008e01181e50cea008a403c2bd086119d633a88068b9301fc2e48150918311cc28846758d3a1a842bd86748faf0e5449946758baa17841378237053e230409989208b9b10842cd402387a6008a11ec03f121a1f5c0e1402384de150c0f186a10af61a6c2f5869d0baa08dc13788c10b9a08f401145cd846e08fe06e82a0847b08f40da81670ce9008e34e85d5047e1a842bd869b0bd606d4137823712520a7c10d81c3004600c403f85b30b9a06b24acc3b501be0fe211fc1b5047e01040e149298d4215ec34d85eb0d3a17540da826f046e086c10c81c3053e00c403f81851251255e25d844092ab03fc2184953879e1a124a8c031011e15b60c7856c929f135c2a0494d876a0ec42c240fb836a03ea4a5c7bd0cc12526079844086d30ec41b447c984de080c3e444b5896a005c32e4821904219da4a3c4d10e9d251608f874886d30da41fb40fb847a03ec0e0485f836a1fdc13d82370d3a1a842ea85e10af6217c460494381e21e3a4a0c41d05aa22c249fc41d09a217f434d853e927b0d8c16e493b88ce116a49cc5030cee1e84342427f84fe09f43b14937837224ba49ac5a10b0d24ce236851085cb105c20c86e909c21baa156c2ad06fe0df401e82e5064a1812498c1b50bf9181616085670c0924be2fe869a925b128c298492b87620afc1be49298b5e1d1a493c69d0fa62496280892383e607a435c4661846e1982490c1b903ad247e0af84c6923b0e2402886ae923707d40f986a29233067c0d180f6922f04b423249158d0a1a9a489c35906f124461b082e090c31074430490f9192129421448ef8476213a346c41908511a1e39484a50e2d1a1613d85428cfb1ba40dc867584f60862339c36509ee19c601383ec8cdf07ac0f686a28cdb1f8c291466b81fe1e52333c46d0a2d19860da81f701fe0702320c4730a2d18d624d8177094118ae3ea829e8c1b03f43c845f38366243a00bc5f3002d009631a80248b1319842c4456f8cc215ba2e6c6610b99000e33a80028b7b19d42de45a18cea16822c0c6750b01180e343860c8b3f1a1c2cf45c78d0a171a2dfc6850b7d166e33e859a8bfb1a3433545958d1a16522f5c68d0bd500d62fe80348bdf17f42f745ab8bfa16aa2c6c6410b191806320862a855f199c15744fb8ce613ea2ffc67109f5166e33684fa8b2f19bc27d42af8c020aba2cac5ff055d163630182ae806b166c01a40258b2e00922c4c5950049005e2c680168b0f161c00b456f8b12005a001c56f000517760fa85dc8fdf105c3f748e9841a23ba421c20d11d11a66199831c8c4711d428b45dd80a2140c33b86990bba188c0ee811b1086118a487c4f9020610aa486c0e103f20a82485c0af079a242600e8268920f0c6c271849a920b079c3b9468b8d16140a481c2810a812406007807a91ff07042eac67d0ba923f6089843c8caf1a3432b468b8d1619e247dc7510a6523e60ab822a8b1f163c01248f78666110247ac1950326075a2c5c0170c6a162a2b5c56b000523ce11a822a8c0f1a1c30348f188f2144a477c4790a330e5428c48ed81420122475c0f5045523a6007839500f1239e3cc887491cb1fec291468b8d1a1a2c29148e389c21552308c611004923860af822a91bf11d42894765846a148a263c2330456028c3b244c5898a007426348dd837209ec10d428d80360064264428b851a009c14545f583da038443a82a10bea188a04ac68f0c7a0edc04a852491b70a0c46cc3dd0a851e5e22886538f2e194a1a3c3d107f60d1c1c348d78036007413048d583a20734055804691a708ec3754663882e198a468c1eb119f06e4466c26d03ad19ae33584fa911b042421e484d8242)) (q (ReplayFast.packedGroup 6 0x13b42aa4a8f88d21172546c08504612a2e0ab849c9513003c51245bf8b7e16ea543c05510f5272e0dc89ca914f09ec0dc88a683bf09ec0dc81de80bf017c1fc448d829a12321c6c74f0ff6270a05fc3dd0a8602fc1c64a8593862a0e3fd868495031efc4e147ef857a0b543f74a7f83721b3a42dc1e310b529f64d3852094f7034414443cd80320f3253cc6a50d9e295e0f68a5694ef105c2144a7587aa2512539c35506620dda4f8c03f03f227c2429c14d09411db6273854e8cd30694279406183c606cc028803f01c21dcc42980608cc31db43b9430d8cd21982185c30b061a0ce41654a718ab6153a0a5c00f029529be0d1802c811b04c4046406583fa019205ec53b017928be0f68a2e90f306cc43c490f890a243a14cc4a9053113c6050801e89df13bc01584f08cbb13e432e408d8a760232003c1eb000d02f60df80bc90f3079c43c486b883a21aa0b4c4e108c905460b48150903320640164835876620d2536c3d1070d29ae08788d494d3092c533c1e311292996105851694c703cc1154a618766225a336c2410cd9297e10381d094bb09042914a5b841a145a189c7bf0e990946189825094b31ea41be4a5784da25aa026c04d00c52956126852294a7136c2a081911491294607c8870949f19e420b8645085124160d98904949b226c2a04a4b857e1eaa524c4170899291e08c80f6948b080c2804a4384ea105c09086530899290604b82a0947f0f3c2be4a3d8a8602fc1c44a3b849e0eec29242bb87720aec1be48e784de239c2a14a39851e03d41194a3783da00fc12581b30eda28ba31bc5710c6e0f7a027c04f07ba0e221a8c7f10f420d4251ac10f03a528ce13b84db0a8128c6126829e945f09d43b94a2d82da0a7a3bfc4ff0efe10b2515c4a508551d1627f83b30e8928a6309836a944f0b7422d480d856220342904a2580b601e2511c2e10619288623584cc943f095c1154a1d8de6219c3754a1b82be127a509c1d1039a02ac5094a19839a285e1298255003d28560e881cd087a10fc055833f1427060400f4a118ae21992507c46f0f4d2836104820b0021282e1cc8011061128261a080af003d1f463a8825f0a6904ae095845c87e31f3c29283f10fa1281e2a087cb016e062c3a3465d93ce000a259c0170cba12ca1fac04112b20fd41bf4a058366078c0eb42a985520e1a0bdc17b035d280e05180888f7307a40d987b89403164441e49ff8ab214c24fec24b0a511d7615f82b90eb91d7e1c5834f07111836306875e93f70e0407f82b9038a071c27c81b7013210ac00181730b0d24ce02880608fc70e3c4994649807e19223cac7e30f2927e627289bc8f5b13842a84649857a19243d649f7848e04040e349f584d6154a3d6c0ff0f5a13e43c949f389a215024f8c0e100c10d261a4836c93df0ecc419492d875e24b24f6c2790ec527ae1d9837c93d3139c1f48554816f02dc05c8542830f06440c3829e93cf06ec2fe49e5805e1d7a4f1c69d00a217840ee49e184ae074a0b5c24702d60702231c12b08c500d601e80348013265400449df869e112a4eec7bf104d276e0d2828e93b3092c13a81b303c61a7435085d50bc215ec0e081d70266275e125829e93ab06cc0f1827300aa07623e8c5030fa20a82169c3db05a60e1a4dfc275036626fa15ac009056918be2b7862f0779274e237851693a30ae4001461f807e187c419492d925a10a2032c03f00c9135626a858e85070a0c0ec80c10a85273e195852090f7140c2f8c87b07150c4e2b785f085570aac18949cd80aa0e224e5c7b10ced27263d88752938f15642a74327864a0c9c1be409381320a8404b809306fd026604e809906fd27161f18552938708ec29149c18ae6148a140c281137f23d42a049bd82ba12724ddc27503ad24be497874e9373106c2b3406581fe01940e247ad81fe0af43d681c4936f083428a49b588221424206466d8cda070a4d9c5ff0c02210243cc03f10f221d2063c07b00ee031c07649b181fe18724d7c45d08ca26b623682dc93570afc15c875e935314944d3c7b10d1122c620e88b0934b033c14445fb896209342944299820217ea09bc4bb0972007a003c12100a20b5400388410c5218b42bb85ab0bce04dc031829903b9268e16b82d90e91268612e825f003d267e2998531087a02bc401498b8bce13ea42fc233045605f442f4961807e187c1c0485f814609a2402c1d90edb1db42ef47b384da1bca3cfc22d02ea08ca33ac115087919ae0ec80fb04e6163a32dc4f9038117462058415019603aa2e6c7b30851063e275855481f707640c881da807300e40db81c2817b02343634091900a0e22046c08d012209ec0f28241036a173434786890baa17a43d081c301f6086410d85410f9600f405e818f0b26009400185cb0ce9173612081b51142148c1dc83bb0f3e162c2c2865b0b9a12cc33585d10bd21e8410c821b0a821f2c05e818f0e8d17360da84870baa17340e1803d12c1121e2f6869d090d024612081b504f6150c34e869b0f7e17ac450852312e2086c0f28091065e162c32d85870baa09040da866b038612cc01885cd0005121e10c84870a8117be2f78694811b023436348258af217fa3e4c1f9104902363e485d710be1ccc0da83ef046e267c1c986b1011a262a4cfc55d079e08541e0840f0a6214d4053899d830209823d6c7ad0701) (q (ReplayFast.packedGroup 6 0x1cd457085430d3a191c2148add8d0e1cca454c0d5005a0a140ac87d9079e286c1358add0fd2012407b80f90232050c02d80770db61cd4585873d0d6606cc4544b0b919219e433b86450f4210b4585854495bb286c1e7826b15ba204439a431382b20f3c23680f701f20c4c583c5430d3a1f4c3bfc4ff0e610c4e38e872f156a1ce2114ca1b04d60c4c1d68087045200b43ec81a5050a03dc48b80f90efe11e439a8ad591922b54570c6c10e261c544f9888710cd2b5621686430f42153639089f30e5102ae1118b2305fa0c0417f82b10a9a10dc2348477058611cc58f869912c600b456a80d501560a2a4c0cafd0a8502ae4b1802d01920344135812f01ee055424c801f0a9e159429b89a1046a02ac36d807315c21ea42e9898110761aca4c0c1b3124624940e186830af6260401f875b0d45258e0d2819d093915361118b2305e20ac416582651642006c58f854d05151dfe4648add0efe258a56ecb070e71258e4b1871c8a9b02241d6802d034a15341f189170a622b72592c1b90b992c8e16482c5086e0ccc58fcb1f1643035406783ac963f00b43ec8b1d833a03da58dc5d70dd92c66050808890c71c9c43187028fd706d43f5422384462c5e015802905112c5603b8079014a0122226c41d0899260638386e90dae26043564aa18dda1b6c385823d0d611afe55086be96271b6c41d86b0962310a45718520961f0fa41d64b0d8e2a1c4c37b82d510d52c1e39587190e461cdc4f987e5121d258e4648b0716161dfc4b1872a96171c5426887128e1b150c34e861b0fa613fc4f5870c95e31ce439d8af10e212c2627f8722960f150434e86470fa610b4582c4ff0e312c0e392870702d61c8a562c20915892c0610481cc826b06cc09a4aff8e760f4c3874afd8e6a0f4c38548b18e6a1c843948af909a222c257dc7350e4222bc3944af98e420b5437e48c991921c5420e871295ef04bc07b4af395e61cca57ac9eb0e212bce398870b15e30ecc3d54aef943613bc1b3422384462baa576c3d30e192bae0158029051d2ba62b1853095cf0f4c3824ae387661c1256fc1cd03a62b6e103804695a71ca438b8731156b10643bf422380560fa455a822315a611cc21b846708ea04bc07b82c504520ccc1d64ad387d22ad4111802b05620b2c13282c906720eb456d82ff08da11e41148ad3025e03dc56ec0f90e661c8438b870b082e0ecc30e4ab586260c5c5584313875a089429b4223862610dc1f4802b0052088c3ed8ab508ee04bc07b8229075a0d7c2a74ab5886e09ac162848100360ccc19c8a1b075a08a4112805b01ee046c09d813d039a012455a841101b21b6c399873103de2b7a55ac39700ee1b6c5708add0e462ad43954add83de13fc33b87570366075a111c43707d200ac135854b0aca2b7417f82fd08d211dc161840d025e036407b822302a6007c05281d30db62b8c39b87250d962b960fd81b30eb52b8e398892315bf1404341857b12812b7621b82c506660ce41d6836704520b7c22c80f686270fa4189822504ca0eb2189c3e9005209ac56e87db08fa11ec18082fd05fe102c56f82cb04ca006c50d80ed0092016c03986db15c21ccc343831295c3177c33c84ff120a1aca56fc10704ca0eb411481cd027603da56ec3e90a96099456dc2cb05920ce4178836695b30b2c2398ab10abd2b5e12d801e95ab0f94064840c95a706943c2840d081603242a5802d09de0c6c50d42fb85f60ce41624ad18abe102a567c085015608c2305ca17151917fe0d0828e85cf0b54173860b0bfd2b3603d86230025047e08f84d3089927c60de87b093cb11ac4ebc1090f1d25de235845c8bdf17bc10d494184960a8220ac37508291e161b280d50f0904e642281ab027118e62de8586891b123411545f1814e03aa2dfc5650aa5135600d80a506ea1032223c35705b9101e08781d08537045c5098440831b004c03b8071080e0e5a082c18d02ce041214bc05113e10a5626b84d4852313444a041878be213fa0b5c3d3076605ac29281870a0619dc34087a10c7e0a543ee418787a60a4414d86390fb905ae1d983d30d1e1a2434987d30f4218fc28187dd052e0fe2099c24b030e0a7c0e0816b0266041609285bf020905b613a8447083e279204bc24b0bf21a3c34e89d705421d34413816d140e025c4bb4acb81ea128247cc25911f1279612581e30366150434e869b0d4217542f087bf0af60764413874d02d6070c04d832f13c92b260ba8160958f042421f48af89a222bc4304ac5820e073249ec45d127a1182561c011060d2b060ad802c957f042c12e81d2957b10743a04abb81ea058401589191573119422e846905b92ade2768550956b06cc4cd4ab388d22062558c537155f096c12c801e955b14d4298825b0f852aae3c4849d0ece060419b84cc87cf13ac2aa836108c9063e1f3818e945b15043e584dc82e705cc5164aa98bd62372515c419145500e60fc8038954f0fac0164aa5822a19d421f833f14252a8e13a8734954304843834a9f84ea0762326c3b3117d0c262368309060a0e5400845db8ea212722e2c25b04b2089400f876906320eb2149c2850456067c2aa413583ca048420b80ff085a190c32687570b8a176c0eb81350526070254ec3d311512a6e1368a9983de229254bc3c5078e268447d47d18fa214c254ac46f08b92a4e08489189523) (ReplayFast.packedGroup 6 0x20d4268872513d61c1a41ac72d13d61c223b5c8350e591d662a1875909a22e420e5c1cb02aa1dac0b04b95966a1c2a57ac03703a51dae5ca84370ed611ac39a8b8f15e91dae16283390e621dac39a855f147e2ccc2058411073a01a403781d0972b1cc423484770e6a2d8427f867f0cee19543d0874f1439218e32a886297271bc41d986e4972309bc3744b8f96c213fc33b87a101a71d3c37640cd81a60332594caed0e712bd6377827b1655033606683ac8ed71cc40f78afd0ed52bce39884ff15e219dc5b0870d8f4221a438541cb82aa05840e58469120e0ac459882c50e1a126c19c84cf0abe0884578867b0e6108861f283ad018a10420e5c155123a058423b81550562072c1108730839705542af8b6707ca0f841d381ca923b2cc4162849b093e2e0400d8b83005213da3b5c5070cee1e843fb8734844313fc33c87a915ea13fc33b87a104422604101826f0d7515263b589ea8443141c33b87a1130209bc378816b0dc905560b082210a6214dc21b80ab056205545798a03171a0f3c1f4854905e22c1c5c782c50902235c39884ff0cf219dc3f88619006e297c59481b9123a17f420e88750d592e3e15882ff060211dc16189a10e62249433c87a900b6084458a8b12971b15545ba83ac95e7058421b80ab13d22aec24d83a70aa92aee48c802c82ab05841108537086e02ac15883eb157615544718155058a120446b873109fe19dc3f8849914be00dc30c44998d622be44204155804e10dc0aa422182c210dc0558af3004e0fac55d88e30aaa05540b08437058a1204598801b0452127c1d68adf029a01f43988a7f09fe19e42f5849904421bc224cc6790bd629fc376826d0476085a0aac47705862bdc24c8155075a020c00f4b8b93d61b4a55dc3eb004e00a421b855509e611a422b82c501ee007455d4af382c210dc0558ad307c6155448c8af3075a0d7c0164af38112006c04f82c505fe0bf42064ad385622bca386cb3103972e0401641618e1a206c29882cb0592099c132801b05fe072c5c385630396009c386826502c2127c07980f5029a206c16582c9060214dc11a822301560fac58283ad08fa235c0bd807d028e07841038ad30dde1acc0dc826d042e1dcc2f085ec95a7087c37646398c72040a3f2c61901361eaa0b0c70d1036099c13282cb00360b2417f81cb170e2ba4013801d02c200a405582b107d61554279845701ee03e456941cb8596006c132881b0396126c5c1849e8397099440d82cb003602241d683cf03960f8c3f241cb8e1a206c574870d04ca206c165801b01120eb41e782c906020bfc29b853104460fa42a480ed11ae2c1c3988b8b008e072c5124b8b89fe19e433b87f10712012c0398b2911922e260dc85fc960f245c01648e780a6268a3a9c7530dde1ce447386b28ea71d4c3d087f116521a1443a86b68fcb1cd4583827b0dd91c3605582b10fca206c16582c904ce099400d82ff0936127c5c08b830e1a2e1e1f28b7a8e1b00a438684f707d616fa5c2c3b30e0d1c3626784e115e22e14377873715da09ec3864b8589fe19dc3d08afd0a7d2e0e0448ac106ca0eb25c0c49b033e127a5bfc6850dd92df636f883b0d692c1647189070f5a0fac2a48169093a066c01647e585622b7440d82cb0592099c132822300360bfc3f2847111922c445bd83cf07c62c125bdc3ad081a031404447e588fa2dec1e78b7907c60f941f0802d122e1cd4267853f0d3a1f4c27f87e496f32b745bc4b7b95ba0eb404480c5081a2de63988b4709fe19e4322873315c61a343944b778abe104406280ea960b1cd45b0853f0d3a191c3e9842916092dd61af8698843f13fc0dc821e96e717ac10b4b71958212725b7c155093d2c6658c81d296db1c945b5c8310e010886136822094ff06cc53f4b698e121d643ee47e58dde1c643958737094a1a143f2868c96cf0bfc17e840a96cb1bc439289470e592d8e13786e6925309bc378475984de1baa0f9c6f10e6e1b2c0f9826d0eb1087e494821e906b20d438448d3968a149445f88d294f329e43694b618e4213443944b5f87c20d9a5aec157093d2d6e5a9873296b31b7c48286b496af258c0ab849d093e0c6c27b4b558f7e2d4e41386da96a3055c1d0849e8eb707cc3ad4b4f8786007a5a6c6ed11421b6a5a5c0ad015e074a5a0c0510d4d02ae5a0843701560cf44c68b49875e0ac45a3c7ab0e611ed63da837c8eb31bc439287370eb21b2a5a2c5c30dcd2d0e56e85210d1e191c21487169683206c0554b3f8f7e14843994b3d942e074a4ecc6c713b21b6a59dc46d09ed2bd657a873a96731ce45918500966f1cb439288670d952cd61d9852496671b6c05e86ec943b1ba450e86ba96630ccc1624b2f8dde1ce405e86dc965b1bc439d80bd0dbd2cae39c872b0dfe1c8c4f982d5110e21aa594c8750d4d22160da8884964f175c3794b0d8c8e1a5c2148b0c964707a437042f185e20b72583cb070e692c4639884ff0cf219143df87330d0e2c42166c6870a45099e17e8339059908a600d801d04cd088e17882c88157088c0558229086e22a458f802d010e03541d686990632057c162849d08d213da58fc1a11617056407b48a9850a0c4e143802c845302ac111826b05620b2c13282c90036007450d82ff06020bc411480d5005a1f640ac8285062622a423c8b0b0fd2291a585c3cf1192)))) (q (q (ReplayFast.packedGroup 6 0x286c1638b430d221b6a163c797058e23ac1f38b0a8d231cc427f86790e662e7c4ee461d82aa14dc23482c506722cc421b80ab14360b1c5748ab705e213c61f083ad044e03dc22c845716bd0b1e553823301ee0ea422b8554827b10dc163813d1662055450d8ab7058a0ce4248c2df09021fec5af84cf0e6213fc33f86550e521c8420e8af9089504f656982c7058a0ce416f8b31086e055409e89ff156e120450d8b08827b0b1c21b8b3102aa286c29b8069058a006c02480ab056212045748797154e03b411980f70752046c09d813d0aaa01ec267873109fe19e433f87a90caa1b6c394844d10761ab2163c15505862ac40aa80ab08ee13c4158861d15e22c0c1638a1b15e50b1e1588af106220eac163822d0466247c11a814d0e622d8427f86790ed6195c20e84908c3b16fc1d383a9143608b4553823289e30b0c23b843700d2055405584f10c3a0f841f28b2a8c3b0bf40aa8ad9081513c61f18555099e0b1c50d83ad010a007c0a980f702361cc449185010cfe1954394844d0e410b1e5ba83ab0523057c119418f84ea2b82037c10702522c2a034c155015601a440d82c7103901a6055815509e21fa414882ff05f60b2430e8467072e0e7455b818f0abe01a4487841080d301a403784068c3b055405584f105220bfc16482c5003610dc3f48691072e11d44e28a1b046a22e430e469185220bfc16484370d221b06287839311a91a4614882ff059210dc158839d10c61202148c155015613c43f482b105220b2c164801b0d8211b450d8a61046a232456e871708521dd434882cd0e652986115883581e627123cbc08707d62e32360c2910592055405584f10fd20ac43cb847116ce286c56e86c10e622c4427f84190cf21ea441a46c18e321c6c3608705040629825c1c029004e021c27a8233170303d42324b6785220b243cb81550fd202ac2788ab7031e157c5b3890f87c22caa3a1c743121d1dae39586c504061daa3cbc797052205543f480ab09e20ac450d88c916212dee52987628f2f055405584f1156e0a4416483010596007400d822304ce0ac423e87971436041c584c4ef16be1fea55bc08707ca0eb23fdcb0b024e00b23cbc7e907c60eb420680870aaa03ac50d810711922b7410384cf1232297c0d78037028e046c3cb84290c861dd4327867f14922c223cbc6190e310a460aa80ab09e21fa421b829108ce11d4239898d00360ce44e282350f2e2adc50d861d8e661cd45b0861d0d7e21a43fd8b34956f286c45ccaa7117203da553c22702b22e345878aa6917304bc07a891904660ea42aa479794360b7c0b084ef16be1e5c1f2861d02362c2a3cbc161075a089c30e811b01ed187639a8b610c3a200434e869710c21c8230ec6fb0e3e0b543cb429182aa02ac3f4829109e22adc39a861d0afb0f3c2be87308c3b11a439a8437058a0ce415883ad010e1cc427f86770f420bc445c836708b203dc113861d03a50bc621b82f0968710dc2af840b04420f84178c2f115752c2e585802c95772aec5834ab7831e15942a88553156e13ac553418f87c6063c1d68a911677021c0164b2b805a2b560ac83a90465247613a8b2a852305543f48437015613c415882c709020b1400d8339123a2b5450d829091230f3c44842918e6a2bf41484ad58abe218c2e84a1d89362e0427b491d82aa02ac3f482c7090210dc162801b15be08d419c891d0e6213fc33c87bf172a1cca48ec0ab09e2120421b82b107c60eb4206808701d6218e52f861d806e186439842c7886e0b0c50b82c689e30ccc1328a17086e0b1e115822d167a054c27841558562055430e891d10c6206c29885370aba287446b82c708f211b436d85d70dce1aec09a86e8943b218c48e881b02aa14dc12f89a1066614c42ae861d059211b423c873515aa232457e8b7f0d3a1a5c2cd81b91439015e06680568ce300ac3384ad59702126c24f8b3b00522e0a431c86302aa247416484790c3a2d92431c155123a0b242368479059618745bd82b104ca006c11489c501f203cc24f88c90e6a218c56a8b4304f62e4a5bdc155123a0b24236847905fe099c30e80ab10360994165801d003608a40d889c501e603c424f8b8716f613bc1f081a70059216e2f0885a923b055423984670c3a207448e87350dda2d843a7869d0e422e8e34b872915f221aa3cbc2750f2d2aa636b88d10d7118760aa8aa90c3a2e86233846d05912aa60aa85570a6214cc19e881b0ed205f44c6461d815605541588ba305960b24132847917421874554871b0e4a1b2c36f841713612aa63f08b4c8c3b2e8455480f901e6127c4648b430c3a1c6a5d1c2b102aa10dc4c68aa917460df430d868f169a1cca5d1c0ab02aa2e860b08b9f8e660ecc3854b85970a1c92554c01b045227160e981cd0416011a0b0c55b138905560b08155103a11dc23483af05622aa437787230d92234452c85de973b1e644184b9b8b861a3c2f088d095072a0c2e148d1824223425cbc23b04961b3a554c3af0f55072e2e186ec82ab05840aa81cb0a6e2e5c11a8b310e621bb439a84ff0cee1e8434283cf075a01f427f8aa90cf12e66267874e972f11dc16189a116cb2ccc39a4863966e221c5b245978de61cbc39386cd0372048420e88630b2d251e38389470dc91bfe04483ac85232e5c58484ff0e560a4437f4b978cf219dc3d487a10a7e) (q (ReplayFast.packedGroup 6 0x22d614d8b8e8bdb17b434e82190a82053445a47a3848206d410c4433886601a214dc723053612e409b87a315a702143fdca17147d1e8e391829b026e12ec25c87a308ee1cc425189250cee1e843fd8735010a157c3fb83cf075a22442498497014e131c569826b13011fee49286790f7e0ebc3fd852104ea25823d1c7a30e6128fe0af823091230eb424b82308f47128c0f785010cf21efc3d1873b0e9a1b823d1c4a303de224428086770f42157c0428a3f092e0c6c1ba87f7079e021411880a708222e7c3d14a3f902e0eb2448c3af0f451fee39d89fd0dc11e8e2808b3f0cf11c3658183ac85372bec39184330ff61cc414d84cb00360cdc1a0833b0e6a2d84448873516c20eb458184ff0e1a19da14dc01d0536094c0bb81e1045609ac39a85010f4615323fdcafb0e4610d4219848115b6132c19b834106761cd448e873509de28fc1d6808705be0d9c3fd4adb803a006414d8adb16792c2634d87bf16112bee39184a315f62c263998b058e9a1b6a57dc68f0d121f4c3d08b3916c2150439e8afa9607157c205839116ed2bee13a873895e71c041d986f4913307a40d98abc90bf249c119472380d2217c391844111321da44bc825b003e22ce18c8a1a913305f45ab889912f11c8e39a806908820424459872b0e46217c03484410d922bc457d48b380d21104084885f00d211045788b6109de1204079810d01e21da4574853704b6248c0d8801f0a020dcc33b83430f420c5c4598af295f71b74433c1f70242219c0d985e313752bce11981a716752bc63f481170ed12bbe1d38a1c90bf217c50d831b0756057c148849d12c613da572ca1b02be03dc18d849d034613da42fc73510be01a45304ae18212110242fc85f02122b4256ccb610cf5249e042882290bf217c5b089270e61217e56880f310bd2b4e5538aba95a301a42204abb88220c0c207492784d6249c2a04aa7877e2d3a1e6c01d07992986087844093630934256868a92c31c94365873715ca1b7a411c17d04d110de08b844086030c04347433d95ba208a034c069067a10dc165488784f61eca41ec6eb0de620f43744437886e01a419e898d110d25563b4890f87461e7a45cca171389221e5a4806890c72cdc4438862915f1a3c2ea8a6891332d741d2879e90c71c9441e872c8f2f178c46847758d8e1c840908afa8ed71b1c38b89b10db51d6637186bd11a21be230ec61d0dbd1d0e4648b0c8d230d9427a461d8e021b2c38d870f00ca1ad2278c3b30e110ce643c86b08603191c38b83010d1a1b62180c68d12aa1b12178c6fb0d8a1b6432486ae84cf280c58c42658eb214fa111c227093d05565b0853e828f2d844004143810e08ca09ec36106ca119209acb0b025a00b2055c15301ed01a60aa814704ca286c0a382cb00d204f4164847906020bfc00d826517420ac40a180ab0a62142c2ae8223019a2c5409a4223809203b403d81358e4204d45b08afd0a7e1a7430d8b12826b1c7436681350dc102ae158813d028e0b240a183390e662e8456e80690596007423c811904460994133815501560bc4043822d075a08d41e787350a462d8444c42f191920bc411a85230d1e186c2cd81b317150ce60a18147027a2e8416482cb003a01a423c81190036088c132826702aa02ac55b826905e1050e09e8147059211e418082ff0596007400d8ba102aa01a405582b10f2e212c0b088c90232012456e81430a161c5c076842900f6192c2bc8b12828f04f40aa84731662286c09e8437131a006c5d08473166211d40aa8069028e14c42ab85090a16157439480490c3a03b456682c70e422e8c34e8aa313e50b1e39386cd0e06001c35b4147827a10dc4c68339003a006c5d0847305be2cc40aa80690156051c27782c70e5213c430ec0870c3a0eb2278c7210e6a13c430ec3cf116113c65778b0b02362bf445742f1845a23ac1d48aef16150b1e55b8b5f161609a44754147809211cc21b81610f2e050c284850b01da2b3423984750e421bf436380070d61050e2a9855107d204fe48c84f2827b055409e826514360b1c09e847d02aa051c111826504ce02ac0a18ae909de04fa0a1c2b100d204f41638155028e11f429b82350596006c02482c905fe099405589ff154e1e5c07682f101ee03e40a189010db6078c3dc84f085e311f409d89010db6078c17884f18d6606cc4b042f189fe19e43d48b12828f0b1c09e82c90602088c132826700d2055405582b108fa051c50d84ef16f204fe55b8b5f005a1fec0ac8127027e069a0a3c26514360b2c00e801b05621e5c46482f10ff600ac0a387370e321b74395824b0e85051e13481af11d6051c0f0850111021b6a1f3c1b30bf90bc6079826904550b1e09e82cb003a088c132826705920554034847102320bc429b82c707ce2ba2248c0ff0f710f9e55b84f115750bc609e82cb003a01a4164847102320bfc111826504ce055405582b105e2286c5c18abb16f20f8456842f1827a0b1e03482cb003a0b242388119044609940aa80ab160a0b1a09ec3e70c3a11ac0aa813d05fe2cc41cb8ab705f610dc03480ab14360b1c17883970e62248c27f86770fe21e843e98491099e1b6c5af82cf070e1ccc39a853d012d124639a8aa30a810f9e0aa8437027a0bfc17d8b31072e2adc59881551436124209ec069027a187423482c506722cc421b81550156) (ReplayFast.packedGroup 6 0x2e439841fb882e07ea0ffc751078e1d9c29a41fb8f221d7421440b98e4215b405c8204822307bc13988a4817307fc05c81110ada141420b81fb0ac61d9c3a941ff817204442b6850509461d4404586db07de147435881ff0a0219e432287a90f2229dc08082bf0eba005c1a6877083f70ebc3b484bf03f615f436b41fb83f61b6a282c56d0222090428288c90db61ac40ff872283f720b40fd86ae8afb1ab41d7882c8a0b090423d80b9022201a42828ae909fe1f4c29b857d0db5158e36d86b10dda07fc0da87408a0b044405c83c10ac614143bdc3c5155e14ca3b0c2d70ef515b6398856d02221c8436d872903f707ec500456d8ada1cc2318c3c50a6115b62b68631022202e4120847b0e421b6c20b81fb0a0219e433b87d30c8a1e8444787610ac614c43b385048ec30e442be852d0ea21d9c07486ed12a6103a2bec57d155e17b4376456d8c6202e42b687538ac614d22b6c631022202e428e87210db6105c0fd85010cf219dc32287a90ba617ac3d0870d011614dc251842b14ee04043a986ed04de08dc3a786850f9615b23a9c0e901160fbc04280b1006e0afc317837e8e1b1d4429b4631822202e43b4863104b2141639086db0dda105c282463181720f042b183c711f517b61378237036a17b2088c7310172090423e86310ac60ef45b08205077a081c088853504ae13fc33b87a116d209941e9894682230f143b4811109fe286459b463181720f04120847d09fe19dc3d0863116c21c3412b883c8e1b232429b84a3051a21c407c8ade8c63090423e847b01721c341e086310ec2041c3a983cf1223006c4e7825f039a074c09d80a112030eb424b80f68ec3006c569470d840e1c3431888c90ec2268450989a106e6003c1c883c1060e21441a1852d12222d22428c31705c11d861e08537094629440e6463187821d4403486310a6d1c361c88207008a03a4480463187821f444d0852d0afb0dcc518448b808a1d42102c7210d621ca41028a00877b2a5c3e841db90f60b5c3bc81da817302e439a43b78f7e148c51d824d0c710d3631883bc8453057c07b40b984821cc405c87210e2e1ccc38584ff0cf219dc1db87a10fce08a205cc57d017108a63df84170a7e150c26d873316220d3205cc7210172090439882290e361b5427f81fb06231f4c13a8096845302e42af82410e6211ec1148abb01b2105c27f867f0caa295433c86830af619dc3d08733082e1efc1a78a5316221b6c4f681fb128108a639883af154e058c27f87ab0cf20afc15c87a906fe1efc20b8b530bfa1d8436f40b98e42090438b84170622157c120873108f611f427f86790cee02e43d487bf0f420d442458abb159e21441148373039a1c3407c831915ba21c2428cacf0916214453a801e959f029405381ce94eb044446a4851872203a4073840b003e0dc40b1811103a200dc1bf8381005a0cac0c1873314ea1fda245c3af154e0dfc0888850817319dc3d0813103c21fdc05c87328623090438b841704821cc423e847b09fe19e432b87bf0f522bd45678235142e09541b9870d06220c6456e8b61059a122c3964acf89fe19dc3d08acf15ba1534438826b01f208b40428ade959f041c0af8adf159e074a57ac3af077e2a9c1bf8a1702222bd25a4c3bf06e6102a5a1c58313e327c42b34b3f81e62b6a309c5830b0a163c1ebc61301ba0f5a3d2c42d0f4a299a59dc19d04592ce62f381dc966f19dc3d0883c965706d42cd4b198dca06d43694b1387a61bd2588c4b110e205bc29149978962265a52ec52114ba2e4a586c1b50f612c0e2e186e88dc7170c3714afb810a2a9c44880a708212b6e3058ad78632127a305c60b003d25a610089688ec306dc3b04a8184ee27b206dc0170b0a185406d4a5589b20b6422540db8e8e0dac06d48f98bbe23421dbc6790cfe19dc3df834f0caa1e841ec8a53076d0ff61fe88f915ad273e4d08536848b0eec12245cf942e0ff6116822b010a273a1a6c7bf069e27b20d6c8f90ed102e628086770f4219fc32a8a530d0615ec33c834f0f7e28ec1ec834d0b1616143e585cf0e8e06b405c82a487b312c452a43d786d60ff21dbc3d707b21d1c2c283b7049e1492520c32f0851273e0ab801e8a7b1a0c2bd86790f7e093c5208524869f1efc32284af139e29da1a6c4170cf219141a686770f4219fc32a8a530f7e1ea429e844b069e29d2518c319068506ae0d58a30865b0cb4290488f8562223c034423f8b0a094411f874693db28ec4f64a7587ba1d1c2c2809987760264292434d857e12bc21442ab869a0aaa509c33f00d124760628881813e03aa391c8810a010906120873485370acc53a42418866090439184b70882042421982410e4612dc220829b021e2cca391c73105361c8a41ec74f10791c8e27f86770f42153413d883c8537090439184b70f86130421a8085078e096c2da829b0f8a2c7c2b1828f0eb700a41f288ca8537090439187c304b6021425b875b08ee2474407829a8eb7090439187c304b6021425b8731124a19dc3d0829b8a9a09ac11642418e6a1cc414d824108ee1bb43ad84fe904310d425c8a128eb719dc3d0882116fe14f40dc86c70eb61c8245ac41f08950906120829b086612043768733022a110427f84a3150219e2120c8b505362b6c53f84ff04f61b6c39986790f7e1f4c1208a5d094617b256dc29b0dd9))) (q (ReplayFast.packedGroup 6 0x2fc1738717011211e423e42e78e661c5c1738089017e0d2431684cf14e111f620b86ed0d8e1b6c186c1b506190d2620b86ed0dfa1b6c3ef81b50bed059e37686c7173e1b6c07f816685cf022423e847905cd0ca615e86fc85cf02fc240873307de1bb439a87170dfa1b6c20b82bd036a24c42e6865305ce1a6c2588329077625441a447678e2e198c37e436d882e0db2329c6ed169a1a3c59586da8c3f1d9c35a461186821332240c4810e69176630f86b688fb02fc5b2429b8bb2154a05fc73308fa022405f86530c22022423a84730535194e23e8089017e10cc32981610ab6153c2748289104229823aec6ed0d8e2be4090879708a1194e05f80890b2f11d437686c7173e2e6a14dc6ed0e521b1c37e8b9f15f21c2c20e81cb0d1e186c31386970b3627ac418879b089e06f414d447d88fa022405f847508e6165c5b086ed0e521074329465195fa22c223ec089017e11d4239843314c204dc328875d058e022423984750866298409b875d0dda1b1c57c86b1024209ec23e475d84160e4c02280e91599194605f8735011211cc1cdc6ed0dfa1c2c13d839a8c630af438140bf817e1cca308c1610ab617662a78b170cd110de46484d0817f1c5c3188089082e1d7423c8209017e1e041b6c6ed15f210dc35840bf81121d7423c84170c620fbc37687350dfa2be415e85d9171206e431286510d36173417387df017e12bc1b684db0c211d762e486ec8c6318c4399465b8a4e1c2a329c84d0d8d18c604485ef08f21c5c316c6fd173e0af43f081ca8bdf1bb438b85c9882e13463638b8911f1120638b853b173e1bf457e876e88fb210402881f1167218b221bc1b9136510d61e1804887370b543fa434b8ca60d2a133c6fb09a21c0a102ca590ca107ce260863083cb0af4592416783ca1e52044c0890e6104fe02082048277014c01e880481730ecc53e408f837208ec4e1826d0bdd022609d8089011e10cc05c81f302ce1da423e8267021e04fa0b3c4c3021a110205cc13b0172022406c808f0866153c23e84370b92120453087c3086a1304296816703a60eb4465804514e60d741cd45c98a9e10dc2aa8115162e1104260852d02ce232a21bc7690a5610da23ec08908f713fc33b86ed0e421ca44e586da87cf0d7c18e41678a6e1f0c21a8166843f2344363421b8e3e234436241678142074a0a6c7730d5d03662ac83c1138e07cc437855314060364334408f8112023a06cc35f0759023e27f8679119220f2044c13b011211f425b8433088203e408789250dda19dc3ab86790ba620e455440898276022421984b715c1022609d80b908f6023c2ac83c11576271c04483ad016b124c4ff408f8172036427484e7027613fc33c867f0caa061404780b5020e24443a88adf139e08d418c83ad093e01f40a6821e816b133c37386e905ca00b4524844b0166048c4f389a2811f02e409d80d909ce13a40c284ff0cf20f9c0f7802d011e14dc5098750811f29fc27f86830af619e42f585d3090a08d42fe875d0432214c32d821b02ce023a018c03101690f9e37382e507ce1b3a0c2c769074212fc5b7408f8efa00c404780b5853e0a840c280b50b91036605c813b0a9e155431a80d912021d4408389109203273c18c849a81b318d427f86790bd609ac53f81ef0ea6240425187510a5a0362480c537093a08d44bf48578656290206cc08b09fe1a0c2bd86790f52191433b80d909f206d458c86d5085610a4495884505722d0a06cc5eb0bfa0364429c6d5082e1b5a06cc23705421df406c8037016201f41d58853042d18d63b483a10c691d7613687538dce1ba420b874089e7128c0fd413b82760bde17b86ec84cf0d7c1d6810f04cd0bde3ae84fe83e700a401384f2827702e40f984e912e6215c09d848105ee10cc01688210882043c3a94821826e124c1e188208ea7110407c80f3021a127c55383190756007c0728923124a098c33c80b10ba600dc53f81c50db507ce4b9885702761d4c48081f28ea710cc0138753086a04dc1e18083075a125c57b4901817225cc42b813b09020bdc21985550ea624cc3ec84a3086a0f0c4a382671201251e4f6892485ef139c18d8947154e0bda09dc0b912e6215c2198953154e280409d84e9005a042422081371427124c410c083075904ee05c897310ae10cc4a98aa7140215541358753086a13fc33b875714262c8424b80f7023604ec4108a7f03de075a509c7d9163a0a22500c4330052139c18d875309420eb42aa84a3086a053403e826b04ce280437884ff0dbe06d433c823716e5280627f89ed8cf21efc41649cb883a2c324b9c85709fe19e439987bf08662e7c29084a30882043c5a6439b87362b0a4a9c11312ad1d76390875d0e51251e18d8634926704dc3a948ef85b20b5c469476185b21d82469c1b91535215e390885709fd223e06480d100f1215e33c8717082e20f65c486ec85ef0dc40148367161e1bfc17b809f081920b64e186ec8f5f006c1a086fe8ecf20cc36f45e391a2178c42b40c5970a2c0a044c0c5013e02223aec41d139518de06086368ea7252424e46e384761efc2f589c30432128c4b943b786560eda278c4f10e59158e38785630d6915f63d786f08adb234c5c98ae311de13c22b1c0e112651416142891e869b0f8c2a742738e022bcc371424193aa163a102c03d0eb902e639a82410e2e) (q (ReplayFast.packedGroup 6 0x3741f980be87370f5406e83f886db18042c6838707a20c521a3c04b0e61041613b84db0a89023626981230899012e044804b011a04142ae83c10b2e21bc29888d70ea2028c0538511075a10441c7829b86360dd2082c10505360e6c39042e1896e244214dc08905c22404044804b011a0b8406982e3020a0a6c38586ed0e421ac457e8717082e0384342869d0d3e186c313859b0c7e24ac1c381bd07f60d1c16b856b14510b86082829b01120db41704437846e299a1b6c8f916c90b863b086ec820b0a6c39a40d3896e043c21e408d85361eec044808d04161cd45b080d30dd21d3c0dc869b0cc223242fe40d385361cd45b086ed0e52034c20e8936811b012c170855d053629fc39a836d05361cd45b08437110e1d3c211869d0d3617542f085eb124a1b5c11b808d140a299c082867c924b0a6c39a8b610e9e1a7453f89248f771bb414d804b05c2157444387bb1302237634e88a18c4e20ae3588afd10e91eee39386b70e5e10743dd45f58e161ac457e85f48f7706e44c5885a86db1ba41b686e48f4f0cdc264476184de2a8221bcb61119229fc49742e180960b841aac3c10b2e21bc298818111ae0d5413042e18536012c21b82e10c5a2c6a2ecc5d90dc10b8602580890a22144c298853503020a342648335067e0cec37f802905c2235c1058209141510de0258089078a0f1c21b87c3133d10de14d8089086e1ff458d443780960f143b0875d13422c0439084370dd91d861d7876080cb1c5c36d86b10dfa0194363476191920a6c53f8761110e17f43d8869b0c2e26041bf86b7007e1b823b0c6e50de62a74353429b8096155c3b0804b0112155c28987550aa60694135829b0512033c3dd83c5078e0f043a8899f154208343d7429b8096155c14d4675866e10ea330c10f1429172641588a0871b2df4195862e83cf00fc0f3866086db1bac1e9893e843f216c46886b50d960e4c3d34007800e1b2a025c04b0e65018e1c988dc80971bb4044836d1262012c4a381c300c61cd4390827b03720e343a7869d0bc2087a1c6c4cf0dc6177c10f41c38e421cd45b0874f071a1a7425181b90cea086a031c11504122852025c94b12620db453f806300961ba437986cf04ea1792025c0891266012a03ac0f914cd012e11d8a7f0dae1c9c3ca8b91017a078c35685c9012e0e4c106804b0baa299c0e180f9006e10f403a80e9026d24ce36d8a7f11631cd413785e583c6025c2f0859b02da2812031ca7f1296179437486f30d9e1bac13a81e300c517964a58b651262022445885e51265252e498894706d9220620888810759251e044855b0a220e3c0b0854f034a0a6c1448821122310ec488843c92671b5c39387950d592376106851a8bcb21dc2f2479584de1e5243bc1e303da1a922f2ca7f0bca1bcc3678a370d4d179611d826d0bca216c2ef85d313361f2436c45e58d4a1adc357806391ba025a002c0e100a207b442d85df0bca1ea42d4860106fa018c1c582b1000a21da498c7330e421bb4498836d0e1602241d985c30d1e186c2f089eb056210fc08a821e92631bb41b680890e160ecc5a6868f0c3627ac158843f01f22d3434785d50db608ec53349258b361074394421b8bc2166c20e821a9247043c3c7491196622612480c39514c923e61ca8a5a91bb10742cd464184161902426cb170aa91f7e10686408cd31f5442d436d86da1cca2e4c1b903c61f7a1b6c36d0e2d077e2f081b911ba166c10c803302a2048c0ef436d8dda1c84426866901120db42e488b18726296a426c721109a19a41c7808914b61722426c84d0e41217611d85230d1e178442d4795847606d43ca485b837207b442e484d882e19a41c7808910b6156c42687a709a1216e0448510909b1cd4324c6b1146e1b6a0fec1fd0c9119a639987170e161c8437681b9076619a40e54841934e2282412c4170e2d19b60da81e70cd920162cd80968fbf216c04b479583f200fc4c880968eef06e42fe85df145d18ae31586848cd3105c4d343e7926e1a12186c0a1008d08163bb81ce817f268c1c34089817e022418682050f2a155c0f985b50aa61d5429884b70f860f9c33480a3161d1e560448205061a02fc2ab85b508661da40be89570535081605f8089061a1d542ab8553034a133c3ca847905360a2406787bb075e1c8437e8717057a08143ef47e18ece1c823cac7950f5d1eee2ab87550a62124c1d647af8d8e1bb439087170db6252c10f47978a2a01c41cc4795817e022418685570ec30ef414d475d878a1da44d0817f0a650c3604480bf061a1d742ae83c110de07cc29884b70f860d5605180a711960eb41aa84108ebb02fc044830d0ca32c6c23984330ca212dc530462d8b6a07cc4d0447d808a1f0a186c089017e11f4186855d078221bc298818111ae098426480a3014e0eb4208831b15760dd22fbcaa315410c3623e8a7f01120c3423c87210e2e105c2fb430d861a1c82315c9310d3517de57e8af9118917be412837c861b11f437687170db61b1c20b830c88fb022405f86ed0e421c5c2f7841708f211f437e45978aba0f04437853113420cdc19d82210f5d12063b0838888fb06e439a8b890c4a1eec4188b6115fa15741de42e782fe073205fc72105ce02fc23e808908e6156c2a784cf08ea1d7223ec7330112165c17343498c56281205fc0bf01120b9c23a8b6485cf) (ReplayFast.packedGroup 6 0xecc4518627070e11142cd43d79422137a1b4c31b0f110ba617487350db60f4c1d9889e85d313f4017800901821ccc159c4cf017e1cd45b084b7052f057c24e40c181821c2a10fc20f0a25030636d800901821a7434784fd005e087c05f8b9f104e1cca10fc8690e6907ee16b88b481831b6c0fd86db09fa00bc00480bf01821ccc385861b07661dc436386970bc204844ea8451140a09c44d140c18db603040fd416d8366078c0b6821e83f7189c2f0873515fa07ea060c00909fa00bc05f80c10db504161f582870aa5030634b86270c3604143ef870b0e662e7c57c86fd13d61dc41c58451070e0acc06083d10ef104162ea85a7052e092c08286a903661f2214bc6b5007e07e42b141058c3627bc35840bf8aae00e62da81f3155d002636d87170072002436387350e4202fc34e80db95461d8205fc0ff082e191c2f08697085a295415c80be801300e43858afd07ea1c8420b873502620a5c2fc863d0d3a036c57c86fd070e0af41b486250c5219143d4860908521e4c41d82e902e2002206dc03915fa1c8439a81050e160b8c551854509b2154435880e1121a25ec12380da852f178431381fb870e0b6416b80bf836609d40f188a480731c5c36d80bf09fa00bc2ab813f03fe128c38580390c7a23242ab87210e5207ec1d78535046a0f5c14b88c70d8d0f5e2ab84f30dfa0f3c3f784cf0ea90a5e47486b1067201841e789f483f7198c0fd86c71126190c325864f0fe215e43b886c70ed60afc15c879b023e15ac1eb874683f71d9c2e388e90c421ac42d58296807323242ab861b12be1754323872111261b1c2e383af0a6a08d444986c7085207ec15e80390b5a1bf22e3c8330ece16b647486b0827f1dec29840bf8db604fc05f8732827f1ccc38b84fd027e00ba2a8c39509a311e452d413f8e162e7c125813f0d1e1934294872909460fe44548415005a13a44de4415810e0a4209fc24b0c3617544f5813f06fd0fe618d84e70f1102fe3858735017e1c8209fc13f14cd0c9e1e6861084cb133c48f421f836609d40f18804817f0f4c1d988270d1e1a24349861b0c4e1e8431f8771020a0fdc05f83f883bf06cc53e41c38dda1b6c0ef821f03861c8210fc55d0c59070e132804b064e0f3c1f186850d3a189c2f0841d07c220c40e184d1043e0f3c34284150d35134623984750eb110563df89c309462bba0e1c6fb0e5a11cc0e1432780960f8c39a4273841211d455241df8e421b6c02583e3079e077c1e0855d0fa2232439a8b610b1a24dc2a341df80960f8c1e7826509f2105c38d871d04762a0c542826f0d0a0ee41dd869d0d361efc2f589710b0616b42e381de84cb012c1f1827284370ecc3d487bf101a27aa09dc4b7021e2b44069402f8e6200bc39040bd9372000c2c185b1047225ba017c6ed0276107420b84f900960f3c05e83270bae00bc38b865101a61cbc132869d082a086a017c04b0ce60f3c20e84f90b1a00bc38887090e1e1a14371869a864f012c1e783e907d613441938557077a18b4464432780960f3c385802f8e66107c20b823b0766149434786930c36189c31f89eb06fe20c41c483f7005e0c9c30244d1883a1b4c42986d9005a060c26886df0aae1542268c23b0766149434786930c36189c31f837f07120e1c1cd802f134504ee39086ed017a012c09d8273879e09ca20ac2090ca21982139c3e70e6904ee02583cf0276155c13943f3841223c2139c6db0c5a09cc268434784c21aaa139c2090a2611e4279426190ea220c42d413b80960f3c09d42058f521efc43e820482a30e6c4d1413b8e6604ec0dc87b1118a1a2416a82728277134409d87cd072a06e443f87b10d521a244b3413b8da60ecc32940bd8e62008e1a3802302761bb427c83e307c20f3c0df8151078215744378531046a060446b8261014e0fcc3938685017a1a742ea87c90d5a0e4c474841487e7107441284b70e51054627c83e307c20f941e783f3005a1c9c392818317222a0c542854307720eec34d87bf0bd625c43d1858b0b9605421f9c3cf07c60f8420b841d07e61cd434280bd0bc61a7423a862716d61a1434d87bf1386128c21d8b31143a1ca22f1cb630dee2e742a143f3879e0f8c27c83e5071e0fcc34280bd0d3a1a6c23c85d50f7e178c20088250bca08dc3e486b5041a2a222f2c9c3094622322f1c8e90b1a17942f143f391621cea0b6c16d137504ee376834700460f8c1e783f280470d1c09d872100461bb2156c4b701ba03cc24e402380460fac1f482ad0aae107401688250e52154625b84e912c61542156c3cf0dda1ccc20b870b037e0ecc5a6863b0d1e186c31382ad070d178e42086b482771c843768347079e04ec1f9c62b0e6904ee1a383f3079e221c09d87330aae230441086c715f2178a279c7170dfa0af4418876f0f76189209dc7330aae08dc0da81bf0e161c5c13687af03c604ec1fa88e90dfa20c43b78625075e19142798530910f0d1c1e782370671210611b88789043083446f47bb8c8a24b21f9c6ed07e61c2a0efc27b03bd1d8629d898083cf06cc0f34035836e00d21a6c4e10ab60d3236bcab7170d0d260f183488d3f006457d44d582be2aaa056c0ad09a90fd61da83f48cfb0f94410411f883a047a282c4e90a09163610a888686430f8c4e342ab86420aaa1fdc18114110fce0da83b31081037625b843c817f))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4004855d0a6a08d412b827306630ce436d4273872626dc23f8510828b001c1e780ad0012099c39a82730fee1a7431388750d62082c1c983e505921ffc1ff84010a2e289423f81451602286411a8a3109460552139c7f70d3a1b6c0d9859b104a1c82133c55d024105563fb869d0d36189c3df852316d902b6004836f000e0f941e7833104ce02b41398774815b1cd439980ad02aa1b6c28f833882ab055434d87bf16090cc60048007079e0e4c19885450ee90dbe2ae8aac8663002400383e504cf0ea41d3878913b60a4208fca1b023e0eb208bc117117102b62638146800f02b4004813f000e1ccc1b78add0e6a0cc4166823504ea09a42a6869d158a099c0c782bd0e850dbe399815f06de276c14784a109aa0eac28c436f8522247c47083ab099e08d450d84a306de1edc291436f8e4e1c0c3f7871c800f02b40048007154e0dbc147810d163d131e34d87bf16b50dbe0048007003b243c5534007801204fc00380ad003a09ac1478b1f021e042439a8b61098e0b7e4ec854084d32d845848540803b0b7c00384ef015a002409f8579010a0eac00e822b02a6056400f802d06de2d7a00ec2350b5609a44118151003a26322d5c273021e1e3c219844109461cd443183310a4515e61d6879f04662cc40ac80f3005a110418b84ca800f002400383c3154e04dc5a84007800e02141d581371435001e00480e1015a04fc1d6831b06ea0a442ff89db051e05744b1851901ee04dc08480a7081a0e4c003452b816e0a82159c43f02fe10ea056c009027e021c056873305661a1c464873516c20cc41668521046a0ebc3ad801b045a08c4079826b138a150434e859b080706cc36d43318d121e840a342c7810e15e455b42b3815a00a4013811389ee021c0af84d50461033606480291642266420640ad801204fc04380ad019a0acc201826b0192044c1638b610a821a6c3df87330b562c843ad852b066226d2201c08700b2035c2018ab70eb62cc42d3c337129208ca159c009027e02b4014802709ee021c2d3812f000f057c159849d046203dc251823501f2001c29185ad8d1e175453386da800f1c9438080070d69169e23a89d6819b002409f80ad010e033408982c716c2169c13580c90a821a6c3df87330b5615e459045ab875e0f0c55388270a4a011c36d8235022e074a2d3c08700b2035c07282330f3e2a9c00f80f3156e0cdc47b411388ea14ac55381130f1d14ae0438ab70eb62cc433a40cd8052009c27b80e10a56039409b8a8b003d02b601480090726039c29585450026033444780d1041601cc0568048819b00241c980e7010e035c3cf8aa7019a15e620683310eb5151610686228a5700a401384f701c20dd420683c3154e04dc545413f8aba0f04437813f04b62abc19d83350822102c55b839301d50d061a084ca8a4f0d0421d40c5818a1c9228ccb3b0461099e37b86f904ce290c35e44f38d6a1b7c38d86cb03fa1c02278c5250a4613c42528ae286d718541b542378dca1aa436982370f91131e39686df0e4a219c365448d894614b424644c383c625b224cc53706862aba216c1e3107d101e1e387690f8623f2153c17d023108160bf81188313226c3fb4151830209a2090c1ff027d047e042813681c312e445940bf83762742004c0e1040a02fc27e802f0012101c2168add11921c5c390870b0e662e7c39486c7117e0484347869301721a5c31f81bb023e054422740e180122b1438584fd005e002410280bf1192101c2168add046a2e7c39087330fc214a43e683950d1e1a4c34a80b90d62189c31f857b037607b402880e107360e2c15382a10312268a228c1bb000510b612b85570a6614d4146875d1389101e10280bf085a13f4017800904ae11142038734888b0f1c3b4810b1389101e05f800909fa00bc12b8ac50e1608140c788c90fd2128c14689c501f203cc50f826b10da101a216cadd0e161ccc1d985210d121e843fc8734880f0f4c203418f831e1c72203cb610a89081627e802f040a0fe41a4c505005a22a420a420589fa00bc004815f040a0d2457280f7080e04bc0d081a3098d101e2518b01041208d40e8803707e90d2627e802f001202fc102870b02be03e40858b3f0c16128c30883370f12133c33983ad010e276c47082350e66148c34786890c8e1e8443487270f221c72102c15f04ae287c11880850ea227145ab8b3e817f13f40178009040a0d2405f810f074a11cc21984410946101c105834b138a1c2c21687328697006c1a5442d876608d4294868f0c4e1262203c10f080e073401b823507eb1c2c2938732874b10f421f833f11720d2e00c84ca86931414139812f05d3043c1144205874a13f40178009017e1cd4102827305d209d4337834885d30f4c3fb869d0c4e20ac102c56104160ba4399873516c2081438387090dea107413a834a840b2d8443483b3040a1a6a1d2c00909fa0acc01743498e221afc35489e30ec10ba623985188567043c0af8ae5097612e430540bf8c5a095c05f82b305d214ac1e38af113890ba63f487c30982130c042860b0f8a056414780d50052232a159c4b715e208be2208069087906561d2822e8013002439040c1882a00b2004c70b09fa00bc00480c105660ba429d873307661b6c12581b3032a0fd41e883d50ae2199426f841d135106560c5819503260d221fac1b30496) (ReplayFast.packedGroup 6 0x287c08c414388ba04b407a814300590626003815d0046018c1bc82dd0592052c27a878302b224641d58499143e08120a5c465160e03d40a1406f8cde0bc2032c0650e15008e4aa8007029611bc0ae812908ba13d40138159033201bc1158023046a05fa0a2c189036605143704189828a17620bfcafd066105b638886d30d5209d40f3414587a605120aec3fd097a0c6429b82230759052e0568006828b1fcc434412188c229bc22d40ad85ba1e1a031c00708ce018c2b08513015a00a4015807502420b6c46088190f0e03c427183a5041d04860038467128502b6003846700c615842898121118202b410781130b9e051416185268227119c08941458b9e0b0c25c881f146102b60318561000e048423383f3015a0f3448588e106822232056c00708ce02b420a847f00590486003811f88ce013e16e804f0f1d018e003846700c600a4015807512860b6c559835b02520c241618aaf11d503ae1af835d08b501d622e836308c1018e003846700c601d423380e192aa01a602580850f8610ec034853680eb048425b80dd00ea14bc0798195093d02b60258087098e00b203ac4b712f210ec034c2c3155d018e003846712aa0b8402580850f8610f416e804f81e21182025c3ad11960ccc33a4007800e00241f1804b02c20a1c2ad854f0f1a04fc027838f0a22145423988a906e2139c2058413098a0f0c03480eb00da0c1a027c009000e0f8c025813f009e156c2a78161050e09cc45484e706be0d6c56e8881075e1f82027c04f000e00241f1804b02c20a1c142855b0a9e018c016835f06b602b4440406384161e02027c009000e0f8c025813f02c20a1c2ad854f009e0e4c45484e706be0d6c4408aa707462074086815308820544118404f87c60584142855b0a9e144423a812f11520d6c2058aa7021a02aa011c479041a052a003c00909fa008c027806300ea03840038735031e2d843908a430d8d001e003804f00ea047c070c00904ce03840a2815d099a00640bf415d877e0c6455b89db051e067425040e181c2051425d8aa70c16057424b8ab7051d05165ab815f15b501d60278075067208d412b8a170e66051416686890f42051e0a38734828b1ccc45984a30e6a09d429186890f4209942a04075809e001c03a811f88e600241b78113821e0e9203ac0e10b9d018e0278009000e0e3c3e6404f800e0024027826b00ea047c031811302da051439a416d8aba0f0429a843904b2046458f41138012001c027811f00c601d413387330e6a044c0c486db0e9a06cc125868f0baa17842cd8a6702da105c07f86c28313128c4b14113851e00a4089411f809e09ac003800907de0d2c08b8649060901d6027826b00120dbc12387330e6a151408f8963094604dc0428519046a148c34785d5163e01d436d411f81c20a3c097802907ca021c27b8189094612ec553811f1122125c11a80f70a4603e42d6424780120dbc003804f04d60e3c1f78063022e091c1828269075e0b1c263828e858f0f9406482c6860b1b8435b824b03cd09a62a68b550d35091e26380e100120fbc027826b06de001c0318117051e00a41f2808709ee062425184bb154e2adc4488497021208d407b811b03bf148c34785e10387281436d418996ae2a9c0c441178e761b7c35a8117120a092412385df0f520e3430f4063871e003c106888f051e00ac031414595ba09a2027c14503be070c0c18735060a2324358827500a2153434e869b0c4e279c027875f07161c843a382d70ad50c1639a81df0386057447986b104ea079c36d41df8386009c01580070012077c03187330e6a09d4182854482db1c4c0b686d4860b057411583ff1232247a031c38f08f2003c031820d1446102451241df8012001c2ae813f024223a41e787748387001c00484d10696070c23c84ee8387002400384d1069605141c781c3060a00b41f0837103be08b4115891d02a62a9c20641df95ba232411a85f1081a0ebc202873b03be1b82202cb61022e09d4526411784ea045a182c38f00520f94043805901ae14442028409075a1d6c34c83048387002400384d106961054016831b11c20a440e18a1a89a3001c004843909a213be09787330e6a09d4277854593b21532277c8e102be0ffc07b44d180120e3c2684439827e0f84200c3e500590d2e1c7855d078214d412d8aaf06e617420a2c009000e11cc1b78439069600241b7800708e605140978400828b0514004434b8696131e013802b024e0424585447f9526247a1a5c00700120dbc2398145111a04241a58151087e23ac16180ab003d05461a58150860b21441824145882a00b41f0814488730564115823307fe02140a8843c86df0f041b741458636047c1e18145154d100623f84c709de0b0c21c840089df298c21f44c794c610f223fc47f087e10ec1a5882288ff0b0c1ff843d080302ac26543ff81e6217a178c2f10e290e7e50b822507f60cdc1d64339845a08ac0428834852f23942a141c3810a05420bfc17f1171062604382970eb50556013802b033e29bc119822b124e052208bc6df03ce1ad2056c3bf0786045c5534007801213f400380238046070a003c009000e0f941f083cf015a0ebc1cf83c1005a1ccc39a8189046a14620a2c157026e127a056c009000e0f841f283cf015a051439a8339005a2b740aa82350752146219cc007079e)) (q (ReplayFast.packedGroup 6 0x1f6c45440d586c20d9422d40ad815a008c00383a90226009c06a8233052203d427a89ae822700b40ac823302fe069423682dd122d04360cc819708b903360cd819f08b902b60118007027a00ac01483a9147101b606686da8047001c01180ad00c600ac014813f00da119c5d084c50226043408b8a17051e0ce208bc3170fd904360038023015a00a40158113027e018c0368467098a2e84237828f021a045c15380f7044e0eb41ae835f08c9045e115822d02a602141d587ed003d043608d810d11d5044e553828f121d01b60038023015a018c0158029027e01d4075811b025203c407a828f046623ac1d1806d0226054421e406d898a01b4164810d0fda285a086c23515ba1ccc291868f0bc22a8c0e1406d871e0b6c1b88517061610340368010819b1c5c35886c703fa1bf2056c0ad000e043423682dd019a045c09a8027010e13d45c08230822f03c4079811708c90336003810d08da0b740568023027e119c56e8235019a04d401384f502961194135811b0e66148c34785e10386285c36083bf058d033611a8007021a11b4011813f015a119c56e80f90e66148c3478647019904360568007021a050409a8027010e13d411880f508b9050607880f308ba045e0ca822a821b001c01180ad03ce0b741c78517027e043408b8a1704aa072450683bf06e604d436b8699061d045e56e8235022e0a9c09a802709ea050c22e826b0236077c399411782522a5427a8199123206540a08154821b008c1c7813f000e044c0a8843d0876043441182ed154e029c20640cd8e2e01be515806e815b001c066846d05ba06240038023019a11b4233813f02ba057c043823109aa133c22b80ad01ee0e7c1298b3e819b001c011813f02ba057c0bf8087046208d40b684cf02f603341cf88b3142d0336003817f0192034413583ef015a0e3c28b81e1019a1ccc16f8734819b04a442180f7022e03e418285410d3a175444a86da815b0324068826b000e02b400981850726033421a8072830b13cc16f830482f7001c0ae817f0192013c33e838f143610f421d83a101e21034176846082db057c0ae817f010e08c4064878908b6117426a83a105ba03c421f838f028b0bb420641199216232c00d890880c70c6c27187888047008c575806281570eb41e28769155e054c11840638156001c031846708da008c1358119032a2b7439a873305ba2c1c232808701ea08c411a8afd052d0466003806308da119c237802302be063c043823109aa115c07b817d02320e7c56d4063804602ac135800702fe021c2b0851100c606540f3845d05ba03d41ca8231046a17d2031c00702fe021c013826b02be08c40bd806316420fec24f4063846a1584003851303c2144418c8a17030a1354267819d059e0b741ca806302da0ecc0a2419d88c2046c0ce8734830b144c288804f1182083c3c3812902120be40a4417f82421f643c6845c8157008c0038185032a02ac237846d00260b745838465010e034406480f5046208d412d8257155e01241e283ad02fe0cd2055c023000e06140ca845d0fb2021c0554195834a13d2055c007004606140f382cf023604a407a823104ae2abc1e2804b0e6a02ac39484190db606cc57e88c4830b17140c2815f0a6e08c4042875080cb016407780d680c72bfc35a88790dbd008e011802b0052018c003806508da0b6c40c835b032a1e1c40d8308832b008c003802b00520194236881906b6138c267807502360b6c03188eb0f0e08d418482cb067e06543f485610ffa1cd413a85f48157099405541958e6a1b6c0d980ab0e5210642fe870b0d3621a2055cae70986222a032c02300c6001c03283af0156255456e87350e66081429040ab920e06b419340658046018c003819500ca02ac39a8733067208d427882058d121e8406d40ab80c6001c01181950e6a1ccc38b84c515ba0b24102844706ba0d0c1d68085003e054c1158235104613c4055868902521e8418087f7057a2c4a102c7330e2e2b7400387870db606cc3a6868f0602191c2cd8419084a01be40386fa80cb001c011819500c60b24037844706ba12641d6820500520a3407682cf11da091c23784590026096429a85090a1601ec201806484cb06cc36a424780ea04a44758235048e1c0c370872f0d9a1c7415e841901fe1e92123cafd070e1e643fb406f80de081612b833880df008c0148007032a016c10287870026018c1648247099e115c1af835b075a126404288ed01da096429a850900e601bc03284f9091a228432c425984b2089c5234247804600a4003805b040a1e1c009846511d608d4557825b062e03b40248367067614c40bfc50900e605fa102c00700461e1c0098063059200a403a80eb08b6046c47583ad099e0d6c02d825704b6126447680ed0a5a1e5c0f0873504ea06762018846832b138c48f40238046018c0038195064e06742368247040a050a123c415044727e4016419d832a067416e8007029608161d1878309e906760038415031d06560118561000e06540ce846d0a26050c27a89190f060564042822b0392208a0f3c46108b6068c27a419d85ba0de40118063032a131400382c9029613d43c18159123202141d5822b0686200a0cac00702bb10540ae891e831f0b740c4cb0702bb1394016402392aa008c031800702ba0624236814309ea056448c822b04b2) (q (ReplayFast.packedGroup 6 0x273203fc6e30cf100d61ea8417070a014c227807f0ef100be0058035005e04ac17b8027005613a425b8b708257002c01a802f030614ec27f86770eae1fc403487210dda07bc0dc88cd000212041c3400187a209b44698001002902063d486e7082e24ac0f7875313ce19744d1807f85720db2034c4ff0cee1fc43ab867f0caa1c1c3728705054e105c1c381870f3618da01ac73102560a1409e807f033e287c2678505042a002c0c1802b09fe19e433f86830f52195409c872103f61c2c39486db07aa0f4420e844d0c66257c2c4844b0dfa16cc1c28069010200d44a286c68273002c27f86770fe21d5c33f8655050a04f403f819f143e133c282818307120e1c39081390db22754473413989021132095c2850a0a002c095819f143e07da095c285024b04f42aa410b83de141c33f86770caa1d5c0fd88d280ff0a142aa406988ee101c034400b827a2a4408b870b02fe1cc41e883d5001500561e883d503de140c33c86830f5217ac2bd80930b12163c2d9807f0dda06e401280150b05009611c829f02ca085a00ac5030cf21ea400a83b1056d002e01584ed03422ae413584430306009c232810b059e0b8c095818709fe1a0c2bd86770eae19fc2bb86790f5207bc0298051012600943a385930b82160400581991242049409c894d056d066637386bb125604e42c2417f827a2a440d084ed08ca0b3c1c386010d021dfa09ec3e907d604f4016409583de15d441b873d105219e433b86810fa61ea43df87f10c7e02544f5852512ca0fdc0218325049a24d209ec255079e06642828265000e05fc3d685570dda001c09e84e9173e1b1c13685c3037207ac11e868e84ab0664132800702fe1eb42ab8732827b11bc09e417f800e0fac1f481a102fe26b40b441978306065c062826705b20b5c27f86770eae234a062c5730189065e37286e90de22e4c39e86790d0209543d4863f05b20b544f5839b07ee15c40cb836a84cb099413983cf03060664282802f09fe19dc3f882690eae23bc39042a791de1c1a139c3cf03321414133802e84d31ba41c3838900a601544d1426784aa13fa132c73109fe066428283cf0cee1d5c3f886ed070e0b3c0b4811b04da07bc036425984da07bc49042558cee1fc41c3420589fe19e433b87bf0ada06542be41df88321d020aac1550e1d06660cc825500c6001c1e787290e2e1bb420c825903be01c443f86b083bf11b43948717083213b41e786db036a077c27683cf040a0b3c46242598dfa0af40dc85ef0b9a0ebc5cf84a31095095600384ed04a7119c096845c847b1784313823d03ad077e13684c3118a13ec16785e71012117a0ccc2530332077c0174199833209542118253037e060c1e7826509fe1c2438f86770d021fc431f8389070e20c44ac82d904b1099612a842304a606640df8183079e1c2c39084ff083a19fc33b86810caa1fc431f879b07120e1c418895904b30b5c27f86810c7e19dc3f8887500aa014c3a3859f0c0e010c30c81970581095612984ff0cf223240ef883c84a71cc427f86770fe20f3c2768387059e245a123c8cf0dc90666398819904831ca436d88990e4107de27f86770fe21d5c33f86550cf21ea432288c903061c2c39486db0e2e1c844af892b0f360a64120858283331cc40ef84ed03ee06640968a8e833313fc33b87290db61c5c0cc86ec847b046c4058386844f03fc4fd837b15690816238846283ef077c0fb847b005d07f637e85690e2d07de1f483eb021505b629a816d0a61077e1428ad4801f003c0a441c383c607bc36e41ad88ee2b1a0cec4690565066e14380870f3d066620c8b0c832f0cac19283f6825711c409541958e5a106438d418f90b61ac20bec7c3003e14dc0be843c831308d41664185949e13fa0bdc207154905b6146899c828706043d34031828605545a686890d2a17a42bd8a790496243401886a682bb13ac426415182a21cca0acc08700c9037e0fb86a28063092c4a087a30fd6037c01841558dca2174354414b84da052a0a8c6b10e161bb43348a5682971bc438786b5047a1b7a0a1c14314fe1a3c34a85d50af622dc53c4143938627f436741418ee61f544b5413f87d21f6a09ec4e50255048616e8120826b15741aa411989ca1282036c9210dd9018e00380ad00c600a41f58287010e041447181610aae08b41198235023203cc07a825500ca01c410582dd03a2118401b84670279018e056800700c60fa4036811388da042e01682dd09da245a036c0ad00c60fa4036800680e3082c333406d805a22a4276814280c7044c0568007022e01c4237846708da004c0168ba109d61f6c03187550aaa14242858add098a016c09a806d027e01e40858716827f2b3c076410b800e018c05684eb11aa03e407880f302161194118860b06ae0d7411a83430e660ebc432806e80db004c58a806c826b004c042822501da01e418681cf00d9045e1428a9080e3001c056802d09d601d440c80f10f1e00b400380ad09d620642aa807501ea03c43aa806301d601c408b83ad04620ebc11a8134827b2b741fa413595ba1ccc294868f0c360df41948716822f021411289c480e300b400380ad09d6016c03a81291032004c07a875501d61f6c0898117027a0214476813501da1434038413d875a242c1184135810a23b40768072822f0e6445d4113815a001c2ad83e302c2) (ReplayFast.packedGroup 6 0xb9405c40698002001c01780050073018c01c803b8e66054438b807102cd00d650286ce805f00140008b9f00c61bb401a81b902721cca012c0250002018c0058288804b0004003800b027a065c2aa40058002001c09e85570eaa154c3ed84e1005e033c00284670b6a07cc02583fb133d001601780050002001c09e875509c2155c3ed85530f0e00941d783c500d2206c1bb8309007501a63b4804984ba111201dc001000e04f43aa84e10aae154c01780050f0e018c376803500260324068826b14fe05b43b483c702c601243cb81e1041e01cc287846102361c5c46685df0bc21ea42fc892b06fa024c2c182b9057a159c3b886d0806b06e43848705022610642f7402f8002001c09e85570fb60632002c001000e04f43aa84e10aae1f6c2a9878b08aa033c28882dd05de00140ce8769009500160008063027a155c2a980070eaa13843c584550a221f6c16e87d705ea1bb40078005075e0096298853502862c82002c0050d61003e38486a90e0a06e442d8419131500063988001001e030458b89e88003009400080c1027a02040c14025800203040078485001614ec04080c5007600d40f785030cf219dc34187a90bd61d5c3f8857b004a04ac0dc826d119a024c0ec81230e8e014c2d7802f12b500d637286f1172600b4373873d016619e433b86810f561efc3f8863f057e17ec01280ed00d209c43a38585006a2562040c001001e04f427088c280ff1cf40dc807e80d31b943788b930dce1cf40f786790cee1a0c41487a90eae15ec04a89ea800304f400780c10002139c426401581f210da000c00f027a030400a84e10112000425b813b01ba10ec53f81ef01f20ac428186790f52174c1be83af12f208d40e086da8003003c00a84e10182133c242853b09fe00ec03486770fe204ac000406989fe19dc3f8812b0eae19fc32a86810cf21ba4373802503f62924034877903762a6200ac0c1001e04f4092801501120ab429d80c1001e00ec005828901661214376800180021c8201dc4ff0cee1d5c01d8706802b003c092800b01820a24040831904d607bc28186770eae005422e85dd02362814490810b0d9d00560f785030cee1fc43ab870b0dda06e446681d90236014c23282cf05ba0e1c2388015023a1b1a085c9a10d4e18d407885370916074a040c635164100060f784ff0cee1fc401286790eae1a0403489210216048c2248001070d01a613682710e8e164c301808080771b9401d8069037207bc09181d6831b002c01640c1801e0634273800b0626002c060418d827a003c2aa836900160c4a0acc10f087d04e63948add0e2e106405c40fb83d21c8a052c5870b06000c052805301f503860ca89c8811b012c1d688cb0866169a007c731001e03840464105810e0a1c11640ed8766277204ac09301d9023638587290e421ccc5cf841d09fe07bc04a87410cf219fc33b83d107aa06ec3d487bf0caa1d5c59a8a3b0a4209344ad84ab0b0e048c13884d30119038600780e10e161ccc5cf86ed04da07bc11d83f1012903b63df87a9125617ec15c856f0b0e168c32e81d90ee6014c02140e1801e159409e87db00160414016400f801e1cc2019c115040e0732007c72903de003c39080330e15023622981d705ae1972019c5030cfe195404685030cee1fc4095867f0caa107455e81bb134604e41c5402585b229b2007c00f0e161cc4376872904da06e40f785030e8219e433b868308421ea42f587570af6216c0ec809300a6000c2b385b10b3a00cc44280250086161c1d88828814b163c2b380530ebd01860f781de807311c4456400f8016003c135828701c200e42a58ab313ca056410880a50e161b6c03086b0814b004c1cb8a2501da029402d818c82b3095c087878f13c20734219821308fa1102070c00f050e002c0cb800b001e09ac14380e105c6085428e81590e161cc439487170d8e0c4c0f78419148a0d1433c86830c8a1ea42bd88550126066452286790c8a2154340863f0cee1d5c2e987a905322814113811d0c2506660cc84a9108a21c20ccc23f04a206a414f414f829e123a0acc00b08e22062070c0e10e621ca438b86fd08320af440a861901f200dc4f04101825201d2070c73101571ca438b86db03de1064391400f827a155427580ab001e11a4070400f815604f42aa800b032e021c0cd87c5046608b40d780f301ea08d412d81590332003c080419988e2040639887170d8e124436d40ab827a15542758553001602ac0278433005a021c119822d01e614b422040ab827a155427582dd001600b404380ab0f8a08cc116831d01ea08d412d831f08c20564241805d02621c2c39887170dfa1b6c0f784ff057a06cc3be87b90cfe2d1c3f2803d020218244a685830afe0ad42b3419789d600b2089c74b0e09002e09e800b000e2a440d0800709da009c015811308b905fe372870f0e121c14252808e807709b4372400b80161cc2017c0330049002e09e802f001605fc01d818381121ccc385821b102500ee005817f005e060c29d8205090a065c062819f006b13fc33c87bf03320ecc5a284ff0cf21ea44f582b9057e0af41d9837f0cee0f541e886810c7e1d5c33f86550f7e17ec30985710b2607bc01d860f0cba00d40ed419f8e1e1bc41e883d507ae042a0ccc6e50e0a105c5c4417f805e04f414285be82730754227412b87aa)))) (q (q (ReplayFast.packedGroup 6 0x3641a18079001e1cd4032802906b21bfa032c1e7059e1fd2017c007000202b408e8537024600bc00d88d7008e0194066c2090e7d01960008007024600bc18b811d01b202b41d583a700360a2c032802d019a04b408f811082470474298850b000e11b429b800101b2045c4e7825f062e011c0e880f105ba119408fc4cf0e6a2374400411d800e0cdc01784670992060429a855d0a160b9c08bc001015a2c6a01ac20d0069044e0d0812e81bf044c06f86a4822707e410086b88223069c07b81790361042e36981b310ee08dc3de8246820b106437586c5020a1aba05ac7d1016a0fec00e410580a207c4453887481db11d443940eb84160e4c4c440e193ee07140e381b7049226aa06cc55d0a61022613a85410d3a17840318088819f08c411580cf051d034639386cd11a21bca064c4db04fa1502062c12d12321172060c46b154901a6034898f138502e623b817a816b14d41e588fa81670d1c37340a9877212ac290409588d2117a00cc01902ae176a047c3b30e7501ce03985e10d3a1f72046c6b704c21bca040c6f303720202044c6a910b61b92040c0790e221cec35b86f30cde050203fc0eb144d01f6094893c801f003c372407984ea1eca039c92116820772030c07300c200dc186807900fa0f3c1d6407d8a7e1a6c3df885880f309d457f85630f8e1692030c1d3167a08d4400869b0d421efc2bd885900c101ce158873b0e220ecc41740698b1a2482030c6b50d9625a4378403b954610b436d403588de144a017c0eb0639009600083ec8043061c398401d8aba14cc29883c91341002e21085fc800718c438e40018006001c000855b027e0f8c0128063069a05844d2802f001600bc000800302c2018c1f1855b000e0074010826b027e0d3409a8add0a2614440f0838f05ba118408d89c30d1e1784036402f8002000c03183e3000e00841a6813508ce11b456e87290e2e1bf420c81e48043000c03186ec803b000400183e3000e018c1a681350e65002e3ce804b071e0efc55382c5056500160f686b280071cc4001800107c600143b68003000a007400083e3117a0d24390800b0dd9007600180050e6600041f183c10042154c00e828900020f0419080b5164100760ff85c50a710016001800500560fe4014828913d10016000855900060d2400286ed0e661c84005c26d037207bc28186790cee14f43df85eb0eae1fc42e189710772002a002c003000215641a483e311c6138413586ed00fe1cca001c7310e5200bc00181ef0dda08ec281868b0cf217ac376883d04da06e4244821880071ca40f78003003a0004390841d07de00bc1a2874103661b6c281867913ce1efc51d853b000a0ee401a810f00761a2c251822e8077140c33b87f10cf21ea411a824d03a6161c2c180370cba16641c082d705522a1c1ef403587721914390851d15ba1c5c53b8791057218341db40058a3a018419e40038e5207bc002801d005200bc275800107c61554135834507de14ec28186790cee1ea43df87570fe200d429e805500a2014c01d8ab30dfa0aec4d885870b06000c2cc83df1325018628186790f7e20dc41485250db600dc11a8a348077147456e82cd0e2e14843a6824d0772161c2d0800300860ae41c0403981c60a9201ac87b12fa077200ec02f000a00b414380870e7a19e43df801d0a3a2b743b28104805f00bc399800107c600d406c8039000a00b400083e30aa60f04190835f161e08944374035807200041e083e3027e00d44378a03075a0cd4465403980020f8c2a983c1019e2c8419a875a806b00041f1813f0aa600141894031821e08ba00ec00107c60074046402180020f8c19081a50aa50016398800107c6001401082f7004b13b42a74021800a00041f182850aa50016398800505ee00042ac800500420f8c0128241021e2462017c0010ab21cca012c4ff0cf21efc399818905250086142800107c61552005c741083e02940108110800b00042ac802b07c6045c2768a9103422ae456e80050e561bbc39b87190372270c20c89a6800b2b74002800b03721bb2005c9c104761bac03086e6800b1bc40dc80e0800300040188007004a138449d8063027a00bc16e800501020004018800708ce00942708063027a238c22e800b01e210fc15880f5093a04dc2518acb07420a2406489a5023609ac0028263016200dc399803507062e4c11d865a806b185c30d87570d1e270c01a40318002001c01284e1000a00e40028001027a001c01284e10a9e018c471826b090a002c0178a7b05120b74064816908b611bc284850b002601e407a80f11596127446a8319094629fc30e84cd02c605541d9866f006100960028b9f0002001c002802508ce018c01d84a3087a03e40878733169a22bc36d403b8002001c002802508ce00ec034842300c6110c39985210d1e1a5430d85d50bc215ec039807d010319040a8407d94fe09b436d84c302662812039c6e513d60ac421f815901f229a43674069825204240d6843d01ee0cfc0bb84ca807704f4000802f0002001c08f8024805f018c0ae8006804b00040028063000e009401787d702a100960008063000a001c017802500e20542012c00100c6001401280690a9600bc003813d14fe01cc03e803b0052016403280d7003602a4465407395ba01cc01dc551007501ce0bf8073011e052a039c6e70de2) (q (ReplayFast.packedGroup 6 0x13644ef40498aba1f8a01fc857149500f61a9818b0b1d00d628186790f7e0ee419687b4805328ec054858315020a542a04023869e2dea00ec0130d610026011803500120074014803508ce000425b8023026e12e4251856101da012c289851103c20e64040810f169610fc177893b099e124c0308088806b00d40008023003a128c01e87390dde2bb4542403d83de128c25b80230a0619e43df8b9f0a4100d600084b70046007439d87370de207bc57f8938805312dc0008023003a128c0148035007a1cec57f89290a8622245ac403d807a1bcc04786b70b921b8201ec3b307a61484349863f0d121e84347805f122900d637286d30e1e1aa401f866c805300a401e8001003a004c5974029807a00a425b84bb0972288436d80350e6e154403e4035896e00040118049006a1ce2024c4a3096e00740118a5d0d121e8402486ef0d0a00045944049896e000401180358ac200d201ec4b70046128c01e86df0e8a1b4a01ec001096e00a400e803d165a1bc439d892903d2140c33b87a10eae150449084cf023625da01ec4b70046128c00e857314b900a625b801d00521ccc2518b97138100a601180090e61008e011802903de1cc2014c023000200a425b801d026e022c25187330e6a1cc439086ed0f9e148c29082430772160c28086770f4203241a8827f11b2163a014c0290636124c01e802d025a2ae201ec02909260c6c01184bb154e000409b84b9096e03941f28ab901e200f43c7843f08b60bb4177840c807b11a41ba8048805312dc000802309762a9c09b8029007a128407a8ab907c20eb404f846506ae01262af8410807b138c33e802c8053056c08c4023805204dc041800708ce0eac01184e3159601d2014c4bb154e04dc0038467004e0eb418d849300fe22ac49d8253071e03c4016843f01ca0512013c3e507c20e9c011c02d1582046200ec01d026e02141d382910f0a1e2200ec027026e021400084b70946008c1488a3f04d608d40148137010a0a4451f80af075a0c6c2498001096e008c25c855f014e08d4135802709461a7c207837505ea0bec1818391035a116c21f866f12c203e434586dd03660072014c73300521ce459187110a06023c3e04029852e27045944027826e021425c87fa8027001c000802715fa004c30b87a10e6a1a1405686ec804f004c30d86170052000439a805d07de0e4c2ae873306a2009c0758a0f0d8e02b430d868f0e2e0f6451d86210af6185c3d086ed039609bc11d868507720f742c185850b1e16dc0d480e30545009e34780010e6a1b6c3a684a3015a012437685ed0d0d004e01386db00e2082c01e839313a6004c07587170dfa0af41c0803700f601dc073805a807b009c0148001009e142402b87170ac21b6c038803c80af009c385800115fa1b6c03886fd0e6a017415e837d07020ed405686ed0d0a1a743138965008616744dc83e6809f009c36d80710dfa082c4c489d30e2e004c15e837d07022e7c01b80c704be073a013c1bf004e1c5c024c4670052000439a80ad1666083431187df0726158401ec2e1001d009e01382bd0dfa06fc00087350aa20122013c1bf0052000439a837d0702026c01e80270e6615743858afd125602b43768b33036a09bc34285510fea1a7434d86fd05a2189c2cd85eb017a0baa013c1bf0052000439a851d0ac20e4c0568027166501260568b3280530004014820d041600be01787348053000439a80290e6600d40078063077a2cca014c04b0e2e012437e82bd00021cd401483930e1615243fc402980961c5c0008aa30e6a1ffc28d86db08de06cc0f186c701fe00a2025c4671182250c49e4049872a11b428d402f80c62cca014c097049623fa013c20d13a500763a6824b10ee2272007c00f0ed2012400783c1022d003e0038001015a003c00e855d07261e743ff816c803b0004007801d000e02b4012802708ce1bb449185d6804f1bb438b872915fa10641f3402580021cd200ec007000202b40388b1a80371bb43bb86b0801f001c00080ad001e119c00d87c302fa14dc21e810f11ad006e003800f08ce00bc00080ad0036007406a8075026a0eb408d80f10142028c03c81d3164e037c039810a803b00040078007003a119c05680250096020c01680c5021e17da012c02f000e003c00e8467004e00a400080ad079e009433880cb01061a4405888ab00f2023401b80f112ba150a014c00708ce0004051852d075a10f433880f10d2222aa013c007001e006c233862d043d007600384670aba1f8c027401b800e000423389d7021204040948787035a2a5417984f5021a0522007c001015a003c0b6855d1635003e0088047019a003a008c01b051a273a007c0470022001c55f801f001e14d429b81cf03a60cfc19d850b0a1a03c4187893c801f011c003802f000202b455f801f00ae0194236800f003a165c25183cf07c20f9416e802d160e01e40468919099e02cc07c8547020a21b2007c007000202b455f801f00ca2e84236801101de009c03c8ac9001e1cd401483430a5a1e5c0f081c901ee046c039402986f2244c01486fe80cb001c00080ad02220cfc06c8079001e1cd4032802901aa1bfa013c001004e19c437f4111800e00040568111067614b4288811f000202b403c8011001e047439a411f8fc6165c11083e1024104761f788490fe904460038001015a) (ReplayFast.packedGroup 6 0x14f41dc87bf0f4215ec4cb86850e9e015c030829e804b06fc003c0630db60064012800700bd013605b804c80bf0c442814059852a240c2c7400380062b72029c0030e49012e001873a808f000c38d404580061bc2020c4b1009500ee258852302de10aa016c1bd009e268c2b887470c1e15ac18a82ae8057241c111401f84ee253a00ec27b050601c200cc0030e650056435886113e606444d140118a0619dc3f887a1009e0022001c0010005002e03e809a8007018c407800301b61cd2001c0190006002c003800501720192005c0630032000c0058011003a140c33c86770ba61d5c00a846908ee034200ac6f301a6037400a86e0803b1644008828b0032002c00188010fee133c1e784b7093a126c0508319063605d400f8949014e028c5b880f301ae037402c82fd05fe022a008c019008e002e00887350e521bb428181b90cf219dc3d087570502002a008c73515b2006400187291546140c33b87a106a215043fb8011099e0f04015809f079e095c1d682310982261c07a809480331cd4031867b0e2e006400e803b09fe19dc3d084ff0cf2121446d8b7f07b61bb439084db082e1d1c2fe8603037a268c2b582b90b2a00b40c2403b8032203c00e88db08861214376807909fe28b433b81930eae0962016c32306290066031801d005a1b6c38b80190e42105c07d402d803a095c1e0809f005a1c3424a8a8c805b027c25f8040803b1cd4016803b00be0204376874f0d3a00742cd403b80a600b41f7851d0e521c5c03c84a9094e1ca438b84190dda13fc40889c90cee0f741ed81bd0f421d3c022803a80b70ae43a44053805a1ca438b86ed00f2106427f8811139219e433b83dd07b606f432287a108521d3c022c2b909ae1d22016c02d0156018a016c09f00c61cd413a84a30e521c5c20c802d0d8e13fc4088871040619e433b868307ba03f432287a90f4215ec42a8541012601a2016c419037e04c404185030e8201540dd86790cee1a0c32287a106a215ec2a084d7052a1d1c2dd856b057210bc42281028007000c031401987820062001c0030e69006602d8019008a014c1f283e104b6021428c802c80b71394271840100b501161e0804500b71394271802d010e0eb418c8493156101561ee80550121014e3a880ae808b0064020c78906322abc052801e8007000c02286ed008212dc27f86790cee174c3d0874f099e126c598897501f220e41e086db0632273a020c04500f2000c242851d01060102022caa30006020c0228047896e028450d8319155d0116242851d00831bf438b82bd0a061a0c2bd86770fe21d5c3d086790f52191416980930f6a010427c8417004e1502020c7170dfa20540fe8857108a12d2013c02711ea1372001c72900060102005c00b0159010603c873500c613fc40886790cee0f741ed87a10eae150426b874700171bb404181b9153e002c046403b80c601fc3f2862e8007018c39a84ff0cee000c3948351002319dc3d088db0db61d5c33c803b03660224029800b0e91000e03187350006004427f86770f42095c2a6826b045a00ae05a809e8023000c12b809f0f86021404b89e5146a0734022807c80070fbc28e80630006018c38b86db000e004427f86790ba619140fe86fd102a0af40b8807f065e0104317400387821c5c001801188321ca2001c4ff0cee1e8438b82570a6e128c33c8645085210ac00180f9039a278402d88170022095c29b804700ce103419d8375099200ac0a980ce80b701ac02d40b5810a1f0a059c109016304a411440af89360c6400f40ad8f420d4446d8746815310c40b78638814b021451f40a1878214da04fc3c10fd1026e0e781cd061a025e0798230811f09342c2408d80a615aa032c1ef03d60192045c0e907861032007c4f9001d02260f489be810707bc0314007800e070a00ec0070039020600389828043001c010407f800e2d1a03ec0070425019600386c880c7001c398405b800e0e72009c2d703f6016c26f400f88360292002c00703de0012003c01300021cd4003800f00ca018c37688dd0d09003e3858007800e003a03dc4510b0d01de3e58029096501d61378a07053a16bc2c28165043901ce21286188037161c4d585a1003501c61408a2c80831f94020842701c1012e25785848087105c0258022804f01540ec80c30121006e1c087e500850026281867706a200d43b140078002001c39a801300361c5a003c0710012001c2338922801314740138001071e0024038c6db00c61bb4000873500261e5435840098f9a0022036c12f0226068c48f40278002009a024c30d147d009e3858735004e018c03c87dc804f0ecc34d87bf00c6072a007c7330092018c036855d0782001c007886f01b2235c3a880a3014e009c208829b075901b62ae80b5001d01263998049000d01a614a858280cb0f4c0124061807a160a02fc05f0e6100c63438520805f12b42558582803b06e4377400d932a0032004c0090e6a001c03887170e66006e55180630dda006c0c781b90bbe1784371869d1731002601780130e6a002400e80630dda1d3c34e85e1031d0026004803080bf009400ec01d001e1cca00ec72916c2133c02f88ab0236018c00e81ed0a762a8c376806d037201a411d85e1090d017e38b806300371ca420c80130035016e22781930895015e13c852a809f0f7451e404b8fce))) (q (ReplayFast.packedGroup 5 0x2e00080090016246c39a872109fe19e43d487bf013219dc3d08a330e2e0f64008400b800204c400484ff0cf219fc33b86450f521efc32a87a10eae1fc435880150132002c1dc805100421d7c00789c1049a161c2c185bd0cd611442f982d70e25003e01e8734801713fc33c87bf0f52026433b87a10cfe1954290873511b60d4401140098032002c211873d0cf21a0c2bd86770f421efc0f780010e6a2a8c004803502e628ec46d807680171cf433c87a90d0615ec33b87f10eae1e843df81ef0002017439a8aa30e2e002401a804f02e628ec00789e700350026004800b00020fbc02e87350d8e007427f8897006a270433c86770d060eec12687bf0f420d442bd80110ade2a0446d81a90055002601c80090076016c098800108861cd455180830e2e13fc02a88110a7a00d44e086790cee0f6c12686450f7e1e843ab8587004a00a42a080bf004d00260048001006e1cd439084ff138219e433f8677046a093412786550f4200cc46d80430e2d00de01b800980021cf433c86830af619dc3d087bf03de1cd43638721154628ec46d8a330356002201bc05f094601040298441006e0ac430c405f80021cd427f86790cfe19dc3df86550f420d4451d803d91b6008e38b87210962008a01cc00100160fbc02e873509fe09d433b868303de14f440887a10af600d402a854102e6160c2b7803d005716e401c400b80021cd40b5870a8007128c0158002800f002c0034025804a02a2019c033000d006e012801a80b70304003405785d2001a029ca5f000d012e5358006808f285c0034045839e001a020c115000d00fe08380068077081c00340178832148404e8013042a1a3442b803b002e162c30785cb0fee19ec15584d7029d00b601283b913820274054806f05720dec039816f00f6272200ec2030d8d00560fa86b0802707bc00c80010a0219e43df882d0a021a0c2bd86770f4219e42f587bf0026072c39a80150dda147c122826f053e015c03a82a0802b12ac39440138a0219dc242801308861bb439a87570f4206e400e40138002006439a872100f2004c211802d0dd9004e0098053008a012c02384170a0219e433f86770c8a1e843f880150e81004e01f87270de61c7420b823b0a0202ec33c867f0cee19143df86550fe2215c4e1884f00760eec3cd80410b06197c00989f0807f00fc38986e716c600b628080bb0cf219dc341802d0f7e1e842bd89c313e605cc19784b2807f00fc3748b9100bd00fe20b85010cf219fc33b86450f7e19543d0803b14a628ec46d8008805b09bc29e4015882e195452a81bd009e00fc064801500b600b202fc23b0a0202ec33c86770d06) (q (ReplayFast.packedGroup 3 0x1f4025400b8a0219dc3d081470006004c02b815f00da049c0058047019d002e25c8ad6800f163c3a3802f112e1a2c1dc808e80070064000800909fe19e43df8003059a08d400680070025000e0068009002601f400189c1046a012402240038016004c00180870946286c18c8047147d003600a871702621cd427f86790f7e19140188687005a0b8c1dc82cd013a00240028011001a003a00ac013001600fc058401189fe19e43df82cd02de19145158728801f1a1c4e084ff0cf21efc018809d0c8a0ee412685870b7a160c34085a90cee1d5c3d08657001209d43e5800f0d561c540268058801f002400b85f30299) (ReplayFast.packedGroup 1 0x3180010032000c004800480071cd400185010cee1e843fb88db07b61ca400f8501154614f400340038006002c00480130166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have u106 := (R u121 (R u109 (R u105 Z2096 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2102 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2107 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2109 105) 109) 121)
  have u42 := (R (R (R Z4119 u56 56) u106 106) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1392 32),Z2471,Z3627⟩,⟨(R (R Z604 u5 5) u45 45),(R u27 Z1552 27),(R Z2698 u120 120),Z3863⟩,⟨Z863,Z1841,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4111⟩,⟨(R u70 Z1103 70),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3353,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 Z296 7),(R Z1454 u61 61),(R u57 Z2505 57),Z3715⟩,⟨(R u70 Z664 70),(R (R u32 Z1610 32) u64 64),(R (R Z2752 u113 113) u125 125),Z3886⟩,⟨(R u27 Z907 27),(R u6 Z1912 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u71 Z1153 71),(R u109 (R u105 Z2307 105) 109),Z3415,(R u71 Z1153 71)⟩⟩,⟨⟨(R u42 Z440 42),Z1488,(R (R Z2592 u113 113) u122 122),Z3763⟩,⟨(R u7 Z704 7),(R Z1716 u2 2),Z2796,Z4041⟩,⟨Z991,(R u70 Z1951 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z991⟩,⟨(R Z1291 u58 58),(R u109 Z2358 109),Z3505,(R Z1291 u58 58)⟩⟩,⟨⟨(R Z550 u44 44),(R Z1528 u96 96),(R (R Z2644 u113 113) u123 123),Z3823⟩,⟨(R u32 Z758 32),(R (R (R Z1798 u67 67) u97 97) u107 107),Z2843,Z4062⟩,⟨(R Z1054 u69 69),(R u71 Z2002 71),(R (R Z3314 u96 96) u120 120),(R Z1054 u69 69)⟩,⟨Z1375,(R u109 Z2410 109),Z3575,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1416,Z2481,Z3656⟩,⟨(R (R Z627 u69 69) u73 73),(R (R Z1581 u91 91) u96 96),Z2707,Z3873⟩,⟨(R u81 Z875 81),Z1848,Z3095,Z4142⟩,⟨(R u7 Z1118 7),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3376,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z312 71),Z1468,(R (R Z2562 u52 52) u58 58),Z3721⟩,⟨(R u70 Z674 70),(R u1 Z1644 1),Z2760,Z4024⟩,⟨(R u81 Z928 81),(R u6 Z1921 6),(R (R Z3184 u58 58) u64 64),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u32 Z1168 32),(R u109 (R u105 Z2315 105) 109),Z3437,(R u32 Z1168 32)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),(R u32 Z1493 32),Z2613,Z3780⟩,⟨(R u71 Z720 71),(R (R (R Z1743 u66 66) u97 97) u106 106),(R Z2802 u120 120),Z4045⟩,⟨Z1000,(R u7 Z1967 7),Z3245,Z1000⟩,⟨Z1306,Z2369,Z3522,Z1306⟩⟩,⟨⟨Z566,(R Z1533 u96 96),Z2676,Z3833⟩,⟨Z778,(R (R Z1823 u44 44) u52 52),Z2847,Z4084⟩,⟨(R u6 Z1067 6),Z2022,Z3318,(R u6 Z1067 6)⟩,⟨(R u27 Z1379 27),(R u109 Z2422 109),Z3589,(R u27 Z1379 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1423 u91 91) u96 96),Z2485,Z3689⟩,⟨(R u6 Z642 6),(R u32 Z1588 32),(R Z2726 u61 61),Z3877⟩,⟨Z882,Z1852,(R (R Z3099 u122 122) u123 123),Z4146⟩,⟨(R u7 Z1127 7),Z2267,Z3384,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1479 u89 89) u125 125),(R (R Z2567 u52 52) u58 58),Z3749⟩,⟨Z682,Z1693,Z2771,(R (R Z4028 u56 56) u120 120)⟩,⟨Z951,(R u70 Z1935 70),(R (R Z3205 u122 122) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R u42 Z2340 42),Z3445,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z1506,(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨(R u71 Z729 71),(R u43 Z1748 43),Z2817,Z4051⟩,⟨(R (R Z1027 u5 5) u17 17),(R u7 Z1977 7),(R (R Z3259 u123 123) u125 125),(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u43 Z2387 43),Z3563,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z574,(R u32 (R u27 Z1539 27) 32),Z2683,Z3840⟩,⟨(R u81 (R u65 Z821 65) 81),Z1828,(R Z2854 u120 120),Z4088⟩,⟨(R u6 Z1076 6),Z2042,Z3328,(R u6 Z1076 6)⟩,⟨(R u27 Z1383 27),Z2439,Z3602,(R u27 Z1383 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1450 u61 61),(R u57 Z2493 57),Z3708⟩,⟨(R u6 Z650 6),(R u32 Z1595 32),Z2742,Z3881⟩,⟨(R Z897 u66 66),(R u109 Z1886 109),(R Z3103 u123 123),Z4150⟩,⟨(R u71 Z1146 71),(R (R Z2271 u106 106) u107 107),Z3390,(R u71 Z1146 71)⟩⟩,⟨⟨Z424,(R u32 Z1483 32),Z2586,Z3758⟩,⟨(R u7 Z695 7),(R u42 Z1701 42),Z2785,Z4032⟩,⟨(R Z977 u52 52),(R u70 Z1944 70),(R Z3210 u122 122),Z4166⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u42 Z2346 42),Z3472,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107),Z1516,Z2630,Z3805⟩,⟨Z739,(R u43 Z1763 43),Z2823,Z4058⟩,⟨(R u81 Z1041 81),(R u71 Z1993 71),Z3293,(R u81 Z1041 81)⟩,⟨(R (R u27 Z1345 27) u59 59),Z2392,Z3569,(R (R u27 Z1345 27) u59 59)⟩⟩,⟨⟨Z578,(R u32 Z1544 32),Z2693,Z3859⟩,⟨Z845,Z1834,(R u57 Z2927 57),Z4107⟩,⟨(R u70 Z1095 70),(R (R Z2062 u72 72) u120 120),Z3337,(R u70 Z1095 70)⟩,⟨(R u32 Z1387 32),(R (R Z2458 u44 44) u64 64),Z3616,(R u32 Z1387 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R u32 Z1393 32),Z2474,Z3629⟩,⟨(R u109 Z610 109),(R u27 Z1553 27),(R Z2699 u120 120),Z3864⟩,⟨(R (R Z866 u2 2) u17 17),Z1842,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4112⟩,⟨Z1110,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3372,Z1110⟩⟩,⟨⟨(R u7 Z297 7),Z1456,Z2541,Z3716⟩,⟨(R u70 Z667 70),(R (R u32 Z1611 32) u64 64),Z2753,Z4015⟩,⟨(R u27 Z916 27),(R u6 Z1915 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4155⟩,⟨(R u71 Z1155 71),(R u109 (R u105 Z2309 105) 109),Z3417,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z442 u2 2),Z1490,Z2594,Z3775⟩,⟨(R u7 Z706 7),Z1731,Z2797,Z4042⟩,⟨Z992,Z1952,(R (R (R Z3234 u59 59) u61 61) u64 64),Z992⟩,⟨(R Z1292 u58 58),(R u109 Z2359 109),Z3512,(R Z1292 u58 58)⟩⟩,⟨⟨(R Z552 u44 44),(R Z1529 u96 96),(R Z2645 u123 123),Z3824⟩,⟨(R Z761 u8 8),Z1799,Z2844,Z4078⟩,⟨Z1057,(R u71 Z2003 71),(R (R Z3315 u96 96) u120 120),Z1057⟩,⟨(R u32 (R u27 Z1376 27) 32),(R u109 Z2411 109),Z3577,(R u32 (R u27 Z1376 27) 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1417,Z2482,Z3658⟩,⟨Z633,(R (R Z1582 u91 91) u96 96),(R Z2721 u61 61),Z3874⟩,⟨(R u81 Z876 81),Z1849,Z3096,(R (R Z4143 u56 56) u120 120)⟩,⟨(R u7 Z1120 7),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3378,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1476 u89 89) u125 125),(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨(R u70 Z676 70),(R u1 Z1647 1),Z2761,Z4025⟩,⟨Z931,(R u6 Z1923 6),Z3198,Z4159⟩,⟨(R u32 Z1174 32),(R u109 (R u105 Z2320 105) 109),Z3439,(R u32 Z1174 32)⟩⟩,⟨⟨Z474,(R u32 Z1494 32),(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨(R u71 Z721 71),(R (R (R Z1744 u66 66) u97 97) u106 106),(R Z2803 u120 120),Z4046⟩,⟨Z1002,(R u7 Z1968 7),Z3246,Z1002⟩,⟨Z1307,Z2371,Z3524,Z1307⟩⟩,⟨⟨Z569,Z1534,Z2677,Z3835⟩,⟨(R (R Z786 u72 72) u96 96),(R (R Z1825 u44 44) u52 52),Z2849,Z4085⟩,⟨(R u6 Z1069 6),(R (R Z2034 u8 8) u56 56),Z3319,(R u6 Z1069 6)⟩,⟨(R u32 (R u27 Z1380 27) 32),(R u109 Z2424 109),Z3591,(R u32 (R u27 Z1380 27) 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1426 u91 91) u96 96),Z2486,Z3690⟩,⟨(R u6 Z644 6),(R u32 Z1589 32),Z2729,Z3878⟩,⟨Z884,(R (R Z1874 u5 5) u45 45),(R (R Z3100 u122 122) u123 123),Z4147⟩,⟨(R u7 Z1129 7),Z2268,Z3385,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1480 u89 89) u125 125),Z2579,Z3750⟩,⟨Z686,(R u42 Z1695 42),(R Z2776 u56 56),Z4029⟩,⟨Z952,(R u70 Z1938 70),(R (R Z3206 u122 122) u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u42 Z2341 42),Z3446,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z1512,(R Z2620 u59 59),Z3787⟩,⟨(R u71 Z730 71),(R u43 Z1751 43),Z2819,Z4055⟩,⟨(R u81 Z1035 81),(R u7 Z1978 7),(R (R Z3260 u123 123) u125 125),(R u81 Z1035 81)⟩,⟨(R (R Z1320 u89 89) u122 122),(R u43 Z2388 43),Z3564,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z575,(R u32 (R u27 Z1540 27) 32),Z2687,Z3841⟩,⟨(R u81 (R u65 Z824 65) 81),Z1829,(R Z2855 u120 120),Z4089⟩,⟨(R u6 Z1077 6),Z2048,Z3331,(R u6 Z1077 6)⟩,⟨(R u27 Z1384 27),Z2444,Z3613,(R u27 Z1384 27)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1451 u61 61),(R u57 Z2496 57),Z3710⟩,⟨(R u6 Z651 6),(R u32 Z1599 32),(R (R Z2747 u113 113) u125 125),Z3882⟩,⟨Z898,(R u109 Z1892 109),(R Z3104 u122 122),Z4151⟩,⟨(R u71 Z1148 71),(R (R Z2272 u106 106) u107 107),Z3410,(R u71 Z1148 71)⟩⟩,⟨⟨(R u42 Z428 42),(R u32 Z1485 32),(R (R Z2588 u113 113) u122 122),Z3759⟩,⟨(R u7 Z697 7),(R u42 Z1704 42),Z2786,Z4034⟩,⟨Z986,(R u70 Z1947 70),Z3211,Z4167⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u42 Z2348 42),Z3488,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),Z1517,(R (R Z2641 u113 113) u123 123),Z3816⟩,⟨Z746,Z1778,Z2824,(R (R Z4059 u56 56) u120 120)⟩,⟨(R u81 Z1043 81),(R u71 Z1994 71),Z3296,(R u81 Z1043 81)⟩,⟨(R (R u27 Z1346 27) u59 59),(R u43 Z2399 43),Z3570,(R (R u27 Z1346 27) u59 59)⟩⟩,⟨⟨Z579,(R u27 Z1547 27),(R Z2694 u120 120),Z3860⟩,⟨Z856,Z1836,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4108⟩,⟨(R u70 Z1097 70),(R u42 Z2135 42),Z3339,(R u70 Z1097 70)⟩,⟨(R u32 Z1388 32),(R (R Z2460 u44 44) u64 64),Z3619,(R u32 Z1388 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u32 Z1394 32),Z2477,Z3632⟩,⟨(R u109 Z616 109),Z1575,Z2700,Z3866⟩,⟨(R (R Z868 u2 2) u17 17),Z1846,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4140⟩,⟨(R u7 Z1113 7),(R u43 Z2188 43),Z3373,(R u7 Z1113 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1457,Z2551,Z3718⟩,⟨(R u70 Z670 70),(R (R u32 Z1612 32) u64 64),Z2758,Z4016⟩,⟨(R (R Z921 u3 3) u17 17),(R u6 Z1918 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4156⟩,⟨(R u71 Z1156 71),(R u109 Z2311 109),Z3432,(R u71 Z1156 71)⟩⟩,⟨⟨Z459,Z1491,Z2606,Z3776⟩,⟨(R u71 Z714 71),(R (R (R Z1741 u66 66) u97 97) u106 106),(R Z2800 u120 120),Z4043⟩,⟨Z993,Z1958,(R (R Z3236 u59 59) u64 64),Z993⟩,⟨(R Z1293 u58 58),(R u109 Z2363 109),Z3515,(R Z1293 u58 58)⟩⟩,⟨⟨(R Z553 u44 44),(R Z1530 u96 96),(R (R Z2646 u113 113) u123 123),Z3825⟩,⟨Z769,Z1800,Z2845,Z4082⟩,⟨(R u6 Z1060 6),(R u71 Z2004 71),(R (R Z3316 u96 96) u120 120),(R u6 Z1060 6)⟩,⟨(R u27 Z1377 27),(R u109 Z2412 109),Z3578,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1421,Z2483,Z3663⟩,⟨(R u6 Z635 6),(R (R Z1583 u91 91) u96 96),(R Z2722 u61 61),Z3875⟩,⟨(R u81 Z878 81),Z1850,Z3097,Z4144⟩,⟨(R u7 Z1122 7),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3380,(R u7 Z1122 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1477 u89 89) u125 125),(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨(R u70 Z677 70),(R u1 Z1656 1),Z2762,Z4026⟩,⟨(R u81 Z937 81),(R u6 Z1924 6),Z3199,Z4160⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R u109 Z2326 109) u125 125),Z3441,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨(R u27 Z480 27),(R u32 Z1496 32),(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨(R u71 Z723 71),(R (R Z1745 u66 66) u106 106),(R Z2805 u120 120),Z4047⟩,⟨Z1004,(R u7 Z1973 7),Z3247,Z1004⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2381 u106 106),Z3548,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z570,(R u32 (R u27 Z1535 27) 32),Z2681,Z3837⟩,⟨(R (R Z789 u72 72) u96 96),Z1826,Z2850,(R (R Z4086 u56 56) u120 120)⟩,⟨(R u6 Z1073 6),(R (R Z2035 u8 8) u56 56),Z3320,(R u6 Z1073 6)⟩,⟨(R u32 (R u27 Z1381 27) 32),(R Z2433 u107 107),Z3593,(R u32 (R u27 Z1381 27) 32)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1428,Z2487,Z3696⟩,⟨(R u6 Z647 6),(R u32 Z1590 32),Z2730,Z3879⟩,⟨Z886,(R (R Z1876 u5 5) u45 45),(R (R Z3101 u122 122) u123 123),Z4148⟩,⟨(R u7 Z1130 7),Z2269,Z3386,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z391 u41 41),Z1481,Z2580,Z3756⟩,⟨(R u7 Z688 7),Z1696,(R Z2777 u56 56),Z4030⟩,⟨(R Z973 u52 52),(R u70 Z1940 70),(R (R Z3207 u122 122) u125 125),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u57 Z1223 57),(R u42 Z2342 42),Z3469,(R u57 Z1223 57)⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z1513,Z2626,Z3789⟩,⟨(R u71 Z732 71),(R u43 Z1754 43),Z2820,Z4056⟩,⟨(R u81 Z1037 81),(R u71 Z1988 71),(R (R Z3263 u123 123) u125 125),(R u81 Z1037 81)⟩,⟨(R u27 Z1336 27),(R u43 Z2389 43),Z3566,(R u27 Z1336 27)⟩⟩,⟨⟨Z576,(R u32 (R u27 Z1541 27) 32),Z2688,Z3854⟩,⟨(R u81 (R u65 Z830 65) 81),Z1830,(R Z2856 u120 120),Z4105⟩,⟨(R u70 Z1091 70),(R (R Z2060 u72 72) u120 120),Z3333,(R u70 Z1091 70)⟩,⟨(R u27 Z1385 27),Z2450,Z3614,(R u27 Z1385 27)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1452 u61 61),(R u57 Z2499 57),Z3712⟩,⟨(R u6 Z653 6),(R u32 Z1601 32),(R (R Z2748 u113 113) u125 125),Z3883⟩,⟨(R u27 Z903 27),(R (R Z1901 u69 69) u97 97),Z3158,Z4152⟩,⟨(R u71 Z1150 71),(R (R Z2273 u106 106) u107 107),Z3412,(R u71 Z1150 71)⟩⟩,⟨⟨(R u42 Z431 42),Z1486,(R (R Z2589 u113 113) u122 122),Z3760⟩,⟨(R u7 Z701 7),(R u42 Z1707 42),Z2787,Z4036⟩,⟨Z987,(R u70 Z1949 70),Z3231,Z987⟩,⟨(R u57 Z1235 57),(R Z2353 u45 45),Z3491,(R u57 Z1235 57)⟩⟩,⟨⟨Z527,Z1525,(R (R Z2642 u113 113) u123 123),Z3817⟩,⟨(R u32 Z749 32),(R (R (R Z1794 u67 67) u97 97) u107 107),(R Z2829 u56 56),Z4060⟩,⟨Z1045,(R u71 Z1997 71),Z3302,Z1045⟩,⟨(R (R u27 Z1347 27) u59 59),(R u43 Z2401 43),Z3572,(R (R u27 Z1347 27) u59 59)⟩⟩,⟨⟨Z580,Z1549,(R Z2695 u120 120),Z3861⟩,⟨Z858,Z1837,Z3052,(R (R Z4109 u56 56) u120 120)⟩,⟨(R u70 Z1100 70),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3341,(R u70 Z1100 70)⟩,⟨Z1389,(R (R Z2461 u44 44) u64 64),Z3620,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1415,Z2480,Z3633⟩,⟨(R u109 Z622 109),Z1576,Z2704,Z3868⟩,⟨(R u81 Z873 81),Z1847,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4141⟩,⟨(R u7 Z1116 7),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3375,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z311 71),Z1462,Z2560,Z3719⟩,⟨(R u70 Z673 70),(R (R u32 Z1613 32) u64 64),Z2759,Z4018⟩,⟨(R u81 Z925 81),(R u6 Z1920 6),(R (R Z3183 u58 58) u61 61),Z4157⟩,⟨Z1158,(R u109 (R u105 Z2313 105) 109),Z3434,Z1158⟩⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),(R u32 Z1492 32),Z2607,Z3778⟩,⟨(R u71 Z717 71),(R (R Z1742 u66 66) u97 97),(R Z2801 u120 120),(R (R Z4044 u56 56) u120 120)⟩,⟨Z998,(R u7 Z1965 7),(R (R Z3237 u59 59) u61 61),Z998⟩,⟨(R Z1295 u58 58),(R u109 Z2365 109),Z3517,(R Z1295 u58 58)⟩⟩,⟨⟨Z565,(R Z1531 u96 96),Z2675,Z3830⟩,⟨Z772,(R (R Z1820 u44 44) u52 52),Z2846,Z4083⟩,⟨(R u6 Z1063 6),Z2005,Z3317,(R u6 Z1063 6)⟩,⟨(R u27 Z1378 27),Z2416,Z3579,(R u27 Z1378 27)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1422 u91 91) u96 96),Z2484,Z3670⟩,⟨(R u6 Z638 6),(R (R Z1585 u91 91) u96 96),(R Z2725 u61 61),Z3876⟩,⟨(R u81 Z880 81),Z1851,Z3098,Z4145⟩,⟨(R u7 Z1126 7),Z2266,Z3382,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1478 u125 125),(R Z2566 u58 58),Z3746⟩,⟨(R u70 Z679 70),(R Z1661 u41 41),Z2770,Z4027⟩,⟨(R (R Z949 u67 67) u91 91),(R u6 Z1925 6),Z3200,Z4161⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2329,Z3443,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u43 Z481 43),(R u32 Z1497 32),(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨(R u71 Z726 71),Z1746,Z2806,Z4049⟩,⟨(R (R Z1025 u5 5) u17 17),(R u7 Z1976 7),(R (R Z3258 u123 123) u125 125),(R (R Z1025 u5 5) u17 17)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2382,Z3550,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z572,(R u32 Z1538 32),Z2682,Z3839⟩,⟨(R (R Z791 u72 72) u96 96),Z1827,(R Z2853 u120 120),Z4087⟩,⟨(R u6 Z1074 6),Z2039,Z3321,(R u6 Z1074 6)⟩,⟨(R u32 (R u27 Z1382 27) 32),Z2435,Z3596,(R u32 (R u27 Z1382 27) 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1449,(R u57 Z2490 57),Z3707⟩,⟨(R u6 Z648 6),(R u32 Z1593 32),Z2736,Z3880⟩,⟨Z889,(R u109 Z1880 109),(R (R Z3102 u122 122) u123 123),(R (R Z4149 u56 56) u120 120)⟩,⟨(R u71 Z1142 71),(R (R Z2270 u106 106) u107 107),Z3388,(R u71 Z1142 71)⟩⟩,⟨⟨Z421,(R u32 Z1482 32),Z2583,Z3757⟩,⟨(R u7 Z694 7),(R u42 Z1698 42),Z2784,Z4031⟩,⟨(R Z976 u52 52),(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125),Z4165⟩,⟨(R u57 Z1226 57),Z2345,Z3470,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z1514,Z2627,Z3803⟩,⟨Z735,(R u43 Z1760 43),Z2821,Z4057⟩,⟨Z1039,(R u71 Z1991 71),Z3291,Z1039⟩,⟨(R (R u27 Z1344 27) u59 59),Z2390,Z3568,(R (R u27 Z1344 27) u59 59)⟩⟩,⟨⟨Z577,(R u32 Z1543 32),Z2689,Z3858⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),Z1833,(R Z2857 u120 120),Z4106⟩,⟨(R u70 Z1093 70),(R (R Z2061 u72 72) u120 120),Z3335,(R u70 Z1093 70)⟩,⟨(R u32 Z1386 32),(R (R Z2456 u44 44) u64 64),Z3615,(R u32 Z1386 32)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1453 u61 61),(R u57 Z2502 57),Z3713⟩,⟨(R u70 Z661 70),(R (R u32 Z1609 32) u64 64),(R (R Z2751 u113 113) u125 125),Z3885⟩,⟨Z905,Z1905,Z3178,Z4153⟩,⟨(R u71 Z1152 71),(R u109 Z2306 109),Z3413,(R u71 Z1152 71)⟩⟩,⟨⟨(R u42 Z437 42),Z1487,(R (R Z2591 u113 113) u122 122),Z3762⟩,⟨(R u7 Z703 7),(R u42 Z1710 42),Z2788,Z4040⟩,⟨Z990,(R u70 Z1950 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z990⟩,⟨Z1269,(R u109 Z2357 109),Z3498,Z1269⟩⟩,⟨⟨Z528,Z1526,(R Z2643 u113 113),Z3820⟩,⟨(R u32 Z755 32),(R (R (R Z1796 u67 67) u97 97) u107 107),(R Z2830 u56 56),Z4061⟩,⟨(R u81 Z1048 81),(R u71 Z2000 71),(R (R Z3312 u96 96) u120 120),(R u81 Z1048 81)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z2406 u45 45),Z3574,(R (R u27 Z1348 27) u59 59)⟩⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z1550,(R Z2696 u120 120),Z3862⟩,⟨Z860,Z1839,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4110⟩,⟨(R u70 Z1102 70),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3352,(R u70 Z1102 70)⟩,⟨Z1391,Z2469,Z3623,Z1391⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
