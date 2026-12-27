import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1720444884026638398) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 17046757502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4094107697) (lf 17248788689)) (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 136351522422836) (lf 7315234859) (lf 7315234859)) (lf 5436416071) (lf 1044962122311188646)) (node (node (lf 1253401) (lf 3178841) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 138554572243056) (lf 12148170915) (lf 12148170915)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 12819095707) (lf 1106053) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 5839167513) (lf 9372026984762097385646))) (node (node (node (lf 873787397950718084) (lf 17249067257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 15302008932) (lf 26940786663433) (lf 26940786663433)) (lf 14161600707) (lf 6913024035)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 14631370824) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 136904835899593)) (node (node (lf 32437673631771) (lf 3408231) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447603) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 2617548835) (lf 14362386518) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 122610245066955) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 10201235480) (lf 128104447385737) (lf 128104447385737)) (lf 125907840311491) (lf 1603340847750594596)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 17046683732) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 59930565173291)) (node (node (lf 1946378261) (lf 3457393) (lf 1946378261) (lf 1946378261)) (lf 12819161239) (lf 14698569923) (lf 62129856929839)) (node (node (lf 8338730055520019054755) (lf 17046741118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107741) (lf 14832853149) (lf 203416228479026))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 1892455)) (node (node (lf 810731505810817156) (lf 3227975) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849709) (lf 126459138850916) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 5839151175) (lf 140203907735783)) (node (node (lf 125905692565667) (lf 14362402902) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 14967038111) (lf 208915598770268)))) (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 12080021521) (lf 11745435815) (lf 11745435815)) (lf 1441185969377509408) (lf 122060556337312)) (node (node (lf 1302663) (lf 3326245) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 12482936890) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 88520954929301) (lf 3277149) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 139654889193596) (lf 1466515) (lf 1466515)) (lf 16040714443) (lf 110016382146554406048989228)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 8120868937) (lf 62129856946225))) (node (node (node (lf 303109) (lf 17249050865) (lf 303109) (lf 303109)) (node (lf 10920724715757726105608) (lf 16107044881) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8338874188302428700867) (lf 15369789635)) (node (node (lf 1812111379) (lf 3326251) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 3359083) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 16174948557) (lf 139104127590605)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 999920078253867210) (lf 141303419314385))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 126454038577176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026930679425286276) (lf 130307766132963)) (node (node (lf 29138736029715) (lf 3375425) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 13355929156955920744490)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 104465954029718) (lf 5704933445) (lf 69826572574799)) (node (node (lf 55528894275619) (lf 10201653272) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 16980353181) (lf 15168323762))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 1612349146650951718)) (node (node (lf 10256524826167014998022) (lf 3195211) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1080961229026328720) (lf 138553766936676) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 12617996332616565440534) (lf 140203907735727)) (node (node (lf 125906229469349) (lf 15301927012) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 140202699612375) (lf 1711436585126035516)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 140752254009504)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834789) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 2214846489) (lf 12080685108) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 1549285556453179416) (lf 13577312605488510795824))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 16912449553) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 15504007331)) (node (node (lf 5570256915) (lf 3162419) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 14362001492) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 9150666052579048063144)) (node (node (lf 102815008776339) (lf 3178861) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 990912328639266970) (lf 9445818464107210014896))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 130307900334283)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 3825639449) (lf 46734814781461) (lf 69826438324303)) (node (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 69825364418591) (lf 17181909224))) (node (node (node (lf 1679533) (lf 3277079) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 109963242962996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 131407277777095)) (node (node (lf 10671562903) (lf 3178833) (lf 10671562903) (lf 10671562903)) (node (lf 3959857203) (lf 136354877866086) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 68726792478821)) (node (node (lf 6375596059) (lf 3359103) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 122609976533143) (lf 140203773485263)) (node (node (lf 8412526037914533249156) (lf 15704580202) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325087) (lf 140202699579599) (lf 140754468700348)))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 14362484822) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 6778806339)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 828746454143238280) (lf 3457381) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608782356) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 10805829785) (lf 13422862408) (lf 10805829785) (lf 10805829785)) (lf 105015911276699) (lf 122610379350171) (lf 132507192107217))) (node (node (node (lf 188423) (lf 3260675) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 92369177608216) (lf 101716705222821) (lf 101716705222821)) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 15704342612) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 9150666052578913616040)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606359) (lf 5839151123) (lf 1957999)) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (lf 4094074925) (lf 68725718556701) (lf 9445818463007429755056))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 109962437656616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 1062977070778040484)) (node (node (lf 99516071190675) (lf 3457347) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703085) (lf 16107913328) (lf 7583703085) (lf 7583703085)) (lf 14832738507) (lf 131407411765419)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 51132995510293) (lf 132507192090855)) (node (node (lf 95119098552483) (lf 13422878792) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913244) (lf 17114587355) (lf 140754200363192))) (node (node (node (lf 647185) (lf 3244315) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 118208171532435) (lf 3391829) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 68726792478765)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 122060220711062) (lf 9372026984762366017742)) (node (node (lf 56627600613411) (lf 16644104312) (lf 56627600613411) (lf 56627600613411)) (lf 17114325167) (lf 17248805085) (lf 69826438225983))))) (node (node (node (node (node (lf 548869) (lf 1720444884026638398) (lf 548869) (lf 548869)) (node (lf 96218610196643) (lf 10200743953) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010416) (lf 17248788641)) (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 138550545711156) (lf 3288703013) (lf 3288703013)) (lf 5436416069) (lf 1071984270166769830)) (node (node (lf 2214797335) (lf 3342681) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 139654083887216) (lf 12148170899) (lf 12148170899)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 14966579355) (lf 1187845) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 8120885321) (lf 9372022478413690945710))) (node (node (node (lf 1089541) (lf 17249067249) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 15435874321) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235342531) (lf 7181459523)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 136904835899561)) (node (node (lf 1270031589472165906) (lf 3424615) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103915996995733) (lf 16174948559) (lf 132507057823917)) (node (node (lf 2885984291) (lf 1785861) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 122610245066907) (lf 132507057856721))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 101716705222793) (lf 117657945423896) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 1603336999258325028)) (node (node (lf 14161240211) (lf 3440955) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 14631485526) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 104465954128038) (lf 14698569875) (lf 69826572574823)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 139103053766861) (lf 1859795))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 1612349146651181126)) (node (node (lf 810733704834072708) (lf 3293511) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 128658162139236) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 1062978719843958954)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 6376054855) (lf 132507192058063)) (node (node (lf 125906229436579) (lf 1785863) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 17114587343) (lf 208915598770236)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 12080783412) (lf 127005338443943) (lf 127005338443943)) (lf 1441184869865881632) (lf 140752388325536)) (node (node (lf 1433735) (lf 3162407) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 128107132035271) (lf 128108608659657)) (node (node (lf 101715094462613) (lf 3342685) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 14966972615) (lf 110016824881924623630434348)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 5704851481) (lf 1657386792662171728))) (node (node (node (lf 565253) (lf 17249018097) (lf 565253) (lf 565253)) (node (lf 10920724719606218145800) (lf 16107315312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 15369789603)) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 16174948553) (lf 139104127590573)) (node (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 8191345281055680184474) (lf 141303419314353))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 128653061865496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026932878448541828) (lf 128108474425541)) (node (node (lf 46731190509587) (lf 3408193) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 104465551376534) (lf 5704933397) (lf 69826572574767)) (node (node (lf 29140078370853) (lf 11274616839) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 1135028616763637916) (lf 2039929))) (node (node (node (lf 1679493) (lf 3227925) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 87421443301523) (lf 3244363) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080961229026295952) (lf 139653278580836) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1695823) (lf 68727060930667)) (node (node (lf 4228128799) (lf 3441021) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 122609976631495) (lf 140203773485287)) (node (node (lf 125906229502117) (lf 15435874311) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 122610245099679) (lf 141304224653501)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 688145) (lf 15503515811) (lf 15503515811)) (lf 5570617411) (lf 1859683)) (node (node (lf 1695919) (lf 3326247) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 132506789404841)) (node (node (lf 101715631349897) (lf 3375461) (lf 101715631349897) (lf 101715631349897)) (lf 33538661834773) (lf 1712209) (lf 132507057873069)) (node (node (lf 2214830105) (lf 12482723845) (lf 2214830105) (lf 2214830105)) (lf 103916399648923) (lf 1549304248285069336) (lf 1657386792661942320))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 16912621692) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 15772442819)) (node (node (lf 82814444134824463330082835) (lf 3195187) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 1785940) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 8855486620552901755048)) (node (node (lf 120407194820755) (lf 3195245) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 5704933443) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 999919527894007962) (lf 8892402629997261095088))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 139648178307096) (lf 58827831877675) (lf 58827831877675)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 15302606948) (lf 3288719401) (lf 3288719401)) (lf 7315628109) (lf 130307900137643)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 8120639541) (lf 6241820741) (lf 69826438324271)) (node (node (lf 88253503491431971867082756) (lf 12482723847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 1576312102153994270) (lf 140754200363192))) (node (node (node (lf 918828892453732484) (lf 3490073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 12080283700) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 138553901154406) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 59930565189709)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 122060220809414) (lf 140203773485231)) (node (node (lf 8412526040113556504708) (lf 16107044871) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325179) (lf 140202699579551) (lf 139104060407996)))) (node (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1785873) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 6778806307)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 1044945627757707400) (lf 136905372803301)) (node (node (lf 828750302635278472) (lf 3506533) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363446580124630417428) (lf 12396576851988690042896) (lf 139104127639757)) (node (node (lf 10805813401) (lf 688133) (lf 10805813401) (lf 10805813401)) (lf 105015911211163) (lf 121510733439179) (lf 141303419363561))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 98966247473176) (lf 128104984289445) (lf 128104984289445)) (lf 97926681079912863791333380) (lf 59930162520101)) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 16107044948) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3375473) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308711) (lf 14698602707) (lf 62129856929895)) (node (node (lf 12013854883) (lf 16912449541) (lf 12013854883) (lf 12013854883)) (lf 4094074909) (lf 1567303803253391388) (lf 811091))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 11274977320) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 1044961022799544484)) (node (node (lf 99516339626131) (lf 3178821) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703081) (lf 16644784248) (lf 7583703081) (lf 7583703081)) (lf 15906480331) (lf 129207851638955)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 3825541145) (lf 12544200348022960848916) (lf 140203907735787)) (node (node (lf 99517145063587) (lf 688135) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429847708) (lf 14967070879) (lf 140754200363192))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 126455917625396) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 131407143297191)) (node (node (lf 14429642899) (lf 3424597) (lf 14429642899) (lf 14429642899)) (node (lf 11289668610479358230546) (lf 138554169589866) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 12819112095) (lf 3539327) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 999917328870719638) (lf 9372026984762366017710)) (node (node (lf 56628003282983) (lf 16912449543) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 17248805073) (lf 210015244632158))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 10201735192) (lf 11342766243) (lf 11342766243)) (lf 1441185969646010400) (lf 17248690337)) (node (node (lf 1433745) (lf 3227941) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 139650057355316) (lf 4094042157) (lf 4094042157)) (lf 5436416009) (lf 1071983720075411622)) (node (node (lf 2214797321) (lf 3178845) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 138555109113976) (lf 1532083) (lf 1532083)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 12819095703) (lf 1089553) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 5839069209) (lf 1974385))) (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 10920724719606218145828) (lf 15436226662) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14161633475) (lf 15504023779)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 128108474212521)) (node (node (lf 87421711769747) (lf 3457383) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447589) (lf 14027432137) (lf 139104396091597)) (node (node (lf 3422855203) (lf 1785989) (lf 3422855203) (lf 3422855203)) (lf 846779546229620890) (lf 122610245001371) (lf 141303419347121))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 14630977560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 918844288368394372) (lf 13134568224772871192612)) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 6241755211) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3539313) (lf 2214830101) (lf 2214830101)) (lf 104465954128022) (lf 981902380672499858) (lf 62129856897103)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 139103053766813) (lf 1859763))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 1612349146651181094)) (node (node (lf 810733705035423876) (lf 3342663) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 15906480325) (lf 1071985919098699946)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622745) (lf 5839052823) (lf 132507192058031)) (node (node (lf 99517413531813) (lf 1785991) (lf 99517413531813) (lf 99517413531813)) (lf 8523341883) (lf 17114587295) (lf 208915598639164)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 12482723857) (lf 15503532199) (lf 15503532199)) (lf 4765294659) (lf 1153043565163184288)) (node (node (lf 1695879) (lf 3211559) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 14631256122) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 128108608659625)) (node (node (lf 88520954929289) (lf 3277151) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 16040714439) (lf 132507057873125)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 8120868889) (lf 1657386792662171696))) (node (node (node (lf 1122437) (lf 1157564759124410608) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218129416) (lf 16643981329) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530236715075) (lf 15772475619)) (node (node (lf 5570207763) (lf 3211569) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 120407060603027) (lf 3441003) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 8855378520966094717072) (lf 9298240007368016167116)) (node (node (lf 3422904355) (lf 15436128358) (lf 3422904355) (lf 3422904355)) (lf 8389107771) (lf 999920078253867162) (lf 132506789224625))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026932878649892996) (lf 128108474425509)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 51132995625029) (lf 69826438324327)) (node (node (lf 55528357437477) (lf 11275395112) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 1826911) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 139649252048936) (lf 129205167022243) (lf 129205167022243)) (lf 127008023044291) (lf 128108608643271)) (node (node (lf 10268893331) (lf 3293515) (lf 10268893331) (lf 10268893331)) (node (lf 1080961228892078224) (lf 128658296356966) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5436465227) (lf 62129722712141)) (node (node (lf 6375612447) (lf 3473789) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 122609976631447) (lf 131407411994831)) (node (node (lf 6641602578041397330052) (lf 15436144742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 140202699612367) (lf 140754468831452)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1187924) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 6913040483)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 1044949476249747652) (lf 136904835915977)) (node (node (lf 720660063086346376) (lf 3391845) (lf 720660063086346376) (lf 720660063086346376)) (lf 29140480991253) (lf 62127843434573) (lf 139104127639781)) (node (node (lf 10625473221738958618640) (lf 12483338298) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 122610379350227) (lf 1657386792527724592))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 55531042054213) (lf 15772442787)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 15301640276) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 9150634525732254580904)) (node (node (lf 120409073901723) (lf 3309933) (lf 120409073901723) (lf 120409073901723)) (lf 12819308723) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 16107217008) (lf 12013838499) (lf 12013838499)) (lf 68723570860077) (lf 1810525) (lf 9445818464107209818288))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 98967321215016) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 83418980732527781374738436) (lf 3391811) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703087) (lf 15436824678) (lf 7583703087) (lf 7583703087)) (lf 14027432139) (lf 131407411962059)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 6241820693) (lf 69826438291535)) (node (node (lf 88255274378863047984037892) (lf 12483354682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 851282596235411612) (lf 14967070935) (lf 17181909176))) (node (node (node (lf 253969) (lf 3162395) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 117659824472116) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 14429659287) (lf 3244369) (lf 14429659287) (lf 14429659287)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (lf 5302214727) (lf 59930565189677)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 122060220809366) (lf 140203773452495)) (node (node (lf 8412526040113757855876) (lf 16107233392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 9371950412022486253726) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 17249067261) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 1786001) (lf 31338833174565) (lf 31338833174565)) (lf 15235326147) (lf 7181492323)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 13422461000) (lf 12684992677) (lf 12684992677)) (lf 1044949476249747592) (lf 132506789388489)) (node (node (lf 828750302635262088) (lf 3539301) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464594523139899412) (lf 14027448525) (lf 139104127639725)) (node (node (lf 725166411895472272) (lf 1089620) (lf 725166411895472272) (lf 725166411895472272)) (lf 102816351084699) (lf 121510733439131) (lf 132507192074449))) (node (node (node (lf 581639) (lf 3293443) (lf 581639) (lf 581639)) (node (lf 101716168319113) (lf 102264782405656) (lf 101716168319113) (lf 101716168319113)) (lf 112713432342723) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 16643981396) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 1286173) (lf 3408241) (lf 1286173) (lf 1286173)) (lf 12819308695) (lf 14430134467) (lf 69826572574827)) (node (node (lf 15235080355) (lf 16912523388) (lf 15235080355) (lf 15235080355)) (lf 8389107765) (lf 14832853197) (lf 811059))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 1062975421309026468)) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 16913219708) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 8120639529) (lf 1761367) (lf 132507192090831)) (node (node (lf 125905424130211) (lf 1106004) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022027194524) (lf 14967038159) (lf 2072701))) (node (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 128654940913716) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 1071984270166999238)) (node (node (lf 14429708439) (lf 3490133) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 139653681234026) (lf 1482931) (lf 1482931)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 14966595743) (lf 1105925) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 5839167561) (lf 8855513644349823500462)) (node (node (lf 56628003266595) (lf 16912539772) (lf 56628003266595) (lf 56628003266595)) (lf 1144019321196232862) (lf 14966988961) (lf 210015244632126))))) (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 11274616849) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 140752388325584)) (node (node (lf 1695889) (lf 3309861) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 84626873552489231146975240) (lf 3195229) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466531) (lf 139654620758136) (lf 1466531) (lf 1466531)) (lf 14966972619) (lf 68726792429613)) (node (node (lf 14966579351) (lf 1187973) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 8120885273) (lf 62129856946257))) (node (node (node (lf 172037) (lf 17249050873) (lf 172037) (lf 172037)) (node (lf 10920688686960707141640) (lf 15704342545) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235375299) (lf 15772459235)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 1486246156383649867) (lf 136905372803273)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 120410684874907) (lf 132507057660081))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412634141899923931268) (lf 1603340847750348836)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 7315497035) (lf 13355938164705535279146)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 101167016493206) (lf 6241820755) (lf 62129856897071)) (node (node (lf 55528088969251) (lf 10200743943) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 16980353229) (lf 1728691))) (node (node (node (lf 1286277) (lf 3424531) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 1612345298024710182)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 136354743648356) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906611405) (lf 1941613)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 52232641470535) (lf 140203907735759)) (node (node (lf 125905692598437) (lf 15301640199) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 122610245099727) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 13422362641) (lf 11745419427) (lf 11745419427)) (lf 5033730115) (lf 140752388227232)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 125356808634426) (lf 11879686315) (lf 11879686315)) (lf 128106595147913) (lf 136905372803303)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 16040845519) (lf 139104396091627)) (node (node (lf 2214846493) (lf 12080021509) (lf 2214846493) (lf 2214846493)) (lf 105016045559963) (lf 8120770585) (lf 13577312605488510795824))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 16644186232) (lf 97318121824421) (lf 97318121824421)) (lf 55530505150531) (lf 15504007363)) (node (node (lf 3422740499) (lf 3244337) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 9150666052579048063176)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 1728595) (lf 9298240007368016167084)) (node (node (lf 6644129827) (lf 15704342533) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 999920078253801626) (lf 9445818464107210014928))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 130307766132933)) (node (node (lf 29139004497941) (lf 3473729) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 131407546245291)) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (lf 3825639465) (lf 51132995624981) (lf 61030076833839)) (node (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 69825364418639) (lf 141303956185273))) (node (node (node (lf 1679517) (lf 3162391) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023109831) (lf 128108608643239)) (node (node (lf 118207768879251) (lf 3342667) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (lf 5436465223) (lf 62129722712109)) (node (node (lf 4228112411) (lf 3539325) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 118211661586583) (lf 131407411994799)) (node (node (lf 8412490009117514285188) (lf 15704342535) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325103) (lf 140202699612319) (lf 140754468831420)))) (node (node (node (node (lf 1335431) (lf 140203706269886) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 14362001425) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 7181475939)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 936859236700815496) (lf 136904835915945)) (node (node (lf 828750302635278484) (lf 3424613) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608782372) (lf 62127843434569) (lf 130307900350669)) (node (node (lf 10805829789) (lf 13422362629) (lf 10805829789) (lf 10805829789)) (lf 105015911276715) (lf 122610379350219) (lf 132507192107241))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 17046839422) (lf 128104447402121) (lf 128104447402121)) (lf 55531042086981) (lf 8634112179769926238370)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 15435874388) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 9150666052579047833768)) (node (node (lf 120409073868947) (lf 3342701) (lf 120409073868947) (lf 120409073868947)) (lf 12416606375) (lf 5839151171) (lf 9298240007367613317292)) (node (node (lf 15235063971) (lf 16643981317) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 68725718556749) (lf 9445818464106941382832))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 102265856147496) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 1062977070778040516)) (node (node (lf 86321931657363) (lf 3424579) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 15705260138) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 131407411962027)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 5704818709) (lf 69826438291503)) (node (node (lf 88255274414894044026257412) (lf 13422362631) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1135011022429913260) (lf 14967070927) (lf 16712007864))) (node (node (node (lf 385041) (lf 3195163) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 14631206964) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466157489772093574) (lf 131407143526599)) (node (node (lf 10671546515) (lf 3342673) (lf 10671546515) (lf 10671546515)) (node (lf 3959840803) (lf 131957099724906) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 68726792478797)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 118211594469526) (lf 140203773452463)) (node (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 14967087313) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 141304358969585) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 15301640209) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 6913024067)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (lf 1044949476249731208) (lf 132506789388457)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 14027448521) (lf 139104396091621)) (node (node (lf 1335331) (lf 14362001413) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 121510733373595) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 3326211) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 1603340847750594628)) (node (node (lf 14161207443) (lf 3359035) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 16912449620) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 61030211084331)) (node (node (lf 2214830107) (lf 3441009) (lf 2214830107) (lf 2214830107)) (lf 12819259543) (lf 14430134419) (lf 62129856929871)) (node (node (lf 15235113123) (lf 17046683653) (lf 15235113123) (lf 15235113123)) (lf 8389107757) (lf 16980353243) (lf 679987))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 14631108648) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 702645114753925252) (lf 3211591) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 97318524526761) (lf 17047437438) (lf 97318524526761) (lf 97318524526761)) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 8120639513) (lf 6376054867) (lf 132507192090799)) (node (node (lf 99517413499043) (lf 14362001415) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 17114587351) (lf 68726792364093))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 131953475846196) (lf 4094009387) (lf 4094009387)) (lf 4899528773) (lf 1071984270166999206)) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (lf 14027448519) (lf 62129722662957)) (node (node (lf 10671579287) (lf 1089543) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 8120885333) (lf 9372026984762365821102)) (node (node (lf 10846892702916925472774) (lf 17046683655) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4228325425) (lf 17248805025) (lf 210015244501054))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25644914ccd839e0c5c5d38b7e9997031c2ad4cc981ea046a663c063130e03d407d80de998b006c00e863696cb27144c3862f16c932d617e8cb38c4a1f22032ca15143232cc50a809f196a0284032811b140a160450c4cbf87521f92032ccb514322854050809f00c6261c2fc8cbf0b02281408a80e3003a1f4450a8a19014a027c04389c500ca261c662844b0afa284434a8479092d33163508cc38afa2842660c1cf063d32fe1b98cb8997b0b6c1154cbb885632de2278496996b285450c8cb3142a17e465a8a19196e32e62c08a04996f028404f8063130e03b41b680e3023932d650c8bf1196715fc5174cb1818604ea657c2db0f1932b639e87fa99570dac1a34ca986e21f4a653cb4f0c81329610986849947084c3404ca18b7e1fc264fc6170c81327625e85b291a3206c3f6484b9096234264dc74d0cc5326610d878c96272c4c48b4c9786ce0bf41954c958e9a1992649c537105d32462e685a8991f1b9c646c8290fd9322e37387f29913185c37984370c7d321e37887e29683185c59cc6e90c7d20ce4b18832906b20d42188b4091532ce404048419152129442088ee990b1b2c36284c70949320e3788b1e962b0d4c17883ab062d213e427806092af2c544ab4c81886a18fa418c3df073d20be418882e98ff175450e4c7d877a1f9263dc0d1063131e631f8c77962a245a63acba70c8120061f2880091cf258447343d98832135c22543d787b201b41eb4c73841a0932638c53b0b9531be3b282110cfd22de23788b698db138c2224c6b8a7a11b433e857b0eca1d8c07e809498d3138c2254c67814202943074c658c4a196a59fc5c5167d318e232867c98c3256c3e64c5f85c61eda62ec7b905821eba62dc57f13353166102834698af1f1c1a24c558bba118c2bc48b78ec619f2421c8b71086314e4aa87cc98a3084c1a34c4f8bfe046a626c9af0de2269a625c29d00e531263a18c28909b244c3a1884d12e22012623c34d0fa9311662087e098870d343eb4c41974225925d6c743175930fe3ad8b66987b2e9c18f48ff92b223fa61dc3730fa930e61b987d6986f0b6c1164c359706244a619c1f70cd130c6289860c985f07a434f8658985b14742744c2b8c3a30a622a8662984f189c3e44bed89e22fb2432c0811082219241dc861107624342e94c2587660e12611c7c50dbd308609b85b297cf14ec5f34c1f9356303c4d34c1d882e11ca60dc3670fad30661e587f2982f04dc1d34c158e4201ca44ec84b1139304e3aa87fa9133256444c4c119742244a607c02b00522e62488c7251221303658988b898170c141d04c098e86301e30a8662980b18543334c038c2a1d0c3324c01841a19fa5ffc915112d2ff628687b697f71dd44074bf988ce19f25fbc2c901292fd634787d097e7113c3314bf186ce1f525f7cbeb11952fb627987fa97d725a445b4be997b21fea5f3c5d50ae924564b4891492231c9c0394873922221ca5f2c7cd0e862e925f1c7430ff92f862ef881297bf1a9c3e84bdd88ce15e2335c74d0cd52116422895697b72f643ff487592c221d25ecc971109a254c3e64bd7908a255c3e64bd58d5a2ea25e9c7ff09f61ff25e8c2ff074121de4b18876979f1bec5be4bcd8e921fea44dc3cb0741211e44d8403108e233a5e5c5230f692f2617e836706892f1e1d687e4978b211c44d4bc38f8222d44b9894697831cac0394bbf88da15ea5dec955177725a44b34b5b96b625c25dcc5e10ae92ede4218920976b177c2ba4b97972e226a5d9c5eb0af52ec639c867e975f12e42d948bd909622f25d6c84d12e21ff247ec2fd06c60d1a424c84911f92eae41387d491f325a447c4ba986e21f5a5d3c91911752e963fe8ba392a62e864b98970973f2e0c4a94b9d92ae256449f4b9b8bd215ea5ccc6150c852e5e4a1895a911f25444474983870622fe42688be92fb260c4be83f107de02525cac029004e0c6a42ec081171e21725c9c6890fa12e4638a87ee971f20d443b8122971b119c34048e192a223825a6cb4d116d2e2e17e8367068d2e263478b8790561f42452c87b127222925c2c2f107660c5a5c1c973123d2e06271807296ff10d43214b7d8c2a19025bdc8210fa92d6626c8b5896f30a9c12c4b77881e130c252843b11ce258446d4b758cb61964272872300e52dce32d865909ca11125b4c50d16d12dc613686e496df185c37486c496db185c37886c296d72594494c97312512da6166809496cf207c4074b658c6200825b1c6170d952d8626d829500e52d7e13383a696bb247c5adc97311292d6626d87ec96af1f1c1c985ac96ab18c43e44b538c561f225a8c7671036203a5a7c915169b25a44aa49259286249258ccb1900192d2e35687d09693070c32e4b47826e16b248cc84712312d1627386dc968718b43e44b4190660032596c00d03a22cb259fc5c300e52cf61e78b2696771b7c37282a109b601ca59cc85d10a3018441a8850966f1cec332482f905e003259ac63309721b8a599c6330c6a0082598c0d3165f0034596c061105e25844274b2b801a23c44b0882e9653216c4b088f0964f1c7438d8072964b12dc2f685a896471f145854b218df62c7e1de87e2963b119c2b94b1b88ba12cc2144b19810220cc4b1885c962f21740404b158fc22c4e422896a9623107420c86dc961f081c3404b0d81ea15da585c20d0d01) (q (ReplayFast.packedGroup 6 0xbee45982fa90b322c417d40b390ce02ca040c86301012156430808080c32164030485390a6018241fc85500c1003641f800c907b20f400648399072003241bc83700192dc631a8b70986b185461a4c6b803231aa6b2c0451ac9030e06080c2993b150c64e4d078a86341a6acc6151ab137d639d8c2a8cd7187433547d986ea1f626b1c0451ac535ae3458d6a9ae30c1c6b8489b85fe226a637c63118dd0b7604d82dc832b02640ca40d5804e03520ebc02903ad074e01481d283ab00a40ea40e9807203a20ffc03b03fd080601d820088b700f422d443b805610ea5bbc02b16ed10e601584388a37027428d4da18d421f5a636c2911b41028e0518df4983b011460e4c69806631b25bcc03318d111e6022847888e301142384475808a11d223bc04508ed11ce0228472889300cc2244051807e0142296c0a50a59038601780e081bf00bc06f40e3805e038a173c0a305cd0bae05182ea85db028c176419d81420672026c03f0099013e01f804e84f709ec5bc4b69808a2da207fc04101fd1116019844481cb00bc07242e981460ba20fac03103e9085e0218216889700cc22544478066111a226c033089907ce01881f283df00c40f741f1806207c20f6c03103d9368e0178da29a73135c69c43d980660f626fac28f05d137ce1828d729be301c41ee4def896e16a26f6c4b70dc537ae23786849bd325c43fe4de7896e1b726f2c50f0a021eda6f1c7b10a061ee223ec47d0f1537866da8a9c9bbf12dc316876d0db9377634b87d69bb7012c24e4dd9896e14426ebc4631bab14ec2b9492f928624ba6e9c46709293746025811c9b9f1b3c32c4dcd862e22e64ac88b89b972554495c9691255372612e82ce9b8f110c32f4dc583060e826e1c7110e2601ca6e0cb270fdd36fe132839e90b7216c0404dbd852a09c26ddc4e30cb936e60a68318907720ec0404db783660e7a42bc061121e215a6dac583156136ce3e383a09b631b9c32e4daf8dd61f8a6d6c3a91aed36ae6208d089b531a8c3eb4da78c2a2ad2419c8330019308e611839e91bb258c46e4da58dd22ae26d1c0b702a6038a6d0c1b303e5367e227849c9b3b06ec0dc839e9b3725c43c64d9983ee091a6cbc04b093d259e1d4896912ce1f8a6cac76b102d364e3a687fa96532ca40404d9184da0e7a6c7c2ff073d363621f86569b171bac55c4d8988be15ca6c2c6410f1a19940e18d849b0f17a440b4d8585a207dc1224d838a761f226bec44f1af936062c18a9c9aff2ac42c38a409afb144c24b4d7b8d461f4a6bcc6fb0fc533d637d8d76923f33d448f47d98d5a1f626bbc78d0fc62eec49e4d758886195a66ec3a7073e055459d4c158dce1e52397c72318291cb639680710e5d030e0618cdc9ae708341a14d7184260d2a6b7c06f00da1cc26b6c5a9054205545ac80729ad7189423286809ad317443ff4ca38c62328a5b2c7bd16ca1ff26b3c2db07ca100a658c3050f920e7c1d283f11961359623884ff0a1a1eca6b1c3f116d135865a683169abf171c2e480729abb01bc03883d49ab706241fe4d598f9a2e7c3334d57865e0cac0af80de9aab0eb45494b7396e6354e019865a929325243e04d5183ba19626a7c1850ae92fde0218bf69a9b1a6c3e84d4b93ca02526a4c69b0cbd351e1fd88129a8b0fcc4084d43839e34ec66d4d41830a15ea69fc5ad0b5e109425e4d3d8c2a185c5764bb788aa1f045db866290b7258442d4d3b974e0c5a69cc419097930d63318c350c7d21c604080e910c224e44384d3785e20c5a69ac3f30695245e50e85bf122d34ce37887e09a5b0b6c3ca4d178c2a340a48bca3300ca02940508a150c1e248c68b8a250aba029404f89c5010e16d4410882b146e28ac6968a111a66288430a86fb1a5e1f84227896b092e256421589170c7d34ce350849f093a10fc23c4d2d8afa248a68bcd17124628543eb858106da281247dc95911f534ae1ce87c89a2f248c34a8a110afa2852673c76b101d331e4ac8916924728742df892296cb34ac4bc4b3385b61022491ca191a5a28bc50e853b00ca16d46338a150aea15cc673882b104203ec6638a05145628dc2278a33130e27144918a0b06ce0bf419787d70f922d9459984230c9a06dc31b4923877a03441a88c7d12d6256445c892306320bbc68b87c89a631a6c3eb4d2f8df6302467c87e09a5b286450e853b00ca15d407a8a050b1a2852695c9250cc5327600e80bd193934a636d83a69a0b1c546824d27861204e2692c2fd0f91348e30a86fb1901348618287c89a3f1ce436f4d178c262d9468b8a249a3b302466887fe9a3733443fd4d19840e19fa68bc7430cc53456344867e9283250c4a04d1386061f22688c3e50ff9343e22a8c069a1b1ba464f45458036007c2a2485f90be0202685c6870cad342637587e09a0f007409b8c9c96d72dac3624d058f8e12e459a839d0b65340e37d863e9a031b9c32c4cff87661f9267ec3530f9933ee35487d092af1f3437d895699f32e0c4b24cf78ff61e2c4b8c97119eb25cc49d4cf38f021b72678cc410fc933be62087fa99db255c3e64ceb8fca33a65eb896a99cf028404f8ce581ea0db408d4ce3860e1f22670c73b0c3a198a66fc305073d337666287c899b7073c5be4cd98d121e0266bc6e70c7d335623386950939334e068831a80cb31fc0324bb7976e2522668c977199f) (ReplayFast.packedGroup 6 0x2be430b8ae69e431464376878a9e3f0c1c78ec6350f913c6e1838b529e33060c2d84f1790aa220278ac2150d093c4e10783429b730bc46dc4f118d162fe262bc0f518ae39b242ec2f106320e141c180cd02e22172787c7150fe536e61d88db89e1b134c4284f0b962e3c26450825a9e0f1c5432e4f0592b624943344f03876a1f8c14083829e031c1c4c04a0b9416005400c801712913bfe71e8a449dfb31043ff4efb956e3be63a18aba9dbf05bc76f4ef785e20ecc67f87e309a6260c77a8143029a0e1418c88b911853bd62dd883f12113bce0a6884390860c62778c01712653bbe00b895093070bc44c14e3b9c760352776c6270cb93bae3a68af09dd31b0412d4ee78f9a28b2772c0f502313b8e69b83af1dc307145974edf85e20ebc18c883f015221ec0914ed785e20ecc76e8bd312ee25d445c8bbb11823a641d78cff070a16dc76b8875109d3b7617883b310aa216c43d8edd19fe1f8c2db85b9109e260e1d78281130622d276ec2f112d6259445c88bf1dae0e1276dc0d306393b6629d8e6c9daf0bc474c83191dab03340914ed3924a219a768c61519993b3e53f874314f53b3653e873d14fd3b2e3f887ef0e562cfa764c61b0c3220ca763c5330a6a20ca762c6270cb13b0e3128e4708da2dca760c1b904dd3afe2988ad09d7b0c1c184894e9d7303d475c4ebb8a763adc109857b0bce3a5a75cc4670aed3ade109846f1d2d3ad604b809b04593ace08f85ac9d630ab415b82249d5f047c1c24ead908a230a755ce9f04b53aa631686de9d4f10d432348a58246229412d4ea595ca1cf45714ea38c2e2b22750c1f719293a7e299862311653a7631a82630dbd3a6e29888b29d330bc41d880d306313a5e00c801500853a56024822a9d271b1426386ca9ccf196c32b81b11ccd3a4605481229d1718943868e8a9d1f189c38c865c9d1b1894745c6870cb13a2630b86f30d893a1e0e788431a6d3a160e7864690bb0acc42e4d6d8fe21fb46b685ac9d07141c69c4e818eb219f273fc8c512f539f61ab83af85e20eba2a8c31b0f7615443214e7b889e302273cc1b30cb939de3448c649ceb14cc29a882e9ce70f94738c35d17b539be51189eb115139b607a85749cd707ec0fc8b189cd3196c32b8e67853e07b2732ca691ca62bfa731c2db0805398607a8344875f0ebc72fc1cb062d3976116822b0342080272dc2db0f253966473884e9caf212c4bd4e558d421f42729c2db069e100a728c6890d422a92727c12301aa21ac43c4e4d8c3a1d34725c8d312ea1fea724c50d08e1391e31286890cf9391631286569c870fb41f588a89c831f141a24e3f86ae1f3271ec36d0fa938ee43588529c731a543e84d4b943a352a71bc2f111a538d618382169c67234c4ba4e31906e23aa717c35d06a629524e6c3ab139938b612f86e09c5717c42f980189c531404285849c9c4f385c21185769c4b09b466e4e23858e0b2c0e04e2184221a1270fc26d1b861b7a70ecdc30db9386e04985070dca26f41374e198d2219f270bc045008215da70ac50b08f1325630e8c949c17382c709cafd0de22baa708cafd16062bd4707c73b0d8538360c181389c172bf47028aea9c1334f4703c6f10c7d381630b863e98d731ac57b86f115c9354e0188d529c0700c4017832e9c0318d418087c89bff1e6c3d086dc9bfb18cc3e44dfb830e03fa6fcc62f0cf937de18087c9036e0caa636c32d06660c040f74051813e0142635c6eb0df62b8a500c0fb068927f667f87e10df629e24fcc3b30df6277460687e293eb0104021834893e301bc09c49ed806200bc19949e9808a010c34247378dba26f439b49e58dbe278632e89878366261a4eec1cf170927661b68a4693ab0cbc196829d03dd274634a87d6939b0bc41a789c9839e0c5a4e2c3070612252a4e1c4b9085126f636e82950dc9261e14881ec930307345be49738c5e31aa010c9b50041258e4d0896292c326744b04959937a25624a8c9b912a1253e4e0894e929b26c44a6494b9332252a4a4c9911291251e4c48946928726b44a14939935224e2499c98d1265243e4ca890e920f26944834095930e0252476c98711d9231e4c288c6807f00b401f403592fe00d24b4c03118d9028e15d80a280a300b4028404d805a0132027c02d009d02564c080948033006404a4017802e025200ac015012900864fa802092c72784010496193ba00824acc9fd004125464fc8020929f2804010494d93e200824a5c9d9004125264e88020928f2724010494393da008249cc9e9004124ce4e68020921f2754010490793ca0082476c9c50041231e4e180208117022c010408981120082022c0450041010e0218020807f00fc0104035806a0082046c08d00410106020802080c3231c030400d918e0032444c8c71111224e46388928103243c040483d921e20f2474c90f11d9238e48788e290ab24e442a483f927220fa41cc939107120de4a88836910b2544442486b92a221aa17dc96305f523664b1893291af258c48348d592c623a2450c963114121664b08858913f258444f488b92c2222a437c96110dd22ce4ac88b290c3256443040b392b202ca469c9691291218e4b48862918325a446048b192e622c2462c8d3118910564a184148f83253c3e048b392961f02458c9470f81219e4a687c0882b236420a486391aa1052430c8d70829))) (q (q (ReplayFast.packedGroup 6 0x272c50383b305e2296c7548a691dba1ffc7c787fd17a61ce439e874314ca298c774896b12ca22e445f8383070a05c476a4ee98c5a0ecc3f186e70df6298436f86891e553b764c58a0707660bc44bb897511722eec4608cff0fc63da41c183850b6e16e437386fb0dd6094452f883f10ae29847748a649d53296c4e58a0707660bc47548edd12d6259445c88bf17420e0c1c28f8f0ffa2f4c0b8873d1dab2c5c43b88a104fa0c741d88ed49dbb17344e5898b140e0ecc1788cff1ed216dc2dc8a5f10a23b7445c8fad06b228e476c857f14b93b764618977070a3e3c5e98171162d3aae5a683189d53296c3ff8977108a297c3e683591d3f28e42bf898284fb068c13e825a9a033e6452e49f99f2625b24c1ca5d1193175476c43af834e0752002cbad11923aa41d783e5069e27e44c18e9f1a02001445a8eaa800b33fc2dc8f690b6e215c45383b30fc61bac17888bf17423b741c18f8f000a096a755ce9f1f5e33fa74fcd0113f23a7a680c2f11f562e524fcc9f90766287c7558a230d123dec46688cb0c4a22e45dd8b850fc6070c6804eab8e8637a47a44e9f9dee260e7be896e875f3aa41f28a29136627cc55d834f07660bc44c1896b12ca22e445f8ba1170a0c641d78383070a1ff45e981c5019a05c4159885f010220dc4538eaa93070ecc1788cff0fc616dc2dc898310ae214449a8e9f0e12277445a88bf17420e0c1c287fd17a63dbe0b882b3162d3a7e17886bf11723a7c18c80cd1dc51afe46189770d7d3aa67b78ea89daf1bec3ca4ea987660bc44f989b314520f943ff897712ea2eec4608cff0fc63c0c1c2834f0286134c42b893510a622e41d982f113ba2e1418c8709038a02a441b8e9f1de923265d688c91eed39962e78acc91930d3c1f28ed71d5228b44fb89b71192259476e8abc91933b5c7548a2d13ee26dc77b8edd1192399276ec3b305e222fc5d083851f1e2f4c76e4f4b91e215f428d4edf8df61e2a754c3b305e20d5c3e6895512b6254c5dd8beb118225045d08cff0fc63da47a583171f1e36e437387010dd6071476f83830ffa1d0c7544edf9b720bc41d98f4b0ff23d2476f46bf87061afc3fe4ed795fe0d5c51489b313e60ecc17883e51f6222d445e88bf174225bc1c183850ffa0acc0b88ed71ded3ec657f83b30b9a0bc455d8f4f149a15fc5658e6d0a762b627d7c2f107663eb62aa83189e1715fc5654ead93ee15fc4ed4c47918a25ba5d6cead175a29ac62385cd104e0de47d28a5e98f70d4463d4c47904e311c1d583e505e21ffc4bb88b9104e0c6452d80d11c7a28e2784c53114b52eb675682f11e162eb44fd8a3116020f941d5834f1e113ea61d5834f1ef62fbc7a74bad9f52209c2e683791f4a311c5d68fab97d6232c7bd4bad904e3dc41f28f73172623245d68ad49f53209c2e683791f4a2b627d3c61f11a53e962df860b0fda1fc40ad8fa385420f527d0c489082e111a7bcc5bf13493c2e7568f0b1ede2c02785cf0b1edf0d3c7bc4f0b904e0bc41f283ab069e1ffc4bb88b9063238f452680d1157534360e78d0c99a70d546694ead85e23dbc5358a07139629a45338e2f07ca0eac5ec87ff1f1e1ff45e987390e7a1d0c5328a630c5a3c2c53087150dbe09441c18ead0f993c2e1d582f10f9a25545f588c1162a0e0c1c281c903a205c47854f9f91e2146a7cec5e10bba3a5a7cdcb41182232b27ccc57f14b53dbe1a782f11edd3c267848f729f2f0df43fe4f959232219a7c9c9410f153d2604e8f489f2316245594f8f87d63e363a587fc97831ca45e04f8b886a2d027c4ceb5039e287a7c3c57f15393e16555857d15793e0e3138715006200cc32e4c678afe3602032cc670142029403286109f0318744694f7f8afe2aea76dc51b00c223da1d8c2f107623b6a7bac4370dfa3a12788c6251e213dbe7bb8f6f1efe27dc51683e51ee93dfe3e6895f1efb212c7bdc3e51ee53dde1a78f771ef30f947b98e570ffd3dde7398afe9eeb39941d58f09919a232c46488b911822e841d78d37070a3c241c14f738756398a7b8c9cd15a53dbe1788aff13e628a41ab83e507563dbc3e6895512a6257c5f588c11742212c18c838507062f4c3fe8405028a05c41598f169edf2bfc1ab83ab05e21f344aa8beb1e9e2aea732c3ab1cc93db671787cc9ed71a3c3eb4f13860e3c4a7b4c3b51ecf1c0c3f14c9998061bec64c8b7c9ecb0a2c3f14f63876a1f8a7b0c6890cb13d7e2278c329ebb18840fc86649eb7106426b844687c30f841f18b189b77189c6dd86270cba19643cd869d162211127acc6250d6d3d5e30a8af49e2f3c5c0ca4edd82e23b72774c87b114e189c59a86e309623d440e1831d019a153c09188b300f606be0d78ee89eab22e418c4f5382863bd276fc857114e0ecc1788ede9e132f4c3fe81c502e20acc58b873d1e113d4632c865d0d421112606cc0d19fd3d3e1aa8c7a9e8b303418c4edf970a3b7c7a24f4d85ae1c0c3c64f4b804e00a418e4f4981361e4a7a3c8ff0ad13aa612887390e96096c4538857144e3aa45114f458712071412d4f438d121f5a7a0c36d0fad3cfe34a8bf89e7b3a6442e4f3b87ca394e1d58e529e730f943ff4f378c262fca79ace0d0b613cce28284bc9e333c642d44f318e1a195a797c65d1e5b261c3714f2b930e1962794c5431e4f0c243e44f258d0e189438f86589e47) (ReplayFast.packedGroup 6 0x1f1479ec0330062400219ac0130022003c19a8f3d1052256279ec0130022003c4b090392066257c4258953174225544608bbb206e3cf44e080130022003c1778d53130a25fc01183e5075a34445e38f0317a60e141c18405029216dc4288f6ea07340cc4a98ba11e7a27040098011001e1ffc1f28d52a06f004c008800f064225441a9900ca04b09ac36f4f3d90460cd619a8f3d1382203c0098011001e17644834f3da04a004c008800f2066254c5d0895511822fac1a6898512fe0bf41828949132a0eac1f28d11133a1ffc5e98f3ca06b2f4c41d5033a04a0d34805c0130022003c19087cd12a10cd6812834d00260044007832112a21f340098011001e0cd44e0873912a62e846888d52866b40943b48767012a402c19a8812a0632354252502f893e40b64ce8589133140960098011001e40944b0502b8a56127a814c1cf194f329c3e650278bc62d42812c0130022003c19089510b1a26242bf90239392258a810c7ff17a6217280fc855121a15fc2e9501d8ed21d9c04a500b80260044007900a866f220c0e94321a01a004c008800f066e25644138320a037186430d882e9dcb01a401680310496093c15e82e8943b073c50e43218fa2267419089990b1638f44c44ed192821e326a9c305121d26861ba87d48643003c0088013066e256435086ad0d2a1f544d489331286073c4d0891d19b61b9c19087ee93db0b6c11249a1869a267417788bd1aa60c6a19bc2ef0026004400783371dca26844a586a10d5a1a5435389a91266250c01086fb077a350a4d0c337134226a44f68d3b8026004400788211056270401084330df62c7c4d6896b0d2e3f3449949ed8faa0ef44ce89a1135210d4772833705de004c008800f1da2008437d89ed0d2e24cc0e78d3b1d0927b64d0847b066e27b435949a1866e26843e28013002201ac00780311ea21a24351869b0dce250c499802120361f540098011001e24cc1de82db202a270419a8be0a03720844e09019877a405e16d90158e8635da772c34d13420d444c489c9805e00b47724337988600cc0168337093e1f444e487d69aa703441b68988939326843e383390bf615d219bc999139222ec48c8337131a1f5c4f6c99d0026004400783750b16251a19bc7c51aa626a44ce8999086a004c008800f039e3a145cc86fb0de226b44da894d0eb219fc19b87d693931f146a989a9133a0bbc0098011001e27b406889890fae0dd449983bd139127b617783bd063126860098011001e26844ce89ed202940460c6860893db0db4008800f002627b44a4901112b21f545bd87d7105627040108305132a405c5d649eda02240644f68988a03326742c089a0a02f1a8c34b89a90866250a808c82720221f5280ac581128d404e0e782db1f8223342015011904e3de43f88321864201a4033830507a9403e2df8906a01b0bf44c8500b8bde241a804c67f0d0a401e34a8470a00b1bec0104ed180260044007868f0d521a9c4a189331da226624f6c06900ce0bfc1b983db13d9400e21b8431165d400637386fb0cba26a27ffc8b112c93ff60e88c9e9ff71c6438b80729ff301bc03687349fef1a9c24f4ff5884213fc23c4ff388ae116458c4ff187a20f4c0394b818fde1fb41e883d31701312e3f787ed0cb2058c6254fdf853a3f7a7f7c12f0b613fb62c28a529fd716045294fe992d61f8a7f3c52b09393f9620b84789fc714ac3084fe192d6331c31f4fdf82aa0f727eec1cf14d93f6e1d08293074d3f663c58fd7973a1f327eac1770c113f4e15781a904b13f465e883a5058a36f27e7c1e90cb13f361de834f039e3f027e5c6170e7a18fc7e4ccaf1f8f245449e4fc58782064c2054fc38fc61f841e083bf09963b6a7e0ccc711723efe3208fbd8f7a0c5a4b8c80112e232ba0bec17d03393eee1b38b8b068602d41f880fe9f730fcc1cf4fb783d21c6438b832b065e057c0394e818c360bcc4594b2d83922cb2697c62d1d0111fe1e187070fc511f630d82f311a510ce37d86150e8611f42198663186a34bc4908ccf0056133c48a8bbb127e2df43f18f490f16053c144806117da23dc241851a88671d0c23e87fb0c2a1bec21984f908fe24fc49e8cc7177618fc3f0840d1f6e237c2b1845a9f6f133c46e855308713ece1b383429f6300f47d9447f8e8611f43fd84f9086600f43fe8fb102ea185437d8f490f16216c478847f0c7e24644b687e11933132c28d447f89f2132428d447d8e86185437d897712ea25e46638ccf177625045be863f181e300c64c87e10fc63d2414481a1099e053c42b8887163e074a219c7430c2a1bec21987fb12ee25e4663894108fa18fa219c7430c2a1bec2198f49127e331c23f863e88671d0c37d84331f6b12043c54433807a1d0c30a86fb127e24f449d8cc717762e845be863f181e1f843f187fd051210cc0a78fb11f6721447d54fb18e861bec15a82ab1806247e48f878c9f5f1dd440b4fad8c5e18c44a64fab89f23e660ba8b169f2708341b5824a885b0ef41a888b9198e0c7c18b80cf01921ef417986410c861c14383842d165d3df6352804b09352cde30e8b369ef7194432984e89eef17343034f2b802e00640204ef78b162aaa743c3571d0d3ba63ac867e9dbb134c77a4ed58b1e2a7250ec31b174e2e624d2c5bf143a2692754c71f0fd926964d28d5e975b2eb40028a6707ca)) (q (ReplayFast.packedGroup 6 0x8e82380130022003c011898d06d61fa44a58105a0861ab47724023804604123f4c0130022003c2c5857d20462622082c0311352004c008800f0fae1f544138d3b12b1008e01889a9039e411c0098011001e0db44a3858b0b0203444a5896320d2250c82088971196008c66d8b990dce154c70188b912d621243f48959104e2f7c01082db045a041420548498026004400783a9077a256441387ee804700c44d4898512fe008c48d891d109222f418d831f20ba1efc17a82f30776414c2da90030ab530366068b84a10b18b43b79024a1071dac40850819036204283dc17f01fd41d63498c00a0d31a54019802d08ce126a701c031135241745be831f1c060c6a82ec3b903a20c7a826c4730af5410601889a9039e24545f58cdb17320c7c18d828d1c070eec701502b87560bc46a14e03806226a44c2802309a210c4701884ea03b03f41a540cf878a033c18f4f938b9e304a7c1c43300413de67bc821686430c844c84f798596417279ec74d0ff939de16887b29c0725fc01182f505e620ba6f2c1f71ab1354e2278d589a930fa44544bab9036204a190c3211c05270634b8f92936b187c3108836936316a44ccc50f0db926563b885ed102d05b60b5816d0ffd225615f82e880d7205c3cd881280cf023c07f4031806600c46a989b900ce01ac4da871f1a9101ae009800f0022354c4dc88951286019c7c189b1006600c43c2873b132a197c37389991dca01aa4ccc0310066265432f86e700ce3e0c4d88013001e00446a989b9112a250c39d836b00d724cc16d806b0f1926566a989b9112a019c7c189b10026003c00889430e761a8c49989950f9e0b6c035878d0dce3de24cacd5313722eac033406b8022003c0098d53137240ac4a4834f112a01ac1ef80671f0626c44a1873b127625145d0884b1ee6243c1f987fd1381259e1648216912b00cc0188e7680d7019c6a989b900d6025641387d080d7019c7c189b10026003c00889431aa626e419086a30d4224cc4cc806b042e0d0c1b68013001e004404a406b8022003c0098999064201ac1a1836d012b41a44a3406b8022003c009902b12920d3c16d81f70596209c3ea836d128e012411588951706325440889c080cf004400780131aa626e4815894912b201ac4e080670042410479e86a30d1224cc80c894280d3184c332839f12ce2482033c06b1382003c008801312b2354c4dc902b12920c840348067006600c46a4869b07ba1b9c386865b18ca2c7c4d88613128625b44b2874d125e2e8468886c50ffa4134487406b9aa626e40348033006201ac4da881f0d361f4c632836b20ea0fe41fd82e7012a40746f28b6680d701ac1ef899480d7004c00780111aa626e43c290410d12250c83d893312b23cf48158949006600c4035865d0c4e26c483fc73b20fb0b6c1de8d76a0570c84017803106ce0cba035d0410d1241ec190806900d6003c32487330f9240ac1a1834b06da1f3c409856d1bf540ae009801100d6085c04982cb0586205c81586e4a08301a4019806b006241024cac00f0022004c4ac8f3d0f0a354c4dc832100d2019c017803107e60f6c4ca833112922c7c4b7884b1ca6263483dc36b0d463b9283cc403205f1f8c816cbbb119540ae2d084ba9aa7354c4d6803100663194345902ca00307dc1a54d538026004400790011266354c3e58033005a00c4330902b00420b6c3e6895b1282249481786e70cba197c30986270d6e26c439d87931afa198a817c0130022003c80089331aa61f344ad894112aa2eec815802105b640bc3c6873b129a3e0c3f18958a05f004c008800f200224cc815802105b6354c190802f00620ea41988949077a1f344ac895b1f062504817502b80260044007899d0b12252c34e902aa0ef0bd44695075864200444088813203a1da40c39073842e0d2a838c57f12c140fe24b894a9aa70c841a683571aa53de67bc87eca05f26c439d878ca0030044007801320020da47b7cf6f128d4006019802d0062400481f869f049e1e9c81750018022003c00990011dca1a944a5506f911a07fa783c6271e0d3cf60098011001e3cf2836c3cb066141ae2d286e09e7b1bac37d8f3d129a189c4d450698b16267272fc3b91cbd419e1fa839ea0cb0ee418b82830805418e13583a6a0c322140ea505f89f2198a82ec2c30dbd416e13583f5074d41662da860aa0af0ef42014ee184e20e920e5c1cb1dc1415639e87fca06b40d43ff50538026004400783a9077a2564828c8270fe11fa60098011001e162c4a587e9136a1a9c81547e98df61fa2827cf450fc51d463a8885aa09b0944418504b8e0a3a14824c4cf0fc1411e0098011001e2582822c2c304e13d9e1e18f668a33146445450438d5640aa820c65f0e66189c32d502b806600b4815503f806600c434f865ea07b16dc3f0503b90ba3bd281cc40f094940de2f785a8a01f1f344588952a00316244ce4d539c06264219ac78b0902198a190cd53133a0c1417e833500260044007832112a201a4033802f005a40042bf898912c603d480783d5022a17fc3f841478812051c2015033903a203a807c7c70ae9403640e88129aa7004c008800f201e0cd60098011001e256419a8d52a01717644094335a06e0cd44b5884520150cd619a87e307664032800c0130022003c19089511edf16344b043358026004400783350042) (ReplayFast.packedGroup 6 0x26ac73750998c2e4262815c34f2055397e1a78e5e9c37143c70d4c9b8c3a326a59ec7c316791fa604e87e89f5700f47d54e218c623882848c63521210c863b583209f730c147dc41af850206ba760c2c31d81248e282892292ff06cc4bf4fad8c5a3eb2883c063002e005400c894298c7318c882507b817a41ea882c063002a006400b89e8a20729a41068af097ef018c5fb4d57802e355a880c36d1b4143fe0e1842b0cbd43f61b38da0a1f7006c0f18b26a1f3106c22250f786161f22024c04906b608b240cc8190fa143d618283f3068543ce17e80f506ca0d1a878c2fd164e42e400d9094a09f0ecc82750ef8d4643a2876c36f065d43ae1d987e2a1d30dd43eb50e7860a309a5d8c1f7176143960d981eea1c72fcc24b50e184da1b7a5cdc53b1735318648c8c60a1bf08141a142ab880a102c15582dca1bb0dc43ea50db803606c459350d98c36068432050bd8eae1ff415a8cb8a14733c43fe4de98d521f5a661cff71fca127265cc6150cc931fe1b680fe94670bf47d94a2f8a76352a515c3671ed528963788617190e19041d481c3065528860d881ee94330d743e64a15860a360a508c73d1bd232ba491c41f08e5245e38787ec80c7018c50a40a582921012050c2ff0f91027e3c086de810f006c09c40858782020e2dc87e480c7018c51780850106021c851892321790196215855a80c732e4031837300ca20ac51580a51432245c512857d146628446d08a2080c70db4050809f00c6047408d80b501c5245e1b989d1198502960508917014a31fc30450d78e060b643c64e35868a38d41a450d58bbe1822869c6570cba08fc35b50bb83720e9a65cccb9217543462a087c8a19f034418f4b478a862d1a866c1e3066130de024835b186d42ee05280a1010a020c0438a19124642ea865c3ad0fc543263e3853f01be0cc2863c4f109f61e2a862c73d1a21430e25c85a896171a3458550c185b6102a85fc87d032942f66a580a5014218242ea90a3143142ee816860899170f2c64550b9865e02d459350b7884611ca85ac42308f142ce1438402a1631b9c3c487f30752100a11ac34b046a0d12857c137074942b63788640a05b17546a54c798df631e251bd02d080928ce4138821146610cc51b50ab883a112a854c1370b61429e66887fca14b1b9c3d950a38afe2852850c6430f7a0c6a84fc49d1fca127a84ec081112207fa84dc71708821b74286842898eb073c63a89cc9b1f0f2c6c750998dd21b0a84bc84b080542561a389670689424e00e80dea12309b43715089865e0cac0af9088a11f0bfc195908d878e0f24039508b860218ac197832b0cb2196c0af84e521130a84039508787ea1dcc40b4f8d85563e32834c6971751414e3f087e50e020edc427504786e20dcc026504385b61f345ce878ca08318ac32e503f89ce058c039502382a204e27fdc7630bba14427facff10b922cec48883cd0fdd3fc63f887ed079e24427dbc99d07a61fc27ceccc711723ef43214f998a56181a7b7c20b0cfd3cae3fe8bd302da0ab458b4647805600a43234ee58cfe19f4230821300893b2e03089370e113aee31d8fbc9d6f1f345a78b409d6302fc6fd4a05940a005c00c8015128d3a5e3e38343068e061407f4e27893e3fd424d40e181760382712c73b14f92e0619780bb164d003e0078b809c3f003c7f84e1d801e3e7270bc00f1e552f060078bc09c07003c7fd4dc1801e37026e1c00f1f6d312e0078c4a9adb003c6b64d61801e3b2a6afc00f1d6d355e0078e969a77003c75d4cdd801e387a5bac00f1c49022e007808a96c3003c70e4089801e0222020c00f008127d600789f4811b003c0464043801e010a59fc00f1c2d0116007804493d3003c4f44b3d801e389a397c00f0e5d2cee0078d5e965f003c66e4b2d801e370a593c00f1aad244600789109393003c59f49b9801e2d824d6c00f16e901ce00780729353003c59d499d801e2c9a4c8c00f167926360b181570745262626b84ba930b055409c497f852209ba48dc00f123523b60ab813a906335843e647e989e23e62241c00f0856144c022803f090640fa2fec34d06910896112800f11da1c743f4800f11da2c9c1e9881d0fe1089600788ed164e0f4c418895105fa1c3c010897f008601144a787cd0bfa08924bfc34d06be0cb406e8946844b253c4a98ba10449246e39c874313d2250a424c32d06620dc40f74831801e1c744768b2707a6209c3f887e9967e241a2fec7390e86250c190c62d0d09089600788ed1a22243c17f83cb044a1c5438e8b270642200c2e68907025e0e943698b3f0b5d0c8600783cb05fe010c02083df1136054c1a4833106c607ba112c00f011636f441887fc839b17441f48802820b20743f64033886e10c4596402d8c2a00bc0168031006500b65be8981005900ce7358b17044a0a1c428403183f63ac4332402f839a00b60e38b2e8047003c021804105de0bc469a890e80270724179831a802303f41a2400f802600440078023132200b41b383651ede2542016c3210047004c008800f00460d341a989b9133a1fa44a5834f020a2632011c033005e00b40098011001e411c01189510b1216342bf894b1312258c07a8115006226b423385790bfa125a018c0311352004c008800f00462544823858d131215fc4b189c906d224cc0e787cd12aa245482085571731)))) (q (q (ReplayFast.packedGroup 6 0x35da91ec46d08de0054022523b842618c400b87751bd548e60ad819ca46f006400a801712c548d617e8363240d48ce8d891050cda1f0c2bd523192b63b463758ed0a45f08546af857aa45b16d4759522b809a1272914c24d04960a5c174522785fa0d8c893522580de0564911c52d0c114886318862f0081487e03681eea43b19fc10a8c62a43713fc2384d6585ce359290cc1e3065d485e5de8bc6a42b1dd43bb912ca42707ac844865ca42338ac29e857aa41f0fcc40b517f8bb645fa906c75f05c61eca905c3030602253a904c6e10dba06fc13747518ea61d42903c20d068d33263e6857f0b122b145518cc906ba2982902cc5517ed33260258cc921e603d40cc820918aa355a901c7cd0afe0d6456288c9148d1eae3d587a1054548060fb90f2a3ff13940394f0d8b5a16a409784b100e50a1e1de88cd12d625dc82b8405163e31f41438f2b02923c3282cc3bd119a25ac2028c7d031a41628fec7c30dca26f476051fb8a82150c4a151f988062fbe5f78316a3ef0db41b5804c9b7f0f346df51f5903a2f828f9c6ad23e30dac3eb51ef86c60bf484451ed86be292a0bec61102fa181a8f5ce97040a010a5d3cd0d174e27728f4c19907f603c40c551e783ba196a8f2c74d1a3632528f1cacb0e862b1a8f0c1db0655477e3f887ed0e4a387a5e1c9cd0c2a2f0a724c67f1c921a028eec97712ea24ac459837f0d89476e0268496a3b309a400b51d78f8e077c1e88330a01f187480751d58d0a19fc3458470a3a71ddc40851d18c3a46ba8e7c213040a1ada8e6cbc10fe5472e3d4860aa3931a2c63151c78fe647161e783cd00e53fd64148ff4a387185c64386f116d547063e18775102e142c3424faf8bc63eba859c35d14b90a3614690b2a37f09841cf51bd8f9a46ee5d18d10a3731d743af8014a07f40fc3198635126540fe36e86e3058e1d74778406380c640fa823c063208d42260319088a11f018c8474ff580c63fd27f8c0631fe1422e031908a801f018c0074e1f80c6387a70ec0631c39385e0318e169783018c5e04e0380c6380a6e0c0631b81370e0318dc29897018c6254d6d80c635b26b0c0631ac1357e0318d5e9a77018c69d4cdd80c633725bac06316e92d860318b60802f018c00b401580c6005200cc063003138ae0318e2a8e5f018c3974d6380c6358a597c063165d2cb60318b2c92e7018c4b9491180c624424e4c063139126e603189b8935b018c4d6404d80c60132027c063009d2da60318b6880e7018c03949a980c626a24cec06313392646031899091db0e941cf818111d946de0e88b7d051a0c5a8dac6910ec646ce2328682a363018c6ab80150032005c022868299930da466451af85e20d4c80751ad90a6048442f50ad8c2e42b28d5c3691cc146a6318862f12a1469e314862b12a146960318e1f0fde468e14f83309ddf018c00c8eeea34320cc42882f31cbd467e408910f0695467603181e91f9e196c2729088a33715fc56844df8c16183c26f852ca33320ac5ef508d80c642320fec2a1053e0cca065c8f111e623d442d885103fa032c41b51978c5e18c4499519580c6267436f519380c60f3c1e6838f00e6272425885ae9de3018c00c8ef0a227018c1a38681222619fa8c8c509231f14ec2d98b9b0b52055c8994dc5831237128c6c30900362e2c1b380b513a908960318015003208928c5c6e30dba0b1c137518580c6005c00a8019121d2cee0318fb7230a0f4459d51898dba1b8431a9187858a09ba8c2c0631f6e17246e0518380c6170c2e28e1f1b813ede0318fb70fd94606282841f097545fe03184b100e6170409485aca2fb1a5c33f4b8d8d322e328bdc0fb069545e60ee8e22a2ef11c400e80fea2eb1ddc40b513382fe44ca7fdc46f0a463fea8b9c159033945c63758a7ca2c706248b1516f8d0e19fa8b6c68b0cfd45ae09783a4a2d3099436f5167857e1eca8b2c74d14f9458e0c085aca2c3074c41e8886a2bf3f4c44f884ea2bb178c8adc767101d456635587b8a2af012c24b4cc3830a0312121ccc300c6090c026483585f220d28aac3751ba103ae0758088a04705fc05e9022a2a714b43035151886629fa8a7c28f05cd453612886c4a297344462090caa293081c1254c35886a30d28a3c2150cfd45164698975100933be6778d32a28706b412d51418e9a30d289fd0cb227b310479c4e078c2e381a89dc43508aa30d289cc4d909793ffe7ff87e0a26f16cc2d48157027144d654a86fb151d44ce05e8138a263018c4099113101d44be53f8a7314f6348c538512d80c6005470b512b8c2a18fa712ca7f1c4a29ea894ced319c1449e1048342a24b057c1ee512386d60e9c0dc8216a23f0fe488f51218ee2203a88fc77310214476166877ca2372f0c4e6511980c6005c00c801512b1445e24d849d09ba112a88ac6e70dba31aa889c18516d1350e5628acb14ba0ef437d834f1a854446025824ca21f0b2c6ab510d81fa15d26abc0631aad442e03185f31c56005c00a9109808601041a5509b9f9a298a002c21900093f2e3748fca895318cc2544ec38d123b0a704c6bb1c113ff637a8ffc94030c24500477b80c6054c03947798ef2024c3bd5013869e404a017c029005d00ce01480329fe700f47f94bad861e2eb26ddc70d1b7539ae01d8e6a895312a484d4fbb860a3eea814c35720513b0e7888ec29cdf) (q (ReplayFast.packedGroup 6 0xc1c0e0531b8b5e04a400b8bf7058a07043e385a8a62f4acc9898489003e10ac22583d9262201bc98781c300e2006c00b8139059a16bc36e85cd262e16c429d8e2126361ab435381f517e2209c69e83df26461ffc4bb8975198e2eec3218a8f15c62ba45729325875a36ba991ca6d16122bac57a8a9b15fa2c0c16d873b075a33d298dd31b0fe61fb441486b103b6357298dc1c307be34f4608931b26431734321891317421ffc94ed29d158130466088b06a63f1bac89f531d9a7a17342ea931b0c86244c48c8ba112b61ffc5368a19160d4c6e55a8ac515d615fc6085319922624645d0895b0ffe1f345835317803604e498ac5d90b5d4c4e00f8449088a18ac329806f09ae4c3e9879311831206042d7530f8036005c5fb8139058a16c43e381c0a61b0fec1fc8016a617054c09c530997423cf2979c2f118494ba653d8a7514fa37d453852b3a566024c048801f25d218ac32992f30956141425b84fd0a0e3d44222868b0d4a1a741fe8dd50c12041418387c90a5e4c0498292f9a5f22ae45448abd156e474453952f9a5fe4c2497c857f152e0eb49815309960a2a6457d8a8315e638bc178900ea60f298c5488e5314f54c16195833106ca45ca980c3a9260a2ae455d8ab714b64c0455f5305a5fe4c0c2bf8a5d159e2b1c9808ac8a6072bc45348af9160a4c0616d873b0dd635da97fcf0b15fd4bf608c811b02b2038a97dc61d0cc94be65668a8b158e2b248e88a74a5ef2aec2988acaa5eb2ae430e8ab6a5e74acc2eb8091003e006c97785ae8b57007c00d853b0b5604e4037844525e312242b952ef827201bc0a8844525db124430452e9a56602441ec801b003e112c037813925d14bae2f685aea5d3175c2d752e79a7a4b8a972cae3158a2b84551845519354b8e3218e0914fa073c53252e195f22b9c7038b0498232be45738af1160a3cf46088e08a5af2d3c70552d1a5761ff2775ceeb15f14aee571874d15c14ad64118606a567175c95992b5003e1a7422284dd25a24b5c95d52b58bae007c95983d90896137495a92d78f36181a969cb09160e29b45758e1320522a128f0c37123c145066358b0315de2bdc5728acb25b64502959d2b325ae1a842eb92d2a5b34b6456852df96062bbc8f28af6a5bb2ab4567858514a14b6e577845515514b667f68aaea5af4acc1f9801f08960f6422484dd09121a542eb92d49a7b34f4571861d15c14ace2eb92b2a583160452852b3a5820fcc969848909221a2c95992d5a1221de428852d3a5a2194c31583f30616007c22292bb09ae42442d78779073619cc0e052d18c560c2c6c152b3a566181a967caf714ce2b9457f8a7f0c2e40a2960c5d707e6007c22584dd25824b364168606a597175c2d452c986560cc41b780dea58f2c045848afb1f362ba2962cab515822ae47cd8abaa5872b145658b4115914b0695f84ab238d4afe2d7838f0fe54af653a8a810b0629c295dc6530c560c2c00f844509ae13742d78511073611d495cc67503814ade2488606a56b112c22484dd09121442959c4ab003e4ac622586a1238e20b2957c3cf00e54ab62ed817b0c114aae26e84449237246c3a1873d1f5a250a954c34d068d4a9e1428ef49f073e0c49c4b6180e612c45b0516ba11a45aa952c18502fe0e9a951c11d1b520142114c1cf069e08a2950ccb9173f2e7c3e6529f861a0e9a94ec57f0baa2b42861c54121854a6e375873b0c3a198c94cc6c5252f24ac49052958f8618942bb85750a1642da3a7c1fb0e9e199292ac01724a944a630e9128a5270f4439387eea0db0bfc83652918eba1d7c896514983b64522947c35319d22c82946c35319d14a2e295860ea5130be445852878f920c041818044a5071f14197525d8c4a081c92e526783ba2dca35cc6850d06189435c523d8c4a1a3433f523b86ba398a8e4c625239148ce0768376a4230fec2f28816a2171bac83e4e2b81e20dda59ecd0d0dd23f22483d2110be617c4483880b100e2cf488587c522092cf62f985f1167a085471587c5060e49a43424e2b842a0d2c93385711c412cf61848015042a45ea483d2110be217cc48380fb061200541fc919e920f48442f885f3120e20441fc923b1c2e2cf48824907a42217a42f987771c5648ec4835211a466484494152338036494491983f907f648f2919d2510612205c33d917aa42348cc40b9175242a35c4934857b24221f1c942c043069548ce1fc83fb101248ec91e9233011a18bc93983410d0948ce70b9232a507204c40783fb242a2da42bc5281876643ac6238384a4ff0c1c044527d81ea15e45f0880f07f62da2840c769210149ee1d98daea4f30fe41fd8018a4ef08241a44b238d321184591526d86d249b28d9c699236549d62f19032a4e700642349210a4e30c241fc820922f549be1fd80f7069546ce3ba91b2a4db0fec935c0f1069149a62368044a42b03f490a5267a03a0d2c8bd92152442496c02052658b1a162451f501d87f64072931c3bd080949862378d6307de0fc4919525fa21e1a02585c625161549763468680a4b711b434252598a5a184292bc2bf0f69495600a8019129d494e2878189059a005a928c0fb0a7e15ea927d2210d0949363b7876d2259492e3b18765225949264428852a48f1cbc3d952458972462a8a6d14d073d425e84b896ea4870bf41b18d72a4830eb4375923f85b6) (ReplayFast.packedGroup 6 0x49ec54046bf9e7a2a4417883b30d7e43aa9e8cdaf15754f3e1789280a79b25544a98bbb17421ffc9c9ca9b27262c229e5c5d700320054838d071246d4f263bf9104a78f258c4a893c58b06252a9c2c53b2709378698c8de0a63f4c7c54c53afa75e2b02766cecd15094f0e26b841908894e0e2ba93831ba94f06548874315294ea654b8b07175a2a029c9cafd160649ec5424547a736202c3258f3527260ff404993631a72151c3f985b102aa3c9e7938138a72f2a5c54082f10709159615180728a8f4ea42e6939b27260ff4164880b0ca60f7c9cb869b0d121a8c35085d50a8e15949d9ca9916124c7e5d68a828acb4c7c9d993af0ffe4efc4bb857d0aca333c5528c9b154d4ece9d787ff12ee25ec47f884b277e14c42be93b3150e29c47298a58a77f2a2c5d68a748a8f2e2c1b382fd01ce0cac1d48547277b2afc9ddcacf277315f45564547a63e4ebc3ff897712ea23fc5dd87e50fc6151c9d986eb276f2a9c9dac57d15914ece56592db0ad14ebe557857d15a14c7e55c8a8915824c7c55d5397a75217349cd939307fa0b2416680931016192c1ef93af27664e043429395272e1ffc4bb88450f9a38bc352835325794ece2ea93a8a75f4e4c79a93af10154ec62e6929d26322a247398a5aa75f192c9cd83fd275b4d8c69253ab85fa42e41a353a9a7364e4c1fe80931a723cd49b185a8a74f2c1c57c8aab159a2bc49d2cf3d08aa334464d53a395261bac54a53a195fa1bac58153938bb24e4a9cfca9d273b1614520539b812234e4988539985e20eac1c25397957a2a5c57c8acd15e22a0417885311c6718747198f3ca72b4d9c56053939016194c3258f3507f64e443e385410a86010c01f8041271e0d1c2d7930b027201bc0aa8151088a3d4419886a5022a0dda9c8c7c90b5a16a4060938f9a721064046538d95a22abc2c18b06a7170bf41975389998e333c31f92e4a2cb459453d538795d62a6c5298a6d06aa27729c2c5e70032005459f538381f611a4022538189124dfe20b8470a6f702f407f537995f64da63a68af2a6a731ac57b8a9515ca4d748565013877a404a95fc36f06592ce61eb82a290174d4c3f6882716720f649a992bf0fda202c2e693691e6a10ac9bd92c5257e1fb440585cd262217542eb937926cd4dee6469353a6d22ce479a937b26a54df62eb8018a6e30054010535387e64dc4182937d0a824d4a9bec4490d2a18dc690854323f625647c1894ea6f73cd459c936926e20f6435384490a8210742d8937787321f229b8c3f307b24c441ef842b26e24ddc2e685d724aa4de600c8015129a24e47cd8020a6ef0c145a385a90a824dd602089510086253449c8021068e0d3475b537188564dc42e685d70032005477784490d564b849b9c35d1de14dc61ec8b470b52150429d931d26df25849b6c95126d715fc91b536996720f6479a93630b6204dc1cc935301154d9657e8b031c162b4457a8aaf12262e0c6fa53198afe4c562c48a9ea5c34c6470587ff12ee21143e692e096733cd459c83d926220ff41ec934313e24c529a1c5ed0b524c762a08543011927c600c801513e2112a59cc3d91e6a4d8c2d8931d011e4d3c59c86950186493e4c287f29673023c1ec8f3526c616c498e85a926864c2c9a785cd057e0b24166934d07be10ac9b292c5249e175469e93670ffe25dc66392c30afe2b9c57c8b3915fd4d9e568857f160d4cb60aa9132a49f10ac96293470d32493c34287c521561fcc6ae89d5069a4c64961932d15d62bf45a08b02a6cb20a43da534390161fb298ec3d91e6a4d8c2d885a9263a4d0a985c0b72615493e2bb80bd249d4d0e1ec93630b6216a42ec808f269e124c2e682c9059a0f7c21593670d2a1ab469e93230baa1ffc4bb8975198e2eec9b0935f26860ea417e83671716463419680ff02124d929b3c3d90b624d3c24985a90b9a4d349a383df085620b4963861102a2067409c9133016e04641b483650d621a143099342a6a710743e4531d811e4d3c24982bf059a4d3421587b50d221aac35383df101630442e6935325ae4c7417e87ff0baa17fc0e18977108a1f341a693650236275405b8b26a6cb02f407f930b02394d8e2a0854301154d865748afb16722c029afcc6b0fc54d7658990caa6b710cc57f5359957e4d5e2bf8acea6ab2a9c2c48ab89c17382c5845353982234f471792d30f9a25544a9891517d62e843fe92bb25ce4d4654c8a83139a29aa9a7c449089a00744f8534d89221374226534b8afe2ae29a4c06f00e20f6a9a3c489082e11229a1cc6b26861ffc4bb8975198e2eec31f87e3268b0ef453c534395d62a145818e0b16262c829a0c7cf1bed4cfe556933d8b062b3a99acaaf2657160c56852b398d64cd45744f35a566007c79a932b0c56194c99b933b002e04d40c485af1a7212c413684450dbe1a2c34e8780a6770c2c164933984ce070299bc3f507ee005a995cf3525660f649958189262d4cd657d86e916014cce56693318b02293a997c7c30fe60e3c2d852d796124b5c956532d8afe2bfc5738a691f962be2995c5af026a4c5e1f78016a6272bbc7e58aeca61f286452e52ad943229b279ac01f00364ab43e1864b08960f640378f350b514ab6959931309224c5c329930f1a724c6c9568016a6532a5c54493278b1a28f298dc2cd058a1b7a987d30f2636062400b8bf7058a))) (q (q (ReplayFast.packedGroup 6 0x31a436e86e30d161a743c0931d04c650926f6c397101a038c426864b263631a4244868b0d4a1a746f68dd51a4a502e99093a90afe4efe9df8ad09bdb165c36e850f0f012036071884d0c96194c1cb84e3101a151c7a88dec988f0eb46238cfe901b165c40686dc9bdb038c426864b072e138ca0585470b8201cc6f685430b361b8c13193d69bdb37b40395421952e33fc540541d802a28142c089609bdb4c6c1fd8ded0f924d84184936e8a8f15042a3540b81c60e5c29d94050a8f007425c8546a80b31a49e6c4891ba9038e426839701c64f3421f9421280a1a6c35185d50bf22fc4a0e5405a84221349e6843f01c60e5c3299423284e16fc00e85b507be50a4a02940aa85306242eb85f90bee495c00c54058b6a0bf4a019404a84f17540715423a84221349e6843f082e0e5c071864b0d0e1a34a1194170b2a32d2a12c5c100e5508e0c485e717ee00641668684a8431764071541b8dd64b6a9d1d41b27461f829e6c0e3072e2134329864b09c631a47a886a50d3a17642df85cd07be50849e68f6d275150862ca8d24a83f2afc2988acea7d30c041818b3ea7c7022c9f140e3872e038c00e854127d1507699093af277e15f45438bad14e1501e55c94071581502e9d3940b281e4ef4a0dccff283329fc6848a7ca82f4ea499a940f277e2eb453994158afa29c2a09c33106560d9406f5411957a2b342be8aaaa81f2a24a06ca870afa2a2aa02d3a7280a037c1b2832b281632fc9de540b92ca2e849d79409a6aa4c64a03cf3d156d50169c58331069a1f344aa895317762e8465f8afb15e63cf4584540382c2058c198540186c64e2a9ffd2e914fd45ce57d8aad159e2bcc6fa8b0096730b3440743239a4e16ca071c84d0ca6192c1cb84e318d23d4424484910d161a9434e80e30b7e138c59c816100e620b4307817b22e60ff416482c5057e0a8c1eb832301b24ff60e0808a9673138c2e08b3900e54c865448ac1175a29ca97cc58d0afe290a59cc82d0c1e05ec0ce83fd26020b1415f8b3881c716fc2718f511baa170497c80c70b6a0f7c21583f9264214bc3e3854301c6037c1b2832b07524b443f2896b12de23ec425855b15762af491d8a5aa6674ccc55e52f99baa0fe4990852f0f8e4be29fdca6915fe442c540530186ca4e2a97cd30106624be2990d32126c21f229e9c50f00312136426839727a6165c2b2818909c62de4855801f1c3600626f6c263002e18d46f653f9830a060404483090189311e6238382a7ef185463c53f5978e2a3a92bc2cd24ad4fce2bc93efa26616ca9f5c6130d0a34f29f4c4190a8d4db60618138a6c30c1c184808c93e34acc4f85321a62634e400a85478a8e16ca989c091030234e42d94cd995ce2c1463c8afe909b0e5c2df839709c611345bc934d07b210ac66c93d303124df42e685b507be3bf435386ad0d2a4c8c69e931316024d844268af2a6274acc9b652c794c64c4c5704efd8b9a0f7c77e8ae915f62c2458292c70c2e1a443558af314d64794970821d26413bf615f82cd0b9a16d41ef85d50bf21ed495992c50fc23bf49b353d3872e0f645bc801d0a8e15042d9536d87be3cd669e8f34a5a32afc567857f16093cd63f0896b12ca331c5d08e0b0c7e4b4266cc01d0a8e15042ec85b293e324545dd87e126c1151e0ab818102710e3678783cd079e0e3403984d70dc50e5e2a393e90c964c6c4f88f35072e4db40c493dd19b21a2c350869d087e02343c093eb27ae16849f74cd9a6da06244f8854727d2192c98d93dd072e3cd49e193eb0a1e00644a58cd927c14db62a393e90c964c6c32989f11e6a430c5a393e727b625840468041008a12c47a88eef0af24f4a1cbd3e90c9627c42a3936d101a4fac36f85a1072e309a9b6c9f107ee151c9f4864b2636194c79a90c3168e4f9c4b0808d008201142588b9b1ea24db29f8d08d06614fbe9ee8b3ea7d327c42a38f3507b24c4485493e727d24fac406850f0032112404693ed0baa4f5a9f6c6a70d2a1e029f5c6dd0dc21f0c1cd85b0a7d30b34588808aa7cf16a42d787c307361b8a9f0c01527354e164ba87fc99b31a6c66c49f18a8e27c4325931b1e6a4f840c48e1b0032202c3508189002a00649c293d6a7c7005477785e927954f862a389f10c964c6c79a90c31016122435093db1bde01042bc93d69bdf150c6f78014a7b7060404485430b59202e9e1880b08894d6e0a8860893e33cd44f88546a3133d544bb4eab95362a143e682f11d5538b65738b07160a4d6c57849f187b24c442b289f1263a16a470d850f215601c48c449f187b227c400c85b108961f0c405c071231515961668e2d2311151e79a880b0a8e15943f687f3079a0f3c1c5807309ae110c22090a9008601041a387cf27b54e6e04689510b06175491b45659e6a202c32985470aca4e6c32593e10d361a2435186a1278642a41f993e2a7cb334479e53e392ce0c143e48541263a47ec4ac894f129a008449980410e9a1bac5c5907d1415247e16d873b0dd6247a9f0cf351016194c2a3856527364f849f193dd26fa4f5a9f1d3e1168e4f7c2a093d6a7c314ec2ea93df968e4e3c2d4456581260b1415f93631a7242a42d8808b071e04bc2208564a7bb005428390a8a7b7192c50a93c3278e42a62a190a8a78b4f144b153d98a764f5e4a893d592c24f4e2bf8962a4f72a5c57c8b0515fe) (ReplayFast.packedGroup 6 0x526696585db289e16b2a4bc5d51ba93af675e83070612243c5d68948a59712dc96553fd8dbe443c9fe8780a92b4d24793882d018211141eb86530c96038c24892b70c22176c2eb815b07b605f4149930106ca1b7c084910f0691524e1c1816f02454cce3e3834b1aae523c0215037902e51dc2d74f279e4e17bc81b853b0a86524c248860903324be69998d7fa5f235fa12dc389070a0ac412d5493888a4f0c03784dd2909524636c82630b5e04a403952ed8a5a183281bcf270bde16b481b817725da4f0a8d0d1a1162d3c9e06086530c96038c2ec8f270f8e150c40b948d25de16bc284910f225a0d2a793c5d90182192c2d485ad2786124430481511e4d523e3e3820f069552363e38e2326c552269e1880b290e005a9f1c5ed27c54da692481d281832de49b48543269a0f64225806f290a03027c1c2db14c103067c1936907b22de42a1844b00de04e42d793470fe61f1c06080e30bae3574a4486b129170d8ca3254898a76150c3e19475221e519aa3ad1051c4227a29b4cb7926d23c647ad84910bb63f542d65369a6d22de406080e308960f64a3a806f0b5216c43588d272883175c2ea945ea6db02d4020536996f2038ca2d85d71a7216c4225936d089601bc9b44f83a8823e0c3e1854316f2112c9a683d900de01c436e86e323165174a42c5db28c5517609c91d90a1e16ba7c1cb791f06176ca2b85ad09223f527c1c0c128823e0c5bc80e328ba175c2ea94850d623d5ca4487c507b24dec2d854899eae0f64a43c6dd058e1b8aa42d47528813e0e5bc85d928b53d5e00a8f829a072bac7ab8d029f07446488380171f064952a41c2030381345e00a9119220e005c49c8d17004107660ec81c0a89f023c3c0944ea8ff023c3c0425f8ee6097c36f53f78266022293fcae7160a2bc49fb8afea1070c2493f43219b2a18b46ef90830bde201c19086df05864412a3ac62d1bbe2de422583d900e21b8c78c91d92315510606080e308564acca3a853b0a862de42258449269a0f649a3806f00e251fc34c8d3d28c617342ec9440a90305dc09c547f8a8614ec3e387c30d62518c2ec85db0bae4f249b18e210422388ca3381f4a8bf517c9bdc20906860d2c1b4937aa8f7205ca3b85a8a8eb51d45bc947aa8fb0794195547b889611241ec806f0d3216a42d880c31c195106962936726fa1fec4bb8cc7258618fca2054758182038ca3a547986022d52a3bc5091a7151d63588b7908960f6403785b11e324da68998d2726d151ae9a48330830720a448b40c18182060c3e18b79089611241ec80710dba1b8c6ff918b0eba51ac8ec547387660e22a38c63523b21b7a0c1cb79030551be31a82630dc5513e0948133289e01caa36c17f02660d2c0dc8088a4670d2c1a192330081060e06080e3030551ae2ed92b6a8d333446884b4f969e2e62a30c5770f9203ec31a8040a37316a4a3085b08307112c1ec806f00e216a42d881831c1a349c89991b90dc23b041a5544f9d3a0222970d30b06610306071842b289e03043e3854316f2112c224934d07b21a443558c8d25c1519e3e3834b06860d9475852e180de518c2e692d70bb6175ca329453069a4b82a32c34506860104107912ca8c716bc7ea813881832de4a2d844908960f642d8806f1c1a1a4466280c10f914a7694e8b06a8c3060c98553698f9219bc1a54333a5c20d341998e2ea5c34b843e6945128b225544a98915174238249b487faa5af4b5c583545f802a385c6ab834a9c172bac57e8b091c162c4c699545d96f2516e1ec85a8a8b30f9454754579eb6111c27185a8a8ab0f9454c5453952e0f94608545187ca2a4aa27c0e30bb201aaa26c1cf1505512e00a8138a6db01bc9b65449a7ea1f946998d54a8672aa4565858514994df69be87430e7a2bb29becaef0e9a2bda1cbd3ff19f25062071c0e3072e4dde20e93138a8234821ccc5d70a210e5e1cb84e307324c4c32586531ea14c4e5bc83969dfb0bfca194ded8d361a9c22343999bda3bf432980e30a824ddc989841d08320e5c27185c100e61f241cc838b0b664df416282bf0545511e2be8acca7a72ae42c68a4a9dc30fbc1828ee09dfb038c6f68efd26ef107420c85410dc64c6c588839b0b6606249e94efd872e16fc0718ded0a824c4c1cb84e3089a4d3420e841908563bf49bb4cd995ce2be430b8cd8a6ef15049bb5445a56650fca21cab5158a51062bf8ae6a87f18fc48c891512da24f43c68b011a662bda77ecefd07ea17b400c543d84ca1b8a9bbd3770b6550ee28880189dfb06242eb8efd0031340e5758b031a062c22a1cc69f0d56111a989c18926253a8e7518ac4a86f192c3e454359e7a1bdc3a98e6ea8670c2c0f8543195f22aac5788aff159a2c146848cf91be950a62f4942316d2203a6ecc5ed0ee23762a11c5e91ba94fc617f93f09bdb0e5c07184e30b6a2de4634864b0ca61a2c352869d1bda17042df8073285e50a43e3854328464234a09542fa6360994a16c6df0dc650ae25b8780a85316fc2da80a128470f7c50a9423284f213458254239c5e1f344aa895317762e84a03857f14ea31f4567507f830a44b270dc9c9079a35826f6c3f301c5213657c8a6915e22bfc540880d8dd641fa071c39709c62134325865301c64c6c6f68f51101937b600f85471c36062400c480d901a038c426864b26360e5c2718ded0b36)) (q (ReplayFast.packedGroup 6 0x547606080e32a1e42a4a88844500de1374071950f0d6e194c17f85d90b5e182409a819d21da042411a551b960a546655f95178b122ab2a8acaa915fe160c5655513a6aa2be2a88c65305fe110c8468bd1025e504aa87c2ff09ae0f648468653073e2f449f881370ef60994130938eaa1b52ac07f550b811602340448f56aa1310cc5475507975a29e2a82c215068553f69b69094a9df29b4a778a8481830304a2e844b00de0f649a68b7901c6540c2d58345295644cc2d785b10bae150ca325463904e1fb2679d487136233caa2ec0c10d421a2434d86530c9653f40718f5118d25174a3155038f9e0db40be546389ba1a849e18c690c9601bc2d587c90b561a6c34487790d4214ec2a184750732518ca429501a8ca4ccc1b68eb0a9ff150c8dc54fd81c60c8c06054fb8daa1f22a7ccae114c6273453d54f785fa0d9c9c587c9036e2752a7ac585147553ce3b98016a9e3296c53994ef8df640aaa76c2db19e9402e198832b06e6037a2d5c7c70b623c6469343239042402a060c5ab0b7e16ac06083230d1631a2a75c84b1ca50c8e2d580c106461a7463454e1992a2be289ed13d178d0c8e19185ab0b6a53845788b0715fe1d0c58294e9952e539e5e38c411a2153862d580c129c231a2a72c7431a2153862da84890d4a525ca7054e38fca0eb463e8a6ea9c34d6490bd4df242e3c9aa6fc80b151153761d694db877a29baa02d46d22e54ec61818950864716ac27180c10ca6192c071842b0bb231a4a02849309121244352869d064617040398abd159a14c457f8b05152e17642da9303178e097c6ec896b102623ec301855b25f2031c08a86b981e244b2191c4e30b8201cc35c85b526b217042ec832328da4ec45ebc96b1c5e2f5aa36c7e50fc235543758bc715290c8e12f82eb0546098c7bc93b1102e48cc36c87c721060c8a9d8c2fd1a4a150ca0946b9875216d421583d70d723492983c34d02351ae62978d7f2602031c35c89551e4f1f3447cc35d1a011ae647c8bbb0ab61f9455f45ab818251b479393070b561fcc35c80e30d1a1a1c1d486532786111403784dd1aba4ec454b8af9160e2bfc534873d05b60f94688897b1096100c1a682fd068a4e2c1a191cf26d9536672b8d10a763511ca6c93b10b5153662a194472762518aa36cf27260e03042d587ed0fe61ae407188290d6e1de432993c3088a13746ae944708ea0e6417e940106c646e42a1948b046a03c48f55307a60e030479385ab0fe61ae4a36530781823c9c2d587f30d72192c983869f28b9535e543858315154c1e3f687f30d72192c35b93c31bfd1ae6244868b0d4a110c34e8e1f265a4ea471793210f9a257c42586b9298253543a194b3260d535671794d38f9a254c5d08fd59a22202e2bf8a8a8d73466c99045ab81821ae4343869f0d3a3f54071880b0baa111403793c30a7616ac2d791331a4e15ec1a584730126085aa5bd4b7160d042e1a1810b069551ae1f28a869a7705242054ce38b5e338c09c480b81821ae434e844527863c9c343869f1faa202c329946b1a75534600b94cf802a4f1269dd3af278652dc71787cd12a62e8469d85cd17d252963ff94a528a151aea35930b0b5e52eea5d93aea99b355c8968348a9774ec4a5b54b986ca4be2a52c74d296551ae17e946aa88f14ec2ea85a8a7a31bac3c65391905a175430352efa2e64c649e84d3b8b5e4bbc671c5430b512716a238abc8d733f544058f270182192c07186b9297234ec35b853b19c608d41838309138a52949c84d3b8a76192c0718d3b19c703ec67180409a7752ec69d93c926c20d2aa65cac1298b162455754b98a76175497846b98182038c3298f2710163f54a5c86b90d1a5312a64ca93192a2a42a62d3c3088a1374037938d26fa11d43bc9349293a4af4a5b94c70b9a16bc28891332989531e1a98be8a98b530c2d485b10b9a512c5f482090bf9530e2a19332a9832a545d68a7ea54f1bac6d78d090e7a1e343c5814f09964a9aa5fca93175a29f235cc0c101c6192c3298f2710163f54a5c86b8a97b02f40205171a2e229fa35cc82d088a137403793c30d6e52f489985af0bae4e049e482150d7252342d854bda9764f242eb8606a97735c410a808b06120d2aa5ccf271faa030432980e309221a9441686070c22175ca05930502b605f4980810906ca03641a480432953083c6ab5303a6062a5c1d68b049fab202c06094a90d3a3f52a5bca9707ca4e9a7eac0911a72111426e8fd4976714ec5d94fd58bb63f542d754b587ca2a5aa59c3e5152152a64058f27295152ae0c394aaa9632a6c58493a1219552ae0bf85aea953024469c94a92956111275fcebf158152a624880911a7252a2a57c01527c34f844a554ad9a2252261ae8bd890170304a44869d0c964f0c222880b0dba1b8c6ff84dd0eba529c8ec54ab89ba52a641694a78bb616bc0bb860ca94b022c9cd49b1896e26c2a51c30328154f662a193d8a92b47649fe54899e4e0304325949528ba5254060946d8c96038c6ef93c31016522437183071ae251b40c385ae933312dc4cc54a186a62a12a4fd1851e724952a4ec2fd06c60caaa4ad4951e4e030432984910d4a20b430886070bb61754a05930585fa4c12a2ed3c3088a202c36e86e3290e01bc00d945d01221e02a4dc1551a4d4cb62ea853b0b5a4cb42bc544f8a760244a2785eb0b59) (ReplayFast.packedGroup 6 0x1f0c6d686dd0dc6548440391c09b5b0c845af86b101824d1c1ec934d0a861f1c85d80e308564dd46d68779291a0e64860801712d208ec11982ce9b5b0414101c0e301822d7c101844b00e242ec22486ab03ea01bc9a383d9269a4f1c9ec42e9a89a29aa101c32116be1124249934707b24d342a187c32176030407186b105d2542ca908779291a0e647ab90c104ce080c11d82ce85d314ec1ec85432916112c038806f206e008c6d690c1012617b4304819d07ba0ba46ce8faf86d209126d6c7c712d20f741cf40238a861f1c29789511292010c02091fb00462534954900e86432d7c2258071268e0f649a684490a861f1c06090bb01c61a4434c81f51b5a1fcc1908faf2122010c9194fafa91a150c3e192992a56175c9584321889601c485d84490d3207d4348934707b2150c3e180c101c60c847d78949127227a40108933129a1ce459e4dad96be112c03890bb08921a640fa8691268e0f649a685430a7603040718dad2916150c3e387c325324dbca9585d725994a66045808d01124f226d6cb5f089601c422486990d220f6406080e30f8e36b25afc5430a762d7c345951316be4a64345844509ba4f0c32987c70182038c8488faf27214ac695887c70f8616bc288839525714ac63e387c30ce6143c0e091c1872a16ba7d7c7c70f8640dc7d78d9d23824ce294cc5430d1614eca8980c10fe61a2c22284dd27861a1c32985430f8e1f0c07190911f5e52349c085d70b5e0e540e086750ce60e627d7c7c70f863ebc1d381c10b4619cc40b4b5f8ca6150c29d8b5f25624a64a89c961129615f44b1529981824f0c22284dd00e201bc29d84752176038c94c93c787ba52343e387c3074236742d193390c0e1e6c1cc5299a7860304848948d2176111426e807100de14ec23a87c701c61adc86083990e720f7495e839f04a24f1c5828aab159a2bc457f8af90c3a37d43759298aa0324ac36253c799fa25544ad8bbb125624948b995132a0218749e386c50dd62b2aa80caef28370ef46d753c78c3a198ca0d86c4a5632d7c22284dd0a7611d49e186530a861f0c0608ff5020a523435b95210ef20e649e390c18f8e1f0ca804b5f8182110c8e3853b0a864f5c34e84430d4a12443e386530c9642ec06080e321824ac42eb85db0b462d7c00b52b1892203049588606a18314ec3e385d90c12205c0c687392a8a42442d7812f00e609841cf81c1075207dc968884d1c5e1f344aa895b12be2eec492884b218236bc97d8aeea1832bdc8608a64aa8b1f1ca3b85a72a8309b41d3551185fe50daa87c583246d42ee06080e32176138c5bc8c69211a2f4409b9510aa03005c1019338a1770304071950f2a02112c224934d268e01c485d86a70d5a1a54aa055438e7632ba81bc1350bde40daaa0d0a918320c8ca46950b21221de41cc8f5704ce54a6176820f059d4dbe3188091011e04d43bf83a703721a1285dd501089242ec34c869101823064071950f21520bfca46936f2a821a64348842b105a4b5c95b85d72a5224cc4a689391f960082a94c2ff0c6254a2aa0c44b00e236b29b7c0c101c6543ca4694472152377c848908526dd54fe7048b13190d548e5828a6b15e61d34a91544395ce298495d9522a1775404225807101821124071950f21520bfca23948d28861aaca45953f21761f0c31b85a9037a175ca32834b06ca5432a9fc2ff03de28840d9839f064a0d0aa8acaf91432299285dc0c101c6543ca80844b28864d340379347291a511c85482ff217616a42eb93d72953005c1079338a17742a417f941321764422a33d0bd115142eea2382ff2952168c85d9466a95352342d78607072a1e6c0e083992951522e84893d6a8870304071950f291a54042248493089601c40378c19268e4d3485482ff08561ac4a21950b21221de41cc948aa91b04d42ed85aea887511c8548c190bb216a42d786090f8604d440b819d2a2a510c0ed936326861df2a21cd3d25660dbc39c87c3291a0ba412281f7288618fc4898b8319722bc4a9ecab72a7715fc5635539956a54d62bf8ac4aa2b3764a43909126dd540606080e32a1e192c32995150d361a243508f5109ba54027d7c39504ce40dc9758faeaa0342a419195211a42511c23a83230ef20e6485482ff2a6a176ca805537a6c609c2a9ac323288e11d43bc839921520bfc2d78607026a1f3ca32553392d6333c59b553199f236baa97cb0915ea2c0c536952d95fa4e84a93c73b247d545632980c101c6543c60c82ff2a2a3a34345868d088a01c426e8dad27214e0629d86530c964e04a9553918ca63a34416868d0c96030485493910c0e529c2e685d72702549ca9587c8a6734ce400b552ba8ea52349e455278dba521c39c8ef11dde548c92a4faf8bde005a6d6d0a90bb23ebc2d78d95102e45d409a8739002e3bc488c894d004209c416d86eb1b5a0e7aa8ac0c105fe038ca8795152152194c34e844500de137432594472a4e175c2ed93c72a53005c13383a70b461f22a93d44708ea16a42d786090c0e04d40ce879b07324c0408494c2aa4b2a942c18ac6aa470d745f452b58bb24ad2a8ec75b16c154560608c190ca6192c071950f21520bfca8886b7088a01bc26e92c907525474a8a5521a1220234a8f5515905a4e4430385cd0bae4ebca8f937d0ff625dc4ba8ccf177645cca8a8daf2a25547e36e94870f01))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c190950a8f3f3a0c78c879f16af0c2caa5479f8d1e1a6c283c6371a41112622382030182038c3cf8449168e16a42d68f0d25522d5c09a8395053a141ca7d88168a0f135c6f684b70182141c31a92d52929141e26b8ded096e022c6c886df0c9634aa224c44728c6038c224879f088e0c8c07180c12872080c611850721524dd4695c62d2a15141e61180e3018250e422382030a0e34a47ad869507221f22611c0e3018250e422382030c961a244d88391184d1126223869b0d4e11223cfc447040603040718c610f3e1fcc6958b470b523c34045808d04ca308c1918d918f024fb43448f5a9a57038c22383230f3e038c0608c61088e080c6c88efd215216c4a85862d1a561b8a77ec5a51eb60e8434a830d2a1536460608203169f192c690479f81c6030463084470d3603043538f5b215224e435489330d1e250c21590bb1292073c5cc89131742023404580410086080ca2b85cd1e3237b4038806f01c63642223d037088e080c06080e308561e7c77e9439169e4424a2d8d29215216c478c8951011602341ca85fd0f9a1b844aa8781122a201c3f68d16a213111c5a780e3018240dc3cf94390b9a442469490a927371764a215109a06e080c4d88447169e038c060879f28724e6a5a7cb4f01c6030481b879f28723bf41019108a87342442d293fca21350e43e28d2921524422694c7c50b4a34a2a1cc3d926e92d3e3cf85cd206e080c06080e318c22d3ca1c806f00e2135c8548f1912a2010c020808b011a17f43e68953174236466c8903f8f8a0d2a6c8d51d16c2495439c87fa98c30c2c6c84b4f8f3e40dc10180c101c62d3c3e2839f07423714135813712a22cfc9e54b4f888e3bf43cf90370406030485d80e3085640fc6308b4ea07f1734215903f0b4a0e841868b4e9dfb1e7c81b844704060304071864b0ca626c477e869f2882516e9ba84d70bb24f8e9ba85a527fa26c42e68391074e0994135807302be510c9f193dca88725444a18021129e17f43a18be887230c341c8809f8116027aa20d443273717645afc5cd2a3e16941d0830d12a200844a785fd16bd3bf6329864b0f3e40dc10180c12176038ca208efd0d3a4e6ca21c30b04da36740e0539b8bb2173481f85a507420e8c186826b01124e6c4a5503fa1523c6436e903f12a225244a78739268d510632590370406030477e869d27864dd62d883950dc53bf6329864b0f3e40dc22382032176030407189b11dfa547c2d2937527fb0c2caa053e3830e031277ec5ef18c24f8c185944298c317bc186813720b64f723cfd037088e080c06080e308562d1c2d485ad1e1a4aa426b84b7026a0994a208fa10f3e50e477e839f0616254404585fd18c13bf61328135168e2d5c14e8efd27fa18d4a854efd826a508ca2f4c6198c2345a3cfd441217640dc06082031e1a09942d681350b5212dc22380e308561ac4a2d839f18463bf43cf82a2a8b72d1c5ab829d169e18d4a21cb751c46005a5a7c951129224e44a189331eda073c5a75441840616a4a2086a527855106060903704063c34132864b0dbe194ca2082a30f3e0b041755441a06e03041018b57184d40dea2080c11fea40da9e4cf6d12aa245469e93d92886459432181cf14c61d34532503784060304a2d8e831e324f2418580e32a96510481b943900e242ec060820328b63a0c2d89339825e0f72969caeb15fa54fc5845037a06e51ec85d80c10406516c7418f19088e4f2418580e325a60e7c6ce8987037e175c99c52d39a7a4b4c2e6842b0752510caa78af92a7e2c12a2dd47b0406516aaa7cf6d12aa245469e944325c60ba432154418182080c071844728f64f24a2d8e830b623c64358830b288155361028343047e0702aa5c39f2a93099c2eb8016aa8f4df43fd50378406038c81b554595f22c14a9f8ae6aa572b04a45c58d14a551ee06082030c9643dc9e4544d8b5216b426b812f00e54f667178be8a793111c10180c101c64f7c2e68e83215225444a1894d0bfa17644a793c78e9a2fa22fec041008617f29c8c135074d4aa610180c125523c329bac5cd26ea4e0618687c8a6eb25444a48021129e24cc48d934786ae2fa2223c203088e03046d6c62d1a412d7e48d8be8888f080c6d680c116be1a44a2b8f5b1e3242ec34990a9268e111c03881f526e94d1e2158951129224e44a689330c2e073c1ab8c610c85366e656873d1b354ac6285850f0d092d7e6d68203018242ec215844b08920f649a380710d3242a478c85a903ea17345af92b126eb175c9b7c30b25ab18c499c92b98422005a958c939004225347cd894e96bf17b495887c516bd4ac69ba8631267219cca3a52a9879a1fca8e0c261038140de2ec947a9b5b1a2c06082030c961a1c9e190a91e3216a45af8dad0f91403e2c089629b5b0c2c94c4b5f8f920c2c9f142038406518c6d6854316be080c19084490d4e542c225807121761ab40fa806f268e0f649a680c101c652341ee900e9b5b080c071832296bf080c2a1853b01821a849e18b5f2122544a5afc20328c61f0c10186531ea21374038806f0a760c84350847527861a6c06090bb01c62d7c19187791b59403e3e387c3074236742d192d5267136b63e387c3291a0e6499c83dd1b392dae3758b6b1b5d2d7e2a187c722110c8634486950891080e06082031fea030410187f30fda0c845af83d90a86) (q (ReplayFast.packedGroup 6 0x22fc1778388a10f1df440b4dbb8666517420c85f7092215042d9801d0406055c09c817701c6208c843881496231f9496847aba42e4b42248c33328ba10642a085f70b66007410181570272024421f84170c9616d43d5951f09224e34a1892d126fa539ca6f47ab8666517420c85410bee16cc00e820302ae04e40bb843f082e194c34f87ab1b762c44843c79d0c1d2136a748b068f5716cc2da849125a2485ca5b449182ae44cc2bc433381c64a34191833289131f1c2ce8fda86670ccc2df820286674a343d5864b0bee080c27180e3289a1224248843f0d4a508c85d884d1bb2421c2e08073287a167c1998fdb061a4f32426c5b5109952965dd8f84a89b4a343d586530c9617dc10184e30b6a4f0c22286b7003a150420b85b302ae01cca1e9423289a423417f92c8a89b4af4a18835328624b443e683bd12aa2eec3f2543ba89a2b22946c6530c96080c271928d26263d42a0ccac9280b15f455c538fa11a0bfc805528d840616fc2fb820309c6038c9468073025e058c4c683a10f8e0c2c18685b3271e12e425b826b167e4f360449404a51b038c101864b0f564a3421f839121761a942fb85b5279a213642692d0a80b3bbc838c01720e121364268bd71f094a3610184e30f56192c2da93c3088a50f42a09511280a504496892bd251a3e12a02c64b14293e163f283bd28311eae2fb80e30d3601ac32985f70406138c34e93c3088a150420b85b302ae04d403995111f0a0f346b087a90f3650143d54f858c9628547c24dc998fa29f23d6c5410b6604d43d694391b9200627c2c64b0d3a4f0c10184e30bee11142a085b302ae01cca1e869f0ca64b44a1d8739262a3e145788f878afe2ada7c2cf87124a256c7b68f84a62b2b3498a8ab09f0f51346158f87155551369a58af8a5f74bec3348455154d50ee10184e30bee15042d9815700e604d420b85b501c61eb4a1c801904ba0b3c15181f707521f944b58ccf108a3db457894e1160d50e629183988f5b1eb4170943aa06f4fc417f8291206d0e46a1e82650b3e12dc1998fdb07220e8aa02c25d28754e6e02280410af14dd649185729b231a2434a844c981b0a4c37145f78baa17da1aaca6716022b9454a8a7f149a073c1aa8c0c8bef17dc07183231b214d3e52d8ab9156a2cf45394d91840616fc6c8934f0bee080c2cb85cd09c616d42158b79083a516c22694870d2a382c69e954713e225d26c8c5f70d421a24325934f0406165c2ca85cd09c616d42eb84452a3e4ebcaa3897712ea333c5dd8d9128094d3e2fb820309c64b1634d86a708994426554858915753e6e16191089c1b0bf46c145f7840616fc2fb4b4f85fa504a2fbd34f0b9a080c2da842b0bb217542fb8b4f258a3364705857f15922b2c7cd8ac4969f080c2da85d50bb24b4470685cd087e50449ba94df227a4eba2fbc20309c6170403985f70bf23834a2d934f0b6a10ac17087b50e722d3c9ba85d90baa17349688e0b0ff625d45dd9448a6eb080c27185c100e6166407183051fb52d3e706945b040617e42fb84e30b8201cc17087b50eca0b1c9a785d90baa17342da8653087e0a8c5a792d126ea259465f4b4f8406138c2e080731c1a516c17085f90bee1ed4163865305461a7c21f87650e724d3c2ec85d50b9a0f1c5a7938ca7133f344b5534f9c1a10741018597290e516a706c20301c6030427185950b9a112c22294370d3a1a2c186830b27350cce1858261074d080e101801d0a82106420e8e0d066616a277ec36d2a1938363f985b11e321f241c9898486670ccc07183231dfa50e41018419083a111c19980e328b610642a0842b1c1a4d3c35686950b9a46e4969954729ee51329a7c08f269d4b7e69e93889c1b516c20e84190a82007c00e843f0d46175434493af0b9a551c4bb8ccf0ef216c4706806d04ea0bb416781f725be53246928bad25d151ee287877ea8b7175c2ed8018a8af2aec565858114995136959897712ea331c5dd944315d251345725443a886381453e544d95c6506c53c54439c0a3a145325441959228fc55c543984060ccc77e84190a82176c353869b269f4d3c2d853ed947e2a7c2c58a42947f15f42c08a3e8667080c20c8541066616a29efc8b91e9d4dde4c292e09c0f51647039454a397472c304524fa8a252cc64a892512b63db4a5a4333840610642a0801d1dfa0ccc2d88f19249d4dd65d092a9275d0cce2ec8203083215042d88efd003a38340a8806f066620b49ba84910c214b562eb92588667080c77e8419083a111c96a85410b620074706806d1e3226148dc85cd003e10ac9bb86910d564b4c0f7833328a54dde1018efd0a82106420e84470b62007470692d500de1132969ca9b16120eb496952d5803a10642a085b11c1a0544037843f25aa4dd62eb852d105a184296ac43f08321a1c34f944729754aa6a5287faa37f29cc0e78a5aa2130af41515037a11a0e7a7add1650e9a0ef45794efda6ee080a6f6c2e915d1364620e8d20984715fc5604b4fa7b21fec57c8aab15e21e7e56689770c3a11266678c28888f150478c89b1290e0062101c2030182111c2d48b4f07b1111e223946301821e7c10184491d0616c41c9812f217650dc6114d2b96ae2ae2611cdf108952d5e564858114951e7e22484470406030407187f30f3e4f7ca26830b237d1e7e1918e831e321e7c5ab8e832152) (ReplayFast.packedGroup 6 0x182a68dc987053a509c3258cde96372c6c0464b61818219724f0cbbb1b5d192e1ef8f348407030434f820313c2189c963902524aa505c31392c7204a495409a83f127fa192a4f0c2030c4e4094963869f0182346c4f09409026a06249fe942505fe2f447ed8b60a84b0624325c65d130e192c0f649e19a36080c313869d0d3e03044f082ff0cba07ac0f194251b8a2d861e4908d16c212c43ce84e90b2a1f22a12c627204a4b1c00c94ae93c3189c81292c713c22cd436f86e30e7216949a38189060a0e9a9a3c5cd002e005450593471265346e1018627204a4b1c34f80c11a365024a12941785fe19740f19416a6eb06149ba54258c4e4b1c81294090cba04d44c38b35284a07b41f893fca84b0a740f083a5061a2542a04c0151ddd346e10186270d3a030468d865d03d6078c17f8627204a4b1ca0493f3282f309c2a085430111502629d93cca6eb05840624d1b8406189c81292c70d3a1a7c06093751a354fce00b8019299d346e313865d1a364c4a9e6d3151e19346e4c386df0dc61ce45d283df279a346c09a87c7074d346e4c38d1b279b261c00b81ed053a337a9bac6270d3a1a7c06089e10a764b1c59a84730ae540963af9024a62b16f4a12504d803244b482652c7896e1d7436e4d1b826a192c8bf42039a361a7410185d52719346e10185cd0d3a4b1c6f08af115562be4566874d1a3630aa983d4112626254c9839524a62734043e6931906ae29ca983cba10ff61d349aa52c78baa080a85dd25121754b0e259808ca51b12cc00c5217a806504a85dc5f70af53cd67178f6d12a621145d08f349f4316cc26c908d1b232f441d282c504e1080e1018b470d3a1a7c6c88f5b05fe4e3434f869d018242ac793895317423e841ef9408a157469c3e4865d0a82078c4a84fa18d3e1a74793895b124a42ac1a1834b06ca03fc0bc91ca9eb73d6c1ef8305271a50447b6895b124a3e84855c1f72a4a32549aa4fa186860d2c1bb810f23953d6e9d38e2f0f9a254c4228ba1275e3cd63fe91651e6a3cf451189eb13560a1c5794f35944e27bc4d7828715f537fe2fb87c89b23080c29d869d19b34dd4a234c2182da50d24f8c29d07b91eae2b98be7124616cc09b85f71429080e34e951b01821a7c34e85bd0b8201cc4f887ab040611d4182854108461f223d5d08d05fe07ac84783310cba0d34314862b26da0bac3d583df274e1f344a98ba1280e15fc5688ac71e7a2b223d5c2ff0695080e2da93150f5625ac4bb87e51b920ea4182820309123f6c1cf859f0522308431484288f5721143d58f6d15e211545554c21873e0984175923293e31a742de85c100e614ec4f8908d05fe07ac3e483310c5218ac9b6857b1246308402249f18d3e1a742de85c100e616d46ea844f12461eac4b589770fca37244f8820387be080a4f8c7ad089e1eac4b587e50752337a3d6c53b0b6604dc130825d008a11a424847ab999e21147b680e3160d192e14e83a28bef18a431580408407080c63e8a8484073d6c3fe40e395e2326c57c40c184ee030410184e31b21030610185bf01c609dc2fb80c11b2a205ca3b87750ce201ac8ba820309c616d432587ab231e10ac66c844d25a21a6490b47ab89222de2325c0e304ee17dc0608d95102e51dc3ba867122ea080c2da868b0d1a192c8c787ab2821192e3458c690923150400c81350b65030610185bf04ee17dc10184910c9603042718541083216cc0ab801d027205dc9a6844d0d2220b4307464b8922080c2718fa104ee17dc2da842b07b242ac226844b0d2215042b992d10b8201cca1e8cd928764acc3f0896b198e4b0c70284938afe2ad2248c2770d0e1a34345864b0bee080c27193c3088a00742a084170b66055c989913302722ecc65a941684ef080c2df80e309220c8c249820309c609dc22684910d5a112c2a0801f003a4d341ec85f701c616cc2e091330272023c0bb82170c1e1f3c1a444938406138c13b844d09221ab4962844b0a824d3485583d91f4217dc2da80e3085616cc2e0813500e650f43bc8511003209743bc92b31a7a382c4f8937d258e248449e866503ee0b3c168943f0f1a2b92248c2770406138c2258541003a1134249934d07b23e842fb85b5085616cc2e0849128461eb4899813902ee183c41192d124fe537c5e3896b108a1f3498392f88f5b080c2718277089615048558d208923080c2718277089615042fb85c107b216cc00e844d269a42ac7d085b50856124409c93f3012205dc30787ad1bfe547a3d6c82d1c161aac3d594528923080c27182770b8201cc1ec90ab0b6a10aca1e8d3d09221eb471692b313e24d647058f3512aa4df43e683ff28891eb610184e304ee1134355849121560f6422585410bee1704039943d0b6604d400f934d1f4216d4071842b0ca6423417f839f05220bac3d6879b0c1e06747cdc3650685194e96886532a8a36ee1de8a808ca73db44aa891517764b9c63e8a788923080c27182772156285213bc2030b7e1244071832304ed0cce0bc84de85d73e6c10b42778406138c2fb8653066651742a0841909224b14351801f003a192c2d98157226604e40398091011e547c10b827705d60a8c5c583d68923080c2df833328ba10fc20b84190a8200742fb82030b6a038c2d9811f02ae04e4048808f0922463c6dd9087166a0944968941129be0eb45e38965286e))) (q (q (ReplayFast.packedGroup 6 0x16962d286a5071618a43e182030b7e1fcc1e783cd00e617f41c7932f22c616b425585d507de53422fec6a50f8a17f45a385d5296a08d22fec62b0c5217f44a485cd288916961c58dab0406030435b862b0c521f149be85bf18321fcc1e783cd1eda01cc4a98525174213a47bd85cd0b4a200c1ef89989ef71f0c5a385ad071e50da1c5c203018219741c582ed0d4a07740f38aab13921fb43f983cf00e63dec4a88b4725d317544e242ed8406030432e8dab0ef21adc24089870b7e1fcc1e783cd05da01cc0f68525036213a425585971f430fc498b438b8406030432e84811b564df47d086a503ba079c119823f13921fb43f983cf00e63dec97483df07164bbc2e685d5100625dc66794c727fd4bbe5a38041068d4ba64fa915f861a42be2a187c89ef71504a1a84ad0bf63dea7d0c203018219742408dab26fa1de435b89871f4207840d889c90fe60f3c71782ed00e61f34292895309d22e842558597208b0f7c3fe4fa18cba12040f6829d1ddb16fc3f94dab9fea080a4ccc3a7208a48ca4a4c94d278e250a499c3ef24a9165e18583a7059e04d400b44c1861a42ba240cc1903d62722101c0c10406120431384c11266165c214894f0a863e844cc89492636062492a44298a8210a2499c933133225245afd31b03125022260c6270616424413684c1096212dc36f81e100e61e04097931b27f924ce4998541131b150c4a8493388523e844a845978902189c060859705fe19740f193d5184d165e2408627040624cc4cc951f0b2e12e44a4931b0312441c9ee801700421d0c9a386a527c125264cc951f097216942d0859709624ff49f18b5e92672634240862704061f344a485410a86548425b85a722be24ca4a4c2030f9a120431380c108523e84a9084b71dda24cc0f093cc92672524044808b27360d5c9f986a5126526362408627040603044a98ba11dda26342a085432a4212dc2d38dab22bf09b49fe86df26361e026d5c5410a86548425b87c7011601044a180210f021d0c36f87fd130e0f7c11a498d8182080c2408eed0c4e10a47d095211b5612c425b826d03c21b7c78680730f024c6c4c64fa1861a04dca1d8b470b6650bc98d84b1096e01cc9ba80149b570304214808d01161e0436f8265279910a625c84290dba1434a8f44c1a12209b40e084b70dbe0b2c3c0448189824a74240484195fa2bd4581873b0c3a4e844df8a3512aa256c5dd892b128224946848daf1c221b147a68665029e13148af44818982080c5838b0909022a146d587c30c5218ac3268841129e2554a5787cd00e20d348474dab8982080c5838b0909022a1406092e90cb9120657e8af516061cec30e93a109022d865dd941a8903248449e89550cc61e2c3e6848106ae2abc3528a6c90832bd457e861d27422c0c5dd892b1a1250fc70844c184064df45b088410c2636ac2e6954712ee25d44bc8ccf125625047d089b713ee2bc457f8b0515f2469c07191e50dd6029c36186c50f1613b42608411094a06a47184fa18b9a551c4ba8bbb12ee333c326862b0c520bfc9be8be9069a0cbc195936d07523e843529355252a4bba7d0c6290c564db41a690949b570bfc9be8fa11b55311662287fc9f43193431586290f860bfc7d0834d211e01c4a579445011a022404586a526e53e869be87cd12a62e843fe83df287650da420cb6104064df41bc80c10cba07a47d085cd2a8e25dc4ba8979199e24ac4a093cb15e229a457f8b0515f2038c7ae86eb0c3a366c36186c50f1609ec27684c108222102474c8e9114d4f2e060865d03c602842a0853b0a864d8c04493caa96b03b497c4fa196c2030432e81e303d60bfc10192e915fe2c1457c86eb1f42150c8554fa1960a52bc4a89435295e254417f85b51f42167c3f0842912d6113c66780e2a5d307a435b81e303d64ba49eac5410a76150c9ea52e9a5d252be17f81371f422d1a974d3150b5a16a40978073095a1354022803f092d346e22f842896c3080c68d86a516c24ba43e2937d295e36ae57f8b0515f2469ca1d8b4707be16d46d587fca95f1f143e1937d288a04dca1d8b470b660f7c2da89230ffa25dc4ba8ccf177615cc7c2cf8522e5511631586290f8617dc04680450112022c4a5857b2a1d2d8668d86a504064df406092e916c20f7c3fe8975177624aca228af115fe2c1457c93a70c3a1bac684853b28ef50fc3615445a88a19740ee9315168e51dc2a0853b278951de98a8b470b5a16a4097813500e612b4255939b01164fca974c5cd2a8e25dc66792e928bb2bc45558aff15f237d42ea8acca5d31734aa38977199e4df488485d5298e4ba25b0cd1b0d4a080c0608b610f8e0c2c186865d03ce08ec119945d12a24c54a1a545d8f8e517498a85aca8bb0c3418587c70ef204bc09a839d00e60b3ca2e9476a89b1504a1ac5ad0b5204bc256807296c3346ca268b6103ba50d413893630f9151de4a5808d209a543aa2ec4ad28a74c542d4544d9a360304a22c1e70cb950fe2da84a10b51346e101937d0c96346c30987c50c5650dc09b943b074e3f6c1d085cd04a209c41d482c3287e2bfc5828b6b15f150fe5f4834d068550ee09b8b471fb64c52a1bc62b0c521f14942c5f7250950d61d3839f286304bc4f84d1b8406346c325c64b284d346e5b082031a3607b41858987073e3f7e7ef83a6a84b22847d55417a62a) (ReplayFast.packedGroup 6 0x17f4386869d0d3e1e143258bd7160a2aac5408a9705e20ecc5348af10c4e1aec31c83e5252a22e466792ed159a115497789e515022a5c17883b3145a26dc3fe866912ea08745dd88c1063a508478187e3029a134c76552ef91722d245c252ed9192293c7a78abca52b230c4bb83830ffa347e1288d1e97af14642fe870d0c4e4b1c34e869f0c962f5ca6b93130c4e27948dd503b83723de277cc3b305e20e0a76eca710b0629d25ebc53b0c4e2f5c2ea88c91df23b7439c86dd0972248c928857b01fa51c40204ef99472163452d4edda37a0d5c1b08a3a9d27163c51d4bd7950e23242c78a3c93cb1ce44f245fd8bfa1a745eb8b07266a1a74557869f202e0d94610c58f14a52f5e2fe869d0d3e2f5c5828aad1842405c99e4c2186ca163c5284bd78bfa146434e869f17ae26dc4fb8a2d15e22be45558a970e9a187461093a7159a30ac4908925177624ac4bc8f9306fa2a5c51689f7136e1f943f184d30df2390c2dc8abc86fb0ed41db837d1d26390a610caf115f21d345348a2d136e14ec80b8d25069a0d948d38a4f014e34441d683e512ee25ec667884b01c63254202845308a206447354bd78d3a1a7c5eb87cd069a405c6f04bd78d3a1a7c4ad8953124a2e846108a6314ca29643a68c9b0ff630ac22785cd17ae2972610c69d1dba257c4258953174225545dd869f1df22bb46109525202f0bf429d8d250c5218ac32694fd250530861a683652966292468883ad219610140c9828d17a6308277ccedd12a62e844ad892512aa3be455390170b062b2280bc53b1a4a18a4315894d01f64a5277cc74d0c3a326c64a8f3d0e9e1fec01e844f09f20fb42e68bd71df230ac2b38457132e283c7c082f91cd53be61f68a1710753b764a98ba112b624945438a9115261d3464d8c2b0ff6113c54585cd17af14ec85d8d249307114c1f6883a8c97193c13b45fd8a321a7c34e85fd146a26fc57a8b0715362c2457e8a6d150a0bc41d9835710861f344aa8bbb17d63e0467f90eb1cfa153c6dc8edc8bfb2f5c2fe864b15e22be45408a9707ca0ecc9d38f3d0a7617544ba85ad1182047c9cb464b8c9629bc8b28a7114aa46ec3e683610b0628ec4648a748c97192c3e6835706b2296451c85831305192e4aa8953108a2eec5f588c117423be467f90eb09a6192c80b8a650e9a344280bc3b305e20f9473e83571e7a1ff43ff8bd3172a36e451389ef20753be64ad8925150e2a4452b8a9306ae1d3464d8be91856113c2e68dd51515192e3258aec8bfb16d42fe8b0715362c245368a8519fe0d5c67445fd8bfa2f5e5798b0515322bec5358a8307ca0d5c5ec8f3c8bfb16d42fe8af115f2508454b896507ca4c222fec5b50bf91afe538858914e5192e1f286be8bfb2f5ca71451984061b9c32486510bfa192c38b8e030e3204bc97783050a321a9498a90c107523be45788aff160e2c1480b8a689df33db44aa8bbb1df21f8c5844ef992b625044aa8bbb0fc62bcc5358b0105b61d0c3c64519942a0c14977813d0dce4c5477c89b713ee28b45788aff160e2c145558a81159a36ec3a18b1f202a25b44b282d905aa25045d0878b039a3e4c28c4ef9a66a20b499f812f0dce4bb42e690c107521f8c4b28ba10ff64c6477c9524a5db04bc2d78dab096e056c97652ef825e0bfc846940321830e9436990c0a58736ac0ad9416a18342a42d887c70a8214ec1d2826d27ad36ae78685af0f8e1b4c1d2493382b61832325c5fd0406194432486e70c9628546d586a5218201bc26d84e709c24b0c57c8a69160e2bfc16d89331b354b0e85482ff28260ea4a9792cd0b9a551c4bb92a7908a3c9a860c733211a4fc4847806d052a0d9426080de9b57285417f87790dce1adc9c691ef293a136c27384e1075242a48608999274e16a46d583df0a8255344a850c1a1821734aa3897712ea333c5dd87e322e5456e3e68ba31ef5430685485af0b5204d42a0853b08ea144486093c49ef74df43fe49998b9a2bfc5838af9195a25dc667945c908314ec66c464b8bfa080c32486e70c961a9450a938d13321ccc03784db09ce13841ee88411b561734aa38f5b92ee25d46678bbb22e6386e58f93fe9b570c143bc85af0b5204d42a0839b08ea0e64a2f4999852a0a84420c305142a0e7c9c683df26fa4e9c3fe897712ea25e46678bbb12824c648b98abb1426266c9538ab88c970de4420937d0c961ccc27384e1284e38bc5f489338b9a4b32325c3791082192c14a82a119bd21065838b0914da528442087cc8bfb080c32886490e1a1a7c34e87230e4217f4397479fa62a181a2fec12f0bfa1e7c17f908d1b223714aa483a48f3f173450a9307275d17f63d187a10bfa0bfc9f8940302b218322fec12f262a16b429d8f5a87234f745a3438ba5864d0a176c5ed22b5080e060820305da189c32e8481071617f4214839113923c3c1e78073096242a4a9043918c4e0a74a1783911e1d17f6313869f0f36261c36f438b9c361fb2176c38b05da16963528aaf160e162456042ed85da18ac1c58629129e04dc3e282030b7e30643f98b47079a175c2ed893313310bb61c582ed0d4a28549c6438b9b56080c9be838b0f8a18a431585a515e22bfc57c91a70bfa1a943cf8aaa92931284365479f8b7e2d1c2e685d50f3e32b22fecaf915e216fc60c85bf168e17342eb85db23ca00540fb83ef2465)) (q (ReplayFast.packedGroup 6 0x1c5431381e31c3e12c48c5425387022be438f8a970bfa2bfc578937d07ca34444bb897512f225ec66788c11282212c0718c9503ee094c54082fd1b661a940f493a7280214ec7068b53230f23f4314936c9b672bfc28c864b14d20b6c3c687930dce144c77683a91c3e100c20385c309d20d341ad818d095a4cf452781e30652045c076895084a728b44fb89b705e24e641d58e53070629a415781a904a61a940ff8aab111e3c8422991ac87031c7c28c864b1b660bf41c0836303d20cbca4e83d31c3e2f042e1865d0f8618a431591b926da12ac11a88fd22c62fda1c0cdb3070225dc4228db4870336cc17e85190702192439486511b0652e484443818e3e17f47bd945125521adc6d9937d0a32192c7768e1f0b86149427484a107013cde6888a88870352cc1c08db58f9a0d3480b8f26870318740ba85cd12aa256c49589250d861b2c79b8c9b192a0a0415881a909f24d0c2b388d307022834a1282589b6736cc35285fd0e3e461c4bb8db4a30f482c7dac845199e33f49ff4db59b6a36ca7d3cd1114dd36d638f85fd1ef61a94a35920b0b1236d26d9c5fd0e3e1adc23d8db29dc30c1c6c14db3a6fa52fc7b694c127b2256c4a98941124a2e847a48f7b1a2205d492794b3056a274c52b861d0cc60b6c72d84f90f1a133442d8f9e8e3f146410186491782194438f906d01ba383497c49b18122176c69f471f8a32080c5e083cf0b8a04bc2fe87150e56192437389b10d4a0c1450a83a50742094416283df07e23b849d380170bae16bc250937d0e3e25d449586c7267d359e25086c28e3f3dec38f9546936314641018bc1079e04bc2fe871526fa1b9c4d88af115f2187418283a5074209441ef86c51e7a2e96497897893634df418283a11c5e26661ef8ba50f991c7e2e683df1b6616b22fec5190abf1c7c2df8c8c8a33157c2fe86a5155e2c1c9958519260e17f62af85190bfa2c1c57a89991362189c679ce0d1847308c56849b194da2c2454d8b03160e27fc4df8a35150a0bc41ab83b310861f34990895501a603345dd8beb0fc633fc380854f1f4e3b8a4ccca6d16122a6c5818af515fa4e8439d9030930725ac4b68ccf12823ed467048318b7216dc427455f8c96260c6b3855f05fa0d8c418455f8abe359c3528aab1306189c57885fd15fe1d0c28c8a97160a192c54089b1133227124d8c34d1a222d244ba49998a76157c54089830c4e146454b8b050bfa192c4cc8975177643aca1086e70b6a10a467989b10962513ca04931b1e2628044fa4d678a32157c54b8b050bfa2bfc534899912f6212c8c3834d075a359a8c3c99912f6212c2af85fd0a322a5c5d68a8105fa29a44c1862715fe192c9978429267a07ac0f1918b12a212c42a1807301b604b419680c5075203b452782db07ca0d6c20149998abe17f428c8a9715e2539457f49838abe2bc42fe8aff0e862c1428c8af9230e1a945558999130607a417e836306560ea4a988df51e6e2b324c1caab15f22bc457f8743152e28b44fb927b12d625946678ba101c637d4aa387fd1f1e260a8c3c5fd0abe2c1428c8a9714d22bfc57c86eb15e21d0c818437d977624ac1be8daea0630eb491f4dc38a7615da2afc5190abe1a94989483183d2189c6e1865c8abf40c441882fd0a3217f432592ed0f9a0d3480b8d011afe4d642af8627265e4cf49a381eb03c64c6c8c3918b269750ac36f53478c4e10a499e903b03c60d2494dc0ed0081157ea9e93350e861f342af933f12ee25e43758ccf12821e3410f8c948abf54f47bd9547266a0fb41f5933f0dd64c5c9a185630abe4a6c1c09128a687285c4ef883aa67f4d2c564533d85fa197419786290c5653f299acf7f15954bb699e86271c1a4d644a98ba112aa2eec32591bb267e3ce4313865d03d61ce436e84b100e6078c21485cd266a1d0c98a91fb25da250a99fc6e721954cd631384290cba1b7c36e81eb03c625fc258931500424d8c99a533d92a62e849be8d109e6f14ec7068f37217540c628c90310d4a2a1c2c1920b151540c628c8a99106217f435b8a5708f640c43e6834d202e537a818ca91152a1d0c50689930c9625544ad8953177624ac4a0892517421ff43fd85cd2062189c7068a8b1f264cf43738fc30f154cf631384290cba07ac0f1918b262a243c2588543266b4bb4039503195221d0c50694c9152607ec30e86eb193634243618fab262e10442629030a65f194438b9088a633187c3315317a18e13e449f8ccf193527965438589151120c628c85fd1062189c98b86a513ca502a81dcf792076083ca1653178a324c4e9058de096932fac5dd90eb170a1b9c5a448318a3217f441886a51bc214642fe8831260f1a94905c5d5215f14ec6ea857512463af62d485b30b8244ca418d3b310622eb4990940b17af23245b0c58d1475279629d85d51baa1f2422f8ebc906352fca608a5714de0d5c3e68b6112a917f628c864b0bfa189c38689e5106219740f581e3231612e490590af129d20c65848a9b0d3e1c34313864b150a0bc41d9865d160e29b45428357038620c24f2c5fd0e1a189c28c864b13ca19740f581e3231612e49838bd712a14c1e32589e50bfa1c34313865d0a321a7c70694df1a020d7498353098c4e3492983c6270e1a078c3e683e5174a1ce436f93ad12fd4bbe8fd8d1312854bb609685ac97af150c68949e58a32) (ReplayFast.packedGroup 6 0x2d4c99f858d0a7639b45254d49810a35224c0c28d13011b2600581f908b6199a1bdc4370e0a18fa018c03101960dec5318ae10d9246dc7448af3229a39c28dbc95512ea1f343ff834d06c20f7c52482fd1cc254f2744c915177638246998553156d1b265708d3d1d1225543648af3235f16fc41491dea35b04bc2d6514d87be52cc17e83cb1b1e226c09b812f122230644e48291242d3a262e687cd06c2292476c953c8d931bc44d58a23122a2eec49590ad1c1234cc6438289038e133c0a7885700c2229c477865316da1b243a983ad04b1194e27b903886f700c40658d3d0d6a11ec3a6865306f63a243fd8be923ca25dc0fb884506be28e48798f269cb31fec4ba892b177625dc6638cef215a38246438b6d099e0a240a784f51cb240e2744ca07139617347448e6b06be28e48a68ed91e4d45363a68953174234447fa8a569cd71d343e692a112aa256c4a989251742326c79e84f907ce05d4040885f112223840ff8e6b0356234a744c5cd140e262c3a68a6b1d121f341a68f731242326c22785631baa29727b9c9310f8e320a744c95512b6254c48a8bbb124a2e848568e091a66321c64d90bd1e7a0a24267814f1f610dee69e847b06ba0dea498c915177628921bdc74d061e1f349508be912aa256c4a989251742326c1bd89311a223fd450649319e7a05d427c892b03f207ec01d874d1f56217c45088e11a2239ac74488d286f71f344a98ba112b6249464d895512be212c3a692a103f62fa41bd89309d130bec02f82591d1139ae27c85670826116a1bdcf3d02ea13e448a8c0f03f207ec3a68c8907be24ac01d830f06f62c5c04c809b1462102c17e8d110de20ea48a68a0c86f724ac5dd803b1d8e234c17d837906f6321ca2a42fb91aa228417d49318f9a25545dd89150e9a2afc5098e091a66133c70346538196298401886530d691c2e27282768ca711ec55a865306c2291c3798c95240254d2379c92512b63322329c9e7143e269c3a68d3d0f9a2fa44ad8953124a2e8464d874f1eba3cf427c817510be23843298ff31075194e55a80090afe116a018c0cb1a7a1e1432987dd0de6289c4f789af15c62bb453e8a65157200b60e783570f9a255448a8643086240a4268895b124a2f14018895f1096254c5d08beb1cd61d5401683e91ee500b61ab885b12621c2c02d91b705ea00b27b9c28d0e1624c449a885b10ae05b41dd84049cd7073c1ab87cd12aa2454321843112b624945e2803106ae1f344ad89251eba198c3328953174225545f487fd09f205d47d58e6b1d8e41da379c0cb0ca61bcc53d8a6306ae1f344aa8beb29f23fd45484f3582ee3b560a8819c8de7032c7b6895b124a32544a98ba11e7a0ad43a693d9193613e401d8bc512aa24ac5f589151c5e34f476a8c0f0de6282452a8a731f563d741f28c891142235476388d305f70bec00484a50d861b2c37a8fd28de70ad40ba84f900763ff43798a0714b6216c0408c89109e2244069801303fd1bce7fe82b509f23e241f29029039e1bca76acf6d12b6249464d844f0e9a4f642e68dd52a71381e3e689531742256c4928be90cc61ff47d5840d11ba10e26e4c4f902ea20ea5b1c1cf2159194e0658d3d1e6a3db44aa895b122a24ac492865314622bcc5748afb28aa29aca9193791506325464d82e906f20f9c7fe902909f21bce7d586430de6228446a840d1fa612945b14c8392562eec699943f16d9194e0658f6d12a62e844aa8beb177624547178dc919061d3468880cb1eda25545dd8e2f122a2fac6e48c831e6a194c5dd891505de0c147c094491c0e1534544465381963db44aa8bbb1c5e24545f58dc91906256c4928f3507be1ad42958ed50ca6325464d81f7089e0d0c1a583770222125a76ac53b0baa23243e48be70ae60ddc662842301fa118ca324dc99a7a2b8c53e8a651572372497183bd039e15662ac831e990729ec6418ae08ca7032c35a842b04ee194c9e487a10b6a173495b49838e76260a4f0c97523ba2782768c0fb08be01126d9cd1105b63b444bc4cf3a4ca3b545204b538baa4cfa5a6caef192a2bda38fc071242516968f7934929391466580914b1529094e3e6820386ba0d7c51c40cb84a62c1c28c864b0196189c38a82030cba2a6c0e18381150a33f45a68b148197094c2d280ca8bfb20cc83740cb84a62bf458380cb0bfa192467945fd84a617f45818af50e7629b438f8a9b0d6e11ec30e8b0713fe28d428c8eed0752387c25f8db512b6257c4a089251096396c3a78ce1247613bc28d83e316511c7e1298b070a32080c5e087290ca24fc456080dd2915032e12985fd160629b416d8b0706ba1adc23d8af515fa187439d89ff137e28d428c8a8519fa256c4af8941124a212c72d878d19c22cdc26684ef0dce1bbc1018eed15360ea48d782f11ee6104c42183e30a36032c5604381870236ca129c5190c9617f438f82530c4e1c54214865d16a62bc457f8743235a1a940ee81e7155625448c589c90a8612c4787807302aa4ba42d651ad94d22a5c57f87151dda34441f2838112f653ac5404b538c96146412987150c4e197438f8b530d4a07740f38241047e462c4e484b11e1e01cc0af815b2416047497c4b538c96146412987150c4e19742fe871f16a536ce0f589c91e1d2d4e38a86271dda0a741c0898703da4c8436f83070e72360ca6a4381853a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c54081cf160a2bc435a8dbb069e3c047328b11957a2c1430a8a2d13ee26dc5668531162218545988977182641aa598c8b91f3a3a04459831f08620bd459851a1861a50ea8a6ca6915ce2af45408b050c2a28b44fb89b71b760d3c7328acd0b9e1744298914d162316dc1bd8b131621453678081cf0c2a41ac45c8ccf1f3a22cc18f895d08620bd406991a0a0d725ac1438d4987ce352280fc8b9050d3bc63aa84590cc5149e01680cb15ce2bc429386b496bf32e4430c1f70685149e55e86bb160a18545348a2d13ee26dc780852716be2a5c89f8f39227a1c144bb89750b72333c030885311de39945668861094e13d43aa86629ccb175421c48618c2a14c446982f905ee20dc218845710c1346e1f883ef28112d7e2958e07211a407c68d85db0bae50245af826b0c6a18cc26089508a4f149c5828abd0b9a3c0435d8a2d13ee26dc68d8a9707ca0eb473985b90b6e21447d5897712ea333c4ae8ef1087239927d5c3e50b9a28b44fb8bd30ffa1d5c58b85d108722b32780cf0116262f5a778c91511823c0442b8851114e2c5c0b88eef870e450c1c24e73952e0eb42e686bb0c2a28b44fb89b70fca539c4b5896509f61d5c663837b08722b342e88531162e22c446a82f905ee129c4198ff30862218268dd08d203e0bfc68d8b4721864f9c4a884b70c6a09b481283a5026a3bba68dd31504ca2cd426083a512a2167c84845598c6612e468d41078132026c204403189163752016c03101961ad4083802d14c62b840c185590a4f149c703455995e62adc1ae8a191ce625544a98a91122a2eec5f58ba10ffe0f7c1828221075242343f187e514f63aec0e785590c8500b6018818300593a7e00a8ef09d1313bc331498b844236fc95741739c3e1fca016c0cb1d12041c0168a6b14b6281c4e5898b02e60d7c74f41738f9a2fa44aa89530eaa1d5c5dd8ba117ae3eac3ff402d86ba00c406586b50a56381c08381730baa00b446fca1303df15fc50b402d8f9a254c5d08f3912b624944ae861520ee255448a8c0f0f0a00b455f8ab1151241247808f9317d21ffc39c83df07d22c5c1828851027a2cb4039826520d63f6a016c7cd0c2a256c492907712aa2454607895317421aec3ff81ef1e0200b20b9c0cb0f9a257c425895b178a00c435a810702e6237a80fd08d05fe08861d0839f025e08820b9c173237d237e3e6895317423ce44ad892512ba185483b8955122a303c2958e0711be2afc54490491e022fa460987ff0e720f7c1f48b17060a214409e8b2d00e63a747ed8265026e2cd44b048df8c2a1f344ad892520ee255448a8c0f0a56381c35d8785203e3c0401688dea03f1f342958e070f0a07be4ad892512ba185483b8955122a303c4a98ba10d76304c3ff8fab005b07bc0168a829f572eec8248d48820f00c40c180cb00621ad40838faa9c0f1c440608e069f57173421c953c9c2f0dec4284107819600c435a81070b9a10e46804bd78e0e2d4e1df87e2887314ac5f380fd252210e438987a10f3d270e76c8a50930318cc4e144398a7637542ba846308be03eca38939a820f286406586b5229a18542e6803112aa257c48a884b04ee2f5c1878439020e1b224aec1fb0eae32e20f7c3df28aa0bfc846839f18c20e8413281ef0ef60cc2364cabf0d924d6246fc95f1096255448a898090e7134c31f46c9919208762c68a50820f14ac7038107043910e61ae817385fa026c04c84390811041e4aa904912a62e844ad8925217a185483b8b530ffa2f4c39c857f203e05b41ae85cd02e6059c4aa895b124a257c425895d10e6041a110c26500e5041e48a8f010c2a41dc6078bbb08f60214204840510a2213c1d688df0d9239d446988590156029c004845b0cce086c1108641020e1b9c70b8a8b14863eac98a80730336472a7d5c2651d3a2cd44b14e179baa118c22f94710089381e38884b111bb16f42744439813602641ef83e5081628341d4839f18c20e841328137262a430c463421d92aa41244a98ba112b6249485e89151e02303c30a847b043a0d744a98ba117a6284c4ad892520ee10e455885d1162e2144052c95f109625545dd83c1014a1f9221cc95317422f4c509895b124a41dc4af884b0b9a157441d816702da10146ea83a9075a2f9c231845f151203ec0208e1707de318210eca130c2a256c492907712aa24543fc81751972198c27c8fab107623742ae845708722e6410e8e06a0932eec48a8705209244aa703ca1312aa24547808c0f12be212c5dd8fb108720f045cc8b11043634ea5ebc61512b6249483b8955122a303c5e286bb0f0a46fc5eb8a83005a2afa5ebc61512b6249483b8bd71c0d41de01e803b0ccd2f5e4a98ba116a62f4c23d857f20ee29d47178bd6a0ef18544aa891506f63c04607895b124a2eec0e780830c86214442788530862237c3648e7520ee20da5ebc955122a303c422828717ad2d4e30a89531742256c49290bd0ff205d465c866300762d4a8dfca0906ae3e22703c9531742256c49290bd12aa24546078bbb108a185423d8a7313b646fc50983572096190c70387f9050d4536065914ca36f272478641838b7e060a8a6c5cd156a15fc2c68ac51db2291a744cab509263a22872c4b109d13a2656288c919af16345234b5389f2407a041c3c5010500c60188b5284ef10ac66b82769ce30a448724b539572) (ReplayFast.packedGroup 6 0x4992385c0e3248a032c01686af0d621c2c97c42fb87a65272112c5bf00de05cc1e9806d05fe04bc4c582fb1b560b1413685d70bb60892385c04b24f6499469e91ff1c3e1c2c70f8525079649ec02585bf092e4a4427486e70fd64a2474e8e150a8216ac8dc90eca52312ac2568478a3ff16fc3f986e7293a07948ff9289838607943208073122614945c18497266a39eca9e52658b7e267406092650fe549ee1b780dd03363742932c5bf1f6e387c3f590e58a4a4392922c0e3019600b435792450d6139ae7358be8a307460c7db52458a7617546c485bf288e0f644649245249f360c1b18dd5198a108c31b81b7164d491629d85d51b1216fc2d694470ab212c470f81730e3a26743bd812d0662076c9cd4dc39b862aea91fce6b1b25484e56088c92335038e01680e3019638b461180cb01c600b471688c92a55480e2c68ac099af335c55a51ef8a261e2a8f5d53d156e16344648a48a3832324528858d157d42762a0854323d5408e3fe88d3056a06ac84e4dc38b1a2932249c26d0381038e01680cb1c5a038c2ea953d2a7247bc70b40e3805a032c71680e309262bbc5708af3251e29ea249c0e3005a20b40658e2d0d5e370c5748ab514f2480c4aa849317762b1463e85b52045370e70b91ef019600b43578dc3105a408e01886069b8738b42da91ef1c5a370c3e6858d119237261a98a3a9b87157430a895512b6254c5dd8925174241dc6e18b0114621d0c6048c030ffa37243fd4dc388661f941de8a7e81c700b441680cb1c5a1abc35880e315de2b845798ab7204616d4a9e8dc3168e0bfc29d91c10b5a3a74097908d2591408e4ab835f0afe29244648ac681c700b441680cb1c5a1abc071902315ca2ba4547874329ce124c2da8dc31589482e58094e51531408e0168e17019638b481191ef8afe1c9a811c02d1c2e038c41680cb1c5a1abc6e1858d23dd370e29d860b0c0e122c6e190230b5936266c493e8a3df00b48f78975119228f4a728a4ca3df16d45dd88c9147a2f1c52840e3805a20b40658e2d0d5e1ac40718ab509262b1429d91c11d3a423c1b78cd681c7032c0168e2d0d621abc4168e170afe038c39387cd0a760d3474e908f238307940ed9315286a2d1ca854e9d8b7a14943034e17957610cc55f40e38afe038c393cacb08662b3a071c61512aa245413b895b124a038c9be8663089e3752071c53b0ab2038c5a3860b0b5a3c34965950b02ee0f1c0f28f570c6a4cec63040e385fe17042de9315211a079413284c1259100b6016929d01c510e673a9289105d038e01680cb15d610e43938a9b07522c1c0718a851d0e3a7453640e3a35e038a393cff501c510e607188291941038e01680cb15d647bc4b580e30e4e10e23d1c1f725411e8618591c08e4f2c241d48c8715fa482c70b87a10f460a843934e1796120ea46438afd21862d1c4a78ac1160e385c09a85ad0a76466a905cb09075216d43f240e381c610e6065802d161247bc4b58a9b2196384c5838ac108725312900c00705ee068c1c18e0b87120f8c0914439958210e48cd452788ae218a071c0cb005a47bc4b585272402032c0168e0b1582482c0718b06a417154c96b5201968e430c4a7826d061631841d28181025e2cb470b4527961216d47058bc70a4e2a6a8f7c02d160e21149568e9d8d56532a705cb071c162b02293c5c1262a2cb474e82650a4e1d743af84c124aa253c09a91dd86160e92705cb0915d6384c70587e1086a25ac55788450d564ab274ec2650a4e3a74260894ea3970b141d051c385e222c28dfc4a10b5d154648a8beb0aa2234a8b5c01b01bd45366629380a1bf42a44b050c187560d4c2014ff1860e437a739cf3914dd381e2948e06805b39cc55e802d0d562aac2c5857d149e23245664fab94fa0ecc5494f638e0e3d8a739c02d01c71aac0718de09b930ad46e44e65811a12f272cc47f109d385e31a92c71823304400b4cc3803e18cc9224c118ebe51c2588c633097226f2499c7130e4f2cb40979315126636aa35ac30d2876330c00a45278c6612e4963902509210bee17f916b00e5060e3e1859b2879038e4648cf2805b038c0c1872713921c3c3d0802d01963fc429340e3805a032c5738b0501c600b417d8b050196060c3738ae715e21ad45968b11227e2a5a588c13d14d22c1455e8a97145a26dc78090cb1ce625942db8ba110a23eaa17dc02d160a032c57380e3005a060c3d08713165a1c440658af115ce29a4608812f262a0bec2ea8e171502073c5828f011b760d3c5884e1785fe42348604c118b9a0bee09793152585060e01680cb05f6060c6088527952e29a45738af115f21d346888977117227342934c119fea0bea0c1c18305f5149e8d78a8085f700b40658ae7160a149c071c2fb15e22be43a68a2d136e39643fd8cd101c50bee55e8a6901962b9c5828af90de22bc43a6914b152e0bec66d8b1396262c7a17dc0cb15ce2c142e6837905f6399456642fb95e22b9c57c874d160a3c0430a8a2d13ee26dc2e785d10a620bec1f38b171142304412c8f5d035a3e044904c118de21b148e1892d0782331c70b42fb95e22be43a68ae70c2a28b44fb8c111e7a10dc4bb8975199e22cc4958c950e9e3d7417d8b169ccb2bc457c874d0a76320c6ea892116eb113c0714b318c6a0c2c5ba45278a4e032c35a802d15e24534065802d14d2)) (q (ReplayFast.packedGroup 6 0x2b8c3798a47044a29e41ac8cc90f9908961af87cd12b6254c4928ba1166e07dc1b182248de71d0c4f38a1f04321bcc53c8cfd06a633264aa895b12a62fa44928ba119362cdc79e84f902ea0f9c811856710751bce1b78ab50de62cdc0fb822512ee211466442259e7a0f7ca2c82ff0685017602e8a79044a291c1ac87cd12a62e842df8ae115ca1d0c6888a8f023a267438e8991025e36ac2e687fa844b2b94570805d14f216fc3a1804b19fa254c5d08d11151e047438d899d0e3a2644097819b1b56175c2ed83691b0904762df80c121ca471a02ed26524f6335a018c02d00ba2bfc018811d044a2a040718a4f157a0344578874306a23abc54b82f1075646246884eaf8b7e2be4578874325f214ec2ea91ad0dd214eca2385d5094216b484c81351256067449e91ef0c11324630a8c908b8b26742e289910fe132465be80330c7d303e29d830901f615d42cc80c480630174578802d15fe089408e80e301961ac410c80310e3a4be4540853b0baa46dc54b83ab0825017602e811d1d39017601680cb0d5e089408e86b108f63244757937d1d661b9c10c8dc319fa25544ad8c0f122a2504492805d16fa1e343c58c09180607241548eed89de146c478888b03fd3abe01680cb0d5e038c112811d19221b9c4ce813d1d6611ec6e18cfd181f1d0c4aa895b122a25044928c0f16fa44ac7a4878b181207442648eae9db70d7c3e64eaf89de3b6a74ece9d1491324608e8225019600b435882190d5e00c469e937d23fe3abc4f589ab15de29ec5248aed06b21ba43e68eb71fb2329c5f489551922132427881c9125614bc84c88d32072103c17a8e309d5f11ec7598cfd1b864df47574eb396c229ca757c95b12a625044928ba11e9241dc75783590b1a48fc55c4eaf94960d4c91f4e9d8b1a2ada018c11d25f2032c01686af23fe0474060853b0ab243942ea94990b5a3b5401886088983099426045c38b8647143f74e6b99a23022648c95512a624ac5d09099195a12846484b7584a22dba2fec1370119047601685fd15fe047457c86e915e24df406586af0d62012c11280e30b7e3bb46888d931e7a2a5c2e683df11920da41828b75073e47142928e9d0fd603042749291092d2dd612880a312d22dbc122892d03ee333c64a45fd805a032c35882190d5e11ec112811d1a7a17f49be8b7514f62bb41a986e91cd52dd6065802d0d5e2dd4358821908f6089408e8d3d0bfa4df402580e3253a1ba453e8cfd12aa256c4a98915124a2e848718d110a4a47145494b75805a032c35882190d5e11ec112811d1a7a17f49be8eaf0dce2dd453d8aed06a639ae75b87cd1fb22fa44aa84c909e224ac28d86c311e2239c81c4b758dce032c01686af0d62086423d8225023a34f494e85fda6fa28a44f98aef14fe2bdc1a98e6a823b089407180cb005a1ac43578b7515e22bfc540811d1d65104e3a18615150227dc4db8a9707ca0bc4688897712ea333c45988c1180630242099397070602c40d482af0bf93ebe2e187ec823b012c7d7811d13393ebe2df87430c2a030487291c5157a2a5c1788d1112ee333c4598c090a62113c9968acc9d672dd40168aff15e21d0c06586af0d62012c07185bf1d5e1b9c4ce871d1d662a5c6888eed92ee25e46638ccf12824a52759c19b025e36ac0b285d70bb6035ca04826b074a1f1c18585b10972022a757ceed01c52dd67578b75075208940718eb30dce264494e8fae9d67032c01686af1d5e2dd41d491ff0d62012c11280e3018243948e28faf1d660f5408ec19b02be0da408e4faf944627ac53d8ab729662a441a982f10f9a210c4aa895301a62fac4608ba120423442759d2c305320a744ad8925180607dc7d74eaf96ea47fc11280e3019600b43578aef14fe18541a987cd12aa254c422891511822e8413b8eaf0fd626744c8819b152a182c2e68f389d5f0ea487291c5152a09041f282f11e720e143e185cd1d652dd68ff822501c6032c01686af0d622dd4385819b0fe61b9c944929d14f652cc548835307560bc43e6884312aa031c4608eaf02c94a76065802d0d5e1ac40258225253a4b0e46492b799fa4abe53992ad8afe29d294ec74312aa256c48a8941124a4a563c5851321c54a260cd806d00de012c0978dab0baa175c2ed87f10bf636141a687cd12aa256c48a89252a7a438e30a874304ee438a6c2c11b225a0c141f782209afb18543a18b7d122624545c1893d0cc635f43c54b75945227cc53f83530f9a25544a98beb11822e84385813d0fe62dd454a83e50756344479c8bd310ba2aea5bac06d025e36ac2ea93348e1726743f942fb86a629ea120c3e507560bc494a4225819600b4358870b15fe3614112836305fa038c2df8af90dd22bc43a1861504820f2c54b8d1112ee25d4663892b0c821b0c0e184a1271653fc5934241819600b4358949d005a032c07187f31ade2bfc57c86e90d5e1ac41208b74844b1c2c578802d15fe1d0c30a80e301961abc35885bf24ca01bc1128173152e1b9c6888977198e19040e182fa9b0b032c01686af0d62012c1b7870b15e22bfc3a1861501c643b457c86e923fe4a241e58a971a2225dc4bc8cc7199e25046c2528995fe2be4374804b0fe635bca4e8b7595e218540e181e50c8201cc489852509ca2e0c5ba8496a48b14eca2385d509b63624a3e8730a3ff16fc07150eda4f6) (ReplayFast.packedGroup 6 0x2cd4841465180320054838448f805a0454313806b1bde1adc8ab92110ca2123c40b4651805a0454313806b1bde1adc8ab864b102e0f7c872848317ee1b9c32885c1218649ec69287c70a864cbc9bb834d0b5e1f34369895503822eec865890ea4f73db44aa895f1776212c8658a9524cb295c53783bd2475455e3b884b70c0a4c548ab4de78ee2379a8f7d31522fe16a26f7c02d022a189c3258d670d4a4c548618def08e6508c8f7854324ca1dcc9f9808903ba197470186cd24df04a42d75265805a04543258d670d4a4c540358def102e4394241871723ff14b4679819b0c1147be01681150c96359c352931500d637bc2d485ad096214b49ad80729bdf192c04880930ee24b2c25b8cb71bde1f1c29d85af102e1b9c328811f07be4ddc9ac94df279e4aba8c8c50d2321327605e8c9d0b6613642d651eb8f861f1432685b30b524c2c2da87e507520cc49d150e39a4e16cc49194229d57189c29d85590aea1f24896817f01f201042d981b50d9a1972707c2911669359e0f38e8e9a2f118ca114cb78c4e438a4dec1e301111bce30e8e0e8c0b12dc4de44839c06439208ac02d022a120c379860526b11bce3799358890700b403586af022a1ac465b86051ace4cd439c8eab102625ac4b682cd24f24c341fd8cc7128200545a28d1709061e2a89acbbb1d55408ea3b87e09d57204c166927907f647ba6b3c7710a06143439680c11bb105460a88ce2996f00b408a880e8c0b181440949c390260b3475546d9896e1cda302c2cd0a76353c2ba8b69232244b208ac115157e4d642c689c2891f48441fc9118822b045403591eb0c0a4acc016806b0d621abc36c87cd069a34f48f58cb7102e1ce43be82c10596123ca119227256d123e227848f0cc6091449081c3122a2eec9a98bcf26be0eb45474cb78f9a0d34016806b226a4cd4a6f933f256e4be439d90cb009649ec811896d247e180c4978d6719c51b6669e91eb12aa2eec65b946d094216d4a2385a90b5e1f1c2a086d9223a1df4047945e8db348448ff88168c0b00b408a806b0d5e1ac4302877310121b643e6834d248a4be495b924fa99a03c417e8234a48b14ec2ba921381fa44b236cc77312aa256c48a8bbb124a484ca9c87730e72185465c82770cc607dc227822523de420c1a1823524de08fc020863503821b6413193152955484e4aa8bbb0a764bc42ac857501fa47ba302c02d022a01ac35886af102e44d490987cd25f20d3495b804b24f648fc81186030c0a430c671847907b23762811d23f2046046a91fc17b030a046a909c81712aa2eec80285b521860fec8ffc3f923df46145a290caa26b00b429d8d4f0aea408e1fc912ca00b1f843f283ad22692d1600a8017200a24e2137c4b116890456016806b0d5e375c28f81150e5a0304358935904de408c8abc51f01224bac9ad8ce2a04714146ecd15725f132de5dd892b0fc63554361873b21962a52137c5b5289225ac6679335267e54f497c8ce1009632da08ac02d096e1dc4035809104de1e5c39b86af0a3e3764247846302291e5e03784e719c5045604884b70f862c942d985c10c0644cc985811484df01ac25b802d0ee2024c04886af0dba1b843e1863504de2c942d9806d0c0244cc98583990c0615d42478115822a4be2071cabf0b022b3a035c02d0bb2038c01690230f2e01ac8d6c3fb28111e5e1fc806a81c700b42ec80e30f2e00b2811d023005946261fb91a10111260631392c681c700b42ec802d01c601aa0bbc17702a2512a071c02d01c6260432591891b561a7434f8f2712b624941fd83f9235946de26c85b2a35b0bb44079237002a441c00b80190e722534615894aa3131d6c38690e4a1db1f0c32692e10b594396313931b21c71b7c4bf865ca0472604176502190363322071c0e3005a1764411806b07f60fe417694089ddb0fe4a0449dd86ae27726d5c5e91b55038e01685d9005a038c3cbc3f300d5038e016898101c617642df87969b5714ec6d54d85953a2a7c53885312385234655b8ab11a1e2a723cbc80f0f2e2342071c98101c600b42ec8d851dda1aac81085b520463abe1768eaea0475124953896aa04314ac95a4eed805a26046f08d858a7636145f04eb387f22042757c80f00d61da4755c3fb223136ae0358d85a852353e2f48d4e99af0fd4598808a99931d6c40744478c6612e42234c918dbe1f141d34981904600b2379c5e9101d08962a08980823b4e6c077857481c700b43ad85d91046203a065c92512821d1c65c82a90f1901760668032805b032c0188aeb15ea18540168b03160e038c357847b0d62086402e8afd0dd21cec08e86f3150a528467e8ca71d6e4a847ec895b0392132411246f3a72a14ec2ea86f31b12493a379c36f0b7e511c92284db1c3d047657e873b0dd2185423d80c11582047454294a119fa329c75b92a11fb2256c0e48437044b2504492878d19c20b54776411d95822bf439d85bf183205cc3f9852509d2128484c892d199e33842bf844f265a2b4202ec03101962bac57a8615005a2c1c4ff8a3501c61abc02e86e7133a04f408e8a8519fa255448a8ac119220bd429a88d2823b038c065802d0d5e00c458386b121da54aa02ec5bf018243945608173150a52849098a53023a034454d83ab1d5500c607180cb005a1abc358803115ce2b84572874313ce287c10c805d1a7a))) (q (q (ReplayFast.packedGroup 6 0x375c07c82770046048412f4277804603e4313806b005a3bb435b425f8d4a5042090c627005a353c98a87190c0a097ca0440f980d61ac410c8023152e2bfc01680f91ada048207cc02301f201ac358802d0ee21dcc13b848f0f861f1c2a0853b0a8625442ac86492306202445245599392166c38e946e891f008c07c802d0ee61dc4a04806b0d62123c2df8276891f430c2d6916302fe420c11a4277804603e401687730ee250245788ae70c2a01ac35786b1152e2bfc58286fb219625ac1fd8abd04ee14ec4528e9b05e22a0213bc02d0ee61dc4a0483fb15e22b9c30a8cc704ee333c39c8a9723de01b4247855906c60bf45af4559957a2bc4573861515020bc43e48e9b0ab2420a07cc02300d62bfc07c8a970d62086401690330241103e17887c110ce231449793990de6047c8df405d81a6017212bc929127504865738af90dd22bc439d8615145a27dc4db8b0521960eb467a896b12da55145b5874705b2331c4a0892f04ae2f3c3c586f30992103c276903911de22240308865001a074c1f1812105ea4a0207cc0f9206600b207cc02300d61abc01680f90f863bb68ab8d8684df1f0c2cd826f0e6d03e6011802d01f2375e5928d87a4223bb440b40f980462b9c0358aff160a1bec54b85b50fc249fc4b58d871a4a0c3c5828ae715e22bfc6638bcf08562a5c30a86b104321abc4fb89b70c6a18cc4a880a7262a2af413c843101f23a6c17b916081f325440168dd724e203e26c3cb0515ce2bc40358aff0df616d43f0896b198e2f3c4b288bf0c2a1abc0168a8105e2072455e84311d36375c6a79409054a438c6c34e9b9d362b326c3c02d1b0e15d419f87c88e8f0b543a38cf4a1c71aec4fb89b70c6a18cc40b895107be029c77c8837114609f2869d30b0b65427628484bc82ef07a4a004023805a01ac01181771adb20742df90331d5635b42a18ca11026261484e911c9adb16fc40e8d6ca13b14242d74fb58a622b126f7cac70e762b2a6dac3f9102d36c622c8ce09a9f353c6c34d278122007425981390b65336678785ad053a30960aa8072966b282c58a918482ef008c016881d0b7e182c81987710ee605dc2d789f58d9a0412452c53b06c6493c84e46498ee219244ce86cd0b5e04a40aa945f10121fc2324c7730ee21fb43f988091aba08d489680412922553207cc5750c9203e48964873880610141538169114919262ac84cf808215d2247c7c50daa4fbc11a4115899e21ca011c06b091e008c35b847b022a2c044dd89fb14622bcc54c8a6b15f61cec30e835d05b61f344ad895f128224944258e5b0f1a33843a784cd0dde13bc28d88f111e6216c42883e3028d09ce57b8e5b14c9045608a806b0046123c139864913ea150c29d85410f8e3aac6da8955177651b42da8b35223a5194a618b4986ca03fa59ac5430f8e142498e85af03c64dda4faceab05fa34946da862912aa2eeca3691eb0b6a1424876890fa69212f2324c273022a01ac011848f0c96243c7178f6d0c9225543e18bbb169245c486546499d563db44aa8bbb2746432c2da86e70b5216b4284911d221e19243e4865d060e349c03681ec8c931f14314862b246509ce08a806b0046123c01686490f8615042a1881707be09cc4fa864b1b6a25544af8bbb10962cd499280212196078c6d84b359aaa3092324c02d022a123c03580230d6e09cc59a864b1a4a192432694b92679309657b923b14c92cd66eb85751b1232746ff49f595222a5452b8a930e7636d416d923084e7192c48782730f860eb47178f6d12aa2eec5a489f484e7243c40b83df075a3db44aa8bbb04e627d653e8daf14fd243e5488a9514ae2a4c4068a6e84e70bc45dd88c1274648b46124023822a1a940119518816b37bc670402380d6123c08a86a50c9600b405a853b29ae1f0c01181e90b4a1972011c53b0a821f0c0118b3503ba36c205ac06b091e09cc75580b50f923364035848f022a1a94016864b29ae349418383091f6a4af44878b3512d633fc1ef86e70b6a197486985a90b5a0e2c119834913ea12b48ff913299b300b4035848f04e63aac05a87c9022a1a9466c4eab8122023c3be40b5822a01ac24786a5288a19343e282731d5650041b180b526160d142d9850922393aae016811500d6123c3528273288a3aaca6b87c51f6a243c4b583df23d608d42848c9c9d57464464e90b70af509ce08a86a504e654626f7c44f284509ce0168817242209ca59acfb512d6432a139c1150d4a00b41398b35091e2fdc6f787c71d560b149b1904d83ba0702755c54117ee44b400b88fd004537be08a86a5005a09cc247806b07f237ba66cccd90b82438a6f7cbf707be44b48c2904d11fa243a59ac115091e1f0c314862b288a2cd40c093db0b6616f425e4b35805a0fe400a4273805a045432583df0d4a123c0358093166a37bc3e3931d03ba081432e81c1052a09ca6f7c09101260f7c3e48d2526c20cfc939890f29ad2cd608a86a5091e01ac3e1862b0c9a51149c194d7121e500406c92f8921f3ed495e83ad118625ac3f2922d25e5123e016848f0ee60454313806b1bde1adc8ab864b1d56194448785410a860224838865d03c62cd2838ce030d9a17049374b358a82150c04487c70ee6189c32e897f03c206c437193150962169c0398197282e20241eb816502160382487c6270f9247bc38c8e8f0522) (ReplayFast.packedGroup 6 0x894693847691d74df439d8afc8d63005c9b8437d86fa46fc011437d80461ac4351837d06ce405a1bec0230d621a849de91db00461ac435186a101f24ebc17e937d23d623ac4cb89d7141e2a745438a9f154e14c430e86eb13c21ff47c983df06fa3ecc4908ea091d747ac9be923124662a2c4cf89df15622974564861d249e25dc4ba897913c2333c49589410a6a14cc64d8f5d0de63c8441b845311d61292927c7fb0ffa3e3c98b83ed268548ce919857d151148cea028f978c3a37d44908925177624ac4bc8daf1f2e1b12918c6eb283147fe5c58bc903ee0f7c9f28b36a3b703e43588e8f004543ee18090fa996f0dcc06e819b254510a6313865d085207ac0f1918b096e32dc9b18d13011532de3c08cb69d1f189c351864b06ce0bf4692932f0a86150432e903b03c62dee0208b8a8d631ac45bd91db00452dee5bd8ae90c2a03e458086b1121e2c243a1853b00462cac9598573089e301c49089150c82070c1b38e8e96f71ac448780f9106a2dec5728aeb0e86008c8ed80f9121e2bac59592b32295243e011890f23b71ab4857490f8a76008c07c86b30aea15cc6c48ebd08c6117c89887c90f9e450431a890f268145069b689d496f7008c5bd86ad215e1ac286ec435155d3abe011853b1c021ab407c82fd0f9218cca85925101f6248c2398b8b0b660244119930b28012dee3588b7b165714ec77680228d63008c3588abf159e46fc07c8b0100462c242be8aad0d5a29ac59592b315f651545084b2b81f22c045848743004629ac90589791dda25043e18caf0dce458a358c0f916561cb495980c121ba20d47578aeb0d62452a86ec023064620844078eab223a2da428190dd0d6630ec8ed4eaf965603e40118eaf0d5a47bc2198e17155210d48a051ef95822abc21a93649d5f2cac5bdc02301f23abc9914b2b80462cac55a8b7b0646208440787730ee247fa5bdcac500462dec356857d15452dee07c8ae515d61d0c547802314c240c437391630f863bb2595c02316560dc45bd91eea45b2a2c89d8a8699f31bec54488d119f2432a8ffc3fb221e44b45c551ef80462cac35680f9106a47ac8b0c6fb08662b048b08aaea3d72b2c55d857d1551338e0378071096216f48f78ce29657008c59591bf90422fc24fcc9f90fc1340e8188a5a9657008c07c86b308f6146441ad0e31535146630a8eed0f8614bc2a185412a16067c8b186e70a3210cc53689bf13fe2b0481890cb0e8a25ac4b68cc711662504681837b05f234b42188b2b0a35146630a8acb160626cc4f98a291576146489f90cb0eae1d542e8896b162e331c45988350c7d458e17e903b17163ecc0c2931b07f945869ae8d22a1c7542454a4eaf86ce10cc7578af681f3008c07c86a7154a333655b8c3fa15e15f456340f9804603e461f8ccd0d4e42bc9d74ccd999a2afc011869b15d218543538aad15321aa441590af159e14c45f88a8305d20bc48714ccd80461a9c857869b199a455e5518ab5203f15f45624ccd80461a9c8579157281e185435486a7199a29646c28a71116a2732666c6a9203e0eb430a857d14ba29d41a782f11999407e4cd8a1313b6296c53989cd069e0f9480f5157804643b64158bf0a1c722c44898b7ea15715f49ce500d8362010a7d7c57d150d3c267848a5c9ddb0d9c70082fd29ee1f2484a863326d93abe3a682fd1ee624844ba8c951e7a07dc1ef8fb29d1f3b648784e2b95c6516479e4e09889e15ca07cc0230d361a9c07c8a9115c22bb455b8aa515e610d41d6953e81f3008c34d80f90d4e42bc6eb93bb1c122a9c5578a871c562a8a704cdd71a7a38245758ac50d624b94a2c853108aa24845b288d29c13375c9da86f11c122b445458d4f2295382621a8e0912262e0c22a8c9b25a5375e55f8a8915722ad456086491bad38ae40f8dd78de2452a6d5c43525cd359e9dc8abe9a9f2b443a68ac896bf2adc4e2c57d154922968b28a84903f2a9c3a68aae8d634aec575464995721d345604559812201bc2de84ab19c5123e91b8017002a00644a5857d12c103e6011881f101e1da439c82ed1b56204c34d86a71d5e0fec9869279220e48dc00a80f8824305ec30740f9929624e44a6896108aa1bc461a406b8e523eba011c06b004603e40908aff152e2be424785590d4a2aac3248aff15f22c143758af10e76187429d8a97219625b449786c309421abe75e8be68c932c143758af10e7618745668c2b08aa24845dd892b0d8a2c1455e85311b5e0dfc894455980d6008c090848f26062bfa247c12100d635b4016427785e244a212fc2f11ca6212c3e0412181f2192c011802d0c4e048438a8de70cba0e0412f89870dbe1dcca0483fb2019097e31387150cba359c0ee89c9198625448c5854309623362090c0f90c4e192c0358023005a2c1409087c70a82150c4a8825f04ee1ce43b88773281229a454b8aff20620fec373865d215606c41a18e2b069509de13b825f81f2048401186a5155614ec4e2412181f2192c011802d02421dc43b9940904be430c2d685a9026604a4258895100e60784747425f805a01ac01180f9160a04843b8877328122af439c8a97075a189c57f8af1145a27dc4db85b50fca25ac4b689651172333c4a090d7091e2b34298825f14d234948188f5d15021c041a782f11d320c644588853019a187c41b448f81fa2f9a090c023005a)) (q (ReplayFast.packedGroup 6 0x10ac227851309293a8651f8ac69ca3160451e4113905614ac945860702263fdc24e841716f1090e415852b0c1e181c0ae9315033a024404782430f721edc38987829c8720ac6664e359e063d4c1c24e2b9c2e2ad26ebc35101a23d541434d858a6235f679c8d439c6e25d2593c2fd0a86150474b900d164d340e05b815301bd333601187d098f329e43748a7c987f32bc52a4c0f86ce43c25dbc15502b634fc2d784fd0c192cae07d909481f335840358e1e8047008c07c8b2b104e3e925afc15b0c152cae07c8023138b209c2df8ca10fda387c26d84e1294e1e5a1dac82717e109be16d86e91b35097e57e86e9195e3f1c5be41d9904a4a4c4e491de81f3076401180f90d42333472840f983b22a4457983b514f60ecc12f8023156e03e457083231042203c13786ad154a10d44e287712a7e2bb24e2c821101e0b341519106921f29ec83e8a62876b097c01181d915e62a4407c8aef076a192c35086a3215e298c1918821101e1ce4166890f24822bb2487c6270ee2441c23b9071044a19740f192ee876b008c12f81d9121e2b1c13786ad16bd09be0ec8af301f22bbc57086fb04be008c5488a631042203c39c903084bf076455b825f14f6076457a81d9152203e40118bad0d5a30fc552425f81f207645798af515222bbc011825f15da4df437583b50d4609ba1dac02303b22a4407c8aef15ea2bcc12f8aed26fa1bac55b8a2313d626ac5708d3d138a1ab41b88aa51ee610d449e89752a7e31e4790878b029e0ed428b8e430ff927160ec8a9101f22bbc57a8af304be2bb49be86eb04df40c4531425f83b22adc011825f158e09bc35689c484df076457980f915de008c7478ae10df62bd45488a631dda52cc1d6914b05b6432c39c896d12de09bc4a0884b1a5a101c1bec5132021097e01180f91d1e3abc59541d981f2008c0ec86a1181e42bc1be864b0d46208471e825f15322c0455f8aad159e2a0c69382f11b09097e410880f0e720c8c1ef94571a8635f412f8a5722162a4a12fcd0305e2097c7848a5914ba2edc532425f85e2362c2988d85154e187412f4d8ba2162b226c2c5310b0211548948a4a9a07362c6814d7d94de29549208a7c9a872084407832307f62da41668771044a48dc986941c9a4f203c3b889c29a1f44b400a92fc981f008c60781d90d4242ba607c0f906fa008c60781d8976f18745db4c0f8d421a8c99093bf282a3ebc35186a1175a4eba5f1c53b0aea15cc36dc82122610a8e0bd84de83b30764011837d01f2303c191882107be203c15186ad0db62a645748a6b1506270c815877125651b6e39c86db15ca2a3c5308a792062394c63588cb224244d236dc6db1a1e1bec5f18a57202629ba5f1cbe30a620eb437d8615219635dc4b58cc7199e22cc5e7866505e2086c52a4d0f8c2a2a5497b8a6714fe32e6178911a85474ef41fd83f905462b9455a8a8f154629e4562845505e214c48948ae30ee249e4986801512710a8e39c8cb91a1e1bec151922c9a1f185454a8acb25ee2aa453f8d0f05e23b4a65cccf91575303e011853b215e15d407d80fd0ae6118c22f9131225a4e6c3e783f91e252f8e53a82f11a851b6e55d94f115110a8e37d8615219625ac4b28cc71a463612131c263086623ac5608c35155d098e5818abb15524df461a41d980461b6c35680f903b234f495982630a7615cc22782a315d22afc55686d118690a8e41a90cb12d625946638ba1054638ac57542a3a2c218fc55d84351551098e9de8be31069076636d80f904c60a8c0ec931497c74acc1cb937d13c22b8c5728aa31f2e2b124f0c7270866385c55492db18690a8e01186db0d5a098c671844d0545098e86180230d5a03e413189e1277a20d48f5916122ad27e680f8aa293c3430c29d85a90f92248c31a857b24a2010236dc0f906fa1b561aa93b3106a1b54a778aea86ab530458142a385460d521cbd1ef15d50d562da80f9256634f41be80230db61ab48578dd7277620d41cb82f1106a3ffc1aa8fb48db74c8ca60931f106a1b5621995068da32c043a18b088acb2b943a18aea86ab18548b092f71ffd0b7e048947e8547008c15186ad0b6a0df407c836b262a42bc2e081d913c2098c3e486130c6a542c1aa80e50aca12dc2cf86d50db6031407b8f5704120b7c16783df277a20d4a71896b12ca331c5d082eb05e222cc97b8be31d7d159675e85b3068a0d1c099820907f90d561b580ed1c7a0d1c30182370235098e18383092a1507663e187c70a861504a85820504c60762175d12f14f10a8e0118d270f9e03e435985b506fa47dc1b693150b820f5c1aa80e5197238d430987c50c6618d40f8950b181e4c8417584b70da21b6c85a82a3092e0b4428993b3106a538c9df896b12da14c4459894105e21e4c7678a8485d707c41eb8ebd0b6604cc76a860f0a26147c00a82eb0dce1594a7189f912d61d0c45c9387150915965748b0905d235f2175c2eb0aca0d2a71ac0f90f920c1c184950b044a12e424585b32902183a693c0f90d660df401193150b7a1f543008d271973150c2a0859b1972542c14f946e9a4f349c3e286330c6a4254a8580ed1d7a013425b849701f611e2693c7c9060e0c24a85854709723af439b8349059638d265cc5b50f861f1c2a1854104de542c39c8263038207dc9d9883529c625ac4b28ccf174232e46888aea93c3) (ReplayFast.packedGroup 6 0x6400b894a90cf281488f8a4a8f83005c4b0475b959e3614584447987560bc463d89cd1471103e14c87b4876320946a6424182262bc4011830f048216fc1d886150c3a2b9c57c855f0e2a3b1478790c3020a35749d48cd903ba26321d8c2410b7e044c54b82f1159a2af42988af107622b9c2af8aff081e2be438a8105160e38dc3a1841392ea3442207caff152e2bc435d873b1ada22cc58389771a210ec612085bf02262b3455e853115e20ec42078af908262c1c329881d0ee61dc4a0492f90332182a209caff152e0eac18780050825103e57f85bf152e2bc435d86e91ada103c1f28b06876316fc414857d1f322aaa120c11315e21f0430e8af90c2a2b9c310861f0c262a5c5828acd157a14c4011857d25f22aac1208aff0eb611e409e80d30b720214701896b11f622e42ad90ff07611d6e30a8ae705e209e438182d91ed24c544b5896d1172250472f8a6900961e542898609093e066c221807288f32bfc58283ab05e227dc51689b708f22c1c3a1914b1a221c044bb88b9118911e657c8ae7160a0eac17889f7136e11e42db8c7d12d6259445c88bf0eb6228c12d811f1f66219c25b8de70b5e170470148679b0e1dcca04475b910a219c41b447995f22c141d582f113ee28b44db88c5109e22d445c889f105e22fc4b5825b014e1f8c5e3811f0dce16d46f390c312a2361c7d994f28483044c57887c10c3a2be430a8ae70c42187c3098b05152e0eac1788abd13ee28b44db80230e1a1d6c23c8b07048222e44c085b70b7223124c0c3e529ce347c62344798e1a044c54b80230eb62c1c12088b9157a28b44db89f71bae293c4c082f1061e09e472f8cc314d211e467c8d9f8a56376a462c84f10a620bc4428867819a0c6418e834f03a91d6e38688230eb620543d786dd21ca14ac9e147c182262a5c58283ab05e22b3455e853115e228b44db802311621f044338965116a23144928c7b149e1f8c5e3808509a615542be8319063a2aac1a6834f03860a2c534883f10a6012c43d8885049648040fb81d50df62bfc333852b1b3d455e37f81d116f944d65828ba915cd414e7b490529b671cf46d94a118dd228421c6c7150719410e1ae9042964f14ec5934b2b80362caa475c78511d544be184917aa25320a494989a523bd446e3b58821101e176431685e3102206245fb8685220a0b14372931b09b6460242ec4fb10b901a63e280689f8702747e146b5826e1ad285dd48d29093cae04d8f2a988f0bc46234b2b86122caa85ac2fd242d364617f8d90a117023c9bd4f5780323d5a838c1612449416603891a49fa30bfc7e84005861e00125a2c0191689413e2ed907096374c7458d503780e240da81cc5412985407e18394a88e9f18743a750178bd2463a7fbc2f1209d36263e38d8899af1dcc66b48eb8cc223aa7f5c7c321753f1e17894728a8f151c8614fb5860247827d9c5e523d132963188ca49f4b18948b64f978bbe49f27b9c62b22f1357e10a8d5e99bb18d466e46538bb240ca261c4c30ca53d5618092189ea7130c81c4eb18726526a2b6c56d1d61262620c898880c70a840314f4f8132026c2054ec58e2a3b124c0c70d13013336054825a9753189c38a865717521962089c113104e333273fc3e51a2239fc9cc4dff8fd6371c70f4bb789b61cc24e2c5751da215ca36dc5bf138a32843f682a11aba2edc1ea4339904a1f42089c6db0226008c3eb853b0aea0ce407d8dfe9e13136c32b4eaf83d25272649c5391925390e0f1908a9c034b0456746db8046306c36d8af3157e2a640118a8305e20eac7218f4114a231ec45a8ba11c2e482c5844cf999f2380236dc0231836008c36d8f411d5e3c2451e858115113c2636d80231e823abc7218f0914e63cb62c08a3a9e133d047848f219fd62b02784d1f117593bbe57a8aed15de4df4375914a9dab183476a85ae9da728ec5268a4b221628e2757cab11516267c50b89df14ea2b446eb8a429c03189c38686570cb24f0c7964dd787ca375a67cc6270e1a195c32c93c303ce07748c54ce3913a25125f1c1e316e52ea69e186d5a90e25fc37141138daa044c5f1853b0ae6113c5748af31532008c5c3824396122c0436894691811044e36a8abf159e14c45798ae90c2a2a6401186db1612044c90589751c6e306c5414113959e4ee441587db0226090a36dc0231c2d1b5636a8be31c8614ec2b985750db62ea44d38ae115ca287c55a83ad15d61594a2c94e7229634442da85b90b6e1b9c63586eb0e0625d486192cb19c6215c460944f168a16b445382a5023e3bba36dca910db620d25d4c6d5215e1b5429d85750ae6390c011845f1da62bbc55b86fb0fa2208457a94b31db203ec5248943144627ac4d5914b1bae4df47008a7a8dab33e45d48ae11c86008c7578a8f075a390c57080230fb60d343e9836b0daa276453c8a6106460bc47a783df117241625d4ce4300462ea45488e1710691f4e1b387d297532ea40118f40975333e472180231da626ac4f58a2315de292437d83ad0fc625ac4b288b917423c244108af5296634449be8dd714f60d9c5d48b271dd9375e1d682f11bad3c263ed8bf106d653e2769ce4300463334757c8210fae1b561b583670da9385e41087d099f3390c0118a89156e2ad455d8e170c2a1bec56083ad1042203c3f1873912d625b467c8cc7199e250431f86630f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a625c826d011107663938ac481f338ac56040c381f22a2c5378a89018615f487e8a868187044c2ec8a890bae030c5488a8b153220d47d786a7114903e608985d90bae173440081d901f210a457a8af3227a44fc2da86e70fa63bbc31384472a3e12c47a881e922c503e641380f88853044c2ec85d70b9a1464214861d0fa63ce44ba8bbb06ce368449b89710afa11e4564493786ce36845588a9d25ea3a3c7a090aa8853146408985d90bae17343e98f3912ee25d46678bbb06ce368449b89710afa2b3c56583ad219636bc3738429159125c65548aad075a432c6d786e7154e10a621486272786547a49bcab11576312454e47d390561a6c3e948a5905614ac3ed9047213d146608985d906ce36849d744799d1e4c247a08b2683b320040ec847901862bca23ccae10226176457a85cd227e1bec8768aee83b320041da81d88187209c2df87f11c3e2d647db81130bb60d9c71e8b270185076608985d903b22b4456290ed0e4d076608985d903b2175c2ed85cd08f2184c3de86150c3a187c3108d3d15d22bac50f89a713ce0eb489e913f07ca3ce42da85b70b721b9c4ba844717762304781838310a601841288837126e1b8c05387090b4224e43c28eed0602076ca4a447983b214c408985d90bae176c2e690ed0a323ce44bb8979116625042be82f905ee11e44dd89fb15d22ab458086d10486116422b8bd5106629ac47982db195e20163c986fd0a3511e679c897517760bf41b38f57075a44f489f935f0b6a1b9c23c844705920b345c594712a1645040768bd5147d146608985d916122bac58183ad22c211ec5ea85192a5d076608985d90b9a2ac45608ab507ca20140ec85bf104e1fb455d86e70e8634744b8845514b62d2c54e48058226176456090ed1c55200653a880114e615f453891011e59200608985d9150a0f9453985db0bae282c53d85cd14f2200454185bf104e1fb465086e71aba0a84039815b114a201489d897914e225047f18a7f169630fa452ca85114a245c7674801a27e10cc3738a7f18ba50523ecc1e90d4a196c721919d087e4ec223cd22705fa0d14789914126c637f21eac6271e6109060fb8a32806308e412085d9160e00c454b8abd159a14c457885cd07aa185430e861f0c422b9c57c84790fba16fc2af8715226a111c3f68e150bf62eb424e804b266111e658383e507560bc44fb8a2d136e2c1489f913d1e72134c2dc897712ea22e45dd88c11e0623121eacd7d160d0ec61b49276847309042e685db0bae176423c87bd04722a448c286150c3a187c3108a8f15261c3c54c8a9b151228344c989d3061e0ec454a87430ff625dc4ba88b917760f52387c5bf104e1c543f643d5877a2c7c0428c7d1ece134c46243b18e1e276211cc7bd0bb2175c2e6830f047216fc4138ca10fda0ea41508d5d07aa056c1d88801156e2bd479c8bad12ee22e463d8a490fb24962400c8270f7a185430e89f9100249621d8c3b1122e34f2400c981104e3f8c4008715175a1f645ab48018aca20044bb8bad11721f644c649f9a5ea1c5455a498195d61c5457e42398f7a17642eb85db0b9a260411c89ab1446441c57a8af3054a52cc89e913f0ffe16dc2dc8975177623047818ef910ae229c0d742398b9a17644c087bd0c260c3c30a861d047227649d78bad13f21a8c9dd8f3912ea2eec4bb88b9076633fc86586e70cb2070c2aa831c93b327e434d8cf9276d22d62be8aa6847318542e685d913020c3c1eb87bd0c26175c2ed8239116a3ce45d6897712ea1ab445c8bbb11822d2c2ff85f90bf627644fe83ab18f6440452849fd8766432c37386570cb2110c7f2843f0386079c0ee849d063a01cc01f80c7025a05924ecc6210c3e18543de830f15d2516450f89e7134e2b944fe83b301063c0c2db88c4916b2b4457591011e4108e630e86150c260c3c41586a70fb622d44ec82390dce1c3489f8afa847320ac35387db0a5631743dc8659002e0a5c11c81ec93b318545748a1f13ce269c6eb89d8916b49545758afd0e1f1c3462e4479848217642e68479156e2b1c5488d8515e911e612085d90b9a11e45458a9b15120c3c38785bf104e1fb43f882a107aa056c7d786e7104e2a6c7f18611152a144c3a18cf68e1f3ebc54c870f21c61a843adcf411ca11c3e41586a70fb60db47284479848217642eb85cd0eb6209c2df87ed0fe20a841d4830f1aba0f540ad815f0e1e49644138c4705e211e475f853125ee1d0c4008bad12ee455445c8c7b148511e662382f1116222d45a58e3d05e21f4435084791319311e5588ac115760f943a1880512ee25ec667884b1e76296c5a58c2915391c3e41385bf0fe20c3c3f682a107aa056c37382f107621c3c6238fe31a3e2b4454f8ac51a9e0f9421a880525be25da68fc53111a625d42be8aaf103e2002623cab5205633ec52d475b848217642eb85db0b9a0bc44c0875b142e2b444cf89df159e44f41f283ab0b6e16e479c897712ea22e44598bbb118214d4299854f1e060e0c18e8853034620da3adc53105e21d6c1d988b111a6259445a89750afa432ca4f86e7188e31746be8b030df631ec575910114a5317641586a70a56317266cc2c10f71311e79c8aae931b31ec523498185e2284c4cd8ac1157e0eac89e83e5227e3ce426989751776230471a40c38b62030c4c247c1802a00643e04951802a) (q (ReplayFast.packedGroup 6 0x6c46c2494b860a33fc3e490950c5241ec89685b107de2cac25e8fdb220d17de04f90ef00a217da035c82700d61fc22fbc5db0bae38f41b685ff023603b42fb912d1a420fbc78993628e67189c01ac09f0bb6175c1828d211e5211e42d180348a3b44d432b84db00e513f65638a3f156d07660ec8ac6872f29245268433148d0bae8618b470c4e548469a85ae813f170c04f80f92776449c175877925660e5c9be84fd0a82150ca85851d07be1ccc3fe836712ea2c9c5dd8f4112964d7a28ec5430a5e169c2ce851c8a5f0c141d382670372146463f89928a3b150423a85430f864df418285af025e45541cc85130a3a01cc130839f07520a749af87a112d625b40fb8ccf12821e2c5a644fd85d6170c04f839726fa4acc07c93bb224e348427e83df07de1ccc3fe836712ea2eec9af87e1075216d46fb85a9251a18da27ecd2105d6027c8a685c3072e1de418280f92776449c27e950b037e06f41d3834b22a2264a27ed37d2566108c21385b30b5216d48f587e112d625b4667894109fa32bc97289e114c513f61b5945f068a0e6483d86011c790bae18285c3013e03e49dd8479073a1f0c2a1950b04da13f41ef8ed9096e548437286e70e7214bc3fe82eb12ea0d9c5dd8b270fc63d044a5c3a91f6a1aca297caf515a22abc89d8aea85d71ff44bb8975198e2eec58f82ea89fb150ca8587c327fa318409785a72a4238d45198367040a2c9c3598f40873b0c1423c8f1d2a1604dc8d085b3096e3b6204fc09f09fa0f7c1ce93150b7a0c144a587c30a82150c2ce852f04c207841d280631ea1252e27e83df073a16f42da85c3013e33fc69086130c521e0409b85b30942252c4b18f7b15ea2b445578b0315fa2c249d08e11252e37d24b1c97712ea333c5dd8f8492970d9c54e8c4889fb0e7498a91a10912060a1cec09f16ca0e742e18b4707be14bc2a084750f8e1f0c3bc8fa109fa04bc2d3838f07321474222807303c244d45a78f510d461b9c399952f16120ef45424733a6fa3d6c3fe44fd968e170c2d793c309fa12ac399806d04c207841d28f51271e38d2399c0730e66197430481b302b60e92297c5410a5e47ec4a6894b0042258c4a788eb16ad0e765b2809f0ef2449c2a084750f8e2d1c89c812f0b4e0e748aa83990a3a01cc222826103c20e7c1509040a2ab1f1ca32933322a30db483d439d8a824c741ce51398f8e2d1c2d78fdb074e54dc13381b9002e14644c984fd01fe043c3044b65968e027c4beccff1a42060c314894387be1e064a6894b1286258c9d2894e830733fc1828d210c524a1204fc627013e170498a8e03030650f4132942f19fe12dc2cf84b9192246840458780813f189c5a390c3013e25f409785a71c0654824bec09f21862d1c31391270b8616bc25b8034928f056c30448c782da101201ac7c722720f7c7d083ef12fa2dec4a58021006a25844a1896312b2231c4a78d851236282c22a834d06d60db41de828716ca3a7c9ef8946a2734ff41cec0412665027e8618b470c4e4b2c2d68f0d19fe309c1ce8719013d44d632d829f0cad449e2e18428a247124409a91a127fa0222248c08f01221242214c135011e0c141f88519074e3f6c8d083a101e24c54a26950d011210a40dc89b11466441e03783dc8b87209c2df8ca10b86471427086069a3f4acc68f8ae4a1ff18a469250f794f62a14541915114f143a64d789ef144e22a2872c9a713ce287c4544ddb81ea0db46ed8e60a1c70b8c104824c8d531aa48744e2b86d636a267fc62b21ed2cae8e583a48f731ee43d782c105cd06de29d82ff0f9238ac1b38b2b21e206dc6c2862929ee39c46818cfea1bf03bc2bb50d18de229f278ec30b1e39416e2278f44a057152c18c4fe59aae48a26bdc36b1af53f8e2d991390b593f2657d8a8316022cf45354f31860a2aec67c934f07be0f2ca7b8d030741303e6678941180e3cc4576425f95ea2bac5818a6d15fa23ac59e825f150a070c607449b8936107488b4faf860a0fbc8934f45a7ca326a798caef14c63cb63748cae9e431fcc27491c498f331e453f4ed987de0fc47ab4ebf853a07d2747c26d2076424436f8993096e0b343c04e5f853e07d2728c3ef07e2355c1a34e3585420f7262cc0f518b138ae1828ed901ea0db473085e71f4242526fec5c50b85376e5fb83469b0b010402183469afb14ec76c80f5142a179c85b85769a9f3d143f24d35825e380a68fcae114c22ba4a938ae29a3b0fcc7f84cff86520e9267ccab515762b0455c8a1114b5200e9be88028fa71c9c00b93370fa503e607c8ab696f73ca423c804316f533de3908d74998b01bc6624cd78cb2196c272938f198b01b43994cab8c4e0bfc0f1849298bb01b40f589ac98930bfc846908f065a07ac6818d90988f135c22084e321bd2d5e22a8b651c65288e1b382ff1446348479490950a82010254ec37313f9288e3518371233927f617f908d211e0cb40f580dd00e512063138715090227e632e80c10cb127666ab912d060a34d24ddcfdb04e1264e1828342931b4404557498188ae4c624b8c5ef07ee204a035c06b238924de1828caa914b3f2466d4835998a3ca22e1c5c30fd920061fb87d28e4f1c9c186813720b51f4e09a93fd011e17bc24891888d5b1ab4874449189721242393c77304d6335c31984b90dc91466182834522460d2a23cc63321a1) (ReplayFast.packedGroup 6 0xbfc7bd897517764d7c3f083a90b6a0cac19683910c1240347dd810917150e665848ae9160229ac5088afa85d7175c1b382ff1dda11e425b87c30a862c9c98e952104da13f419583a5065a06c42ce8b8b0212182211cc03506ce36841da82ff06860d1423a908d078e16f42928a2121720cbc07681090c12175c7ab94650a0e10f4256872d11b9060e0348bd50069027e7bd94a512e901a603483df006a0fc41f791f30a5e08e404f8f570bae0bac0c1825e85d70fc41f78f57060a0f7c23c839d096e0e643e18543263a0ceca90826d1cbe070204fc0350a5e08e48f9804d00d20fbc1f883df0d42368419d82eb0b2a027c57a8b03150a29b49d08518813f01347bd89751776027c3f085b5072219242eb851f093a18242828f350b5d192600c8834813f027c695459595e62c2457d91190a3e416c24e42eb860a189c61384791e52389c2ca86490dce1c6498a82eb106a4952175c5d7096e0baa41aca0b002e3a7c010891b20f9192631386592a42261c9a545958c4e44644ac84b704da070432a90908a5f00d48f9806907de0fc41ef91011c7a0db44138f570bae0e64959818315ea2c0c5848a8514da1466475907c83074acc9be818302190e661ce84b70f864c745b88e8f0e721b9c086818315ea2c0c5758a85114a29b20c1c7fd12ea25e45dd89410fc60ef461f8a7e821b2bcc5748b0115062294535406b8a3e1174946839880d301ac01a91f3021a023c0c182390a0e097c9be8069106a03fa034c5072566023c04991f3060a40e41a58d2103ee0b0c1cf83a900d2347a283c08f01260c141358479074e04dc8aa8f1d011508e641385bf0fe20f3c8e2852502f9060e1828e3d06da209c1a183451e2607dc16180ed2a164d8c1cf84791a420ea49598d1f2a5e4df4034cfc900d2243c577410da3e60c14086818308523d5c2eb851f234203fc28c834b025e3cd410b8d9d07ba18240de84891a41060e41385c31bfa175c2ed945b0b2a005c283410da3e60c1471e8f4106da209c1a183450852085c6ab8d9d01da14bc0de85d70a3e0ea4690812f0b3a38d4304903b018204349598d1f2a5e125c9be844f1f921f8c4b58c0f12d901ae01a86a10c9224cc02687d100d6024c047909f0bf608e2035c649006a01ac21481832342175c00a418380d610a40c180ff0a3240e479a859d0b46147c30444298bb610a2499d1f3006923462cf808a903f331471a464b963610fc0464649a20200d2226d315097a11322cfc30d182d01ae2df806a806b1f2c01a80c2889b099c1ca95370b6100d601a882b17e2113227ed08d071e018c26d85ae88eb0bfc5e8839f025e04dc738900a889b11d401a882b089a0b1c16682cb0c91113623a83ef0899123e1d484778ffe31043f1444d8b3e11d40498477006a192c41587d1089a192c2e68475011e024c01a882b060a38f42ca914d1bf60d2c0fb92d92882479427e444d84d6381c22692c5192204dc247444d8e222cb4226812f253e123a324c3051c7a0d2c31bd07b074d167e23a83ef12c611d40498477006a192c8d0859f269a123c01a8ff50c96468423a808f012624dc41583051c7a288c07f9039069634840fb82c3041e18dc213839f0b520ea42da93af103e1f944b58ccf12664b9455b864911a124ce6638ccf1b564b9240fcaa5153e207c5538aa325f6320c490459f9056181c98a825d05c21ed40318cde891f2cc4112808a88eb00d44158bf1006a3fd4247896308ea1e744158e3d085225f42848ed50b8206743074475806a192c49b848f1fea20ac1828e3d085225f4291859f0f6a0b9c14c806d051e11d22cfc5231fea10a44158e3d060a24cc7fc89b91c6a11d60ce83a50c12167c2ce94391a42108c23a49b99b7a26e400f801708ea50e2247c5d70bb6123a511cabf155a27862c58a5092fb28144a8858b0f81258e5c3803492970b9c1478299073d250e14f81f28493023c04982c7221e0e9c1cf9431049124de01a882b19f522d600f8e688c9b2d1c133825d289a022a325c0350b331a6c5c345958ada40e211cd1a1030603fc81c40358f9600d4061c239018503963758d9a813f1baca2b4035813e175c01a85990b7e4c5407283051db23f6a072c035262a027c2fc85c10b32165407245f78c4e099470186e281cb0c1471e8bf10faa309c7ed80e5067a03144be44d593421acc3e8403589aa027c2e68305006a4ebc32580f9256607649dd95470bee25dc4ba8367198e333c5dd864d144a4b92325c035013e135441387f10fda38f48e284db0c951e06182836b126e2fdc1a2464ba15237ec2e693af26fa0c142ed85d70c9616c41c7834b28be07dc798944123ca3a8201ac30509aa027c2eb84790e663b6401a8d290c6a42a4a854733904e37f2326c8b5157117deaa3897712ea333c5dd8e1a89ab17dc035809f0bb6175c39984d50c9715042a1856d20720f7c7d0878089ab027c2eb806b0bee1ccc32583050f9218a44be90a9097a1354037817c8c9738ac2fb864b06ce43ec87887d70c9a288a325c09f00d61ccc2e68e2b275e551c4bb8ccf22e625d45dd937d0bee176c2eb93ff1da62c7c373864b0f9e250c3e185410ada195c81c84451f42252a4a1c09f1c560c142eb8cff0f9218a44a584bd2152250c0c1494b80e207b432f93c3188e42a4807464b860a1f5c325894b0f8615042a18e970cba))) (q (q (ReplayFast.packedGroup 6 0xf648544491811e02241868398891331bc00b42eb99e21fea0efc067006a077c347826305d631bc2ed801687371b9c74642eb806a077c03385db0d1e098c3d582eb00860054124859e85d71a3c13180190eca0c84415829b0f6d098e285850f0cf9077e033803503be457c1cd801f06162d546c185a30912023c0c493fd0efe0bac8038262873700d41cd915f09221504399929889230e6c03385db0e6600d48af87c92532209c2df8ca1238a3ac425685b08737077c03380351a421f1c2a0853b0b460e6c244808f03120e9c9fe81b90efe4022244c01704ce0e9c3d582cd0d2a11c4710439b9a42150c2a087c703be019c01a93630f5a4a6434b868916f6176ca2d80151416441488c8e9f00421ce45a2907c873326ec1d3432185820af433f429b8bf61f42130cac116062bf45758f8b155d092616182c70cfd08f62fc87d083bf019c01a92b11a42084c98e4067806a2e2401a80670c5a18942e192b30c6218bc3e181df10823eb40458089004225644a789390efe246c8d88c830d2e24f46578e9e83bf170c01a80670c5a189495986310c5e1f0c046813723422d1c2d983df0b6a142428289330d2e1a54337918d073208f40ef87e11bd908f61cc8ecd085212447ee41df92ca2e844b68941256608f2033c03500ce077c347882b0ec6148c3db87af05361e7a11cc4892629077e39b82490616007c01a80670472170c40f868906421cb4130839b09fa423445283670b5e0cac19681df0ef513f62558c2c873700d403382490e6e098440f86950d121a5c29d830b0472170c10988a50b5e04bc27e83df073607040e18399873223742148ecd256614bc581901314d914be46e8ecd256620d458f896b198e14ba46ec8dd1f922ba246ed2b311ba2c0c542907d14d923763fe897712ea331c5dd935f268a20d48568a7c906b4acc4ba87a197762c7a27ec2130616006c4c984fd09fe540a130c30b262a167413083a5053a084c3d0481f849200d40338213036d1cde4878248873b0e7455d4491885233e495983990fc225ac4b28cc71742510c2978435039e296211ec7fd04790926033931d1a4108f65818caf14d908e646e84b70eda181498e945280cf00d45c48066813f099438986de80cf1cdc29d8491003e00d411c869508e2027c033936f011e1dfc65240678e6e14ec248801f006a08e434a8471013e0c2c00d81b10d0a1e04033423989220c2c04f8035047208f49b7808f026a1dfc1d281b90cfd08f618581b1036619fc3c0839e84731cdc01a853b0922007c04f847908e21f5c00d85c3047208f484683c9064a411c2de852526de42ec69c849e847b007c23c8471003608f475f936f011e1dfc772423d8616081c8be877f0582388c3c0823d049108e600f801b0b8600d411c881f0cb2195c0f089f1090e4c544a34737921e1242297ccf90ffa10a4260d0ad0a5d124604f8035106a3482214cea515d5027e01a809f1f4210a223ac4870c1110a68918474813f00d42148695013e15042a1853b2a25027e01a84290d121a5c2e1809f279a02842488737168e130400a806321091cde39b87390ede282c88c80191d3e2d1483e80208e6f27a425c87368853170c01a87ad013e4f344b187ab234210a40218719097200643b7873692c700d43d6849189224e040444841826e21045a3493780de37c2499c68306761f5a46ec4b711b9243e1858b55006923763b68b70914b14242828ca4908346dc68348358a82150c94c47ad8a82150c02147ab84be2fdc5b4867e8d6b2cac35a4781859a1dfa324c73d0dd2185c2cbc6c3174a1ff2021c043008a1a02267c019002e133a2cac46f0ae514be7538aa68a332b0455785078b16294a27ec213194a35c41a185091df910a68d09123210a006400b8045085111e6340867d05961dfa23acb310ede005a214d25f28e90e7639e8ab885d719fc10881b9272246c2131c68528ea06e49c84067842632946b883430efe0db4033425f8d02443c33e42398d12189466b81e325310896230843f0449044e312847102262dca0dec5090a0a19f20dbc67f0a1a1a020c1c4432389044e8068680821b16bc69f84d71e1100d601a85d9022604261f983228187030c896878081870dac7d7409f80e216f47864035806a1754089853b0ae6030c04f82ff0f92108c0848bd5036d04262ea811305fe14ec2b98841124616f42e093150b66423409b900b03be0112061c5d50a7615cc8cc89230b6620ac50a8d7d216e3cd4291860e813f00d42ea81130b8614ec2ba85730186027c231845f02121de48a6804506161f240df81bd254a44b41f7830b0b2e0e7c1d382992671042629d839c813f00d42ea81130b86030c07c853b0ae6113c42085b503064acc08683df0212027c175410d806a175408985c30a7615cc22780c3108216d40c18d7d060a4acc49185b3026e4c543d690f704720e7c12f83a926fa347c08687e112d6098c84d42eb95ea098c575410996124de40844239860a28541b58ff1084636120c1c0350baa044c29d85c301860e72084caad15e630d457440c38a76175467f89c50a7617543d540358f9600d40614069872e294201ac035233201a2035c61d0d8901a60c1806905fe00d41da83670852368411c83df07de3b642eb851f05d61de4959806b0732042457a8b0315d629b457e88eb195e24c449e410986ce) (ReplayFast.packedGroup 6 0x34fe36489851a7d366e04886251a4a0bf4794931d03c6229466f4d8b9a7e0d4c1af857f0f8229cc6418a409a7f1bac2bf8a8919d2432a4c2c985267d311e380903c930b311c4c284eb10461b246c5899f15622b1c6f78acb0b1234fa6c5c4eb104615fc2c1899b156e2aec39d8d3f8dd60fcc6c2834d21ea07dca998d3e9b0b3f643e68bbd1f8534fe2ec91a11a1236bc2da83a91b3a0e2a623c9850bb21dd490749b19f8634b24c2c0b50ca204d47d98d7e92e304d42ec8daf1a120ea42da8c470f8e16b2364c5d90d9225c45f08cf1285125c63649359016a176432985bf102626c45b489711736511c284912c92e326c405a85d912e226146b690270ca126164d880b5130a4dac4ecc5d9102616fc329850925d60e3c65049858bb226c42df86530f82140c3034971936216fc05a85d90bda25c400a8ca1130a16bc5ac8d3e9363176440985bf03024c445ac89b092e317b405a897113b11b2640e86c899f3176467c4d7d83c627e269ac1e30cb12d262ec881707be484454c8625185a29ac1ae87cd12be212c729923b15060ea417e8d250a864c7445281e3216a337a49cc46f284508e640e9358821b176440e8823021a24e411c85b29673176432982cd102502d62ec80b507f2204a593cb3917c1193637585d9177624ac684943f0de5077e3bb880e816b023c2ec8823103a2d2429d8b2715f22c1457f86eb016a2a5c865896d125e0fe46da917505962bc489786f3094244da05acb49103a2c9c582882315fe2be42ec81df0c9a2bc44b58ccf016928e629d85d9147119363268daf05fe36ea593cb490a76023c2ec83f91b6a0b2c8978b27169223244118dc3103a2d242ec8db5059643d41a68305238223249e98ce90c9934a61d68a6e96cf18949434b49903a208c6948b4916ce34d40188a809a6b34d499a933f1a8f1bac95b89551776432ca6d8dae9a6b2afc5678afb15322bcc541853123a12d9e2ec8db505960fe4047809316cd2d262ec8db505960b1c39c83f91a522074411808f060a46841d38b49211634d457c93fb160934d69ac8d35159629d46c58a5c9a6b15fc55c8ab7157629cc4068a5a8c9b17646848daf0b6a0ea43264d2b92aa256c7ec8bbb124a36c47e14d298bb21ddc6da45ef8bde351a3cbc7691d6517e63168d9519ae0fec25b8ddf0f2e17e2654c6971951347ea01900a9a0f107c2384139802a3f8c89b8015027212f2391c7230f6517a6048853b08de17a4255901699f71894343867c99f314ec907850d0ae533c629d818503022d145cd44cf802a133a418cf691062414a66fd37725d5335e6ca876b0c5a0fec8824cc587e6265489189d8993b048c1c4410d8b5a04342d78d3f0f8e030426d83991cf20e9a648c3fb24f200546c24c8387f6258a63fcd250cb6078c98e4c6f8c6227521bfcbfb06fe204a624c1e90cbd311e09a83f707410f860f187ac86ff0fec3e0429191620be417b83e105f20bdc419800d111a23bc642825506fe48ec0ff4271852209c2471c8e3110d310616c86ef0f1930d61fd930d24f24dc212bc6e90e820954657825716dd258e17e8962985b083491e496381e2258a60bc20d23650b5e37782d70f19303e2bf89de974b2aac21a8ae6947316cc51c8572964f44dc593841f0ae52dee312916e964f024c4208b2701152d9e17e8b490696150c64e4b4985fa0d0c5a4834a96cb18948ea48fd8d12189412f4871941623f474f4039807221c25abc431005e42b25a7c36d13a120d634c88348e671fc439987ec8f4b1e9415d86de968b28e42d94b2787f2083c183834a96370da402590e2954b28247c48a06953b012c84f4a3f8d4a479a123c1e7048d28e6282841f1fc528967558181102d04e603784ad011204e2511c1e3208119363269066944305cc70f91a293e32bec30b8ae893d335743f949c58c5e18c404549bb8d32091a4dcc801281125f685b8c1d0cad258e1b2834492b32f0403987f3053a19624a7c2e5049e0a7c3d9494786de4672399cd6f1f4517a62f4809308de494439949398c4a06f469c8657198a1472327c62f0c620222060c64f018124ce5f58bbb28924d44574491b878a3bd2487caf915ce1bc458248dd841648f2468c4610929210675e84bd1fc601bc899483584161a0a40fc41f1bf11ede238867c8f3f18bc3e447378ec22d9a399d137251a2294732472d87f60fe47f246db869e28e233bc015003200fa2f6c5ed17f519be3b78f6e8bf31db436c45c388e2097a2d1cb731cd207b403884448b3f08341b591131ae514be39e93b68a17209c36d44fd952a295c5498a99221629ba24dc1bd083e097a226c69723e10fd63b786e482130424010429b86e62742137c3f523a5077e1fa9174804300d403381df0c5e18c43168021026a0624248423d8c4a1f0c233849b0aee1f5c088804c804300d45c4803503be08f433786970c4a18b431787c500ce17342eb8021026e00545958137002a463413783ef126e167c7ed844c84df209c2df91c516b242a2010c6250c6218bc7d691970042253c1378938847b00d40ef862d0c6218bc03385d50bae08f4238829b17ee1e04341429b853646c4341808b0586167a14dd47b058e234211ec03500ce077c14d823d0bae189431686310c5e1f143e887d7104e13f433b8045236204dc8548b2b1d0612f424f9047126d13f624e8495007e)) (q (ReplayFast.packedGroup 6 0xbb41c5854712aa2eec2f4d0cb178e1b9c2da8de70f862c922a3c2910bb2008c4ca85470ab24adc7938d7f065e112c6f083918a3e365a1c5c0b501820a44a6f42ed81260a442ec8771132a0f7c31685f91bbe30b430286e7262a3c9c6cd895512be2eec42590cb24c908e6148881d10460bb467c8238865f0a442ec8771132a151c9b084b70122189c9848de70c0a31fc2a18655262a337a176c2910ee2024c2ec8b490bf10a4625b87710bb22dc498e93cd0b662c442fe40c1904602d412b80c1266909ee00c86b0818302d406082578bb204cc92240c18bb202d409980c1021a008ca6f823904ae054417782f1031e0d341ae827b07f60d1407892f884f744b46ab8870831f1f344aa8bbb21961b9c37d857f246e29d40c78ac482a3095c2ec813302a20d4c1af857f246e29d46418a4282a3095c1d685d902661aec3e6895512be2eec5f588c11096432c7b480851e9e1b9c37d936b02ce15fc4cf8ac51062189c43a889f02a229d44218317019a4804091825a84af176409987c107f6095c1a9835f14e6258c52042579426266c3e6895517762fac5e390cb1ed2134c37386fb1dea2ad46dc862702a229ca0c7c62702a34c242a08543137a1962099c7731b6904366ca83f919ad03062ec87271989011639387d310021f0400c912d002a01145cd936a816b02d4086829101820bb457f40c1821a02d40488d8b05222be408680b50f0a030458286eb0bda2bc439d84eb157a28b44fb89b70bb22b34298872d101e2a5c01881332196054454082ef05f20bdc4b5896d0b6a4c5466388fb199e25044978df5195e1bcc534818f06c607945bb8ccb065d03062f685d913b235b205ac0b50a760a4457c881d160a208c57f810d284624e42278af10c9a248467040b585222be440e8b0510462bfc37580c115e21cec05a8a6905b632bc8188d77127a2a5c1d4892b1f72094403540b5852226dc5168abd15f204344118aff103a2c1456680c115e204cc39d86eb09d602444fb85d9016a25ac4b68cc7199e24bc6fa86f300d62aac25081ad04ae2a5c01882f91502063c1b18ae70fb205dc3e190d284af0a444db8a2d157a2be4086882315fe20745828acd01822bc409986eb0e7602d44b6892f00d606b4128896b199e37d455586f3198e0bbc27585d906f20fcc8d0825715ce469c32582052099095e4a0912b0196435c7a988e904b102d6148881d160a2be44118aff0dd6043404880b5283634248658a810b6a2a5c1b183911a3a0e2a0c7d12b130238c47a941338e76187429886eb09d63e044598fff124224f4496896b0b7216dc6fa806b1b5e432c68b8fc3077e4c743c8884f033e227c13d40c185222be440e8b0510462bfc375810d09d62af451689f70bb21dd440b83df07e62a5c1d690cb12d625944b78cc7117e212c060818f14d20b6c7298403080e2a041a6835b0bd20be40998ae70c4a3494721931c82671bac865896d128225ac6638d2d04ae04ca2f4c3850706095409f418f8eea305c61685e881830a4440e8b0515f2208c57f86eb0bb204343ba881707e62a5c865896f1096259445f896d128225ac66383ad07be13ac55e8a2d13ee1b243a0898314d20b6c6968e530806101c540834d06b60bf409f838505f204cc57386250182366c38f931482673e2c0998c890a36063c594413f82d204fc78b4983982e1a342f441338dd632245ab8e04821b0a4405a94090bde02d414894090bb2208c0868a3919e228940bf8133173635c4934410d8522208c05a85d9021a1df46c3410d852220745828af910462bfc375810d152e432c4b6894112d622e41d68abd016a50242ec8d870e72260c6578a6893070fec106926d2486293c540897185e231ea086c291157a2b34298810d016a0a44a0483f710461764843410d8522207458280b52812208c57f8af912e225b4497896b0bb20fdc8d081350dd62af48d488170e721b240868ae70c2e2dbc459825105de0e9a364c96d128225ac6638caf14d21a3434c85e995ce3e2c55542918bb217a44c28d9d052246444074291a67e17a46ce85ed05222b1c4c28a8b133e176401184eb0d920eb4176880f159637bc0a886eb1a8e36bc98a8983206235dc4b58d8514ba0b44667834d03ca366459b4291930a17642f48d9d0bda13ac364880f05da1ce47c381510b6a51b44b5896d12ca25bc667892f109615fc30e899b1426276c54482911575054628185090122176497581510c1936762f480b50bb2367429d8be119e2133a09cc5d90032005c09c4d9d8bd202d42f786509b1750a45f049858bd2261269fc6f70df2214a68bc5d9204526162ec872d87e6204a2f4c72d016a261451c853b104617642f48a25099e33e62ec8d17215d17a651c853b0bb217a4267817f17cd261639685d9016a14ec51c813519f2133a396c72d267d253600c8015002e2532396c98510461b242ec8d3f15622a2c56583ad0dd636bc4b5896d199e21144a0858d0b12290c54f872d0046351c5638def06ca2cdc65793d11a0207dc16891108e5b208c5588589153e163452187cd069a0d4c1ae8a7514ba490c60b804b0d321cb26c0c51b0f1534fe69f88231efd34fe4c286c9016a362c69f835d0afe13ac375899b1426276c5448a5b219625ac4b6896512de333c497884b1b024bd455b873b05232cdc67089810ac20a426c0cc171b01) (ReplayFast.packedGroup 6 0x1dbc3c09505069a2b6c3e68953174229142c687fb1581330e64192f901f615da648c6250d16097e131825e96ef1a345bb4b818f8e2e02641d2f908ce31fe6798a4f1dee2af2625cc4b157a319ca238ab09897312c6338589288e2a7a625caab0afa511c5664c358c8e269a60bc589154130363b6876f00292f3e91f8bf6978749a43428b7f17ed2ed633f81b70efd2e6e2a1854101112dfe0c48d4096ef18948ce4b578e7a2bfa5a4c20d0d262cd259fc7650ec6005259cce1d0af52cde2328e188997132c6964b358c5a3ba2594c58b15612c9e58282eb160d2c960118ad89623008c56d441d883a007c03884e5231528e61b28e608ca3012c32848019002181a517c1990c11052e0e4800700260c5c0a58e3a8be730b4021820d16162da40c2834708da420a2f8c5f30be20052512c7fb05721ffa505c0150bc644822f7c5ef178217241e787f0940b138c62549f58f12102a4ecc58b154123b61fd801490931fc42e48dc089cf3dc452f44278b162a1a14ac6e113521ed4213852309750236413808c816f0d9c196408d816e042404640b787961fbc3f884e713860bfc00d82951b8201cc7e880b720b10a560368161109102361e587ef0fe2139c4e182ff11da0a540398d1f02c206cc424408b9bba3d0c7384089811a022c044801493870bfc1e587ef0fe22e445e0872b02ae500c0f18d90937b3924210868093732bd40118ad4932b177c59349919b4a2ad24c2c6f907861f8a4c1c5b70dee1f824b0cc130eaa13e433449518e2a189c797464b8c9617ba482c90509a6213c2dd828b219d25361a982868ca314ac355849c8c972644325403f8ffa395c82b401985e22f0a00ac651002e006400a803f12c2253491b857d0b02254450289851a1e0a6c4c14985802e005400c865112c2253491b858106da28124c1c0351a9525a63538fe6929b006400a8017129919464b48a2f0ca125a600b801500322cfc328c65128112536816939a927314ac348849c923701b4132919491fb1c648b445378a6e188c46944dd89ba138c30648e992d2028c12248b385fa4672444c0f301de122402048718ae2061c12f424187be0902433c46719aa3cfc281847880872c2c236820d0d1a18940db8c2d225e010c1838d711ee6484a404c6070c1e20060ae819c8feb018c0b186330cba138c20c8c0d00e51f4e50d802314691f067e08fe88463391c2368f110c4a1a2476181b10462168a3dbc72700461c7a3c8c62d01411dae8c086dc8e8f46d48964741903e193c0de87b68c9f18c432789c5011a46c239bc023099d1c9e7098b088e3f2b4c56e86f115ad1b66556843515d1133e2678ab28b0b161452246c99fb644941d046b1a8fa01ca357c36b0fa9141e56085070b122c1a283ccc70a0e1ac43578b088d632b042c5865314a51abe23d80b515d62c0c37d8e8514da19de1278ade8ca7209c71e464b8fe21c744d245078c962b0457588b9198e141c3548a6d069e073c7de8b7e8c9b00d456f464b877a0eac5848ff51535181607a92fc8bfb07ac03945f9841a2e32206c1cf0df63f0211cc8b9158231ec178823915350a0e206845a84372df43c690d90506086c9b445ef8fde1fb41e689a48bdb2fac469847d063e0bd441783bb109d17a631686970b3d17660de84bc8b8b118421f84988ab301cc5e08d748a8f2bfc5788b3715f100b6011802c899f14c4561438b8a4a125c5bc860883b30764568437f83b60814125432f922a3ff45dd86171a66321c08a891a86471894345865685db070c36a86130c850a46281850f0c1d09ee17382bb057e0e7a12bc8270fde1fb42e38e1e849f0dac6ee80348473042456f41bb8c4a1a240db8b64834b00d45464151976a44c42b9413983761f1c3e281b70cfe1dbc3668f19002d04ce3138e030cba07ac0f1918b09b201ca086ce0f1985030628d81d3111223da05acac121ba2baa022cba51579008e01185d91042203c39c80350bda077c39b81092236142c19185ef138630d41bf894d0272443c8c28b690dd61f0c34088fd089a1a54018d0cb206225ac5328a6114b2331c7c540238bb202d435d8045136e27dc55e80c10ee212dc1488653102e2a5c2ac8b05101e0f7c41182ed15fe2b341d685e90a6225ac4b28cc7117e0434578802300622a041978ae70db2185437d8747179e1f0c31f88b3034a4b2c2d9843105f24c5408f883d04f20e1c4539142821b02d402280c105222a5c3b88653160a1764049880f0bd225bc425881710462bfc1ef862d0bf230b43028a69262a394c6cd8a808183011406085d9016a203c40987732359030602280c1016a17646c3810d0266095c404940900622a044b192f88183011405a87271371011605a85d90182448405a80c1008a17640a88cc92669011605a80c10089063e0f58658808b01140a8c5d90a762f8459384cf030a2f9a022c239008a093c2ec8ce70046447c2f794df10261f0400b815105de0bc4648834d031d093e2ec8d26847317648108b3910260e2c13d86bb0bb2194c2df918316721dac40983df0472008c1c591850f82005c505867719fa0eac1a9895512be16345f5884b10ce2cd491d840303863a7c1688369049d0e2e2df865313ea4c4211cc5c523261fd2060c0b51046030425b829105da4cd405a80c1096e0a4411c82ed8bb214ec3574239816a207406082391046)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc03984a901110c36185830c903f10fc4684801802a1db463147db8b9a551a2a6c7bb0fc2153431f43f78c9e0fda3d6cf4712ed1eae87a83f31042204c40885e50bc6443a3cfcb2516051cce35080948c9f142c5658abb0afa2d3c55445ab87a631b22b6c6950fb503be077922082fb05f433690de8a830a1c1de8dcc8a170db407a850b0f8e3144687450b86da39b4586846f0a1606242a087c51bb5142e500850a8a832c342378e6d0312376c5b4830706122f0a131c7ab036e098c1a0922e8a1749a42b88d7089c306243d543f7806a2b621f0cb3f0d0507ce34b836b03e5095e2b68bf883e72704639829703e5044e2c08ad081bf2e2401a40218b7e0ce401a80230042037c4138b9318761cca06fc82701be00d408986251e51044e19c80350046037c01087331952150c3f687f105422edc8dc94f681bf00d40be83f70046008406f868902262f042d589590fe619643e483e11ab9044e01a80df0d1205f401180210226098c2854113806a0fdc06f8257003e00d43449447104e38e408942578d1205f43d685b102aa209c6b040df8672008c01080df104e1cca0bec62f0c62022206fc33901be01bc6b7817281bf0fdc01a8023004216ac06f80890a821e7a06fc0df006a0fdc01180210b562d548eb807304ae209c270817c87ef518c19c80350046136c1fb86890e620a8482843f787ee207c32785d8893711b46fc43f78a121dfc84e808f138a126a0efc81317f6077c1fb80148efb160456140bd860a0fcc39688110a1e3aac3be919f058e3ee41d383cf017a04ea302c8270bdd14fe3fa853f1a1e1f1c1ba8c588a7f014429f836d0c0910361a78b21077a10344b544279512109c51e45038522140c4004def854606726f6c8cb1e7534a653f8d2914aa53b453c406980d2294a6dac703077e405236dcdab0db628ea6d5c35106b6295226fcbad1479067626f8dab033920963b887730029049e09383a68feb14ec6da4133904a04cc41387f48267025431381330f9e43ec6878d249bd718ac9334de7806a2aca5c6c2071719209635180948d4f18b41628f151a0e0fd22c2ce3d0b0a2b0a19cc3391bce2aca19ccde706721a9c5508de7104a162c77f4de786721a3c01a4dc1a04e37043cb88ec9bbb0f9454640c5818a022262fcb3f18be00526e0d08113762eaa6dec8110312203a07bca9b05e22a12020c0f7008136d655989d91489281650287ec8adb1a542338b1d0a1e15b259ec6e9195e24fc4228a19167a2a045378a770fee0082338c8210bbe203c33885789b632a3ca2c93f5075a425a6d5c4df00de05748a94cf78d3a33da6d2c02314bd368e53286f114c136765548aa728d641526cdd0c91a4111e634584789b3325445754d979f6e2124031825692a3008c56947f592a21fd26c5c02314ed361e61d83730d461a2417e8ce501ea43cc51c932f212a06e491f8bf70bfe34742ba4d8588da2d9a5f1c01f0c562f8a685c44100e52e4614b82e693871894685472b85ce1eca181c30106060222082c72b07a20f4c5e081048e57207439547ef81ba1fba082c9a502091fbe1b2832c8267270c38a8fb71722003c0b181328e571fbc3f8872b1349036e06d80889af31cac0c74487890e4aaa4ddc5e313752ff65fe8ac09adb0dcc7a14bfd80462aca2fec5fd0655211e1ad82db075a0f944238c368feb189c38a8b910fda058c039829d0fea3d424a8c71b0fda2d6427189509377179400a430d861a02224a1c47124362ff2076c20d0d2635cc90381852226492c91086310d0603ec07689432436013c4a781f30495250e10686930d0646d400a82e321c626ec24689430f65336e1b4926a916b216c455c8ab05551d764c485090dbd19ce0db86811c924dfc45a45ed803e006c80686730cb10eee3ae875f0029004e82e831b00260c7c17a83bb200513461a781cf0c2a24545f58cdb0c86417418d84d108621efc2f64d578036328c772850d0efd352e6878cb282f305ec0bc834a9a8f1a648f84d418e8a3a243c54d338ffa25d45dd8ad91af22b4a693cd0f0ae910be419842f10a1347e17f83a48a0f141c5574d1d8f861b7c28486e29a2f1db46f54d0f8a7e14f40444cf983120052679c3bd219d33c61f7906299cf024404983fc8437455c37f821a99bf13648c04cd7954215f45614cd599c22b5a5a3d0c3168e0222364cda30d91332e3128c650cb213948444baf8a822eba664c26d23b91b868c086e0998b208c8ae484d909a2c12661c6310422388c33f4c838c5e11b4438c5730bba15b62bb88710ae509ce97c8c8318fe330c3e1853d0a7e022466482730d16078c87d925d1e2219641a6804d0e721b9c24e85130f323f646e14273a5f2320c63f8cc30a7e14f43e387c304e615e462a85e1002a51d488782cd069509ce97c8cc30a7a14fc044821304e50e2e529873d149509ce661856d25f2320c63f8cc90f8614f429f8089198a1a446e18ccb0d321f1c3428cd5249a1ce4026838b0a26140c13980150f020d34a82438b892e2de41c592cc84e71f344ad894104e63f643c986e91f05335607e92f8999731fc64192f919861f0c29e853f0112177c5ee8213242a1a12664c53b15b5331688b8681040e01321c5c44b16f213941c587f302f248e2661cc7f25f2320c2bb85730b9a061c2ea85dd0bbe330c00a922105fa097c78a86910e72) (ReplayFast.packedGroup 6 0x20ac1b6856c9c0f34146358c651bca34543ee8e0e9bfb379468a87dd18d61a446fe846508c2381c6328e0f8b0e2e244874e0781e2122494d4dfd96fe37f40788939809a24e46354dfd98d61a446518b7f167e1a0c6fc821525360054026852109393796635869108ce328c6fe80fd1bc937f6635869108ce328c687857696ff31ac373820d027637f47038d1501fa17e4233834b0f862dfa703cc6b0fba1b9c6fd836b121e0da42c38c649bfb08348da8691002a2cfc171852b0f6537ee10691b502761a446b99207030a005459f82bf21c620d424687b29bef1ec46f187829be32b843788aec9bd720ac3ea4de5967e126c07d425f88da11bc07e848901f503ce587857681df2c3c2bb857301e603bc12f4b0f8f862c3c687488988da11bc4444ddb9ad22b8c38390e89ad31be437890e49ac315fc6894d418de21c1c5138c4b15d9345656486f11589344e55c86f11569341655386f1154500b6016871e99e333c49598d131a0a29aa689cda319e24acc682c35d121e20ac71e4cf199e2368c1ad8c6499e7434453c4cf194d60d6c5284c6594961bc4523481593762052609c6910a421eba59dcb3b02fe006a59dd4bd02fe0072537d46d16f651222f9c2e522b1167e609875520bd10d68898342884f173430741a5951a06942138b4f147a10d45444427884e2a2227ec36b0be5043600b8067021a1962183c827167507ce34b859f09fa3d0418382fd009e07ca033c62d00cd1d6e34a809481ff0d9c17e821306862e2c0c280fe8bd31a5429d825689fb04ec2f4443599523192213ca87034a109c21a8a8f1ada162c51e4435834a109ca068a87086a13f4546853b0baa16542b9846d0cda0c0c6c144fd834a109c8348a5717122a5470b853d15360c0c7e58a93151a18b46c14427834a29bc27e868f0d121a5c34a8a95151e295c213840d0ca62a6227ec1a519e21d6c54580950a7a14fc54685d517ce16540d2812b01f603f431882130912167c33f8739249a13f2678c1a5151a32a43ad8a8a979b173c5e64ca988ce525a26ac82109a9320e36a89f8984f04ac6134b4b90422d2a636d389163d123e0e4848f08f931962c08a8a89f713ec156885a98b3343c8798e6d04123872628c1e71349260e2f080f317b922ae0428983109e35243a887fc829305244554b5f8eae2d7a625d04928cd0ee637f83b903a23efa5e1c3e91ad12ebe3a58b5f87ce1ff25aacde50695154617a80cd0635123e3dd87bf0aa1084640e848f04212d1e4dd8812885f3b24320863f039210ba59cc62f0c624db2336c66d216d2c8e45c8c7a90bb061c926412580820494062421b9d32217202fc05f043502f601180bc947318546a04a0b82565182500cd0f1671271618191409383007c6f547a586a233ca160c2c10f4923761838c58892304c424848d19a0a0c3223ac30108e91fbe17e87ee8a7b14f46414741860a33c2387c2fd14710c26387802082772c8c095c307027502260958088824b049404441318262022207dc0fb0111035e06b808881b303640444137826e022205cc0b9011102ee05d808882770c2404440bf817e0222053c0a70111007600e813a8037006c09d40ff803603fa35ac81d0a0640ca1bec2db1a5a0df420445ff95661df452245c39c560582296ca77175a2a3226fc7fb1e724f020b0c715002e2b7400b816114ee1c3426f80170dce14b22a1c3f7149914b656c8a5f20322b5226fc01715be2084254c225091f447c1fd8a0a88eb078c0e042259042084640988110ee626ea0b0c2fd06ce4cbc3eb41398e862b52033cf291e3e0222031ca011fe2022200bc13900ce1c3410880670046005c38a80630dce089409c80170e2a018ca9e81610046308a0b0d35929be1b9c0b042698afe284a112cb05160e2a5c0b08af084234bfc55d41398e324c54701853b288e175409c85ad097204b6096808883772eec86541618e86452a0abc1dd290504e63138ee0802f1c3438c93151c061c5c09c8157096e1b340b080170a76175458e85ad0a5a4d6a0b1c4df1475005e00b821102c505860ab86cd096e04e400f8719262a380c38b870d0c4e065c2ed917f0a762d940d8816116e6319423a867c82c31a2c91141578272019c38c931500c6189ca23815702c21b947608163012247246254163803e2d920b0c1390eda413c00b415784d20fd209cc0670e324c5409c80890972089462541398e324c542a192cb1c0604b403385b10d9a1c340318627025a4c542a185ad0bb6175400a80230a861f2446e94a280cf1c6498a80631c061c543138067003a150c09685ad259617542ed80350d12344c2e187c91c7202e42ff83d702c9019e38c93150c4e019c04490c30972516c01a868904920fd2033c0670e324c540318e030c4e04a401a868902721f242d381570eda47f40db40678e324c5470186271e3614ec01a868902c216bc25b86cd0e82345472380670362005c632819708e905862ed85d70b42055e00a91d907e9019e00f82110375018e0848063004617549ca80630bb6175c701812f0e324c5400a81570baa1c542e6806725a1055e0ab93630b61055e9fe925316e1019e37384b90da60c341d383a507be123a031ce03025e018c664816300461c543868067105a2d7a031ce03025e2ebc1868719168e055c044806302c2150c35a4157968e4c7425b85b302ae)) (q (ReplayFast.packedGroup 6 0x43e41087d51c2e00640ef89bb0ed20dac3594019804600648df8a768033008c08784cf12a20ccc0ef822513761ddc0118ad500320e1c0d2433396963692148c96b0fc908960ef822510422f7c71c82910952208488e8eab1c7a1ad2148c22507e620843ea834d169638e45ef8951004612a40d28bf107f50896410881282a30b3483f410f83be20842ef87d502a20894048851f18aa0a440878808844b177c41082251a4e4c34409422582a2385c34a882103be179411289950029089675581850449054641081df1c2e17942ef81510eee1dd433883330029054641081df1c2e17943ea85df0d660dc429f81508bcb177c3b487670f3a0054307817b17c1077e4108bf103bd138637d90ca83bf077c4108d4512a2008c25485710bca1f521fdc3fb09c22a0a1fdc3fb14bd17960d2836b1a7a29dc38f8c7514bd178e4078eb3137513867128d2883bf446c4a8882109c22e242b881df14fa2bec2068af68ae349d46de8eb30029077e5c4895109c2446c959861703be069463a8d8a89c3385c34b8da487f72b7456c8ba715ad0e1e41083f30f561cb44088be106da17944dd85e3058e0e1a05dc7c913aa2e0405d921f21250e1e1828637233d0cee8a3881484df20848e98b4683bf20840ef826f13750b7612883a484bf162c53942418b1229c20a4d4c1034a1fdc9d995070df6432c0d294c1175a29d452a8a09139e25944b78ba1117e212c7c794dd1a520f9416d8bc30e92100c203885b162e36ac09f8db310fa22841c28387032a016c8a1413185fa24c44908975192a090479e402d98d61f74016890f10561f74016890f18d615c45ef8d04805b1f743db87cb02621f7401685711a0a31ac295833b12be212c4a98ba112b624944aa83fb026234f437387dd0292368c678825f0b3e13841f4816d0ffa102439c8e7684bf0cec4aa8bbb010a344a0a4c14906be25a4632414984320fec19d895317422d7c4af884b12b624940988d3d04be31ac3c290770b3e0b741f481491bb6319402d80530782064c45a42dd87f60cec4a98ba116be257c4258c4d04be31ac3c28107014a0a344288ddb115a05b416e414986d208640a48cf30ae234141bf8c6a82930cec4a98ba112b624940988d3d07f6167c83b8b5f12be212c4aa8bbb108a313412f8c6b0f0a0ef463e8f4f129a0fa46ed885b00b6052219dc5711a0a31ac3ee833b0d56344c2c68c650f9a25a62b88d0518d60d341a98cf306ff012c1bf852b1b3e127c20b80d925360462463c5e1221915c63ee8571121e162468942b78cce0adc331472787d2231a2b8c7dd0ae21c7a2c7ca370fc915c609880348a6f008c56b45218df2364c79e8fb1193513860988d3d07f641dc626825f1bb635043a78ae287f704c46f842dd85ba102219dccf10f9904c609884e11a29097e38286f715c504c619d853708da04ac0988c6b0fba0fec6af834b04be03d4347858f18c90fee19d80fd1ae2343c5dc433b8a6e11bc2908c6b0fba0f7c2b8801507f60fc4393833b0d1e1a4c33a890f1b4633c44cc87cd05a625544af8bbb109629bc3ef8402867714dc2378571002a062419d82131a1e443219dc5370fba11bc2b8801503020624290867f0f860cea2b8c53707be148463587dd054a08541fc83ef0e4e15c44b4899998d61f7434989990d1e243a4ccc7dd19e214843e6895512a6257c0528bbb1742212c5378bd30fbe134c4638dda92d319fc12f87c30ae915c629b87dd07f21c9c10a83df08da04ac63585cd0ae20d1c1a68b8917b6243a29bc521194a343c29b85771267329407d83410c5e1a1229bc521194a343c499857b0a6e24e62ee85e1002924ce63585210fba329407e80fb0c5e3c5400a8ffb09661c7a33cc693041a1a0a2c7c58f121d14de10a903f1e29148629b84e11a2a11b409585208a6f31ac59f84e11a2a1f7407e85368a431f7463587610e4e14844878b3f09c2345407e87390cf60d1c1a5834d133114de5d9871e8a4331ac59f84e11a2a03f4098847b0a161fd45dc44e198d62e243ee890f0b0604c219dcb450e3d04c663586e70fba34143488b7f1bca34546fe81310122024c3b18c13166e11942908ca51bf21ecc19d890f10461f7439382d1014e1f146788da309c20ff429b8e4119e6161c1b28c6489c30b9c14c828f074a04dc38f433b98d604c4682852108ca2dfc3488b4f245504c66828b7f18d604c4230833b12d215b4026433b8fba243c6f28d611a2904c6682813116fe24e46358691194604ac5bf833b01b20d944ea433b98d637f419d812b0fba2dfc6788679068a0d2c1b68215121e0054295819918a61f7449985b50c12176c38f43e1967e2fdc341433b82560cec728834486771a44651812b06760d2c10a849100290cee19d83f107c104c60958d051bfa379468a87dd16fe33c46d18c6b0d221b9c703852b0ada243c270836519e619e46b8834b014e085433d80150f5e1ecc41182d105ce1c9c14782990a6e04c41d14537877a14dc3788e87152514de1de8ae313ce269c50f8a8f28b236c437b828705e2415c45c91f9119636e429b81ca8cf31f74635856d121e14ac5bf86910dce19e459f9167002919e667983bd0fba33c40cc81890c1216d467544e18fba31ac095856d121e14ac6fe8b7f19e21a441a28347042619e45fb84e103320fc430481170b6a0364a6e8cea8adb) (ReplayFast.packedGroup 6 0x192e35484e10c9d18de01a807900ee01d402b805300aa0ecc1788319063a0d347a190e5039e093c50341f38c5a07ca2ffc58d140607be50d88c903dd0ebe31d83ae8bd3008c4f145a785fa43cc4b38e608b37008c12780948a8b0eb4675452f86ca340a290c3f1074d133e8428014897702545368357160d12a65ce87948937186c12bc2f71161077e44381d482cb03d41a58d71042a059400a4197aa0a1ae41a241659a1e231a0b0cd1116b630da087c01f0c6a12a2086c6f70a41022604486951835022601a808915b1040e4ae875707ce429a071c70518ee0dea044c039012a00d456981df15b900e635090fd00720224313816101c3095c2338ca31a1d0226399803921fa4404026852f006a29dc56e8ad9021e2b5201cd10121fa1b6c3998039011204242ff4089812a0e2c0d293b30936530201cd0fd22021ccc3508627007200d40848017021a0f5c4fc832301c22e6c4c381e10daa110c36f80730b4e166c3b78165032e200201cd0fd012a00e40d28bad14ed00e63998627220243f435080951a420c142a284bb1cd21b9c2e18e03087e022405380bf0e8220040b383f1074e0e8436783a902b6391c0c5844f0b9a133c36d8103099e038c3fd8a250071040e55d8abf14b62ac452082db0fc625ac4b788ff109615a4081840a807338043f1896b11fe1df45018a43149a15a43a4803881c725d45dd87e301c6291225dc627097514be350862510cd146631380171afa04e2283c5250886127a27fcb3314b9126e1d6849a82c3189c3508161006a12ee32c8657130e110c21f84a885af25dc4bc8ccf12821d3c16b88a887f7189c7628715130e195c3ae86e28473189c76287150daa195c4c48443087e024c4bf84a882732e6c3e44113861a1f2204ac095160620ac5fa864c81ff1ce46fc4095812a044c9d740bb86ce0bf407f80ba82271e1404a80c30a320256326811317121a5404a81390d2a0fea089cb89047218b48808a531582044c56f44a98dbe1b8c28484ba89370f946888bad12f629544258e6287ef0e7c1f883ef002908e61188afd047225b44a0867714da141c5818b090dd632bc58141138bd2044a11cc49b0fba0fdc56f423180320e2c11e8afd046213fc29784a904720fee60d8a84847300643ee941b077a25ac1fd847b1a8e04e44c6823914a50fee00c8ad1155e3d047f6423d87160fec11e449b95be0fee0118021161108f61c584a915be206456e423189521f5c00c84a909fe1ce41b5823d095213fc39c849b07f618947238ec30cfe06c41188d0f16cd0fee1c5863707f610a231bc4a910320e2c28344ff8a5e0e2c281802315aa14bc1c58503004613fa29bc7c31a1e19f433f846f257114be1c5879e847b08f45fc438b871618dc29794c1049e2b621c5c38b09523d021c5c4a918360e2a297c10909a90e2e1ce873d0fee0e2c2978afb0e921d2c7668ad7021206947d582f101a20d4463d8ff717d6232c29b46378952306a2f2c3e90322498a29bc7890e021c0c4fa8fc5032243a2297c02109ab14dc56c44a98952008456b84d50a5d14de39e8ad68a5f0064254850780422b7a254c507004612a429784d58e7a135455485430b160e72297c5070046135457b8afd073a14dc52580c30a5d14de2c58aa68a0f2b6400c8ad70e7a2b7a281c8eb15e913fe39d8ad689ab1a549be879f0d2a4df426a853715f9135634a937d0e7626e2254cb0311d62bd434484290d2a0fee5578afd16062b047c5891915be25b41fbc109296104c61b38130870f1b445794375904e192a1b8c6891c890cce3168e0c85a71d6436f42a38e7a426213bc3c31eca3ef2137c69918e500fe1a782d307ce1d4c01f424381aa001c66642378d323002112c249229e1eca0cec30d196502de17e80b6821f043c56b413996122bac581840d14d9030e0618019027243bc65b8051033a0dcc07a8bc921e6339c5e7419d9ada00d48778c391876209c1b983f700320bfc07a8bc907e243cc6728d87212a0f7c00d81b9031a347c1d4819d16122bcc8ff8afa833b0674536952d15e906767bd897b14be212c16d84068273142c09c8109018630ec00c8adf033a2b4c08483f703bf10cc56a41398032142c01a8adf034a142c0618c3b006a0fdc09c819c8377237462c419d904e2b7209cc3e5075a04e4699417d8f8605f2061c6530a7e08940ce88c71cda1774061419d83be00647a082250d2e14fc0d2819d15d22bcc121844f161906760d281df00323d04112869721ee0dd44d0853f118e03d45868e6d033a248c2e685dd046e19b400a834907be2da416291150dca432c0dd896b12ea200c28342259e82077c28586b283bf3d0487780510a7e38f43e780f5033b313c2ba410f901a297a00cc8211c7a2084254810f0bbe006470b86a1104216643fa88c70ae6067427f8808821f208400c8b9300462b5400c8e170d46008c52f810f1486006470b86a116522a7a087c0191c2e1a840118aa10a6e006470b86a10b32043c0d2860525ba077ca19410f8a6e006470b86a110421664011810f0e6e0894a7a810525b9089629b845504ee00642cc8b24821f043c0ef8bf114fd077e48f8df4821f203456c40198032077c410810f0ec21ddc3ba826f13760054090c0910545043e0ef88211c2e043c40982cd044a1d9c3ce812100290896410801903be13546f780910a05))) (q (q (ReplayFast.packedGroup 6 0x6be04d809d1dad063e3e6895b178a063a0d3c0fd2499063e04d8097045607dc0a18219154a18b40c787c7060609a450b846d0d0a15cc42e8576831f18b41348a171b06286a0b7c68b01aa283a0a1c68b141e1a2451680d58b12284a064ca5300f6480c58340b18c4e063a056c26507490256560936700f719dc04a40078a86069c0588b07000e2fac1d982f109760c640568a6d038a39f44ee89ff00520cec2ff8bbb21d61f94269814d107e3b2c484816f0b76188c46240078192086405680290bfe23045dd83b305e243ac3f2828b09a620fc1d7887b11a606bc03d80070346382a064c1a70162150c5838beb17760ecc18787e5294236e2058c0b102862eec1d987e517d60c3c71780c901a902c60a18bbb07661f945f5821901620d4c6dc40b1977643ac1d987e509a602b414580290bfe2304178883f075e21ec05841af815a230477c81a300f5050e5dd854321d60ecc3f284d3015a0a2c014833b0bfe230417889f707ca3be497981a30286215c41f884f126a24240d788d31cea192a0d7c28b0c761b04384416f815a00a45dd90eb07661f94269828b0bfe213c17888d31cea3bd2058c8d300f6001c0d181af070501ee0568bbb21d60a2c1d987e509a617fc0148857114e214c442883f10f6230417881d5190e096c058807a81ab36e417885ff015a00a45dd83b30fca43ac26983af11a60a2c5f58697063103260568bbb21d60a2c1d987e509a600a419d85ff17d60bc44ee8357063236e4765869702dd02b65f582f107660c74013833b0bfe23045dd90eb0fca134c0a680c90c7202b406a883f1d9621ec46986c109cd05be5dd90eb11820bc446983e50d823be206acbeb05e20ecc18e8bbb0fca15545f582f107660c744608bbb21d60a041c480a91e0605bc3f2814d1a6e03541ac8e4e81ab150c55e40ad97d60bc41d9831d17761f940a690eb1a6e150c2ff88c10a9e02b412182811e060e240b7812310f221ac06a4243815a153c0a684d3004e20fc43680d581aa0d6455e40c997d60bc41d9831d17761f940a690eb09a6009c69b85430bfe03242a780ad048603541ac8ae708fe3bd2121cbbb07661f9487584d3034e17fc46082f110d221b443a883f08fe0a047818aeb035f0e241f6812281932fac17883b3063a2eec3f2814d21d6134c0138d370a8617fc46981af06b203244fb8ae7203639620d7c2f111a62eec875802d0d762fac1d9831d0fca05342698385004e34dc19d81a70a8617fc460830f04862b9c4f38aeb1d960a047818e2f16920e2457080a90c42187c41c883d10f6229c0d7424397760ecc3f2814d21d6134c01385ff11820bc423f847d107e215c43d886d114e090c13e825a870b0cec5f58543162a2bfa19dcbbb0bfe150c19d89b7034e1e1455e8831113e21d40418b0707661f9487588c117d60bc400283eb063a153c066827d11a606bc1c2433b9776069c3c290eb0df63d9c1d98daf0fca23041f18447158200141f581431f8e0cec0d1906111450fae0148bbb21d61bec1d987e509a63d9c6d785ff11820bc441f8857075e21ec44388a711a6075419d80b107d5111e1f18029177643ac37d83b30fca134c7b38daf0bfe23045f582f1010620c442b8875113e221c19d827d06320d5c0ea800707d7068ca49427d9776020c1d987e521d62304178854f019a234c091816f04f90f8e5dd83b3034e1f743c287e50b6a43ac26986e71ece36bc2ff88c117d60bc418783791a6e0c741a68359004e0534717883f10ae214c43d886d114e090c2a780cd11a609f41ef81af13fe4e4c56f8447025635cc4da8af4835f0fac1f681af193909f677c92f30c6e06ba0d3c5ff11822fac5dd83b305e2008c0d390eb0fca134c3278353172a2e1418c8db9051620fc42b887b114e2b646d7833b015201ee091807b07c609f477c433b87660bc41c28fc7056209f213bc57f1585069e011854315b61aa45dd83b30fca43ac26988230f0a17fc4608beb05e20d4c58a88d3172a0c646dc82771d76069c30988531d961aec7c086230d8200b41c1838907be02a441b89eb0ec21a1c19d46a997760ecc3f290eb09a6008c2a185ff17d60bc456d8353162a2e5418c8db905161a5e2a78ef48ce31854562464f8a862c422cdc9f7136e2c621d7c28b24920eba2a1c54303be006456f454383be166a273c383071205bc74841df91822eec58f83e50dce3be412881df0a8618e401684e70c9a379a273cbeb07660bc463d84e7006a193631682d289cf2fac27386a91489150e0ef8785177631f446083e525e6050c58f84d30dce0bc478185ff17d60ecc2a18b95170a0c6442b81c3126a1c2435d802d1d1a19342a780351c662b52326cbbb163e0bc446083e51e0631f426985ff25e6050c5f58543172a0184485864b977631f446083e525e6050c58f84d30b75150e0ef834d069e150c6988a608a87077c1a68de883bf2eec63e88c107ca4bcc0a18b1f09a63be41788f030bfe2fac1d981df004e02a442b8853109e221c453886b10ea150c590864b1a6e0d4406a854f024601ec0d788d28c97068c32581d48a872aec63d85428c9731f40a1830f06f20864a60941b04fa18de03d812283bf0c6418e834f06a200a40d1854310ae2c840ef45ff94262fac50d87d30bfe28b401a863701a2280c3258a1f0b3243bc5d6464b97d62eec32589cd140d) (ReplayFast.packedGroup 6 0x257c5e2884b045607dc0c787390e9a289c7a7840901160ea41d683df1412283417e8bd1166206bc50b8d0f069652f431980a0835f02741348a2c833b12d400a418f8136025c04e8a2d0fa6041c06a8a310f9a256c5e2822b03ee257c425895317421ff40c78a0307be0f940458a0d14120bfc7cd418f813a28b42c3809d145a041c06a8a310f9a026c04b895b178a08ac0fb895f1096285c509818f0b1a280a0c7d0f301162822083c7d300ea01dc02a807900a6015c0028e6f013a28b451487431fae3d2206ac0d5141246bc50d40d584320c3c06a895b178a2a942af8a1a81ab3b9c04ec005006a286a045c3bd1e9d001603c807700ea015c0298055000a43a404582ef044608e4504809d145a041c19c8a31077a06dc7a780d5119a070c6e64107800a02745168a2903de001411c8a0900aa01e402b807700a601d487486eb036d027611c8a090446022c3e387c500aa01e402b807700a601d400290e90432026c04b809d020e28a41138f6d035e256c4af81c312822f1442587950f2608ac7a786e70e7207dc1d5865d0d0a283420b819c820f08e4504822303e21a1c0da818f1d1a28c437383bd020d06d611c8a090446022c17781c3036a28c41de8bef1e9d06d611c8219011606d40f886870f8a39a432a8829140907c611c8a090116015403c805700ee014c03a800521d20864872827d1462090c0da81f084730bf4045422381160d3c17e8a0882df1634509408b82de28b404581c306ba06ba0b7c00500aa015c03a807700f2014c0b790e50116070c111805500f2015c03b805300ea43a404d809d1d6a225c44c8915127e42b45188339145208c4374878e8447015403c805700ee014c03a800521d205bc872808b0386026c04e8c430d1e28a411886e90f1e24fc66390ad03df088c518416f8116070c002816f145a1a2411c8a29046207bc6218eb4847305bc5168689170d05be0458625038606bc1ab8a0903c605bc69241ef99c63d220b7cb9b1435022e02a807900ae01dc0298075000a43a40458a0903de28b40b78a3104fa08e450f427d86ae073c5b18bff1d6908e602a807900ae01dc0298075000a43a40f78a2d011628241ab816f146208e45148e8d0dce07bc516808b14120d5c0b78a310f9a1e844aa423981360274375823882df07bc516808b14120d5c0c782431452015403c805700ee014c03a800521d205bc113418f831e28a4121c35700aa01e402b807700a601d479290e5039e06ba0c7c35700aa01e402b807700a601d400290e9031e089e03c807700ea015c029805521ca3e245ff8d0c831f18940c741ef83de28c400282238042286a0f7c0050116282402a807900ae01dc029807521d203540dbc3bd069e041e8178f4e81ab01e403b807500ae014c3738d690c4a3d82045c08b145a03545018005171228a4083894510960d6c1218f4e820f1e141188f4881ab00140458a2d00aa01e402b807700a601d4874809b013a0dcc4e88f6b141e284c51482310f2624fc6638f8b143e1a24665408b84d2285c06a8a0f1952286a002c08b0c5a041c516835d000a287c0c78a290e1a3a340e181ae831f026c04e81af0f9a070c4ad865912823052002c107145a0014518809b013a28644ad8941031e3b5c514418f8136041c516835d012e022c0c741078116310c0db8b891452022c0028a3103de3d3c08383a9075a0f7c50680b71e82340c5e841b7800a28c404d807900ee01d402b8053013a01541138a29036e439437d8795000a28c450482271452015402b807500ee01e402981b721ca1bec111423989521f320dbc1b7011618b432c80171435089e0db82271d16287a113ca09000a28c40458b3503ee089c1de8bc5119e0d3c7a74227839e026c04b822684473f3449f41b78432261c0e1800514622824045862d0136025c04c83bd069e08e42058a2d119a232c44c88b90a86088c18b8a0d03ee0bbc33f81b70d020fdc6b18fde84b71c34326423986ae06be3e68b971d6900160d78a1f0c5a022c38a80051af208e44d28c1884733b1412d87150cae1b5411c93c284b712041c040058432022c0d78a1f0c5a1c5432b8ec514120fec4c38ddf0dbe1b8c3e987590ede135c0028015141a16fc2ed88d1071a262a0d7c08b04b628b4621825b145a06bc514809b013209f40468a0d03de10241f287d283df022c316809b012e23344678899128207ba13ec08b035e28a431c862d0432026c04e8a09154a225c5e2889917d6233c49f89cd1e9e1e547a48a0d07521b9c39c891b0fe619f436e89c919bd096e0d78a29011618b404d809706ba1f344ad8941178a07be7a48bb1045506be19c8a2d06ba022c04d8097031f1f344ad8bc5045607dc59a408b8432063c04581af145a209c1838e3d0db506be1ae818e811728c40c7808b145a050e1b08a0303de284a045c05500ae01d403b807900a6050c872818f013602743478a290df61e5449e8bbb01160d3c504408b8fc60ea41a6862d06b6432c5018a0d192e1fbc084808b1961063e02a805700ea01dc03c80530286439404d809d031e28b43478a29035e0c1c51886fb0f2a24fc49e889917763ad43f181c304870ea464b41af8432063c516868f1452015402b807500ee01e4029814321ca18b45528899127e06bc51881c5013602747a487950e721b9c36f9463052626920e2c8271091)) (q (ReplayFast.packedGroup 6 0x2a823a7c5df102d1d361838737911e07fa399c4fb04711cb64238a7085bf0b7c3b886a28db704ac07d90948da3239c11c42df85be0ff2360c3df1e891ae600b8c828d6b0f94a6c8e528d672b1452e8a111591041e10981068d531ce461646a780da1c8c14b89ac8d470fe4476463b8cba3d6432f44f585363e7a200c8b7167e0cd68a38014855339cc542421f8c6a1b8a001c27f0c3a1d0c10f82a9195a000c496892b199e24f419a42a992ee25e46678941066909fe30e8743262e1fec4bb8975199e24ac33184f50de5087e3a1863b0d4632b4001892f125625b449e87e119321e2a001c2a9080205d4183888f052623bc18b87430de601ac001896b12da333c4228941192a1f343c681a9043e07fa001c7e30fc2053c13f84c50486000c25246a392ea25e45dd892b12821f84379878b098a146a31dc401055223c41f4829a88031d0c3fe8be512ea25e45dd89410fc610043c642a98c3a1d0c154897920aa3e34158863b27a10aa63a18941124a1e341548c948d2f1d0c4ad895312822e847c6878c8c9f08c432746818c5218ac06c467786c615fc2c68ac90376292a1ccc305073200520dac1e906c606d48474087830205541c780868ce3053c1ac439987e20e6232dc02d0fc119565838aeb25422bd2327cb5715f119365828c8715cd192e37c86f7047118eea80893c8c6f00545fb82c508e9187e6d38ab68c2719c456345ff863a08e22f8c57d1565166e14d8238800b00142cd43af800a0eba16bc0051d9500de01b800505ad0436002810c8bd300dc0029034885f001401b842e89f7001401b84fa8b87001401b8c4a8a83001401b85408adb00dc00288aa80bf001402f414b800a052a0e5c005006e072a268c037000a1342009c005006e004a2afc005006e25322a7c037000a400a2a1c00512090cbe002832e827f00dc002813e89fb001469f44e7806e324a25dc037000a231225ac037000a375a21cc03708710176002803700b912a601b800520d5120600280371075111e01b80051a910a1e0028037050d10b601b901a882300dc002875087f700dc795402f806e00140174033806e001401943eb806e1fa21f1c037000a10b21c6c0051fe50e260028fb0870b00dc7634381800a00dc771421b800a00dc10d4359800a3bd21abc0371079003601b800c867700dc4194331806e20da18ec037105d0c5e01b8005162d0c1e01b800510bd0a6e002803710b50a4e01b800510c90a0601b800510a9020601b8005010109f6002883e84d3001442b4061800a0182131c00510a5090e002885084730014427422b94c629842198a66845329540f8c543082507be8568ae9157e27c436c8642835f1ed492b82e6831f2b0c0b7c57f156503862ee859481332cfc90e403793b600dc4fb8c0f13b602640f889c6813300dc2c689f6807b119c34c8b0f163900ee34c846701dd00de01d89df003227fc01b89eb007a275c4ed8581138e278c14d8109139e274c226856d175900f601d816f13bd00ee01b89eb007638e44eb8099006e142c4f5403b806e27ac415882713e627ec01e89cb00761a5406189d7013308ac4ed403d806e11344f5403b8076279c2068c1b139d00ee01b89eb0c4a1a2401d80e109fa0d9c29f89cb139e00f44158827118e14f443889f313f6098c6af812b0cfe0d2c39c924d20fa1bac4f7403d806e2e4c4f5403b806e3d0c4f54037831e277c0f781af0cc200ec01e80370c26187430a89ef13ce170c11486690e7202644ff87431a9a27ca04cc811101e4c6c2f84037807600dc83b8927113a08a44f38239013207bc1b581ef035e1f5211cc1ef139e06bc5f842298452249a115c58b138d08a644e81ef035e00ec01b87d10faa1a6c351834d13e632f44e541ef83de27da113c5dd1cd9088e1b488dc83df07bc0c789df03e323244f141ef938e16344ed41b78cb6197c3e2862b0c521cbc06d8330836b1c846e341af836a273c0d789f7031e277c0db81b5139e0bf40c789df035e27dc3e6895b124a41dc3098d8313c506de1a6835f06ba271c0dd89ca836b06d40d789f7007600f41a981ef13e620a40db89ef173e19aa0f7c1af13ee00ec01e87431e0a1f320dbc03d007606bc4fb83531ab2279c313818f13be27ec0db8955000e274c50a89e2836f06bc3e689f6835f06bc4f385e913fe20ac4f98433104e27ea0d7c1af036b17a44ff41af835e38ac4e789cb069e06d42cc89f2836b00ec01b803d0e8619a45ae8cbc835f06bc00c89fe835f38ac4e5818f13be00ec01b803d105627cc3a18669124e249444e8979197a1ff41ad83df0e1e271a0c7c18f13c5003e0f4800f0cbd063e7568661006905be2be89da813308a44e5407999ce0ff416686a680ef0bf4106924306c648d48898b39065901d63a68f450822165a02bc09107ed015656c833915b5014e32d841716e500160028a07013228b41b5818f013228b403a807700aa01e4029805702de39bc0028a070032209c4158a35146228a46d4843321c9063e04c87d5145905be0028a070132113451641438f86343c0d88658820f1f0c4de40d5903a2814191409d8dd23f6204cc8df0132232450d409b88c642e42b981db1a1d02660b78a02812f0d8c0dd408b8d4a22ca002c09d145a050c3e9807500ee015403c805300ae0014737809d145a026c04b8099020e035451887cd12b6) (ReplayFast.packedGroup 6 0x4240d28149298214fc2ea8dd508da019c016838b0061058e00c82d280a7023401c801900f600d408486890c4a06947158f4100a619cc1098e670b46105c723873903e229c48558a7480a700d43448f41007238ac08481a50c4a005c00c807b0baa37545c38053298208c45d6816303861cb411440398032097c2cc91f30071097e8cc82e90fba006412f836b034a01eca6e830921ee29e453f869507ca1f5c1a68153011a093c52a430980320dac0d283090d5a006403d8339089a0e5a19cc01900f612d42c0899e861306945d6807a84bf2f5404441f380322f548cc8088802f00d4312801683df048c43b8316802f042400b86b927860dc202acf8f0bd100860f7837500aa006441381f3004229c20f9c50b076a097c51d40219b2e008202ac1ef00aa0c242c2405586d607bc00c8021003201ec0d2833906fe07cc5d6402180420152285c01900aa209c61d83390b7e00840848ca128c635744ce819b25aa182a1bac1ef00321d6c1ba41ef83de0db65c4837e86d7042404642d3849e01520f7c1ef05a60ba600c836d00a90b4e0468019161207bc1b58109049e02240a441ef8032015455f836b15d200d408481a50a822a0c178824f14d60ba41698afb03de247445e852d0a16334c528452da83e14b2169c36b15d200641278a6b0a820ba408481a515060bc401a8abf0db22c243169455069e0eac4e68f9d1176230c466891907063cec742825116021b9c1694541849e00d45158b0106d62afc36c8ae900322c2453593bd06663f2c57d452d95d22bec4f88f9503dd106620c8194885b10b4321441985022202207c147081b146c03088f687c739b458685cd089e39ac3fd43c983122fda1bfc01906e90dae1bf8acf06d6359a1bfc599157e0dac55680c313c10dd601a805486db32a401a436b8d4200646d0836b0d6a1f42180c177212906c60d88216852b2c1457c8aff15e2187439d8b6a84f718a420c8656849b0c04866423d86b606520e2c8a1062d06be0aa8b3a827b033406985fe82673084557413195d62bf475b8b0282270da494d8346821f092c14b824c81cf0da46e8401b85fe03d4387836521e615e4930832b12ce078c00d40b38d560dfa046c01900ab02340d2807b01ce297c0598ad30f96268c087805515ba37740898a77039e0bc41a785408227043c8768ad8821f1e14046807b01ce14b40878a451876209c099410f811a039c03d87850a5a044c3c2810f011a01ec0738a5f01662b4c0448ddd038a284456b411393b22aca087c3a9011a043c046807b1bba06940738a5f01662b4c3e587dd00aa0ce4413865305b629141ad8403119a233c45c8941139a29dc6cb8ad7047a3cb2087c3d700f62b740468ddd01ce297c0598ad321da2b640a9835b02662912046c0e714be02cc569808d15ba04c40898a7704f6103456c882b18da1b9c08783f107de0eec00a8523081e06ba087c08d15ba02cc569811314ee039c52f840d15b231b4373882b060a09ec49b813106ea0f2409e807304ca3f6c14a810f16761d7c839413d811a2b7409880e714be02cc569811314ee103456c882b18da1b9c13d837507921c1438391991542073c4d1813d02aa4ff43a0821713260db452283e312d631f42c5835886eb0c1414c894b07ba05543a0427b86ea20ac0738a5f01662b4c0898a77039e04c40468add134646641a783bd154231b4373827b07be0fc41f783bb002a148c3da82d10806233471e83e3148909ee182882b18c20e7c1d0826504d609ec1e48217069605fc1dd8bcb00290f2634787590f610dd60898a77011a2b740738a5f01662b4c2068ad882a71bec16d907882270d9c05980e702620bfc0468add14be2b4c00d83a90792044c4ea863504da26a439c87d5105653b456c41138166039c098801b0792023456e807b15a60ca409990931702044c3168ad5086637ac56c41339566039c61d882b0112030c66b401b85fe0cb41958e711a3e015c68181530036007406c4131826629dc17f80b315a62b5c046871f15ba01ec0738a5f02622b545c48ad9046232bc49e8367126104ce04680b30e3e2b5c56e80e714be2b4c5898b62811b0de403d87cb00aa02341ba8132826302cc0988ad28a2f1d2418b41338f0a039c52f80b315a62b5c1188b3c81cf02cc569801900f61abc415882715b22b74219844d15a902ce059801900f502ce0598ad90d363d0409940b382661e1407380b3069a368455080c30be22b0a073c1330e861dd2059c78502661d74667877115aa44041b68aa101862b0c22a866903ee02cc1ef89931bb902ce2c28add1c56297c16d87850ee22b543ae8ccf0266440455080c3158630a46da84550cd207ec0fb87bd0f7626047ae810113461ff44bc897b1282212c3c98caf20ae100c2048147099a145c53b83a9027e08e45c580b7063a039c06380b28ee31dc4099475d8b0a38ac52f82db15ba24fc4b589770f2632bc7a684cd0eb91dd656a87718d123d023aec58515ba268c3fe8bed088e2aca3a8c24307d51ad64158038826738ac099882b148a1fdc559803913b118163128d208b0b209c099ce55154216145f88a770ea22b7419c8d7b003238f4099823100f61f2c02a8a5f0c0a1ad40d246058ea2181456e47519af6297c00c807b1a9a2b6472a87511c7a2e4c5f88ad514ee1fd4406852d21ce2b5a3a8ce550b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a346ee83ad0571052638686270eb21a1c5a48cfb029214a43b542d385a629dc0b8808d15b22acc0a08adb0afe16342c48ac3148a2a8487980f5027207dc2bc8d5315a90b4e0b8808d15b22acc0a08adb01522a34182857f0b1a16245618a45154239b407a81391a1e31542bc8ad51f42113c5aa425395ba094c56c42b9880a1f8c20187e5051a0ae41fd42c3889e3352129cff5151a02a42524215879601da0ebc81d17f60b4a0d7c26b0c4e2cba0c7c3651136340c8364141811a2b6c0a0818e832b1ec42fd87b28283050456e8171011a2b6c2ef8adf0bba24e41fc85cd0f9a2fa4265895507d237745dd81d714ee31f458f8215035e09ac56b8411032906be18283f7035e0e9a10ac5df15be05040468adb15ba05c43e68955177629dc58f86e707f224e42e684cb1bba0c142ee8485069607dc10a82c3041e2b541fb8d0f0aee479449b86e115ad075e1fc808d15b61c3c0eb41418282094c252d12914ed094e0a080a91fea2a320a0c5df15be24e41fc85cd02822a3479c80a912ee29dc422808d15b6489c387825282832b640468adb0bbe2b7c49c83f90b9a0c14252834306960d340a0826b09aa2fa2252c08d15b60854161820915aa363c3a193d887f312941fc84a5012606242e685f5098a2b7a265c08d17b62b6a262c08d15b60b241f78a8d01523ce453b897721e6211476d8a44894b24e409144858a1e121439c808d15b6268c26284a515be177c4dd8ac30ed21ddc3b98ad915aa2b5c2658add02e21bac2c18d2b0f99132e56c84cb15a6134405e8a8c89a3023456d86e92086297c054922714ed132e08285ef14ee02a454644c5900e2b7c252c7390b9a023456d817117d112161668cf8889b14e4469438387be4152159c2cd0312143c00a41d783ae2912156c08d1f222b6a153c17505030ad4240427d8a561a743d742298d8a1b1c31184c509ee1b4425241ef842a0b3a0ddc229148905c65598171011a2b6c1af8a45037609da0eac6150b3e170a0b8ca77011a0d4c56d41098d4a07a408488b282d331743dc4145867641ba0a0c39f074e0f3c59d40bd903a08446a280bd10261ddc4dd40a986f2132c4aa800715ba02a41ef8ddd15be47d4091c16f158502a61d5808d15b60d4c265895f10961014178895517d60c640a281411ca6100c8328b151182268c1c19399034605a405482a710e6048c43c887b110a09f414081d50a2a1cfc04e414187560de40468adb06a62b642268adf1bba13046888f3917a60504202840302da0ab4140890d099612142e9414187560bc446688cb1172230418c838327320acc0b880a9028207ba260c35317b1113656c8379011a2b6c1a9844d0bbe1304561444d889a2b62265c08d19fa2b6a226c08d15b60d4c3e68955000e113456e44c1890a1f320b7c08d02de2b6a242c4850982023456d8353151a0bc41d5895517d60c644af884b12a62e844608adf1bba17442018405273205141fd80a9171d13065468955000e2b742e6844c890b2a344aa800715ba254c5d08f3915be206c6e0444d97562d4435143b58d3a197a0ddc08d15b60d341ae81bb14bd0e2e2c68a4486eb023413b8ada86e7023456d87cd069a0d4c1af8a77148a06ec0c74371875a023456d835d004a33aa185c30b09250d9e59f8b7a86730d0488943338eb21eca15bc615180a0adc3a64309886e10c448a84d122ae04f2174c2fd16850b4e35188128573268c559825f8b6e090a0b5c40302d6102a114c08d15b6075e2c68ab2832b2acc2dc89a30c950526312825b0eb20892012c22906ba0b6c3e6895f109608c44ad8941049e2f1401281d71e9a396c65782430fbe21fc205816b032a097c47983eb09e20ad40a4851a84bf0d7416d87cd12be212c4ad89410462075c65787df081605ac1278bc5004a3d34121887f032a04040c68e5b17d22b7c6bf85130b6a4352118c3c11a75075e15c83df06ba1f344ad8941049e0b6c5e2802512be212c4aa8bbb046201f40b583e908162b7c3ef83bf077a34b44d8823904c6222c44284850e720d743e6895b178a255448a82db197a08b472e81f90b06075c691874f1561093e38084ca804b0094014822c84630ae41ef835d0f9a25545dd8231053608e43818b5284632acc3a287490e7e2b5456f857f15ae36542ef8ac284532acc1ae87cd12b625044af884b05b6100c3ef8caf1a5a13cc4aa8bbb134616244d841f18f0e13cc3f1829b077e08e20a4c3611d2904e62338691194614f468780fb0aed0426340928281c3037434089ac816f47147878c511d89014e1118d0e807329f40688a4a802f005c0464035837a341a018c0b700a600e41b980310f8a023401a824f01bf18c431780d918dd00e601c803106fe0234084862f0c5a1f0c9f680e117ce175442040bb85b236d205bc0310c4a0dfa018c36d00a600e400c807b01be02ec061808d006a04245f385d50a7641a40d285730b2a0ccc236838b060600c409c896b26be0ea407d80b720e245aa09cc02d00a600e466384c103860d9c85c4031805a00c457240bb811a037c0298039006a042412781a5017600b409c40bb80a20d9c00c811b00ce02ea09cc36d003201ec1c5914a82370bf403c8139042628ca06fc05301be35b41bf40df80a602341b390fb05fa04e2033c19901e2046a029c08d01be014c01c801900f61f740b1837f011a) (q (ReplayFast.packedGroup 6 0x4aba076c693041a19e491e8c0108461f1407645ab95060d4c1b945a381ea0da41a340bd8c5218ac07d4017802e02f22ccc0171dd5165600b86548b0b005c3264583802e18ea14ac0170529001600b80048a8f005c7914541802e213229fc017164d14e600b8c7e84e7005c139452d802e151a022c0170089146600b8ba48a2b005c967450b802e243a284c0170fb113ce00b8dd889c7005c68d44d5802e3a6a268c0171b75132e00b8e2c898b005c9cb44a5802e4be224cc0172651121600b9514889b005c9d44411802e473a1fdc01722050dde00b837687f3005c41643f3802e29a21c5c017136d0dfe00b8af886eb005c57f4373802e2c121b8c01715550db600b8acc86d7005c55e430b802e2a02180c017149d088600b86b683e7005c57841df802e2b9a0d2c221003500d601a867c82c71aac54e415d802e2c1457c8ae71b7654fa0a9c5250931046e00b93fb15f1037e314841b0cb9030e3a0801481130d7c529407b802e4b42011c04b0d56008c29589bb0c1e181c24f815d09c6172a028c20d0276189421a4031831a045a010c06d01ba16aa00cc7c501bd005e0b1802100620dac0d28a5b002e29cc00c807b03be232c79d836d1575005e010803114b60dac0d283ad003201ec1f287dd00a207cc0448a4106b60db455d815305b62ad420188cb177636bc00b8ab88113030c4158c3a80a300840188a5b06d606943ee801900f60c041a6835b148238f44158abb011236cc0288ab900ce0dfc010803100320dac316811b15650c0601080311562296c00c87dd06020dfc5c48089273d0c0617e8021006200641b581a5075a01ec1f28e3d10562aec0a98db3156a2ae428c801a84e3083c49c41b3836609c20e2c1c504b10b4e0a482c38046006a13bcfef003504de09b801a842318d418541d78122023c1cc41bb804e00a418f4171834a2a5a0a4c07b160d050637186df0a120fda091c63521c104161c682f50899002e0ff81a90016321205ec21906ee218464a40a985fa387c3f786b0811b0d9417e8e1f0fde17f202ac69d0f65009631586250d024a6c1b28300803b0bd4198401b8246009448380250292006c53b80a9151a048c3c28141060a0fcc05e8add003a014c0dd4025804a015456a4025804a023456d8ab3024605045ee80f5071501560468adb0282048c0a4801b14ee02a45468ab306a61f344ad8925004a2b7c3a1838b060a39b407a8d0f18aa15e47d0844f18660d2a012c08d15b6305c559401b811a2b6c0b88a5f06ba05243e689551776048c17e801b15ba0dc40128a8d1a122b5c00e8cbf03ad00760468adb1566052452f835d0f9a25545dd80251a122b5c1b88a8d024605044d18ad5003a2b7c9078825203a01541d48cea80ab0fcc7dc86cf18c21b5c7bc401d86ba1f344a98ba112b625044aa8bbb01761d0c62380850ffa1fec5d787511cb5006e0468adb02e2297c1ae81490f9a256c4928941024605040828adf00aa0f2c00d801d15a6084456a8743195e1b9c60c85c9134a07ac13b8d9a84230074569810502e2048c52f805502820f2c00d8adf05fa023456d835d02921f344a98ba10f0a352c0eb90fb03c61354822818e803b05c452f810500aa0f2c56f808d15b60d740a487cd12b625040918785003a2b540eb8ad709aa3cb20ebc2fd0c5a1e44687821304da345c1fb401d82e2297c082805507962b7c17e808d15b60d740a487cd12b624944a081230e863024657844f0dce1ba41618c1915ae0fdc68f8d1d00ae172400e8a0a820b023456d817114be0d740a487cd12b625040a08211020a075c56b8ad315aa1ba4aa14055951a023456d835d02921f344af884b12a62e8416d81230aba2b7c6ee805504a705b42044171824605040b881e905fa0d8c02990b9170215d20b8c17104a62b540a48ad305a60dcc3748ad7024605240468adb0282014c1088a4515be0d7c6ee8be486e7094c56a8ad30c2a048c0468adb0282014c522835f06e6070c653437386c60bf49d590b903ee436c1048d5314010b4e1298ad50c2a05c40468adb15660bfc1e5837312aa2454156832b06de0e2a161c1490dce1ba460c8ad7057309944d242ad8386079432089a5191505c61298ad5011a2b6c0a4814115ba05c43e6895517760ab456984e108662a3456f8363241e43d439c87a2855b023456d8ab302e21f344ad892504a62b540918141055a2a843528d8904ee251c1c54277824605240a087c30c4e0b0c2b942538246023456d8ab3028200f460b4149811a2b6c559827715b202340a48ab315b62b7c4118f970715052656c8171011a2b6c0a48ad7024615743e6895b12a624945d082ad154204e456a861d16be3cf46c9819d8b3e05be1f4848080a7014c736414982e2023456d8ce915b20b4c569870d0c4e1aec1298171011a2acc56d89a3010a05246178a7718fa2c7c2db82d7163e0a2c63e83bd0f9a25545f58555063d05260468adb02e22b641698ad302922b543e682b9060a254c5d08b5f12b62494559837507be0fa40b7873907761fec2bf8ac3090203f4800896082df0c1456c82d315a6052438686270dba2cc40d78217069605bc56180fb01fa06721bac08d15b6094c0b88ad905a62b4c3e682b912a62e84422870d0c4e2acc4d1855f0ffa29dc39c8d250dbe09b468783748573257c42589531742094c559808502e2) (ReplayFast.packedGroup 6 0x31e3438625027222dc20085e1018e270a073c4e3024d031e07e80c7088a43e45df40c7a69224dc22084e317c61242036c325068901963438625167e41d467d914718c64dfc2358d64807f16fc03685230dce142c03285d7007d019604987630c4a1a1c61687b30d4e0b9a01fc37f00da0b0c28581f3029216641478603007e0dc41c5837f00da13ac161814906e61be437b81f306d6095c66785b50b321504285874700ca0f1c2ce8c2b06d901961b9814909a214fc85183e707d215f4240403f86fe07cc16181490b320dcc37b86f90a1601b429184eb0b6a0e2c34e836b0a82095c18288fb0b7a1d1c063830b09a214fc85183df07d21b2401f83e70902039c3a7403f89d6024c1c586e707e600fc4a5848105361ecc298864b0a1a034c0328494818f16d40f583c70b3a06dc9f8836d0856031c298855a854b0d944fe428f8c3a0dcc37b86f90292148c27580930b6a0e2c373836b0a820c1412b8ccf054a0db461483710d3a09f46f1850d0d3a16d43a385f3051e0a644a58495074a0f7c21f8137214618ac62e84d0854b16d42a0805f054a18a43158feb026e141413742a58a82097602f8d2084af25ac4bb86ac80db01b416941ef84ae10e2036c06d0ebe16fc1b9836d06d616d42de874703de31f43f28bc706160ea417e817103d6138c9f8832b0a5e3f6a0f7c37f06e607bc2e785d10fee14c44b5896511f609740b885410d7a16648e186250d0e3174185425d8a620e2c373830509c63f6c09a8015054a097414d83f70c960a74846830b01a6156c2be842b076a0dc20f7c3730fee44f40b8830509c63f6c09a801504ba0b841fb83a90a7e1ce40f7859880db01b43afc5bf0a1501b62df806c8ebb15e4210847280db01b43a3475b88ea055c1bb406d8b6a01c40368c71118e0b0c0a483730aba0dfc00a82a5080207cc2cc861d0a820c14271825d073e0ea417590a30fca0fa44b58481199e417a200c6250d0e10023a8c9c326fe33ea3a7c58106011d1e2de85c100e51d162be836c8e6b1274286909e8e5b176c392c5d700291c7e9e1851c8e33148c2eb860c8e0304d42ed86eb87421f1c2d646e18b7e306236dc57d06e1107e20f8f328daf1b9c41485bf0fd91b461b28e430b4d0106020834a8d43111463489e889b309bc2d684d90bb1092618680150912092435045e792e6179c20046c79a9632cc651856f1ae11ae629d85a88d6f08345da42e3927216b2105c68d0c4a1d9410582e30d061ecc24386568d6b0b9439146b187520eac757830a8b3b017c1828d2119fe1674595839912723fac137846312451abe0978072856318ac6a841c585620712356c4471e791a8609b83a68d37017c6594695996a43fc36d468f894216a22cec1370b3a18a43e446899a3e2cac0d94057811e06cc02b4151a48648d4349820d19ce03f40a884890caa03ea076c30b069a0d3c07683f28d032b2c56486eb159d19e61bf83750dd2077a339cac90dd22b12337c99115750066318862f05fa0d9494d92070031197e1bf86eb06e90356345862501a91336352865e86cf0c2c76d8f6d00a628ea196c6570cba1a944c3413d97ee0d9a00cc6250031014634882fd03fa0d1c1a191b5027a0614312862f167200544e2832d07de37ec0288725269107f63188213086901de3c684cd0f2501461b18b4900a237ec0fe80730e6a0f4c03b409b9272026c00a42c9a1e60b2438746478baa014a0cdc19b0b8218222fbc93900a50c2602584971efa149428f88e9238a0fda015c02b0611016602d805880030bcc00045ed80e2288209ec33d0279000e3758002804b18a401245b180da17da00dc5b1003516b62d6801a8bd74fdc00d412d825a006a259c4b3003504a6094801a825f04bc00d4135826a006a2d0c5a1003516762ce801a895b12b400d45e78bd6006a2edc5db0035175e2eb801a8bab175400d45c18b82006a2dfc5bf003516f62de801a896f12dc00d45438bce006a255c4ab003512e625c801a896312c400d453b9736006a02fc53b0035016602c805e870306ec2a1414b83760e02000c001029510be323842e8bcb18c46ab40138056004a1dcc73d16790b7e16682de867f0d442f2433986a60ee209ec33f0671009e013813c822704ac08941b58d3a06d2092c12b0249169e1b285a68243062409040b386ca02ca0e5c6310bd900a601481ca8a9f00ac2a74669a61e0db2054c3650151009618180248c6f18ac31b408b86c6022a32ac62f24b50ebe01483ae87ef0c141fb46538d16207a0abc62b02ad19363b18b3689af0d8c459441d89ae10722e2c68b0b8918ee3558b1a8c4718ac51f460f8c5a19ba1fac62d07e90ace1b482b282130dbc08440b18e3202c22b8c81d0ae111d631584748bff18c45c645fd9b860dd217dc2fb03e517ee62d838a8beb27940b845f1a6aa0dfa2efd4a10291174e8f6837e890f105c24345cb9c5e0fca2e4c57f071516ce1118d0f1619019e0258067041a012c2d942b381ea088c68782b2821f012c34c810e879346ac1e485a28b5316a400d45af8b5e006a2d9c13b0d32481c08790e30e8d0ace106920706921f14095846d24b60acc2bd426f8b66006a087c20d027609bc08788951ae50ec607a82231a1e39b4586893904120ec42d182c5059a1f14095841f0dc9108e211801a80471aac58d88230045108e1af8a3b1192))) (q (q (ReplayFast.packedGroup 6 0x160c32b81c30cea0d1c1a6803f07560c2c1b28161060100fe20188cd113222e40248d37060243cc18540298d4647d2004c0090baa0dac014882300d900a61bf803f00ca07cc02080550dce32341b980090baa39b418081490b3200a46678e091935028627c8c9a80531bdc37c861d071624b44b5897704ae021468887fd0ff613ac03f84f70c9605c41c486cb113e09447e982590b5a0fdc335819f035a0ea4490813717d618a463d80a1061500261b582c302920db429886e7007e019402a8c8d06e600242e6837f0dee1be40f9838b0b3239340b48d9312ea2eec49580850c96222c473802906da187464a8ef1130206ac0ff82af190900a61b681f30afa0dc434e852b07160444014844f0b0202aa014c1710432364c4bb857d06e225d45dd8085117214c472686f70df20e2c24a849d0886013408080ab08ae0a9418584d1069e0bcc01382f500520c7a055cd9312ea2eec042864b10de25dc47f85311c9a15a47a280af07d203a2004c06506fe1b9c01f804100aa32340f980bf104605242cc80e706d605241b683730dee1be40f9861d071605a400480a798520dc2004c37302920fcc088817106da1bdc37c863903e618741c586e708f614ac34e8009089e115c22c849504ae10fc26a80ab1e7a25d45dd808509fa04a419882f5014e0c2c3158d34815705c40a483730df20e2c1f383e90536192c0558129833e037a004c38b03e60dcc37c86f706da05240b4861d0cd607ec0fc812904ae13547a283e9001204e2094c14907160dcc37c86f702d219ac0fc85310b9e04a472680af02723d120b4c925199e25e47c98256827305241f483e70a620dcc37c861d071602ac325885905360c741de8f930b9e128c4ba82eb0aa6218a055c14907d20dcc2dc83c1010a14fc4b685cf125e16a40e28948801314c437b86f9001202bc055812904ae0a6c47d88db0c9610ec2dc855a82533e4c2e787ac82230db40f9861d071634444bb8975199e2eec1b584d5010a0be417b864b13020c72073c14906da0dcc1c586e706d614c408881710a820f9407385b91c66115c32582f905ee0c72088c69f0562037c13d85a881cf1a7c688897712ea333c003866b061607dc7e781770562461a05fc06506fe1b9c01f8c8d06e61bdc37c836d191a07cc16181490b3202fc22a8f9906e102fe1b68373017e0dfa06fc1370b5902fe30e838b041e198a036c8130bc61d9c3514057985e14ac34e816880ab142c01f8c8e808300fc3738c8d0a160dfc373803f191a0dcc37b86f900ca04a40a4859900ae01b402a804080db015c373803f02520dfc64683730dee1be403281490b321f0c0f9852300da196432e879b0d3a0dc427580930c3a0e2c1b593c304ae333c3318c2b089e0db449c851080db1b9c01f806506fe32341b986f90dee04a40a4859903e614ec0e181290292067c0ee81e307e60c2c268834f06d613ac30e838b04ae22e4667831f0f4a198c013830108ae11441b6837101ea315202bc6e7007e04a41bf8c8d06e61bdc37c8065029216640f9806d0082148c09481490c3a181c2e6850f0bba1fec13e836d12ee11241b84041825205243e3806503e60dfc02b804080db04a40a481f3012606dc05f40578b9a00540c48187069607dc8f2404180ca04a40a4859906fe1f1c0f9861d007e1b9c020882906e61be437b8055002a1e0c10b80570f521a741b8813902e205fc0d980df092206e43e381790c11015e1b9812902921f1c3e1837f0c3a19640d9811102e2015c952829d00da039a088c7c31a2204e44ba8371000e14ac088830a842f04a40a487c307be138c3fe817112ea04e40038371061614ac34e8111985e31743954055825205240f9861d02220fbc15f82cd02e204e41b8852b00a904464148373025205240f980bf8c3a0e2c05f821706e102fe3e387c30a561a7432b841b045e1ecc15d82bd06960d0c05f875b01ea044484f422f8f8e0b1c165834b068602fc3ad80f502221cd2020c065025205242cc81f3007e0dfc37387ed06e61be437b8041036e08bc1b8852b0d3a336413e422f8c3a0e2c10bc13902e207ac1b68c29041f249466789791f26095c1b541eb8f8e343c133948f041e3c4c07a875a827304e468841b7811e04a40a483df07de495c3fe81710a5625dc4ba800706e2333c1858c2b0c6e343c1b64041825205242cc837f03e6187400a878304fa0dc402083df0ffa04e64bb8ccf1852017c1b64041825205242cc87c703e60dfc020869f027207dc10b8c95037224944bc8d1102e205fe09a83a6827305e430540418f8e1f0c6fb86590cae0a5c173841b045e07740204129904633143cb86a3168d019636b850b027201940f0853b0dae142c09c86250d0e1b9c0bf85db0dce00fc36b850b0d0e04e4312817f0122270c69c85a8824f178430440658dce1b5c28586250d0e04e40bf809100ca023c0d981b7138634e401f81271946176c2d781291a1617aa093c0911a7219ec20b812b03d60fc409383a283d7176c2d78129226606041a541b78c4a1a1c0bf808f012241d417387b30a5614a44e1875121f2231a0bfcb3f20ea451c00a852317221eca09cc6d70736142a093c17f0695031e003841280cb1b5c28586e71d1a1b5c28586e7053a031c09380651385049e36b850b053a023c0d980e7196a078c29d40e781220f5c1ee830501cd) (ReplayFast.packedGroup 6 0xa7405a81578baa16fc02f81570b5a0e3c09791cc82af17bc2df805f05761fcc2d485ad238a0f3c1c98395278604d425584ad1966005406f862b02ae088428e40b5857e0b3c2ef80b4859f0de488482bf05961cf414e85d50b7e017c2d484a10b1229c455183532132372c3e642cb93222ad45398617058f0d4c3e68ca712aa256c4a981d1039224ac4a08ba1047d0b1630b82ff07961f34653895303862e841958383031d0afe17f829d0baa16fc02f86e10b5216b426d82a10e6217b47368d02857b0d0c07a837685772f043f5812f0dd50abe302853b060a16fc2f78bc10fd604bc1d08fa10bae22942d742a184b21b8214ecde1052d08fe65690550e7a431c0ba823e816b02d4098429786e207760ee836c851f45ac6818fd081bf14ec06f427d83863b1200ec2f3003909ee087830084eb11f4082401b8962006c0dbc1b7026a0eea138ce9314e1099e1af8dc8821f0da40874259825e2f020c5c3f10315095665783f2847f07145b7423b96060f9454a4235969a2c0a119c01b1d0616b205fc4b3017d08be49e83df12562dd46c74227825e347a102c2fd03b60812051c24b048a1aac051421786ba29b2102c2051fe20d1c1228185057e0ff2107cdc50e4907ee3f687f1054216a42d68b59184907e625b85a883d70dc40eec57d06d506f634f8c48837312c437141b7825e06cc66e8136836712e431986dc835b18c468c41ab89ba11120c4c1dd040e084208ec9391a1e14f408e4187a90e424400a853b0bb616a20bfc4b70b6205a684880e682cb1d2c28b40378c5a1db401b414382861b720b0c6dd013e050e2588072827300548ec83f4825318543a18e4a822314ec2d640e980e604bc2d640e78e8e14ec06ac4b7017f175c2d44049896216a201bc4b70db900a62818b02801b0dcc2d58be880130dac37380090cf2197c1b9837f06ea00a402480370586052437680bf09c605c42df800d0fe502fe37380090cf2197c1b9837f06ea00a41b68049006e0b0c0a4877903e61cec30e86ed0b7e1fcc0068171238a1b841e686db0886149427484a1095a02bc128832d0d961f0c315892f01be25e43ed40af860a0e9c09a8137002a188ca94400d83e61cec30e836d0a620e2c688897712ea25e466784d5125638dc4a08df505f20bdc18583711c3e110c29284e9192a260477884a1001a0d5c36588f71122095428d806d9cb607fa01bc6e7001219e432f8373005200dc31280d50d160c8c32c8443087e04ac03680af0a761f22057c2b103c61132036d1c500ab16fc3f94049801219e432f83730122012402a862508ca35ac3458c91042606f402040558012012433c865f06e601540364093866223d2036c51f0b7e05c437387f3238a110c2558f2080ab0dfc0f9861d00120b0c0a4864f0052012428f836d0a62197c1b986790dce015468889751c6e0c2c0b98443095613a202ac0090cbe16fc1b94049805200da020c5bf0d7100de36d836c80530dfc00486790cbe0dcc01480370bba017c2b94037889e11bc286846308d207cc2b881490d8204ac04986e7006e088429c80bf044d00de2fb853880530dfc00483750dda19e432f83730dce00a401b804100920154336806d0ef211cc60e8221003e108432e823f047608cc0f38d21069209d407e82cf002901b6236867502560d2c2b78cb280ab25f4236812b0d8d012622780290292193c1ba837f08ce117c0f9812b00aa01243e180bd069615d40fb85cd0a5a3344656405588ce07cc23d844f0d4a0fcc0a48c9b199e24fc492897906ea0b6c5d78f451b261e4c1f484f109e9012609581490cb2195c2218f4507ca05c469091c51b6e343a020c0090cbe0dcc014867900da010431284788083002432f837300521de437380090cf2197c036804107e600dc1b9802902920dd405780ab01fa02f400a8055029205c41f28048815715dc1a5857904e2343a036c0370012197c1b980290292193c33c837506fe1b9c1b8806d07e602bc05582210b160c0458680bf81ea050c1a540af8f8e0bbc17e8305161a0c2c0b88fa9060102ae00486790cbe0dcc01b802902ca352c1098ca506861dfc163875a80db00a40a485b3161607cc03689771a221fec0b885cd060a3fac6908d0f03d6270400a80fd046901b618088b9199e32540fb8065061600fc0b88305069603f405e801500ab07ac690403f8d6225c201bc0090cbe0dcc01481490c9e0dfc1ba86ed0cf20f7c271878102e200fc024805503e63cf44bb88b9199e00dc64a85b30d6207dc180806512e20c2a032c1e906c64eaa01bc14903e63cf44bd884b06e20dd47a2845307160fcc16d8221089a1b44180835b0812051c0c8803680ab18943428933194a3c54500404980120524327837f06ea1bb4377867907161b9c23d8f1103e63cf44bb897912f6333c4a0884b0a5a326c0fb804107e6113416d90f30f260c04277851b06b623cc0a3824280831a941588d0f0aee02f46c680fa807f00a41ef81490dce113c01f84671e8a07ca01fc44f0052138c0b883df02920dd41b88f4503e61894616846d07e604ac16d804101fa03d41a0833d01f6005418090fb058a0d6c18581c10756070c01f404187be138c0b880290292113c7a281f3185a11b402080490cea14e487986a0809304ac312867f028632ca020c37106ea0fcc16d844f1e8a07cc236812b0c4a)) (q (ReplayFast.packedGroup 6 0x2b8c5768c09089e0c142c68a4b161a03d46878c551f4202aa0b7c7cd12a62e844ad89250dd22fa43fe8baf033a2b820a9c0090f9a254c5d0895b124a25549be8d3d15ca2bbc14782350ffa123c5af82190b3e0fa43a64027816a002c040801306f211ec013815306fe07cc0b7817d864a25d20b7c37f03e609fc9be855d0ffa32b45d7816e82a7098410c937d1a7a15740a9817d15c62bb453e835319fa329c950895512b6072448a8941124a032c31f8c09147210c422d81ff112623920bed37d1a7a011c5708a7906a633f47ec8be917ca25544ad869707d624ac4a0892511421b146208fd30cc9011e9be804712ee21143e6835304ce0bec1b385b30ad60f8a023d37d0ffa551c5d783df07d2173401c834d18ae099a01ccfd91d6e2fb421b84f4804f0de4130937d06ea2b9453f8aef06a64a840fb83050b4617f2009c37908f6119c0798261001219bc63c8f6d1c5e25544ad8953122a2fac4a08bc517420a3c14e8ae314ca1bfc37e82db039e27b411681f7008e004c39c8e5b0a26125c21586432142186c30c802680272b8c34193eb0d0a190c0be803900250a7639e86e90dda41545d78f8307d21e4c5f684f4851f2fac48a8af715ca299c37a8617039e123c2a886430a9e034c00942618a2a09841bf81df07720fca130cf6d1c5e054c4aa895b12a624545f58941174209845718a7d14ca510c19c9029039e3dd421887bd0c36009c18d426192561cf461f878d05b23e0c11fc48f047d03ce23385ff0d3214f407d80f2842b0a0c28d88e111e904e655c867709090206370800b1ade020414f8bb7059d02061e582ff20da0cac1b2828e801702d409c800b0102063e3398aca810304e405a800b0cde15fc004400b86f211ec10a8d3d031e0e2c1bf814906ea0dac32781df06da07cc18583b904fe14c4005897712ea25e466382611282322447a8d8080170dfc29883750c9e07cc13f838b039a2ebc18b8081060e23544488261124214b43a6800b1d0224b2130c91511a63814218801c831f308c9be818f15922b2c5638a7504fe0d4c67e8be517d21a5c0b7421586f208541bf814906ea077c1dc822f87e6088608784a4842b308c0c78ac915962b1475182c714e9063e7bf857f02a70b2c55c41398272054c004837f02920dd432781df03e608541f986e10b7e063a10aca11045e550a0c7cd6f031e2edc10a81c303b62df44898ba1067a551a10ac3cb05fe08520c7c3cb05fe0a7c0c785ec82a71b840a98c22842b41b40c7c32b06de0a3a0a9c139016a1b9c69e83cb05fe4cd40a98ac9158a2b1c162834d06ba0d7c1958a5d14860ab405489130a4a13942798b831cf5054e9be86e71a7a063c1ef8d8f04a215fc1e58ab9156a08545b7949d02a624b20c7c57f1a7a0f2c55a8215280e52744bb8153998e0ab209cc6e107960bfc05a815302920dd40ef813907be363c921818e82730dfc1e58a1107e604e4252415398460f2c17f80b502a608841ef8d8f031f39c40c7832a84431b9c05a933502a61acc2bf8215873a410c52d41538d32085209cc69905fe0dbc95f804b06564524344829f01b21dec230843d02a502d605a834302920dd41b58261027207cc3a181eb06da0a745d48171044234444bb88b905720c2c17883ab18f60e6a15cc34304c202d40f5836d0e2a0d0214ec0b505d609820a0c2ff0796306415c8140827302d413083430c4e1c541758ba90d1a1134043c5bf006e01540b983d307a212c48c581390bb616bc89980871ae109861a18149016a0a7413083df07ca0e240b84261853a0d0c1ba8149016a0ddc0f98743072a0c2c2df805f0baa16b408f8e7f04c205c21cac34303be0ddc0f9837502921d0c14e836b0a3202d43fe8977198e44ac373834086ef0a741a181df06d602d41bb8171072a0c2c1d582f10b7e017c2ea85ad023e4e6446188b9139a31ec1d0c3f307370ec41804395853a02d42df805f059e17541a094790b5a12e4096899c86ef02d41ca829c868b18b42df8377068a176c2eb891b028600541e7812f04d62cac37284b906190d062df8341059d0e562ea83768727017c16784b9184d0e261828dbf134a175402f82cf0b5a12c435743458ede1db41a285db00290e0e206879286ef16fc3168345123601021a2c76f0eda005409a85af09621b348e343439bc2175402f8e6d0a7101e69219235030a01e20a1c99d028501062df8041096212e48e2807301be04bc6644341896205ca020cb7100810bae313871502fe16fc02a818709624712130c5d50b7e017c16785ad096204bc8e2870a816b17c405a94cb0291055e1d48054816b0a7405a826102ae1cf417581711a2225d44bc8941001232bc1f982cd064a07ca166c6250d1a30b402182cd0d6d0c9649582e70de50bae1758d9d12ee21143e683250a710bae39e85891e6e25dc42287cd0a720d74175433d8b9a010214bc53b1a49098605a815704c200240a4836b052e14640ef864f1c0a244c49482e7213109861308de10a721f341778589064b0d741a98a59012e29c2177c7cd14320bae1a98a5b012e29ca130c955122a09844a98ba112aa24546ce873d20aa51647c58f3682af44241ba40b5853a055c05a42bd9a96010c10982bd1ae102d605a814906d60dd41bf8009053a14640ef8e05122624a415182e789420b3e2ea85bf057f017c2d440b5a6aa) (ReplayFast.packedGroup 6 0x8840f98615180626040a288d28043009c1b683750026002c05a87390e8607cc316803b12f6212c01e834d00720c2c11b83f306b60c04010899d010d00f6316817107ca0dd411b844d07e60bf416d8403075212941b28021065639c48ca403b80160dd43a181f30c5a1ce405a85bf007600e4185803d07a608dc3f783f306b60c0201dc3750e961d245e18307111e05c479c85cd07ca1d0c39c85bf001607cc3168375016a08dc22683f305d20bf401e82db0a760f4c0cf8ca50426080433f848b0c1206340bc93050812070c466889913d9009e009800b016a009ca9c803b266a011c5458ac707ca34445f28977069a0d4c1ae835f198e333c53a8a5d1486301c601804b0152113c0fb85250e3613cc21583d9083a0bb4a0080a3043e0362023c5fb008e25dc4bc8cc7199e21144a08a190f9a15fc1a98a890c3e2adc52d84a514e6199433189810152016422785630ac2149409484f305ee0be4215831d066e190a01dc03b15622a2c6888977108a19a43e6858d069a019c521403b8076011e2bf8f36804f009c8f1857f1df5009e39c8013001602d43168027159602043e68ba3008d02061ae823714b9011e54583e50e961ce43e6895f109617a454583e502da08dc27f4027816a009c01dc977108a28642c3857f0075009e05a800b1efe15fc013403d933a050c0388172804f2a2479c85cd004e0d741af803b81e6296a013c3e50b7e18b439c87cd12b6257c4a0884b216208dc1be8a5a8027002c05a802706ea077c1b6803b002602044bb897512f225ec6638ccf1282212c05581f30c2a301c601844f03ee00f418581df069a0d441a7830107e6012c18488e908560f64321863f03861b9c10886e30c66044a01ec30b06ea0dac35d847b0716333c1b681f30c2a3bc404e89811806331c8ab853108fa011c26a83e905ea0cec44681ff05b600f2055c345001500ae1a8834f00560c0204ec3e705aa051c3c686ff00e90206185836b03be0dd4005834503e60e2c35d805c80eb01dc1c1405d839a1fec5d78bcd008e24842b18c06808f0c5c46a83070c2a14c448a847d11a6041400e843110c618fc26384a68077009c1ba800b0e860d140f94039869e08dc1f9402b821e0fca013c0392a6a004c01c8027266a002c01d895512b6254c4928ba10afe29d41a989150ffa2ebc24783e9068a2b1c30992a10b3e1d340e7802b1731010625884e88073009c99a800b13362ad4558801314e60d4c3e6895512b6254c4928ba1039a0d1430f8ab70072198a01ec79300ee103a01cc7fb175e159c13a4027a66a002c3a18039004d00ee2bf87cd06a629d201cc743068a54ea013c345156d004e00583cb0b7e1b84009870b0d9e089a009c3cb05fe16fc370870b0e3a04bc0208b2b041d002e05a800b00ea004c1bf814906ea077c0b883e505ce1922009c01315fa2b045818aeb15361ba430b8039004e03dc54285df075604c4653805d1085009e18780ab15d62c0c57e855d08f604c401387cd013a10ac4ad85131282374c796869914d900e65818afd08f61ce4281873f007629b410b8aeb16062bf430b86e9137e04c43e68ca7086210dc4ad89531282071c01c8d2c8077119c01e40138182004c5728ab528b22a3c53c8353175a16345f28a4700762b8201cc51b087223c2009c0810026054c01c8a7d02722a4a01cc01302a611ec374803912ee21147b687cd008e00ec13340398dd22ebc7d3905506a60fa401c41538e724df439e8467297e00f641a89390079004e53f8a95002604e61a991bc8183030455a8429151e34444bb88450b1a291c3e6835d012e2982060c47b010205bc0608a9328a204e44a98ba11a223ce47bd87390b9a119c0a940c1861e1cf4374818f12ee25d44bc8cc7108a24ac4a08c89193e28641518b6f0f16310427681a30181063e374873d175e344482a83df07d21c3c01c835f147905be54a80131a2225dc422858d1432293404b8a6680274df40b78977108a28643e6801314cd05be9be84670e722a5479c85cd02a72c746528d0e81030e7479b8977108a1f34177835f148101d600580b500ea0254040836b0c9e151c1b6830b02e234442988d42810354e499f933508f61ba404080cb86a64aba03ac095001602d40a98d3d26fa05bc1c5800906fe0dd41b581df03e605c41f28d11142201d44bb8979199e1354065852d028b0bdc17c814482df54e49be816f152646ec09c416fa6fa4cd469e847b0dd202041ae835f02de063c4bb8979198e333c4a08b410afe1e2c2158a5d158e144c5f984f2831f4df47ea416f8dd24df479b8a89156e296c520897707ca012c0548cc71e8a149465d912a82a7002c05a815306fe0dd40ef817107ca2844117415382a6063c2bf866e82a702d499a933f2a7211ec040835d06be3404079857f021e290a079c10f1481020639e87cd17d23adc7ec895509e2132428d892b11e20a8c47384c280270d341af80671499002e05a847b00161574009814915fa2b045818aeb0dd2185c0408a850bbe40a43e6813114da256c21b80f3128224942818af50f16198c51c82148157085c1af809714a5009e57a8b030a062bf457586170dd205243e68ca7026216544aa895b034224544a0892500b23cb43318a3903a6238c1414013816a002c2ae8081002634f49be8027001219bc63c83530f9a256c492815302de)))) (q (q (q (ReplayFast.packedGroup 6 0xda403340af815215fc2c48a7514e202ae4c186911d722cfc29b40a9894a016429c409f8eb218b45a48dad013e343c0fa82130421028e0058ae9005a2c7a04ec05f1cd9025620f827681270b240d890f2811b017c49c8086801f255448a86e91ffa003a043c1f90b5a04d400a4081951e2a246408a8680ab2aec2c480591551002e161800a80a70bf41b18b76806317244cf4029873a3cda007c9531742256c4a08955125608fa005c00b00a600c40a4800b06d6003c0b8802906fe07cc30e85990b7e0024894830b05e20eac02a82cf0baa017c2508e6d0d860c04591892c80ab0bc40f9861d07ca0db426a8531118624b48a293990d86173408f84a10b5d00a6007803102e2002c2df882900aa00c400588290b7e3aa40ef854722520c2c1b5836d005214c465c83f280ff2fac81588d280df18ec2fb4029841a1a4c2df88290fda00a429587990f4e41d4341862f128500c6018800b105216fc02ac05f0baa07ea029c8290b7e245a018cde10062002a023cab90c2e2ad2018c5bf0a5620a43f887ed1222056c3084029905216fc3f887ed1222056c38c860d0bb6317a009c1350bb616b2007cff5001702d40058013001e05241ba8393006207cc014803f02e100a61f2800906fe05f482a400f8026002c1c980b50016004c018800f008e014c9908e2f06aa015457e8af514da2a6c01480f7150a33f48e882db0756210c4aa895b0a6614d40698beb128201dc0a540559c5e4df4a5f80550f9a2f945f4895b12a60f7c2e68925174233847d3844f175a15e42b98a5701ea1f1c00b40318d1614f4095803080a7003c0098047016a002c17e803100a601bc101952b26fa01fc02a406f811a169c394844314450156a598a6329123dea029cb03152a299c9be94ac801f011c009800b016a003c1c982cd00a62b042c6864714a5014e029805500dd014e1a6826701ea088c02585b300a6046462a845f01720f2202ac05526fa01fe2ae8be50f9a2fa4a28817512b6254c30e8925174219942cf828080df52cc17d915a80ab2c0c11d805514fd0166233803880ab4df426087fc808f002c01f801280830c148d583ef0bed00fe02f85d51a4202f42ba40318d16119c6518d4a8027002c05a8047069a004c02087150c4e021c02a814906ea0dac0b881f307ca1d0c3fe897712f225ec45c8941109600c4226830b0d4a00fc1588ec50cae0c040f3843f0096156494d80d7023100c638a834d001e0fcc1ad82db06021e4c046851300de171c221870b1e0e288c27483a9065212bc203929b0061015605a800b0026011c02080cb010e189c38a834d001e080c046806f0b8e14942218a2309d23de4257929b06920b7c2414041808205241ba836b06da00241bf864f02e214c4688897712ea25e445c894100aa024c18581f30c3a38da02ac00f04a9010606588f9001f1a940bb81e91d5e057c6ff8bc1001d004e023800b016a004c38a862700b205042e58e2f069e0c2a009c047069a002c05a8081029200241bf864f00261de40f9807f06160d441a7830107e6012c3528507238a0c14020805512ea2f04495812f05ba01aa03fc30500fd0206023800b01960c141a6807f87960cac1508688808f002c05a804702920dd4040817100fe021c0f987431a2225dc45c871502e216fc02a80270752387c1858095089901fe0a4817107ca0dac1b6853106ea00241bf864f20aa25d44bc894100fe07cc30e8caf1c6e0fcc1858109094901fe0a4817107ca0dd41bf905512ee22e41b5807f012705c4185844d007e09ea040c00b05d6011c0a4800b016a004c3bc837f06ea193c00981f300120c14020897512f224ac4a0806b195e09441f986a5094a012c28391c500aa09641d24047808e308a02cc6270e2a1a946ba80b6808f016400580470e2a02d42df8055004e0ea470f93350102021c3e6895512a62fac4608ba109be024ca6940959a6e1a9413e40938e861fe4767821b1521021e2df8715004e0154313868b06463b144ac843f0daa056c0958b430a76168465184870c11020638a8a8926420f9435282b117ca14ec55b813b1685016600582eb008f011c02c8f0b01022b24545873d23790206023857f00b101fe312868b05fa0a5c0f18cc30bc901661ce8bd91e6d011e05a800b00261de43e689531742010600985bf0bde551c7bd85cd07be0aec60c8055079a4714292844309d212b425580df015e06fc1964013855e004a013c52508860102009c05503060c8a005c00b004e004a01ec351069e0e8201cc05f0baa15ca013c05f0baa0b3c2ba84b91e3e03ea010c021004e1dbc49c40278042069c5ee40218c5a119c6528f151a1e24e458e4013812a002c05a847b0026009c1c5837506d6077c1b681710a620084688897712ea25e4667894100720d3401e844d07e60b6c657879300ee1b9c02381f30c2a26047ae8ef111a6146c17c8092808f18b4043403d86ea34444bc894112ee333c663897503be0e2c23d8219007607cc30a8c031302016477888d31c6e0bdc17c831d06ae220c478889103a607fc5be82d5100900ee3168699041a04ec21a4039804e0dd40098171004234444bd884b12f225040ef838b016a11ec01d803900fe027201dc37502e234444bd884b12f225041f283f305b632bc20186e702ad00e61ba8d1112ee333c4ba836d06d614c40ef838b0432) (ReplayFast.packedGroup 6 0x4d22094c00b18e1048e00583f8823f002c57d411d80160dca08cc00b1505044e0058a5081af002c55f40d380162c02068c00b15e5033e0058b088147002c1ee409f80160f6a03fc00b15d101c60058a6a80df002c54c406d9b2647944ba8fd32a01016e5dd8c7d163e134c4a98ba11f262f0c5af831711ae2364384805b0b75017638387e30512190202ac013007b00dc267402b806a09da010c62d0eb21b7c29586910449003e0a78641022a0a241ac40018016000400780210586132a010c021001e00041b5830b069e00ac1a883f306e20c04159874480430b0c005800f0292077c1b9800106ea1bec1b5830b07160084465893d12ea134459087c112d607240e88cc711f600f45d78727006500f61c2803d0b72034c082855b05ea10c419d403d84be090c2178437019a156a019c31702ca2fb476f40218016003c0ef837300020dd41858bbb1641003e005800f157e2ad45398001251e2aea007c00b0002003c4d38ae914f22b949a2835300422b8467587cd0b6e16e44aa895b12a621141618d99177625044928ba1050e15945af80bb0047111c121859f17da2584446862100d900866cc8ae500162ba44d38ceb0f9a16dc4aa8953108a2eec0038ba1050e028c7b38a8f088e36b45e6805f1589003e00080210586002c87b83530f9a25544ad8953108a24544928ba1183e003c9478bbb08fe2c0c06b8aee801f002c87b83530f9a255448a8c1f12a62e844ad8925070e2c045848af31a2200343fe800f0c2a2d7c2cf83e900ba1202010c2c30002008c010928f0afe015456540218016008c584800b00020d4c58087cd00662bec03d80212a2d00ce4a98ba1218a003a011c24100b24ab200dc00b26ad0006005809f00020c2c1b5801b00460dc4022857d06da00f40ae40238016006c00081df013e07cc30a836b06160dcc1c5852b006613441a7835107e60c04355806f0046012c32884d502c6052424f88c312d613ac714845d0a0a161423f8c7d163e2de42d7837f0b6e1b9c08f81b7088e1312019c52b00360d34000809f06160bc40b8834f06a20fcc18086ab0082012c3288163093e1cd422e85050856253c22584e5001605a40ae401b858600041b5801b06e214e42be80ab06d9006e00580330002027c0ef81f30c2a0dac1858373003615242a988b112ca31f200dc00b006614ac04f800103be07cc30a836b06160dcc06780d107e61aac0258651093e113c26883d9082e057403f8b790896248403884e50cc6483439c9209024614ec00d40d18c2a073c5cc8a1d1226152c45840cf801600cc000836b06160dcc252830101a213440578d4e8067027c00081df00160c2c17a82f30a5611ec1b58373071604642158431063a240408e80330202164c2ae8c6d07e61aac0894033801607cc08e838b06d610c400e88af0aa6155c17a83730f0a0c0406781cf03a20c4401987e712de064c42582aa819f0bd41798b7d123a22f418f80cf0786153a08ec00b05e60bd41b585530aae0dcc383863d0a9e0f1418f88b902390466005830b03e618541b98119162618fa08cc00b06160dac0f9861502320dcc00487070e0a04a4268812b187a190a095c00b0a5605240f9861506e60e2c0e181cf07e61aac1d8804b0ca20da41258163089e07dc2758667199e12a2094c00b0f7e0dac1b984a5015e156c47d811d92d631f208cc00b06e6155418a83131f3a0a42089c39102c5038e2db80e2820b0f142dc80d31a9d02be2da85d5013a03ba030cc9b192a3cf415a838c80030d0c0578a73013e187c0828ab5156e2ff4005847b157e266c3e6895512b6254c4af8bbb17d641244928ba1109611fc2cf81130f7e03dc03082390b86240c000833f0b2100062c3800109cd044e0058abf0f9a254c5d0895b124a167c4cd8955065e2ae40038a8911a60bd4089800b157e1f344aa847d12b624944a98ba1217a2eec23f904917d62ac463e899b06b219c40a68cc117860e3415b411380be00e405b8f1d1da104161a98a7281ef0f147798cea815f0b0c05740f3825e2cb40db40af815e15fc562858d0156291a077c05f0baa14ac3048f350b5903060059516815f030405580af06a6027c03d919b0f9a25544ad8953108a24545dd89251742307c23f80d72a7501ee005807a818302bc04f948b0182099c3e6895512b6254c4228915177624945d08c1f08fe163452480d78c2a167c82484a88183002c10e40afa55a02ac5b0409f8152027c055c0f5016d027e04f836b06da15f41b880d70016027c18581df015202d41f981cf06d60dcc0048547015613443f1896b198e22e43228557198102ae1a68067069e0fca04fc00b0156266c5398ab5157e0d4c05787cd12aa0cbc0038ab9013e2a22057c0ab14e602a46f080d70016378455f8ab5008e00b481480b514b502ae00580a9018202bc1a9858901ee02ac0778aad1546265c0798a5881ef002c2bf80af06a6030403d8ac5133e03cc5a48a5c81e7073c71f8955122a2eec5f5848f08fe020c82585510472153c21640ef8eb21a4c30781ad0239032e01b81b308e204ac65280ca81af1d6431686911c322cd423082130256032e29d8b428183002c05480af0b12032c0558aad154617c401686172052030452c40cb801615fc6f0933f00f62b1475186f1205202d452e40c18d2603bc05cc889016f175402f8574816b)) (q (ReplayFast.packedGroup 6 0xa6c05082d681ef0ef43938baf0e8603dc1ac82db046103de1ac80f70f7a0bcc332859f0e990416161814081d316f43138717096205fc0c340278b7a1c5c013404980be17543a3804901d1040625c85a881fb005c99a40ed8c4a097206ac58d01ad030e381878d050a1f8a05fc73926fa2cc40d786270a762cbc00980b984ca1d1a057c5fb133d020e7b38c470106090a009c01301aa0052051c5d107da1ffa048c2c3019d012602f804880972f940694017802e012c330816d01220c2c076834f06a21ce43ac8761167e0fcc1fd83010012052466d83f1229605c2025c01701220c2c02583510601012e051809106da0c2c00b834f07e6000402581ea8147005c048830b012b0d3c1f983510c8e0c02048c01700d70d4c21140618e1a0eec3d940178586005a02dc62518022c2c1b48d631be501360618a7280230fc400840358122178446380fd0eb900ae5dd8ba11096067c86540178002005c3128687005600d4051804d0122176c09a830500b6138c0be8fdb012a1d1c035403580560c2c0008017006a01841b8836b0e8a017c4634061823a05c400388cb02921a1c29580610b6a1d1c0ad83e520ae1ce41688722806b00ac08e830b02e2001c4ba88cb07660bc40a4838b0002005c05780350b6a0dac0ad810507ca1c9c82b8f39096a498c27d90be806b005c59f80010d0e18948a3801500021a1c3128523116e175c33f8c2d006a19f410985af08d604b435381ed135902be59f86870c4a4872030c52b023a001c4ba88cb02920f9479c92630b9a4042015c001002e0184015800101461292035c1350bb61a1c31280130b5e14ec2128cf70bb21c340c48020809b00ac0518687167e013404a806b0b821d1c397810d027a005204ac687020101ae0268b3f0d0e189419a86870bae02e2026cb3f0d0e1894295806b020e0132035c64d026501362958b3f0d0e1894035804d0b8a33dc0b986a700e604bc13b80af0b5901ae59f806b002a082c41a870d0e5e1c8404a406ba36a175c05f820701bd00ae05186870c4a00ac2ed813500d60404009826f0b821c7a035c199026a176c29586530c120c343a383f11fb500ae3438b3f00d6043400a8133005617043a3872f027b0b843d886010f6504ce244853a80572cfc3128687002a028c05c802b0d0e189439783210329043605186870c4a148c2eb81010172041e35387468203041c29d40b98c4a16b42d4812f0e3d01ae295865300d502be2eb84bc80d71894326806a81471a1c31285d500be22dc2f3806b026a004c26c85c10eb21c340b0406b8d0e189409e824880c301ac611806b0002005c343862500b20184099406b802e01ac95780010d0e189402c806104e101ae035807b00d6005c00094dd094a378408086870a56028c386803700420ccc10582e5002a1d1c2ed8a2e8147537c00388cb12ea4cfc1f290c1080a34443a98bd305a204fc39c90a5279d01ae035801680c3017c030406b80021894343805f00b214e4030c0b910e1005e000818306f2005c08e830b029207cc1b581a706da0c1402d837f0012166430e8b1f12d625b44b284d5125e2e84179806b17863e4c3fe81c504a20f7c13c839f074e04bc051405b860a189c38680f302fe409427180151fb64ff43a3853b002500c65dd892b0fc21b0c2da868e802f005c560919b18a6033c5428bbb18fa02bca624017806229cc956803114f629cc0c180010346459453e87cd0c3a017c2ea855d0232263c4aa895b12a62eec4958925174202145af87fd0ff60f7c1f483051cda120400b84f709f21b0c365866b09fa06a439b40318002016c0d3953d033a01843e6895512b6254c5dd8925174200c40418b1f16be043499f406193362ac455c80611432129452d8c67009714ac34e81630ca2012c2eb850d0a0e066c35a807280c30ef44aa895b12a62eec5f5892517422c7c63e89851786134c1ac814d06320bcc17a8060835b17542c6809d1491069e000803f0305016e0c180010346016ca9e4087a7fa14ea02dc0010306068c03d86390d761c340bf805b0c4e409404387cc80b71e14558805b14321294633816314b5021e386817f002a176c043418b8e8200542ed819901e2062a043c0f312aa21145dd80310abe31f41ef85b527fa14ec04341638a56058a02dc05b12a9068e38680f30c4e175402f85ad04de17043a384b902c2099418685210775060e0c18ac102920326064857f01562b420c1c183061607cc1b5819302e106862da818e83270474003897511960ecc178838b020a12d41f28d110e4e10145e987570831060e0c18de103060004295869d0326067600d80d683274abca6e800129be001c4658975094a0f9479c8d110806173439c82d10336491a0c1c19d0326060c35f419f851a3cf416b4183833a064c0c1419d80be175406b858d1cda044a0c9c7cd12aa2eec05794e2831f017c2ea80d50b52248c25c857b01fa304407d40c18182035a0c1c7cd12aa001c2fa417d826a075c00f84d882e7096c4c38e8a8187035c0038a88801b004c07980d50185002e005800c82df002c340416d801616aa0b4c00b05290576005838680d3002c034415b801615020abc00b0db1054e00581d88297002c98f40f9801603e20a3c00b2415051600585a48287002c9bc41418016132a09dc00b256504e600594b08263002ca2a412b8016) (ReplayFast.packedGroup 6 0x2494005863900de016c95480578ac6326a013c0010a561a74313870d004e0f5405880570cb210fc03981e301b614ec0738125002a0b04030407780161574026806f801618e43e6895b12a624945d092a900b6187464a8f3d0b3e0a9a02dd451152626bc011405587ca008a026c05f0c4e005a021c00103d21332015c4b90605006e01280179a4a0002005c00b00f6002c611801b002e2b82011cbe50f9a15144aa895312be00ac5dd8ba11096432c79e828d09a60b5a00dc01b001618543e6895512b6254c4af8915177624945d0884b183e017485e94df0046028c0ea802b87ca0292011c3ad07ca1c9c2f4400b801601fc06880d7019e01bc3e6895512a624545d081471a22050c011912b02ae0076055801d01de170459640238f9a254c5d08d1102861b9c055801d0a71002e0058ae115d6005e54789a728b22ad45f287cd0a8a25544a9895f014a16dc015400b80162bd456089bf1536005c2a286e7005a1bec2da8b03015603bc0c7400b8016006e4d58a9129662adc1d687cd0a8a25544a9895f014a16dc5dd8ba110963d8c79c8d110e4e1ccc201400b88661f344aa89152092307c00d80ab001600b42fe87cd12aa412400586e7003a063c2da8544803b017c4638039016e0eec231845f28e203ea00dca8901564c9a00bc6150f9a255448a837b00171f344aa89150c2a2eec02e895319da1f8c89583b70ce210c411c854d03dd001e25b851080030b0c00d830b000e0d3c1f9800b06a20c041598149003a0002003c01b05a600043fb8007002e048c00d8375023a1344185838b001600741f98023089a0b6c1b5804312ea25e44bd8bbb1282212c58f8c7d010605ac20586e70b6a05940c6803d0f26176c61840438036047400387f7000200740118017089a0dac1ba83f305b60c2c1b6838b17862f345d78293062e23dc041896d12de2504425905707be0c1400d801706ea0b6c005862500861ce43b68c0d00ee1e4c09a851b031611ec29c404391fa06bc5988747002714ec009401d8016189400d868d18021ce400e817100b6129200ec01b0616031c08e4007802e006c1ba811d0616000402183f305b6001c0b8801d1196415c1ef804c800f005c00d8375061604740038dec8087002c31280170fee048c6168043059a17e40908c0c809b002c18282bc8047006c08e80170c9e046a00ec30500362eec011401b8016005c00d801d1c5e099c08782b31db9007600d92af0f9a254c5d0895f1096006c00e8a5500aa002c4ad8941009a01ae02f8dac80ab006c1618a85002e29fc08c82a91f4e53743fc923a809b005c00d8a7f058604648b88ecd195d007600d87cd12a62e844ad894112aa2eec000801d14ea005c00d8a7f05862a145e68119131e002c61687390ffa030c5398c47088d007600087cd12a62e8400d82c3150a002c616804d0e723e9a00dc01d01ae006c00e8091003a002c1a980010f9a254c5d080ed0016005c037814b0d523442026cc2d1616358c021401d803a0b0c1de83530016005c3e68ceb12aa16d45dd8b1f0dce013403593a1007a015409a83f1010d01ae0268353002e1f344aa8bbb01fa506c7b383bd19d62c7c26986e717d606ec4af884b12a62e844ad89410b6a2114000800b050e1c9c1ef806b010612a40b2857f17da05bc72d805514ba062429d406b957200f402a8135010d01361a987cd12aa001c405804c803b017c0058353000218943e68955000e3484055849880170b0c005806b06da0dac00e8149002e0dd40f98743010a25b44b2894117422ebc0e687fd179a0ffc14d80771e961e4a035c00b0616025400ec00b0292005c0f9814106160dac0c9817100d6002c1b68149002e0dd40f98743023a1344185838b010a25ac4b288b9199e2e844c08baf039a2f34183801d09aa0c6431080cd06610216005811d03e6005c1ba814901760db43a1843309a20c2c1c58085188e020c131808d12ee22e46678981003a135431084ba811b2ebc0e68bcd062d01ae182836b023a1344011896b12ca25bc45c8ccf1742212c393801706ea1d0c3fd8baf023a1344185855d01561204180859f0f7a31ea011c11d09a20c2c00b87e318fa197c2da85d500be0404011400b802e002c06785df150a000467e83bd12aa33ac5dd80070b6a2c7c54d86e727420c143138ac102fe061c25c919b0047189c2ea8049011a037c47e81e11c45002e00b802301a2057406b800b00f605b400b80d317ca04c4182811919fa256c49285cd07be163408980f506963d7c2bc40418b3e1202011c06b004601043e6802301fa02fca9e4023802e263c53d8a7f1d9e29cc3e680bb17ca0f9c4aa895b12a62eec4a089251742311c04280228083028402087cd12aa256c4a9895f108a2eec4a08ba110963d9c05f89ab156e298c14383bd0e4e311c04182db088e05945f68792817f25545dd8f6712be212c4a98ba112b624944a08beb0e862f941de8c7d163e06ec26980f7088e02145f6859f1cb602fa020c7cd0142255400381071522010474e410792aa2eec7b3895f1096254c5d0895b124a2fac10c8be5077a31f458f81bb09a603dc22380850b3e02fe1d78fbc81431f3400b83bd157626cc57780010c7225544ad895312be21145dd8beb000e24945d0884b050e021463e8b1f152a2d7c39383df015616dc1828a4d017e1e941c087fb0516))) (q (q (ReplayFast.packedGroup 6 0x33b200ac00f0096003c252800b01e60124051826501b1004600784a50016025c7d780a50022005400780810a71000e5728ae115d6000c571400f801e01ec047800b014a030c730801100b62fda007c00b00860294047801900a6003c05b80eb0a7602840658213203e02c4085838f0129003e005804300a60b0c055800f007a019c8cd806701f6006c2bf80ab158a267c33490b314ba255c16d895512b6254c4af85b70b722eec4a08ba110962f5c6578d2d175e1d240f8844704a5019e07d801b1336024452d8ab50f9a33b44aa895b177625043f18bd7049e19c200dc043003602ac0338de08087002c1618093015603ac074804301a615fc5638ad100062b22069cab71582000c55c40438016024c07585bd01d2003c161812301a602ac58180431bc24df45f485251eed03ee055800f2669034e04980ab01ce3782049c0ab001e0b0c0498152807b1b9c01e813a80a70fc4069400180a6000207cca23000103de0de800081eb3abc00040f18d2a0002076c205000103ae15280008033006400040e782120002070c1b50001022e045800081b7036c00040dd97c6000206ccd1f0001035e0bb800081a7258c00040d18a120002067ccab0001033681b800081973d5400040c9a46a0002063d2430001030e87980008183423400040bfa11e000205cce43000102de65a800081670bf400040b186560002057c3270001029617f800081470f1c00040a183c6000204fc1e5000102760f480008137076c000409786c60002047c3650001006e1b78000801f0b0c0478de1001e017c00d800081131a743128055011200363a3800c811f002c012800e8113000434e8cf718ba4234039812f01ba09346c840258002009467b82a4801f003c060800f0016022403d400f801e02ac6f0408980020d9417f90f31cc203d4008920480d31b9c010802c801f002c03480ab11f200dc0078c22806f0224000400f8002002c3e6895512b6254c48a8bbb124a2e8400787e50cb60ea4079800d0172347a007cc1f2a7a002c2da800d005a34f499f87e30b3e3cf400783bf07d215b2006c0370a760032044c691003202641f88962808f02cc000400f986a2ad4023800e810f175415f4069811e000201bc00101e609b46648635211a1c440dc400b8586002c01b88f9006e021a021c35d14cd00de04485390002002c04480371d5e05dc0af809f0532340c1a681e917020bf485c814501161a9402186271c82091c67382091a72356c13740378002002c044803704e60d7c0344089806e0224159810f1bc1022600080970212022204bc001006e03e404b857f02a502562de85d7095616ba049c57f01f101c6038839706c208aa025c0690b1a03e201cc00101b203ac08b403780160d3401c803711f2000417e869300960834921923519ce444c0c283e1003245da01bc00105fa00e4005834d0126080c73082c921e6339c6ad82131a1e03d45df803681270544000407180e20d84089403980160d3401c8203006a23e2048c35d14b500d600082fd01260b2438780f526020cac49c83fd02f648fc2ba857901ba04ac01a848d0252049a047c0b30113025c6f040398072129400080390166378201cc0010016025c04480010016025c047800100be025c17e834d0a72231c05b8039003a026c22785d30d82489a047c35f1491021e000800b04060b243878d5b01390216536836114a50206000809b18a901fe34e8d8c805700041b1820d246a0acc32a804f040a03ea014c1550b5d002e01480c10052002c02c807a803f0004015806f00ee14ec701801f0426093423a81590d9e1844305850116c901de00082fd00de0134065853b181a072c00f8a230bb605e40d5402980ee002c03c80291bc101e6000805f1b0a00e2015c00100be175434d802b0b5101de03b80290f9a2554016891517761f8c6aa83ad151e185c04040778052002c3168de10002017c692405180f2000201bc0010e1e43cc1098bf701b24fe2014c2c300a201dc3e68953174200dc4aa8bbb027200a403f857f02dd01fe03b807e806f002c01b808380021a2c312806f0a76084c0f18fa51b9e11d201bc2c300a200dc03b94df075a008a01bc077006e01fe3e689551776432ca6f40378002002c373803704e500ee0008363007500de000800b006e18b417e805106ca065c3e6931b1ab625541fe8bbb01e2060480283470b6a084c088407780b2002a037c2e900010196000853b03b62e0202dc54301390146161805080ab00043128c5c80a3000400582730002002c17e852b0d2200641b2809903fa023c0cc896301e2356c08b860901b216d423086531a5e00b4676404b800208341b1805080170b0c00540238f9a2ef49af400b8046034406781310096008c06781310016033c068805500e228644a98ba11e7a047c026807a80ab1a7c00082fd03d20d8c757817709ae057c07090930f86129403290b90a72018c46392048047002c02d80230f9a25545dd8139009a308a011c05b0016008c5488eef009a54f2011c05b001618e402a806f17ca2a544d9802280df5144001823a80ab016c0058639009a1f344a98ba1015e01bc02a880a80df3bec79b405b80b60324560406180021c3431381b30dba0c0c3e4853b03c6288c32c869d2785016e02d8ab7035a54ea02dc0770016016c0138de080b71f344a98ba112b6) (ReplayFast.packedGroup 6 0x2c0118009001e001400680030022004c0a4864f06d6077c06480c7002a0f7c2eb8c4520aa19242da8977094216bc663907b1f16043c1b84013800a001c005800d001e000c011801106d6151c0a4864f00be004c1f980c7002a0f7c2a180312709004e0068009001e000c0ef81491f96016428c4011800e002c0118003000a05c40a4864f2295003e003800306fd002e0038023000a000c32f4007801a002c007800680170b0c0028023000605240b8800b02460f941d68003004600340598149000e18b403780770a761b9c70180a1042611dc2e081c10b9a007c369802880170034041800785860034001800706e2005c03581dc800f005c0058003001a0fbc271872d08ca1db428f80068017000c0068009004600441f982db03be002c2de80130e72303467a83a90e01004e006800b0b7a02943168b2f166209ac0094017800a0024001802302e205240ef86fb00220fcc09183e509c20eb416d896d12de25044258d2d080e144c0c68427227d00461618010802b003400184e3018d00460068015002214ec6d64015801a005406480c7030a30340158050802b00ec006c2c3001200140018023005a07cc00681490e860dac05d801506f2005c32f837f04fe00641f98097013a03d405f83a9097e1f8c0b4825712ca333c5d08c950ffa06a41f481c48033008c00280030012005c32f836b03e605243a1801c802f000c00a836b00320dc4006862700361d1468780168037001405080dd0822084200ac0090046000c0a481f300320dc41b58743001a05c48a580150e89006616180230006002400681f302921d0c1b58019229605c400d83f3003b0b6c657893d12762eec5d08023005a002400181f30e861ff4623800d017640541e08243088e023413f836d009a0dfa00dc003012e027406b80d101ce1a9405c80bf1a06189c7d78095073100660028003004600241b581f302921d0c23d800d0dce197c381862701160fcc00c800301d205fc271800a8033000c011802d00120b6c0a4817102b60eb41f28d110b7200d44bc897b10fe250442580750806101c03e823c802b00140118003009a197a006c00500060412004c00500060dd2002c2c300060dac00a836d0db60014054802300060034002868700aa189467b80730a56052404480e7033605c42e6913f0dce00840044015800a01e4006c0050152000c1b580ab06da1b6c01180030586052400280b500d2000c01180050d2202cc0478019006e07f404c8171033200e48a5846101fd00161618003002a0db41b586db0006008c002869d002a0074006837f001205242cc81f30c3a009400d802707be0fbc3fe8597188a1cb44ba84a10b6a00c42d787c30a7604bc05089ac804f0304605812f1a060334039401b8a561a7439085bd0886006c07c84951c2a037a00ec02d0046000c00a836d000a18e40a481f30f0a05c41d683e506d600f435d801d0e723444851914b12ee25d42db85b9199e2eec46082d71e06009c3de80a6803b000c0b8803d00c2001200ac005003a003400a401d800605c401e804d000b000c011801d06da00141bc81f303be18540a4836b001a0dfc0048599005e0fcc780810301c600fc019865b12d6333c02b403f804600b42dc803504d2229c024806c805f007401784a4806b008c01685b70b72090a017c00303e600140068009003a0db40ef836b0292166489d804706e1007601180030aba00140f981df0c2a05242ea805f001a00741bf80090b320fa41f38031124225d40208d92803b000c01181f30baa017c006837f0012166479e803112e90016001801d007e0fcc00281de803b000c01181f302e200f401f83f3005e1574180835b03be052408183e5075a185400e8045006a1b9c0c785b502b6010c89e403580463f84865402f800600fc1f981df006a00161b58023005a000c1b6853103e618540a480e3020605c401e86bb005e056c89e8bc70eaa17444b5896d12ca0a4c26a849b11de0be41c68005094e10c420a402f8006008c01681f30c2a0524071836d02063c042dc8243005e01262e885cf062d00be0168023000607cc30a814901c63c042dc823911ce0db4298803d0d763ce44bb89750aa6331c66784d517323bc417c802f094e149a01ac08f0069010e2c787550322120201fc03f094a000c04b803f03e601940b8803d0292157400e804f01da010c02485b50e8e056c389809f05ca1ce43aa8757048a06cc240820900c6059c1fe4049803a1754043818f0b5a12e40968b2c8087000c0118171007a00740a4913f227a1b9c0d0403f80060dac323836d0006011c36d403d8006008c0a480090b32452a019c003004605241bf859919dd00b6001838a8047000c08e401b8c5201fa007c0b70a76084c067400b818202940d240038006003c2524003800600fc0054015814a017c12e8cff0c5202f409b80c501b61cbc00a80f1015e167459582e2802b038407b8c690465000e007800301aa044a006c00d0146029407980ad0019000e00780a90005004631680a50136081c24940038586004400a802d1a7a006c001803d004633b43e6814f12aa256c4a98915177624ac4a08ba1183e017431f8115048608e4473804326fa551c7bd84c307d20f9c5b6803315ed010e5368af51606550c57e403d801e01c4042401b802a00b4008800f0a72129407785b50406)) (q (ReplayFast.packedGroup 2 0x1c00680050006008c004802d001e002c009800107e6189400880b30292193c302853b0142084c0e0825105b632bc6bb80e5127a0efc1e08bbb125608a46844013800e000c002800f0012008c016854703be0524327836b00260db400a83f305b628440718cf501ca0f9c0ba83bf0782173c2cd4015800e) (ReplayFast.packedGroup 0 0x586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h106 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3235 u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z924 u27 27),Z3978,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u32 Z1598 32),(R u112 Z2475 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4060,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u44 Z1804 44),(R Z2644 u123 123)⟩,⟨⟨Z527,Z3725,Z527,Z527⟩,⟨(R u121 Z1251 121),Z4163,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨(R u71 Z726 71),Z3898,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R u44 Z2227 44),Z2857⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 Z3296 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z4002,Z957,Z957⟩,(R u65 Z1681 65),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4104 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,Z2687⟩,⟨⟨Z583,Z3786,Z583,Z583⟩,Z1296,Z2043,Z2791⟩,⟨⟨(R u1 Z795 1),Z3920,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2313,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,(R Z4021 u106 106),Z993,Z993⟩,Z1725,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),(R Z4122 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),Z2707⟩,⟨⟨(R u6 Z638 6),Z3829,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1365 91),(R u121 Z2107 121),Z2810⟩,⟨⟨Z840,Z3938,Z840,Z840⟩,(R u32 Z1497 32),(R u112 Z2359 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,Z1775,Z2594⟩,⟨⟨(R Z471 u106 106),Z3645,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1193,Z4147,Z1193,Z1193⟩,(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R u44 Z2172 44),Z2837⟩,⟨⟨Z878,Z3960,Z878,Z878⟩,(R u32 Z1536 32),(R u112 Z2415 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z929 91),Z3983,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1612 32) u64 64),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u71 Z308 71),Z3496,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),(R Z4079 u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,Z2675⟩,⟨⟨Z554,Z3746,Z554,Z554⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4167,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z2000 71),Z2776⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R u44 Z2237 44),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3304 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z975 u52 52),Z4007,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1687,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z373 1),Z3525,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,Z2691⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,Z1312,(R u112 Z2051 112),Z2796⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R Z2323 u125 125),Z2902⟩⟩,⟨⟨⟨Z161,Z3337,Z161,Z161⟩,⟨Z1000,Z4026,Z1000,Z1000⟩,(R Z1743 u106 106),Z2568⟩,⟨⟨Z424,Z3614,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1373 91) u123 123),(R u44 Z2119 44),Z2814⟩,⟨⟨Z854,Z3944,Z854,Z854⟩,Z1513,(R u112 Z2371 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,Z1783,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z495 u27 27),Z3663,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1213 u96 96),Z4151,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1952,Z2754⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1409 91),(R Z2196 u59 59),Z2841⟩,⟨⟨Z886,Z3966,Z886,Z886⟩,(R u32 Z1544 32),Z2420,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3992,Z937,Z937⟩,(R u1 Z1653 1),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,Z2679⟩,⟨⟨Z561,Z3763,Z561,Z561⟩,Z1274,Z2005,Z2782⟩,⟨⟨(R u32 Z745 32),Z3908,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1459,(R (R u44 Z2245 44) u48 48),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4011,Z979,Z979⟩,Z1701,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z386 1),Z3553,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),(R Z4113 u106 106),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2695⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,(R Z1320 u122 122),(R u57 Z2067 57),Z2802⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R Z2327 u125 125),Z2907⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z1004,Z4030,Z1004,Z1004⟩,Z1749,Z2580⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,(R u6 Z1924 6),Z2732⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1387 32),Z2126,Z2820⟩,⟨⟨Z863,Z3948,Z863,Z863⟩,Z1525,Z2401,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3427,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4051,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,Z2626⟩,⟨⟨(R u91 Z506 91),Z3689,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1223 57),Z4155,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),Z2758⟩,⟨⟨(R u7 Z701 7),Z3880,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,Z2214,Z2846⟩,⟨⟨Z895,Z3970,Z895,Z895⟩,(R u91 Z1572 91),Z2425,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3996,Z951,Z951⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,Z2683⟩,⟨⟨(R Z577 u108 108),Z3780,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1292 u58 58),Z2023,Z2786⟩,⟨⟨(R u112 Z772 112),Z3916,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1466,Z2306,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3323,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z4015,Z988,Z988⟩,Z1715,Z2541⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),(R Z4118 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,Z2699⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1351 91),(R u57 Z2080 57),Z2806⟩,⟨⟨(R u65 Z830 65),Z3934,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1492 32),Z2348,Z2911⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z4036,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,(R Z2589 u122 122)⟩,⟨⟨Z450,Z3627,Z450,Z450⟩,⟨(R u32 Z1178 32),(R Z4136 u45 45),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1940 70),Z2742⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,Z2135,Z2833⟩,⟨⟨Z872,Z3956,Z872,Z872⟩,(R Z1530 u96 96),(R u112 Z2411 112),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3445,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,Z1798,Z2636⟩,⟨⟨Z513,Z3708,Z513,Z513⟩,⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),Z2762⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R Z2221 u108 108) u123 123),Z2853⟩,⟨⟨Z902,Z3974,Z902,Z902⟩,(R u91 Z1578 91),(R u112 Z2464 112),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3236 u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z3979,Z925,Z925⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2477 112)⟩,⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4061,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u44 Z1810 44),(R Z2645 u123 123)⟩,⟨⟨(R u44 Z534 44),Z3732,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u121 Z1252 121),Z4164,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨(R u71 Z727 71),Z3900,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u44 Z2231 44),Z2858⟩⟩,⟨⟨⟨Z35,(R u112 Z3298 112),Z35,Z35⟩,⟨Z972,Z4003,Z972,Z972⟩,(R u65 Z1682 65),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,Z1864,Z2688⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3787,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1301,(R u112 Z2045 112),Z2792⟩,⟨⟨(R u1 Z798 1),(R Z3921 u45 45),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2315,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z994,Z4022,Z994,Z994⟩,Z1731,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z412 65),Z3593,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1148 71),(R Z4123 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2109 121),Z2811⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,Z1499,Z2363,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,Z1777,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z472 u106 106),Z3649,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1196,Z4148,Z1196,Z1196⟩,(R u70 Z1949 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1403 91),(R u44 Z2175 44),Z2838⟩,⟨⟨Z880,(R Z3961 u45 45),Z880,Z880⟩,(R u32 Z1537 32),(R u112 Z2416 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3984,Z931,Z931⟩,(R (R u32 Z1613 32) u64 64),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u71 Z309 71),Z3498,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1831,Z2676⟩,⟨⟨Z556,Z3749,Z556,Z556⟩,(R u121 Z1260 121),(R u71 Z2002 71),Z2777⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,Z1455,(R u44 Z2238 44),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3307 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z976 u52 52),Z4008,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z376 1),Z3545,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,Z2692⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,(R Z1317 u122 122),(R u112 Z2054 112),Z2797⟩,⟨⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),Z2324,Z2903⟩⟩,⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨Z1001,Z4027,Z1001,Z1001⟩,(R Z1744 u106 106),Z2570⟩,⟨⟨Z428,Z3615,Z428,Z428⟩,⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1374 91) u123 123),(R u44 Z2121 44),Z2815⟩,⟨⟨Z856,Z3945,Z856,Z856⟩,Z1514,(R Z2380 u106 106),Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3415,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨(R Z1214 u96 96),Z4152,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1958,Z2755⟩,⟨⟨(R u7 Z694 7),Z3876,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1410 91),Z2207,Z2843⟩,⟨⟨Z889,Z3967,Z889,Z889⟩,Z1549,Z2421,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z939 91),(R Z3993 u106 106),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1655 1),Z2488⟩,⟨⟨(R u71 Z313 71),Z3506,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,Z2680⟩,⟨⟨Z570,Z3775,Z570,Z570⟩,Z1275,Z2011,Z2783⟩,⟨⟨(R u32 Z751 32),Z3911,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1460,(R (R u44 Z2248 44) u48 48),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z4012,Z981,Z981⟩,Z1705,(R u121 Z2531 121)⟩,⟨⟨Z391,Z3555,Z391,Z391⟩,⟨(R u7 Z1126 7),(R (R Z4114 u45 45) u106 106),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,Z2696⟩,⟨⟨Z619,Z3811,Z619,Z619⟩,(R Z1321 u122 122),(R u57 Z2072 57),Z2803⟩,⟨⟨(R u65 Z824 65),Z3931,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R Z2328 u125 125),Z2908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z4031,Z1013,Z1013⟩,Z1752,Z2583⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u32 Z1168 32),(R Z4133 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1925 6),Z2736⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1388 32),(R u44 Z2128 44),Z2821⟩,⟨⟨Z866,Z3951,Z866,Z866⟩,Z1526,(R (R Z2404 u45 45) u48 48),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3437,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),(R Z4052 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1795,Z2627⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4156,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),Z2759⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R (R Z2217 u108 108) u123 123),Z2847⟩,⟨⟨Z896,Z3971,Z896,Z896⟩,(R u91 Z1573 91),Z2427,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R Z3997 u45 45),Z952,Z952⟩,(R u65 Z1675 65),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1849 u108 108),Z2684⟩,⟨⟨(R Z578 u108 108),Z3782,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1293 u58 58),(R Z2033 u48 48),Z2787⟩,⟨⟨(R u112 Z778 112),(R Z3917 u106 106),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1468,Z2307,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3324,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4016,Z990,Z990⟩,Z1716,Z2548⟩,⟨⟨(R u65 Z403 65),Z3568,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),(R Z4119 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),Z2700⟩,⟨⟨(R Z628 u69 69),Z3826,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1353 91),(R u121 Z2102 121),Z2807⟩,⟨⟨(R u65 Z832 65),Z3935,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1493 32),(R (R Z2351 u45 45) u48 48),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),(R Z4037 u106 106),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R Z2591 u122 122)⟩,⟨⟨Z453,Z3632,Z453,Z453⟩,⟨(R u32 Z1181 32),(R Z4137 u45 45),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1941 70),Z2745⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1392 32),(R Z2142 u58 58),Z2834⟩,⟨⟨Z873,(R Z3957 u106 106),Z873,Z873⟩,(R Z1531 u96 96),(R u112 Z2412 112),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4057,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,Z2639⟩,⟨⟨(R u91 Z516 91),Z3710,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1237 u27 27),Z4160,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨(R u71 Z720 71),Z3886,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,(R Z2222 u123 123),Z2854⟩,⟨⟨Z905,Z3975,Z905,Z905⟩,(R u91 Z1579 91),(R u112 Z2469 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3237 u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z926 91),Z3980,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2481 112)⟩,⟨⟨(R u71 Z302 71),Z3491,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4062,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1817 44),(R Z2646 u123 123)⟩,⟨⟨(R u44 Z545 44),Z3742,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4165,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨(R u71 Z729 71),Z3901,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R u44 Z2232 44),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u52 52),Z4004,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1684 65),(R u121 Z2516 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,(R (R Z1874 u5 5) u45 45),Z2689⟩,⟨⟨Z607,Z3789,Z607,Z607⟩,Z1306,(R u112 Z2048 112),Z2793⟩,⟨⟨(R u1 Z800 1),(R Z3922 u45 45),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1479 u125 125),Z2317,Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,(R Z4023 u45 45),Z998,Z998⟩,(R Z1741 u106 106),(R Z2566 u58 58)⟩,⟨⟨Z417,Z3596,Z417,Z417⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1914 6),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3832,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1371 91) u123 123),(R Z2112 u106 106),Z2812⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,Z1500,Z2365,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,Z1778,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z473 u106 106),Z3651,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,(R u91 Z1404 91),(R u44 Z2179 44),Z2839⟩,⟨⟨Z882,(R Z3962 u45 45),Z882,Z882⟩,(R u32 Z1538 32),(R u112 Z2418 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z933 91),Z3987,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1644 1),(R u112 Z2485 112)⟩,⟨⟨(R u71 Z310 71),Z3500,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),(R Z4081 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,Z2677⟩,⟨⟨Z558,Z3754,Z558,Z558⟩,(R u121 Z1261 121),(R u71 Z2003 71),Z2780⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1456,(R u44 Z2239 44),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3312 u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z977 u52 52),Z4009,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1696,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z377 1),Z3546,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2693⟩,⟨⟨Z613,Z3805,Z613,Z613⟩,(R Z1318 u122 122),Z2060,Z2800⟩,⟨⟨(R u1 Z809 1),Z3928,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1485 32),(R Z2325 u125 125),Z2904⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,(R Z1745 u106 106),Z2571⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4129,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,Z2122,Z2817⟩,⟨⟨Z858,Z3946,Z858,Z858⟩,Z1516,Z2382,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4047,Z1048,Z1048⟩,Z1786,Z2623⟩,⟨⟨(R u91 Z503 91),Z3668,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1215 u96 96),Z4153,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1962 7),Z2756⟩,⟨⟨(R u7 Z695 7),Z3877,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1411 91),Z2209,Z2844⟩,⟨⟨Z892,Z3968,Z892,Z892⟩,Z1550,Z2422,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z942 91),(R Z3994 u106 106),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1661,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1846 u108 108),Z2681⟩,⟨⟨(R Z575 u108 108),Z3776,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1277,Z2014,Z2784⟩,⟨⟨(R Z761 u48 48),Z3912,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1462,Z2303,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z986,Z4013,Z986,Z986⟩,Z1707,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z4116 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,Z2697⟩,⟨⟨Z622,Z3816,Z622,Z622⟩,(R u91 Z1349 91),(R u57 Z2074 57),Z2804⟩,⟨⟨(R u65 Z826 65),Z3932,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1490,Z2329,Z2909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z4032,Z1019,Z1019⟩,Z1754,Z2586⟩,⟨⟨Z443,Z3623,Z443,Z443⟩,⟨(R u32 Z1172 32),(R Z4134 u45 45),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1935 70),Z2738⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R u44 Z2130 44),Z2823⟩,⟨⟨Z868,Z3952,Z868,Z868⟩,(R Z1528 u96 96),(R u112 Z2409 112),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3441,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z4053,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1796,Z2630⟩,⟨⟨(R u91 Z510 91),Z3691,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1226 57),Z4157,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1971 7),Z2760⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R (R Z2219 u108 108) u123 123),Z2849⟩,⟨⟨Z897,Z3972,Z897,Z897⟩,Z1575,Z2434,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3293 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,(R Z3998 u45 45),Z953,Z953⟩,(R u65 Z1676 65),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4102 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1850 u108 108),Z2685⟩,⟨⟨(R Z579 u108 108),Z3783,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1294 u58 58),(R u112 Z2039 112),Z2788⟩,⟨⟨(R Z786 u96 96),(R Z3918 u106 106),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1471,Z2309,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3325,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z991,Z4018,Z991,Z991⟩,Z1720,Z2560⟩,⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),(R Z4120 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),Z2701⟩,⟨⟨Z633,Z3827,Z633,Z633⟩,(R u91 Z1354 91),(R u121 Z2104 121),Z2808⟩,⟨⟨(R u65 Z834 65),Z3936,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1494 32),(R u112 Z2357 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,Z1773,(R Z2592 u122 122)⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨Z1186,(R Z4138 u45 45),Z1186,Z1186⟩,(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1393 32),Z2170,Z2835⟩,⟨⟨Z875,(R Z3958 u106 106),Z875,Z875⟩,(R Z1533 u96 96),(R u112 Z2413 112),Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4058,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,(R Z2641 u123 123)⟩,⟨⟨(R u91 Z519 91),Z3713,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4161,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨(R u71 Z721 71),Z3896,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,(R u44 Z2225 44),Z2855⟩,⟨⟨Z911,Z3976,Z911,Z911⟩,(R Z1584 u96 96),(R u112 Z2470 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z3981,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u71 Z303 71),Z3495,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1826,Z2674⟩,⟨⟨Z548,Z3743,Z548,Z548⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4166,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z1999 71),Z2771⟩,⟨⟨(R u71 Z730 71),Z3902,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R u44 Z2233 44),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3302 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z974 u52 52),Z4005,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1685 65),(R u121 Z2519 121)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1876 u5 5) u45 45),Z2690⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,Z1307,Z2049,Z2794⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),Z2320,Z2901⟩⟩,⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨Z999,Z4025,Z999,Z999⟩,Z1742,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1915 6),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1372 91) u123 123),(R u44 Z2118 44),Z2813⟩,⟨⟨Z849,Z3943,Z849,Z849⟩,Z1512,(R u112 Z2369 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3405,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,Z1780,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,⟨(R Z1210 u96 96),Z4150,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,(R u91 Z1405 91),Z2181,Z2840⟩,⟨⟨Z884,Z3965,Z884,Z884⟩,(R u32 Z1543 32),Z2419,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z935 91),Z3991,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1647 1),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4083,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1835,Z2678⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,Z1269,(R u71 Z2004 71),Z2781⟩,⟨⟨(R u32 Z742 32),Z3907,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1457,(R u44 Z2243 44),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z4010,Z978,Z978⟩,Z1699,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z382 1),Z3547,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2694⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,(R Z1319 u122 122),Z2064,Z2801⟩,⟨⟨(R u1 Z811 1),Z3929,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,(R Z2326 u125 125),Z2906⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,Z1746,Z2579⟩,⟨⟨Z433,Z3617,Z433,Z433⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,(R u6 Z1923 6),Z2730⟩,⟨⟨(R u6 Z653 6),Z3841,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1386 32),Z2124,Z2819⟩,⟨⟨Z860,Z3947,Z860,Z860⟩,Z1517,Z2399,Z3096⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3422,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1789,Z2624⟩,⟨⟨Z504,Z3670,Z504,Z504⟩,⟨Z1216,Z4154,Z1216,Z1216⟩,(R u7 Z1965 7),Z2757⟩,⟨⟨(R u7 Z700 7),Z3879,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2211,Z2845⟩,⟨⟨Z894,Z3969,Z894,Z894⟩,(R u91 Z1571 91),Z2424,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3263 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3995,Z947,Z947⟩,(R u65 Z1670 65),(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1847 u108 108),Z2682⟩,⟨⟨(R Z576 u108 108),Z3778,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1291 u58 58),Z2017,Z2785⟩,⟨⟨(R u112 Z769 112),Z3915,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1465,Z2304,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4014,Z987,Z987⟩,Z1710,Z2537⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),(R Z4117 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,Z2698⟩,⟨⟨Z625,Z3817,Z625,Z625⟩,(R u91 Z1350 91),(R u57 Z2078 57),Z2805⟩,⟨⟨(R u65 Z828 65),Z3933,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,Z2346,Z2910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z4034,Z1022,Z1022⟩,Z1760,(R Z2588 u122 122)⟩,⟨⟨Z448,Z3625,Z448,Z448⟩,⟨Z1176,(R Z4135 u45 45),Z1176,Z1176⟩,(R u70 Z1938 70),Z2739⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R u44 Z2132 44),Z2824⟩,⟨⟨Z870,Z3955,Z870,Z870⟩,(R Z1529 u96 96),(R u112 Z2410 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3443,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),(R Z4054 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1797,Z2632⟩,⟨⟨(R u91 Z512 91),Z3696,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1234 57),Z4158,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2761⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),(R (R Z2220 u108 108) u123 123),Z2850⟩,⟨⟨Z898,Z3973,Z898,Z898⟩,Z1576,(R u112 Z2463 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4001,Z956,Z956⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4103,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1851 u108 108),Z2686⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,(R Z1295 u58 58),(R u112 Z2042 112),Z2790⟩,⟨⟨Z792,Z3919,Z792,Z792⟩,(R Z1476 u125 125),Z2311,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z4020,Z992,Z992⟩,Z1722,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z409 65),Z3589,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1144 71),(R Z4121 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2704⟩,⟨⟨(R u6 Z635 6),Z3828,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1360 91),(R u121 Z2106 121),Z2809⟩,⟨⟨(R u65 Z837 65),Z3937,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1496 32),(R u112 Z2358 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,(R Z4039 u45 45),Z1034,Z1034⟩,Z1774,(R Z2593 u122 122)⟩,⟨⟨(R Z469 u106 106),Z3644,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1190,(R Z4139 u45 45),Z1190,Z1190⟩,(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1394 32),(R u44 Z2171 44),Z2836⟩,⟨⟨Z876,Z3959,Z876,Z876⟩,Z1534,(R u112 Z2414 112),Z3178⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),Z4059,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u44 Z1801 44),(R Z2642 u123 123)⟩,⟨⟨Z522,Z3719,Z522,Z522⟩,⟨(R u121 Z1249 121),Z4162,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1991 71),Z2766⟩,⟨⟨(R u71 Z723 71),Z3897,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R u44 Z2226 44),Z2856⟩,⟨⟨(R Z919 u27 27),Z3977,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u32 Z1592 32),(R u112 Z2471 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
