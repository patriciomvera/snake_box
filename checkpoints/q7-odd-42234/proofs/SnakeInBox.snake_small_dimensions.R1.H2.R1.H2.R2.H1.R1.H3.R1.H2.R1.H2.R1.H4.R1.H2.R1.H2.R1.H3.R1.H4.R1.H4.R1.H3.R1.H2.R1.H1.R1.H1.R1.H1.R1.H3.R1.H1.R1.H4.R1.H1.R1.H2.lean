import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2463722 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13577312605488510795824) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (lf 499741) (lf 8265118743802991411352)) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 12080021511) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 15101321437)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 15033630744) (lf 12684992677) (lf 12684992677)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 102814874558611) (lf 3424597) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524836) (lf 125358553464916) (lf 103366442524836) (lf 103366442524836)) (lf 5704933443) (lf 62129722712141))) (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 14967087323)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (node (lf 101716168335525) (lf 15301640199) (lf 101716168335525) (lf 101716168335525)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 100615582834835) (lf 3506485) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168998) (lf 131956025983066) (lf 104465954168998) (lf 104465954168998)) (lf 1531274456545656852) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 1794235) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 12080685108) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 123709890977997)) (node (node (lf 1812127763) (lf 3473689) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 12214255633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101532530700077023240) (lf 13134550210374361710628)) (node (node (lf 13745439023113) (lf 3473729) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 109963377180726) (lf 132503030849705) (lf 132503030849705)) (lf 7449731147) (lf 136904835899593)) (node (node (lf 6375612447) (lf 3424615) (lf 6375612447) (lf 6375612447)) (node (lf 1116994424628740264) (lf 136355548954736) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1540278906820018198) (lf 62129856897103))) (node (node (node (lf 237573) (lf 16644964576) (lf 237573) (lf 237573)) (node (lf 88859811120685952352403462) (lf 15301910628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111747289283) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3195173) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 15435874321) (lf 4094009387) (lf 4094009387)) (lf 8560262142083443769480) (lf 13208364209916567371846)) (node (node (lf 7969714099905612644488) (lf 3375433) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 62127843434573) (lf 61030211084331)) (node (node (lf 1318945) (lf 3441009) (lf 1318945) (lf 1318945)) (lf 12550758555) (lf 123709622509769) (lf 132507192058031)))) (node (node (node (node (lf 286739) (lf 132507192107217) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3219847) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 52233044189267)) (node (node (lf 647175) (lf 3547567) (lf 647175) (lf 647175)) (node (lf 26940786663433) (lf 12482723847) (lf 26940786663433) (lf 26940786663433)) (lf 56630687948871) (lf 123709890961617)) (node (node (lf 30238247673875) (lf 3457325) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 62129454243913)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 136353669906516) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151123) (lf 59930565189677))) (node (node (node (lf 172037) (lf 25233924200) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 1105925) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 21475229728) (lf 14967070875)) (node (node (lf 139273) (lf 3326223) (lf 139273) (lf 139273)) (node (lf 101716168335497) (lf 15704342535) (lf 101716168335497) (lf 101716168335497)) (lf 8486466157489704943750) (lf 106993846205060452603936802)) (node (node (lf 118209782161559) (lf 3424567) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (node (lf 104465886920854) (lf 15705309290) (lf 104465886920854) (lf 104465886920854)) (lf 121510330671253) (lf 132507057823949))) (node (node (node (lf 1122313) (lf 25502253116) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 12483338298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505150531) (lf 123709890928845)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 13422362641) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 1261021641035644936) (lf 3424579) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1080961229026295952) (lf 15033876534) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14027448523) (lf 136905372803241)) (node (node (lf 10551960966121102983190) (lf 3359083) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1531963) (lf 122610110881943) (lf 7449960551))) (node (node (node (lf 630829) (lf 16644964576) (lf 630829) (lf 630829)) (node (lf 100617059377319) (lf 15704563818) (lf 100617059377319) (lf 100617059377319)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 83418980840616371454885892) (lf 3162407) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315267629) (lf 16107044881) (lf 7315267629) (lf 7315267629)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 7969822190145161560200) (lf 3490121) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 116561655005256) (lf 33538661720085) (lf 33538661720085)) (lf 12396716465226540220432) (lf 13355938164705535475786)) (node (node (lf 88521357631641) (lf 3539313) (lf 88521357631641) (lf 88521357631641)) (lf 4094124077) (lf 119311441666201) (lf 1080995317913796782)))) (node (node (node (node (lf 1204357) (lf 132507191877809) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3441021) (lf 11476967587) (lf 11476967587)) (lf 103915929829532) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128457) (lf 14227767303) (lf 57727649128457) (lf 57727649128457)) (lf 118210990497987) (lf 15101272273)) (node (node (lf 47832447000599) (lf 3162419) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 7315497035) (lf 57731273269289)) (node (node (lf 2214830107) (lf 3490135) (lf 2214830107) (lf 2214830107)) (node (lf 170427993702422) (lf 126458199326806) (lf 170427993702422) (lf 170427993702422)) (lf 51132995625029) (lf 62129722662989))) (node (node (node (lf 1220741) (lf 25233924200) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 1187845) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 6241869909)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 16643981319) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 118209782210711) (lf 3359035) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 14832378013) (lf 3375461) (lf 14832378013) (lf 14832378013)) (node (lf 101717107875993) (lf 128658162139236) (lf 101717107875993) (lf 101717107875993)) (lf 118761551593620) (lf 1080994218401956012))) (node (node (node (lf 79791760605864921497911300) (lf 208914457788476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 14228168788) (lf 56627600613411) (lf 56627600613411)) (lf 55531042054213) (lf 1008927827197264028)) (node (node (lf 10403111059) (lf 3522845) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147913) (lf 129757943210148)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 131953610063926) (lf 3557187619) (lf 3557187619)) (lf 13893198023) (lf 9150666052579048063144)) (node (node (lf 14966595743) (lf 3195245) (lf 14966595743) (lf 14966595743)) (lf 1414163272303001642) (lf 122060287959190) (lf 7449960495))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 99516339626131) (lf 3309863) (lf 99516339626131) (lf 99516339626131)) (node (lf 90673421238059478307651620) (lf 92369177608216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 50031738740763) (lf 3244363) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387137825643986964) (lf 125357748158536) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123709085556937) (lf 13355938164155175485482)) (node (node (lf 725166411895472272) (lf 3473779) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 123709622493337) (lf 62129856946281)))) (node (node (node (node (lf 1335431) (lf 16175145169) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 105015844192414) (lf 12765570287955625001034)) (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (node (lf 10920940888539839889416) (lf 14630469639) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127008023060679) (lf 7181475939)) (node (node (lf 84022336846697872777953286) (lf 3375413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 66527500738633)) (node (node (lf 4093911069) (lf 3440987) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091751) (lf 15034171482) (lf 105015777091751) (lf 105015777091751)) (lf 1531274456545771588) (lf 7315693645))) (node (node (node (lf 73735) (lf 136904835801273) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 10201636888) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 6241820749)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 12101532530700077023300) (lf 57731139018789)) (node (node (lf 7896026205551489900678) (lf 3350935) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7583703085) (lf 128654940913716) (lf 7583703085) (lf 7583703085)) (lf 6376005711) (lf 128108608430249)) (node (node (lf 8117414157133615939732) (lf 3506533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 131956831289446) (lf 136901614280873) (lf 136901614280873)) (lf 52232641470487) (lf 7584211051))) (node (node (node (lf 7379454313395251101828) (lf 25636487262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540137507) (lf 14630821978) (lf 56628540137507) (lf 56628540137507)) (lf 97926681115943859833552900) (lf 52232909938767)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 1835025) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595131529) (lf 1892455)) (node (node (lf 101715094446217) (lf 3211591) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405331) (lf 117660227125306) (lf 3691405331) (lf 3691405331)) (lf 16040714439) (lf 9150666052578913616040)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (lf 1414162721943142426) (lf 123709622509781) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (node (lf 8486285992611741450374) (lf 10200743943) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 1008928926708973726)) (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 109961363914776) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 10404369013426366930962) (lf 3211601) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916265447573) (lf 136352864600136) (lf 103916265447573) (lf 103916265447573)) (lf 8855378520966094717072) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 136904298930377) (lf 62129454063665))))) (node (node (node (node (node (lf 286725) (lf 13577312605488242360368) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (lf 4094074925) (lf 9150562459341049888920)) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 12080701492) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 15101321433)) (node (node (lf 7822230220957683957892) (lf 3244331) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 1053962173398221003) (lf 57731273498697)) (node (node (lf 120407060603027) (lf 3473749) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524820) (lf 126458065109076) (lf 103366442524820) (lf 103366442524820)) (lf 5704933395) (lf 62129722712109))) (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 21475328048) (lf 14832853195)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (node (lf 92919941079177) (lf 15301927012) (lf 92919941079177) (lf 92919941079177)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3522869) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 85837127663781805736280084) (lf 3162463) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954168982) (lf 136354072559706) (lf 104465954168982) (lf 104465954168982)) (lf 121510599237829) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 15705260218) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 12214255621) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 3422740499) (lf 3490073) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 12215001142) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101532530700077006856) (lf 13134568224772871192612)) (node (node (lf 18143619768329) (lf 3522881) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 116560447045686) (lf 132503030833321) (lf 132503030833321)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (lf 1116994424628740248) (lf 1540282755446259734) (lf 62129856897071))) (node (node (node (lf 368645) (lf 2031856) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 15435874309) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311491) (lf 6376054863)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 15436226662) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443753096) (lf 13208364209916567371814)) (node (node (lf 7969822190145161576596) (lf 3408201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834789) (lf 128655343566906) (lf 33538661834789) (lf 33538661834789)) (lf 62127843434569) (lf 59930565173323)) (node (node (lf 2214846489) (lf 3457393) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 136904298930391) (lf 131407411994831)))) (node (node (node (node (lf 548883) (lf 16175194345) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3375485) (lf 6644129827) (lf 6644129827)) (lf 103916332548268) (lf 52233044189259)) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 57727649128487) (lf 12483354682) (lf 57727649128487) (lf 57727649128487)) (lf 98530627489893313900199942) (lf 15101305049)) (node (node (lf 47830433718291) (lf 3178801) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 5436448843) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (lf 6107586627) (lf 7315742797))) (node (node (node (lf 303109) (lf 25233924200) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 1089543) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175925887369248) (lf 999920078253801626)) (node (node (lf 270353) (lf 3424531) (lf 270353) (lf 270353)) (node (lf 128105521160359) (lf 15704580202) (lf 128105521160359) (lf 128105521160359)) (lf 1646665) (lf 1876069)) (node (node (lf 100615985488019) (lf 3473719) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 128108608659657)) (node (node (lf 14832345243) (lf 3342687) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974313) (lf 16107962480) (lf 101717107974313) (lf 101717107974313)) (lf 120960776315076) (lf 132507057823917))) (node (node (node (lf 40134926082057) (lf 25502122044) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 13422362629) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042021443) (lf 123709890928797)) (node (node (lf 82814444134824463330082835) (lf 3244315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204227498147) (lf 13422960712) (lf 129204227498147) (lf 129204227498147)) (lf 110514274869385) (lf 128108474179749)) (node (node (lf 1261025489527685128) (lf 3457347) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1080961228892078224) (lf 125356540198966) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14027448519) (lf 132506789159081)) (node (node (lf 10805829787) (lf 3391851) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 119311441649815) (lf 61030076833871))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 16107044869) (lf 127005338443943) (lf 127005338443943)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3211559) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 16107315312) (lf 4094009381) (lf 4094009381)) (lf 50033081278531) (lf 131407277777095)) (node (node (lf 1269787) (lf 3539273) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 117661166649416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709085573321) (lf 13355938164705535475754)) (node (node (lf 123705863954589) (lf 3359091) (lf 123705863954589) (lf 123705863954589)) (lf 4094124061) (lf 136903762043033) (lf 1080995317913600174)))) (node (node (node (node (lf 1335429) (lf 16175177961) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3473789) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 52232909905995)) (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (node (lf 10920688686960707141640) (lf 14228185172) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007083520195) (lf 15101206689)) (node (node (lf 47830836371475) (lf 3227955) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 66528037642341)) (node (node (lf 1946378261) (lf 3539287) (lf 1946378261) (lf 1946378261)) (node (lf 1396146124410372118) (lf 128657222615126) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 51132995624981) (lf 62129722662957))) (node (node (node (lf 1351813) (lf 16712016089) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 1089553) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 1319057) (lf 3162391) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 16644104312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57729796874311) (lf 55531981545509)) (node (node (lf 6715326495144419672198) (lf 3391803) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7583703087) (lf 15033860148) (lf 7583703087) (lf 7583703087)) (lf 1695823) (lf 132506789404841)) (node (node (lf 12684861589) (lf 3391845) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 131956697071716) (lf 136901614297257) (lf 136901614297257)) (lf 120960574849172) (lf 1067481769849749676))) (node (node (node (lf 110512261243017) (lf 25636487262) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724216359) (lf 14362001413) (lf 30239724216359) (lf 30239724216359)) (lf 55531042086981) (lf 995415378645057692)) (node (node (lf 84672462880915) (lf 3522847) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 14362484822) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035269) (lf 127558718357668)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 136351656640566) (lf 3557187603) (lf 3557187603)) (lf 14966972619) (lf 8855486620552901755048)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (lf 1414163272303001626) (lf 118761685827734) (lf 7449927759))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 127005875298467) (lf 1187847) (lf 127005875298467) (lf 127005875298467)) (lf 8412670170696942895236) (lf 122610245099727)) (node (node (lf 117108525670547) (lf 3375401) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 98966247473176) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 130857454854342)) (node (node (lf 50031738707987) (lf 3293515) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 126457259802696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132506252353741) (lf 16040960235)) (node (node (lf 1008894837821505680) (lf 3506547) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094124085) (lf 136903762026697) (lf 62129856946257)))) (node (node (node (node (lf 1597575) (lf 16175145137) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 105015844126878) (lf 12765570287955625000986)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (node (lf 10920940892388331929608) (lf 14630838362) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 15033761832) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 66527500738601)) (node (node (lf 6241394717) (lf 3490139) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (lf 1531274456545771540) (lf 7315693613))) (node (node (node (lf 188423) (lf 136904768684216) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 11274616837) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 6241820701)) (node (node (lf 1543675923) (lf 3375385) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 11275477032) (lf 58827831877675) (lf 58827831877675)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 7896026205551422750854) (lf 3375425) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7583703081) (lf 131953475846196) (lf 7583703081) (lf 7583703081)) (lf 7449747535) (lf 136905372803301)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (lf 52232641372183) (lf 62129856929871))) (node (node (node (lf 237585) (lf 25636487262) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 1835013) (lf 56628540203047) (lf 56628540203047)) (lf 112713432342723) (lf 6376087639)) (node (node (lf 46730922074131) (lf 3326241) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 1835153) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 61029942616103)) (node (node (lf 119307280490633) (lf 3227975) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (lf 16040845519) (lf 1925227)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (lf 12819341499) (lf 119311441764553) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (node (lf 8486322021408760414342) (lf 10201653272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47833655337027) (lf 1008928926708908190)) (node (node (lf 117110136316053) (lf 3506473) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3342673) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 123709622395033) (lf 13577312605488510992464))))) (node (node (node (node (node (lf 548869) (lf 13577312604388730732592) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 3539321) (lf 3422871587) (lf 3422871587)) (lf 4094074909) (lf 9150593986187708924056)) (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 22542605918217) (lf 12214255623) (lf 22542605918217) (lf 22542605918217)) (lf 56630151012419) (lf 15101321425)) (node (node (lf 7822230220957885309060) (lf 3260715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 1053962173263995074) (lf 57731273498665)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167217803412) (lf 128657088397396) (lf 101167217803412) (lf 101167217803412)) (lf 6107619411) (lf 7315742821))) (node (node (node (lf 1089541) (lf 203416228479026) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 21475328032) (lf 14832853147)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 8486430125394151096454) (lf 7181459523)) (node (node (lf 100615985504407) (lf 3359031) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 10805813403) (lf 3244383) (lf 10805813403) (lf 10805813403)) (node (lf 101167352037526) (lf 15302656100) (lf 101167352037526) (lf 101167352037526)) (lf 121510599237781) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 7315628093) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 12214902838) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 5570224147) (lf 3522841) (lf 5570224147) (lf 5570224147)) (node (lf 10994736881380318609451) (lf 12482723857) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 114912455614661) (lf 13134568226422339960868)) (node (node (lf 18143619751945) (lf 3547567) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 117659958689846) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731143) (lf 128108474212521)) (node (node (lf 6375596059) (lf 3506535) (lf 6375596059) (lf 6375596059)) (lf 1116994424628641944) (lf 12617996332616565440534) (lf 7584211023))) (node (node (node (lf 630789) (lf 2031840) (lf 630789) (lf 630789)) (node (lf 100616656707747) (lf 15436128358) (lf 100616656707747) (lf 100616656707747)) (lf 125908377182403) (lf 6376054815)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 7969822186296669536392) (lf 3424585) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 131953878499386) (lf 33538661834773) (lf 33538661834773)) (lf 62127843418185) (lf 59930565173291)) (node (node (lf 2214830105) (lf 3482023) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 123709622509721) (lf 131407411994799)))) (node (node (node (node (lf 548899) (lf 16175194321) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3391869) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916332548252) (lf 52233044189211)) (node (node (lf 647199) (lf 3178761) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 13422362631) (lf 26940786647049) (lf 26940786647049)) (lf 98531217785703672605851654) (lf 15101305041)) (node (node (lf 30238650343447) (lf 3211569) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 66527500755017)) (node (node (lf 981886983952629915) (lf 3424599) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 30239992635415) (lf 15034138710) (lf 30239992635415) (lf 30239992635415)) (lf 6107586579) (lf 7315742765))) (node (node (node (lf 565253) (lf 3080313) (lf 565253) (lf 565253)) (node (lf 88255274414894044227608580) (lf 1106053) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1597507) (lf 1810525)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 16107044871) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453701) (lf 57731139264549)) (node (node (lf 118208171532435) (lf 3506487) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (node (lf 101717107974297) (lf 16644833400) (lf 101717107974297) (lf 101717107974297)) (lf 990910679573102740) (lf 1080994218402152652))) (node (node (node (lf 79790579942186610048679940) (lf 208914457788476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 13422862408) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 1008927827197329612)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 14227767313) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 1261025489527668744) (lf 3490115) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (lf 14966989007) (lf 136904835670185)) (node (node (lf 10805829783) (lf 3441003) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 122609976533143) (lf 61030076833839))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 127005875314855) (lf 16107217008) (lf 127005875314855) (lf 127005875314855)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 99516071190675) (lf 3227943) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 50029725442067) (lf 3162443) (lf 50029725442067) (lf 50029725442067)) (node (lf 1387141674136125476) (lf 119860189937736) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 132505178595529) (lf 13355938164705535279146)) (node (node (lf 123705863954585) (lf 3391859) (lf 123705863954585) (lf 123705863954585)) (lf 499771) (lf 123709622493385) (lf 1080995317645164718)))) (node (node (node (node (lf 1597573) (lf 16175177937) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 3506557) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309471) (lf 52232909905947)) (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (node (lf 10920940892388331929636) (lf 14362001415) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 118211393167559) (lf 8302034753247350751392)) (node (node (lf 47832446984211) (lf 3277107) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 62129454227529)) (node (node (lf 6241361947) (lf 3359067) (lf 6241361947) (lf 6241361947)) (node (lf 170427993604118) (lf 131955757547606) (lf 170427993604118) (lf 170427993604118)) (lf 46734814781461) (lf 7584194637))) (node (node (node (lf 1613957) (lf 16712016057) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 6241869901)) (node (node (lf 1450129) (lf 3211543) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 10200743953) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120453641) (lf 59930430971973)) (node (node (lf 7895918115861830975622) (lf 3440955) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288703017) (lf 125356405981236) (lf 3288703017) (lf 3288703017)) (lf 5436465227) (lf 136904835915977)) (node (node (lf 14832345237) (lf 3424613) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 3129454) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 14362386518) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 1008927826794610844)) (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 101715631349911) (lf 3342661) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959873587) (lf 109963645616186) (lf 3959873587) (lf 3959873587)) (lf 16040714443) (lf 9150634525732254580904)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (lf 1414163272302936090) (lf 999917878962077846) (lf 7449927727))) (node (node (node (lf 1417349) (lf 3252619) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 1105937) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3408169) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 100065759117336) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 130857454854310)) (node (node (lf 10404224882845128286226) (lf 3342667) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674136010772) (lf 128656283091016) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 132506252353737) (lf 15906726091)) (node (node (lf 1008894837821472912) (lf 3539315) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094124077) (lf 119311307448473) (lf 62129856946225)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 105015575691422) (lf 12765561280206010400794)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (node (lf 10920940892388331913224) (lf 1835015) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 84023517546408279781031942) (lf 3424565) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 57731139051561)) (node (node (lf 4093878293) (lf 3178845) (lf 4093878293) (lf 4093878293)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (lf 1531270608053633044) (lf 110016382146554406048989228))) (node (node (node (lf 319495) (lf 1925339) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 11275378728) (lf 125905692598437) (lf 125905692598437)) (lf 13624729795) (lf 12839352759550854397980)) (node (node (lf 1812111379) (lf 3408153) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 99135754491495030974873608) (lf 13134568226422340206660)) (node (node (lf 1253401) (lf 3408193) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5302214727) (lf 132506789388489)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (node (lf 136901614182553) (lf 131957099724906) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755446358086) (lf 62129856929839))) (node (node (node (lf 368657) (lf 25636487262) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 1835141) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 46732801122323) (lf 3457315) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 8560226109437932765320) (lf 61029808365607)) (node (node (lf 119309428007061) (lf 3260743) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840787) (lf 15033909306) (lf 3959840787) (lf 3959840787)) (lf 8781650092566125297862) (lf 61030211084387)) (node (node (lf 14966841503) (lf 3375473) (lf 14966841503) (lf 14966841503)) (lf 12819325099) (lf 136903762043093) (lf 132507192090799))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707362447494) (lf 11274616839) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56629748359235) (lf 1008928926440472734)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 117657945423896) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 1908841)) (node (node (lf 102815008792731) (lf 3375445) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (lf 5839167571) (lf 62129722712165)) (node (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (lf 499765) (lf 136904298930329) (lf 13577312605488510992432))))) (node (node (node (node (node (lf 286727) (lf 16175194349) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3187075) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 1794139)) (node (node (lf 385031) (lf 3514795) (lf 385031) (lf 385031)) (node (lf 57727112241189) (lf 12214919222) (lf 57727112241189) (lf 57727112241189)) (lf 56630687883331) (lf 15101321377)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 128653061865496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398212802) (lf 66528037642343)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366241058964) (lf 131955623329876) (lf 103366241058964) (lf 103366241058964)) (lf 5839151171) (lf 59930565189709))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 57349) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175925887369248) (lf 14967070923)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (node (lf 101716705222823) (lf 15436144742) (lf 101716705222823) (lf 101716705222823)) (lf 8486466154191170060422) (lf 7181459491)) (node (node (lf 118208171548823) (lf 3408183) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 10537361557) (lf 3277151) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 15436873830) (lf 855785096552431766) (lf 855785096552431766)) (lf 119311307415701) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 25502253148) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 12482723845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 3422773267) (lf 3162395) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 12483436602) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 1261025489527685140) (lf 3359043) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1080961229026328720) (lf 119858981978166) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449862223) (lf 136905372803273)) (node (node (lf 6375596055) (lf 3539303) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 122610110881991) (lf 7584210991))) (node (node (node (lf 630813) (lf 1966304) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 15704342533) (lf 127004935774371) (lf 127004935774371)) (lf 117111747322053) (lf 12913148743045081579550)) (node (node (lf 83417800140907063963435012) (lf 3326245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 15704662122) (lf 4094042157) (lf 4094042157)) (lf 50032947060803) (lf 13208364209916567142438)) (node (node (lf 7969822190145161576584) (lf 3457353) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 29140480991253) (lf 136351925076026) (lf 29140480991253) (lf 29140480991253)) (lf 12396576851988690042896) (lf 61030076801067)) (node (node (lf 10625473221738958618640) (lf 3506545) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124085) (lf 136903762043081) (lf 1080995317913796814)))) (node (node (node (node (lf 9518817198302440767492) (lf 16175194289) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3416479) (lf 11208532131) (lf 11208532131)) (lf 103916332482716) (lf 51133398278219)) (node (node (lf 647215) (lf 3211529) (lf 647215) (lf 647215)) (node (lf 57727649128485) (lf 13422878792) (lf 57727649128485) (lf 57727649128485)) (lf 98531217821735768159698950) (lf 15101304993)) (node (node (lf 47830836387863) (lf 3309873) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 100066832859176) (lf 7449485359) (lf 7449485359)) (lf 6241755211) (lf 66527500754985)) (node (node (lf 1286173) (lf 3473751) (lf 1286173) (lf 1286173)) (node (lf 170427993702438) (lf 125358687682646) (lf 170427993702438) (lf 170427993702438)) (lf 1744981) (lf 7584194661))) (node (node (node (lf 1122437) (lf 25233924200) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 139269) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 16107233392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 57729259987013) (lf 59930162520133)) (node (node (lf 118209782145171) (lf 3522871) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719401) (lf 117659824472116) (lf 3288719401) (lf 3288719401)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 12684894365) (lf 3260771) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (lf 120960776315028) (lf 1080994218402152620))) (node (node (node (lf 79791760533807327459983364) (lf 208914457788476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 14227767301) (lf 30239321546787) (lf 30239321546787)) (lf 55530505183301) (lf 1008927827197329564)) (node (node (lf 10403094675) (lf 3490077) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 14228267092) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614601) (lf 129757943210180)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 128655075131446) (lf 3959857203) (lf 3959857203)) (lf 16040730831) (lf 9150666052579048063176)) (node (node (lf 12819112095) (lf 3457387) (lf 12819112095) (lf 12819112095)) (lf 32439015923739) (lf 122060287959238) (lf 7449960527))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 16643981317) (lf 100617059360931) (lf 100617059360931)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 117108257235091) (lf 3260711) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674136125460) (lf 15034024008) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 132506252353743) (lf 13355929156955920744490)) (node (node (lf 123705863938201) (lf 3424627) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 136904298930389) (lf 1974385)))) (node (node (node (node (lf 1204359) (lf 16175177905) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 105015844192430) (lf 52232909840411)) (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (node (lf 89464347790445215167578120) (lf 14362402902) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127007486189767) (lf 6913040483)) (node (node (lf 47832447049751) (lf 3309875) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 62129454227497)) (node (node (lf 2214830101) (lf 3391835) (lf 2214830101) (lf 2214830101)) (node (lf 1396146124410372118) (lf 136353804124246) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 51132995510293) (lf 7584194605))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 10200743941) (lf 125905692565667) (lf 125905692565667)) (lf 97322144410151951708749891) (lf 6241869853)) (node (node (lf 1712273) (lf 3227927) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 59930430971941)) (node (node (lf 7896026202252887867526) (lf 3522875) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (lf 5436465223) (lf 136904835915945)) (node (node (lf 14832607389) (lf 3457381) (lf 14832607389) (lf 14832607389)) (node (lf 101716973658265) (lf 128658296356966) (lf 101716973658265) (lf 101716973658265)) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 7379382255801213173892) (lf 3129438) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540153895) (lf 14630469637) (lf 56628540153895) (lf 56628540153895)) (lf 97926681079912863791333380) (lf 1826911)) (node (node (lf 15944596496403) (lf 3211553) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053944578930204834) (lf 14630920282) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502109321) (lf 1062977070777794724)) (node (node (lf 101715094462601) (lf 3162439) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 116560715481146) (lf 3691405347) (lf 3691405347)) (lf 14966972615) (lf 9150666052579047833768)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 122060220711062) (lf 110620845065368920025317422))) (node (node (node (lf 1417373) (lf 3260675) (lf 1417373) (lf 1417373)) (node (lf 6715398561535624495238) (lf 1187975) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412670172896167501956) (lf 1008928926708973774)) (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 10404368998033204142098) (lf 3178833) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 131954818023496) (lf 103916265447589) (lf 103916265447589)) (lf 8265082710607389065360) (lf 15906726059)) (node (node (lf 1008894837687255184) (lf 3252619) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094124061) (lf 136903762026649) (lf 62129722499121)))) (node (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 860289795624386718) (lf 12765570287405265141786)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 1835143) (lf 97318121824421) (lf 97318121824421)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 87421443301523) (lf 3473717) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (lf 12544200348022960848916) (lf 132507057873125))) (node (node (node (lf 581639) (lf 1925307) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 12080021509) (lf 125906229469349) (lf 125906229469349)) (lf 111063963566275) (lf 123709890978005)) (node (node (lf 3422724115) (lf 3424537) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 12101532526851584983048) (lf 13134568226422340206628)) (node (node (lf 18143619768341) (lf 3440961) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 102266795671606) (lf 132503030849709) (lf 132503030849709)) (lf 6375989323) (lf 132506789388457)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (node (lf 833265998702641304) (lf 136355146301546) (lf 833265998702641304) (lf 833265998702641304)) (lf 1540282755446358038) (lf 7584211047))) (node (node (node (lf 630801) (lf 16712081633) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907571876035) (lf 6376087631)) (node (node (lf 29139004497941) (lf 3178789) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 8560262138234951729288) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 3342663) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 92484965266054652776169490) (lf 125356808634426) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1712209) (lf 61030211084363)) (node (node (lf 8191210140627843104918) (lf 3408241) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325083) (lf 119311441764505) (lf 132507192058063))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 11275395112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47834058006599) (lf 1004422578034032798)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 62129454243941)) (node (node (lf 120407194837147) (lf 3391829) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 15034122324) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107603027) (lf 7584194667)) (node (node (lf 3422855203) (lf 3449251) (lf 3422855203) (lf 3422855203)) (lf 499757) (lf 136903761928345) (lf 111225344864161882050265136))))))
set_option maxRecDepth 524288 in
private def p2463722 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x210452b4c85946228a420a84130149312e186895d02220dac09e8a29146200941408055038601940308a2f005a00ac01480270002289c6258091113e2284436887112ee2324418817713f227ec500858511162204442893112fe26cc4b3842106760f4452d8a6b0ad22084261859d0d82292c5278a5f0aea17b46424c4b8386312c210883113f2222c4988989137a0f44410882318fd312e186806100060004513826111d621c4464883102ee27e42c286591116262450c8c478b7a1514429495d86d609340e1810700c200ac0138001144e312c521811d116a22dc45c887110ea21e446488a311de25740ba8c4714de314451f8c8d1236220447a8c89053932361a78c8b805600a41b84c89849a31ce6288a3f18af0d3c2108c731116315a640c49918b5311e5298a2f0056009c5138c8104aa02446238c87853a241648288f8988f20c44fc89fb1402222c4408885126225fc4d98967188e292c09e8a29146200941408055005a00ac014842106760f4452d8a6b1042208c2f085750d82167452f8a4f190b1cf4641c46b09c53206529824d005a00ac01380050006289c5318261079e023c1868a4b091e0a7463cc4bf18cf25a447d4c4b849a070c12b825318ce312c6278a6e98af24c421083d09897041c0e1824d04a6095c5318a53079e292c6258a2f005a009c0028a270122228c43a895b1062123c5018c55897e25a644389689897311c4b38905910a280441843cf805a00ac0148c4b093227ec62d8881149e25fc4d9859d103e1b0462b436b849a070c083802b00520c4462083cf079a241463c82571486315436d870f14de314451f836b18c2246262aca43038631041e683cf020e315263fc4890b7a151c3704c79920a070c1888c41079a0f3c126810700c228bc0018001144e298c63c8a4304c223ac47688ef10e221d443c88c9114622e40bb8091023a19642c28c550dfa1bd437b87b508f231f62de885d18f726344ff8a1e98ab00ac0148027053a23d447c8881110a246c5008c5498f3298c126811114a6319c63b8a6f189b31145258723189931de37e8725149631a624c86f698cf294c5318a2f005a00ac0138005144e0a7447c88fb110a221c50089691896292c62384bf0122123c4518c5393ee256a625cc4518a524160e1831118820f341e7824d020e018c0308a2f00060004513828b120a05dc6258a4318ce294c2c28c6918e6222c4c489eb18ea0244450887112020b0c34f882498eb161432c84890b7931ce0158029123227e462ac36b18aa28fa634c58514860c441268a2f005600a40018a2714c6098447688751146024432c8c6f14de314451f836b1232246c44588811312258c63487350b7a31c623c86f698df20c4636c9f918d7222c50c885698cf290c188824d020e018c517802b0052000c0008a270b6e047445a88b7117221c443a88791202228c47782c30122098434f87cb18ca29bc6288a3f06d6246448d888b110226f44b18c6718d3311c5254c678bce174c23c86e098cb20c4631c9f918c3222c62fca1910a9312e03081c300020c4462083cf079a24140bb828b020e28bc0168029004e0014513811104ae294c5318c4f14de312c04888a310ea256c418848f13f62804440888512fe259c25f8a4b0932316c5278c5d8afe167262dc5db0ba531662ec8a5a98af297c39586f6989320bc60acc151235311e0168027188d310e2bf8a4e920b0a2c188824d020e018c5178003144e2324466887110f2228445a88eb120a02441618c49147e312c5218c43137a222c4fc8c5598a2314e4188a6e98a30ebc1d24c4b8516093401680270222095c5298a631896292c6278a6f106228044428967188d313e19d8c4d94b6217c5354c4b89323114537883113f2222c50c833b10aa29ac3da87310df13126126802d005600a4013836b1232246c4458881137a258c4fd8c430222095c5298a63105e29bc6228a4b188f12fc29b84c2988b126439a86f69887000c0008a27023a0984244869f0f961b82620c06300c2000c0008175058230fe4668c3d93ae241261dc34f07e60db261cc919186f286c4de4c3588a21b02619c6970d7d30c62bf8824985f17742e84c2d869a286450f888b1106246449d892906de109409f839098570c2c1604c298da61b4429687ab00f9309e36986d10a5a11ba60ec5591839309634c877d0ed5308e34c87850ed1308634c878517c61da460fca0b1393286c4e44c1d8652029260dc7b7174d306650d88f2982f26cc60aca0f13f5304e58080e3166530461c786e3181f24ac4e1c9e51385303606a859a9817085c36a4c0988961af2603c885136d30160888390980711442cc4c0184ae0e3a5fecbfd13112ffe440897f0b352ff6445897c97f71b54367874304852fbe007822517dd225603581e7112a282446b4bf991422fde035887111292fd63db86e297e721b406e886b90d6003a5f8c00f17df01ac4358a0711252fb6417838f17d727e45f4ca1b12492f9e44f8a0712ed2f963c78be387fa21225f0c4990b9d2f7e12c825b17bb003c048886f141222825edc8a101212f664238bd7910628425eac1290ba52f4e383882a97a309b437b4bcf8e2620aa5e6c0f50b612f2e02982b2979308c41c24bc781f616c25e2cb830e0e2e1a5e1cbc3176a2eec37f8bc097872f0c5d7870717652f0e38087131771) (ReplayFast.packedGroup 6 0xf240158029004e296c66e8a3f069e0dc448d888111ea336266ec5e318a20ebc1d1827519b9339651d8a5b005600a42f18ce5183300ac01383af10761bf4671829918322862670c3b319c2298c673c26d07493176016802918b933861e4802b0052296c6708ce5947e33941a7837099cb24644458a1919c7217c42a87bf14d533862f183b318a20e8c1348cdd8836313e33885d0879f0f3c51d8cdd071e208c016802b0052009c627829311e623d44458881143225fc2ce8a4f19bf33446174cdd8056009c492888b11e633666278292879f337451f83cf14c61cdc66c4cdd805600a41a68371071e336e5f4891899b332b465cc5e314b50f3e52d802d0056178c65c8821069a28fc65683cf0e861d2452f8a6b0d821efc4d986e3199b22044df4cb9805600a41c78925111624641b88a3f195a0f3c3a687431496297c34b8cb898b7294c00281c3020e01840008a27199a290c08e88b5116e21c443a88c9114605d44918c5b14c5335666a8a5a9993195c2e84c5b999228ec62d888b1432336437e87251496126437985d70f6a195c42e4cc984da328c51f834f005600a41368cc899b300ac0138905920a0a62618cc3111f1316e5188a29005a00ac014802711e625f414c86fd0e421c3c3928a6b14c6292c24c8c5b0de6293c3f087df0b3a15fc0528a5719af19d42eb4923945e289c41689f91116286442b88550a8e248a666cccd1046296c416802d005227e44fd888b110228644bf859d149e33562ec8cd38ba2334632b8856999b0e3c665ccd112490dae2ec85d0800b041c1b580050222290c51d824d1996041c0e1836b000a04445218a3b199a09340308a2f0002289c6518a3f069e291c0ba8c87119214cc43888a1105a02444fc831518c133361b5800502223332668c88b199f27e44164ccd948628ec1268107005600a4664cca31991332e5378c7787660e92491c7d50121023e4448922800b0dac51d824d0386041c03080030002289c63b800514a60dac51d81c3020e0e2c0478a6f0dfa09341e78ca914c50f3e37e83ce9987330c4bf408f9996078452d8a630dfa09340b58a31145201940308a2f005a009c0018001144e1bdc37a8479093212843da8a4b0e3e29ac3f080a50ce2077c42a841714320f24445817512c2231c46484bb10da21c44bb88eb0ad2023c12f4ccb8db632ea664ca3f198f0dc4662c91b19872204660c9fb105932fe653882c9977318c416400586d628ec12681c3020e01840018001144e001463bca43023a22d445c887110f22324477817504ba0c446518c77147d328e1d583a4800b294c1b58a3b049a070c083838d000a29bc651874d0e861cdc5258a5f14c61a5c65d8a5a997b221c4c24cbb8bc632e6016802b004e1b044d9888112c612fc23c85d2996f167465ac9b713ca260a659c985196326b44904caf941e25fa651ca5b0bc60f3c5318c45149632b451f802d005600a40138371123622044b18ca2995b0ee441d4ca994b6178c41d86f507721ed451f8c9d90aa31661fe8c2c9883301c48f43cf94b6178c41d83b910be28fc53583fd079b1efc6168854800b28ec5298c59049a0f3c531825b000a292c0168027105e27e4500888b110a28644b384bf0dbe2152002ca53079e298c0308a2f0002289c41789f9111624c450c8005079a02444508871119205d44adc3ed07a10f363e98854800b294c1e78a63105e27e444589bd0956018c51780050006289c1e680911142228c43888751202256c161848b12bb1a7c3e486e0879b31041e683cf14c620bc4fe8883127e27e44458063145e2574436890b193a0cf42114c9d879e32a45314c59849a31645318c9d14be1cfc6548a6a995711e42eb4ca98f7e3192653c9f9194b286c50c4c9d8d2e32721e7c02d004e0f3c525882f140222144b38ca398e212fa62cc02d0052009c39683cf14be292c64e882f103e27ec5008881110a25fc4b3859d097e293c23c8c590ba532863708c9f986e27e264ec02d0056326e3608c99982e20ba64bc9fd192b27fc4f04c9189021b8262bc6970d81257603180610006000446388ff02ee25741614c4b92ce30c64f28a0092bb1f2c34f89bd13d61b8423c84811496316c6188a4e86d709340e1810706d625741458c4b0222290c6488a6f192a14cc1268c51147e0184517802b005200045138c5702ea232443888a101220c5442a8a1911162464639c3fd06e9315e6288a3f18e60d3c62b4c9598a228fc6438a4707ce31cc649c91b110224f42114c9194860a2c37e824d0e1e1c945318a4b0dee1bd424b87b5190e291c42a8a19111624ec626c3ed084523b64fb88ec989725741b5824d0386041c0308001144e294c6258a6f189a290c08e8c51116a28fc43888c902ea31de1a78c8d18af2464445893107ce0f42626c24d189629bc12b8c4d14c5312e3878c7714c525761b5824d0386041c0308a2f0056009c0008a2712ba04445218c4b14de315c14e88f311ea222c4408a19123631cc5238175190e232429988711142024418a885498e731446468a3e98af0934521830d18a228fc0308a2f0002289c6398091114221c44648c5702e9323e1e88c89911624c2639c533190e31cc5234c87990a0ea2625c02b004e321c4ae81110386018451780030002289c1868c4b148e05d44648871114223ac418809104c227e4445898918ea)) (q (ReplayFast.packedGroup 6 0x1c743698a609acb012c0a64d6396ee1c745914d619ac22dcc38e8b1e9ac31c0c3828b129abf125c3794d5d8bbe174a6adc0f90c9616d26a1c2650749350650f8d319a2e20a24b3c9e512cd34be3ef86f29a0f1dec3674d018d0e059a67fc46b0b69338e533878514bd338665789fa99b311e466ac24d0df1334e12686f4998f11ac2d8487190e21b8265cc24d074932a64238c19994a282a517c5eb107526de50788f493130cec211497f8056009c12b8711053124c663d85bc924727fc4c648f994362622459c33b0539228661b89b09117298c62b8a5e90eb08fc39f86d0800b120c3704003800629bc43a882d13f6220450689f911162864498800510ae215432d8a57108220f45238a6707da21243b083d4910f00ac014834d198d221611f873f0f3e1b4243ac00314de2284529810700ca28bc0168029004e0004513882d13f227ec5008a03111622044428887143225fc4b388c3029a06fc08e8a5b116622dc436887512ee228c4918a6319aa293c69785e10d06292c2eb8479097626cc47c8568936714e469849a3940e268a47cc02d004e11e424c89b314952286001810d020e29bc529802d005220b44fc89fb111622044928a1912fe296c45085d9149e167462e882311f126ce38f84be91f328bc513885510ae0e3c2a38667062a22a64d5887f812221fc45448a194de20b44fd888112fe27e44458a1914a6296c6978cd5149d0a961f983d28007000c0888107148600ac0138a5b10be29ac1528cff147e31441d788a1049a17bc5278d011a060f94210897f13060e04440888511ea26dc1498d071475228642f8a6b005a00ac0138c51075e20ec12686fd19c628ec14c8c1911ea298c44087291366350a152c029004e053445e88bf11822204441888512fe24fc47c88a1147e350415248a187fa2282152c02b004e31441d7824d1076109437e83e505320e041528a3a990f208c2ce4c4f88721292477c7d310a5000e5298cb914a6041c0018a4f14b634bc4be888b1432334a43cc3af1075000e5298107146228a40148027000600045138c2f0ba6195c23c85571ab6292c6ae814d037e296c42f86810ce229ac2d580a508720c2425286d91952290c08e8ce1189e22e451d8c8710f2291c477826119b132a6016802710ae28644458961097e1bf43918a3b04d632a26aecc6b1175356e32b802d0056126453188571432222c4d88a5b10be1a0453585ab08d6297c34b878f0d8535663d4807c9aaf281414c88fd911223f26aac79f1039313e5188a2904ea313a47bc9ff11ed354e42b8d51994a26c2627cc4f0149353e62a884a9a9b1dec4244c57805a00ac62b4d4b88d61b3a62acbd7123921c662a89c480c32f5c4c040058386001403088709a931efc6a3c6970dc1351634b86e49a87297c3c786c49a8317bc6818a4e9a7f1a5c3df86ff0dc501860148027029a22ec45f888b1106286449f80609a7b09b437a4061885201845178001144e215c42a86630cb60c3c6854d3b9a5623d269bc4990de523261368ca2914300ac0148027029a0dd448d88bc90e301840e18001144e22841c5811d116a21c44648175000a34da69cc325014934de0148027029a22fc441893f07da109269ac65f0f9e2172699c91b127934c629d88529237283c48d4d2f98ba295c696c6690ba134ae50789b29a532fa44794d27940634964d688c29a472f4c3df8c62914322845294d218f7e215268fc4990ba934763e486e89a37119c2d54d19924a286c49d4d17910627f268ac90b118f281c4634d1393fa27fc49f4d118e9a32b2450ca43000a00a401388a10299343e0ee841c9a1b215c2a388549143230c4438a03117a22044bf88bb1116286449288a1020e00b40148857071e20b432b882314de16746178a4e9143070c45f8883127e22ec4458a1900c228bc0008a27084a10a41f6830d148e05d44648871107e228453380910f9e2152685c09102ee2284684ca091191341e015826d047e298c52f8cfb8f1e1bfc6194cf598da20b2642c7c510a512ce4fc83cf8cb631aa002ccfb079e044452180050386041c67a8a6f14b601940308a2f0002217c5358cff147e31441d78d0107da10845238175190a210441f88c70a66295c533886d0b0a196c3dc877f12ee215c50c8a1f1116220c4ee898d0ffa20042de84b30acd33fe015802907fa0dd448c891b19fe2472680c85f14d600ac0138d011a06293c2f7883b0dfa338c51d82990676341647c8423110a2502671c6fd04da1d0c3a68a6314be292c67184830d2e28844e186e49a0700b40148cf89a0325f44bf898119ff222c4408883143224f4508885508461fd44244cfd88da01f267dc3cf020e044452181c300ca0184517802d005600a45138cf514de33dc51f83fd06ea246448d891d1242222c4408883110e286449e8a11130a215442b8423109616e4331865b061e1674048863d113e281c4ce4cf98afa167267bc3af074533d61e781c300ca01840168029000220b44fc89fb1116220450c897f141a215c2dc865b0b3a295c0bb88c710da21044ce8a470c7a33ce1f6884a99e3221447c4cef88c216aa676c49f0bad33ae4258ce993f633765078a0c98b7329448c43cf94a6316c53780050386041c0308001144e0f3c521811d116a21c44648cdd02e933962ee883a99c30ecc6734cdd99c228ec6728a6319b3) (ReplayFast.packedGroup 6 0x27fc4b24e9f8bb62f8274ec82d0c5a27ec5078a0d118633cc74c4e9b8d3e1f247044e9990822b1a74bca111d2b380c1c8492f928a24ba749c9c30dc13a4631f8ada9d1f007c24f81330bad3a263c788469d0320f45734e7388a21682737c9ff1cb3287c42a4e339ce62b8a461c06d00e2230c3294df584460dc24fec5bd0dc226364e1898e918701b4038865111862b5c31689fd1bea26345774df595be217c6fa8aeb15a61c5437f8e32931b27f437e80b71cde2b5c4618adf016218b438c8e3f0e022b2c5758ae309c211e424c8ad30cb6161450c8847131a284250cc0b7016a1dec3c2881d0fb22b9a4fec06d00e2194456b88c315be18b450c8ad31bea27f45774df595be217c575878f0cb6320e7438846943337d4737806d00e219444618adf146a29dc3168c8315de217c6178aeb0b9e1e3c23c88471422282c50689ff1436283c4e08a19127a35245718e11093e39642388ac70b620fb406688550846008c3da833b15761cdc73ec2670de939ce3df86e09cb320fc5738d958f722152641c8c315be18b44fec82b13f6283c506884719e61e1474049299cba33ca461ce6f00da01c432886531cfa37d4316892915de27f45718c831186365455f48c38c5a37d44614c838dfa1c3473948c393fa2b8c5778a77012e173c2e8810710c6230c252873d1905230e21c84910b622b2c06a80fb0e1a2adc41589fb1406283c4d68a0d1186211c0a4877b0096396436749fd95de173c2e884991596367455f89fd0e4e218a4fec10715de02dc05a88631d122aec392882b13f627f450789ff141a287c746c8470ef639e440e4e89816a02c411f86d1056e0ac43bd83ab049a211c5618a111c060e52494c85f125230ba73cc7b510a924a65758e89158e24a47298e789253041c57589291416286c50c8aeb15863a346908ae29d1b025404b8729107620fc1ce87eb0de924a65058a1b143228444ff8929072a215412687b50f7e2b8c745c7290de93a260838cf31422282c4ff8a1b1252286442a87b50f7e2b8c39486f5107609341ce8395158539f656b8ad30cb639f4743cc6b14153a1641f8ac69cfb01b403886511cfa2bbc42f8aeb0c5a3a0e6798e531d0339e45634e7d997e39f273fc9ff13fa20b273ecad715a639ee32d88569cf320fc573498d93fe26342de4e778e82320a73ace6915c539ce5658c83816e02c464149e393ca278a738c82919c21662737c68b15b539b611f872d0da532c64fd8830930b2614658836e9cd71df47324e698f7e120c63e4e67822237ac6fb83909ccb1a6435f4e6390420e3a451c8a30121398624185c09cbf394c72ecce91051396e39386ce9cb31cfc55d4e579c0a0e4272ac09314ee03ec07a81329ca71dfc4234e51927a1092727cc1f0ed5393623286cf0dd610fa725c0b301620eec2fb8e309c9316146f54d4f9a9e0db24dbc9b71419391e3bd86d09c8b18b44254e4387e6212a720c3e5109538fe5e7878f1b2d36fe34b8dbe9c7b30dc5054e3b942e023c1b64e398ff638de50c8e3594362772719cae31c222b2a718c0fb02d138be60c884a9c5b30644294d959b2a20aa715cd97105535066a088529c5302cc05881291c4f0ed40b34e258f6e388e34f86e09c430d341b64e1f878a0e126aec1291ab938761e080fb0789386e22085b09c33088c6194e178f6a214a441c9c11106287c4294e1585061ff2709c77b0d79384605b80b11c1f126439a85e709c138362f3883a9c17038c1b84e0984ae1b8a666c257104a1b8c66689ec9c0f215c1c78e05943e380e4ff89289c03287c6ffc9ff138137f6111836d188230d26fdc0e31b0a20ba6fcc0d50b3d37de4c889ad12592ff62de8bfd0b3137d63408ada9be70cec14d4df191f227e26f7c725105d37b63678ade9bd704442df4de986761ff26f3c7b5103937962be85989bc702d40588de1876635e26efc7b910a5377638c8c991869376e2be859a9bb31c4c6ebc831182e1afa6eac2730df5374e13986f69ba328944a1c425111322244a14bd797ae26d26e7c3af0701373638088289b971c6c4144dc981f60e1a3c3c7871b8f113c35e4dc5888a11ec25f4dc38b0e21aa6e0c785109136fe12b86e49b7b16042c18bf09b771a643c384530d7924964928a1b117536e606a83849b6f29cc51880a701b603845f84c95992a22fa6dac7b50de536ce34c877d0e261af26d8c5c109620522437ca0910dd2fe65fc80909b5f0bac6d6c2e5084536ae23c85c09b5304442e04da7869a0e426d2c7c910a9368e3e486e299f3038c67c4da187ce10926cfc24d0dc5224e449806a9b3b0ff46cdc84b1b3333a44164d9797b227f26cac9fb110322045068d829b2715f46c8c0e30b35363e38c8d8d88a21af26c5c71908a2326435e4d89910228345f1486d996e1af2435c86d10d5361e24185bc9b0b280c65e859a9b070ff44254d8181c60dba6bfc4510d7a32d42cc4d7d81221f5c45389a913b135ee62086be92db281c4b6440d8876148423a440b881a01dc2054d7984da0ad2294c5290a4e1b3a6bbc7e104e21bd2697c4a11a5d35d60bf862a9ae714ac2374d71893e35bc37985d70fc21f7c09880a49adf008424f86f30dee1f8413b4d6d9ad62dbc2f18b6a9ad7179c2fc8b8c9ad314ac23a4d639ac635a4589871716e135a639187151639358e6b18bb29acf1bf40198035149a))) (q (q (ReplayFast.packedGroup 6 0x1060208022806f00dc01149399452008a04ec09d0045010e021802280d724e4035400f9272003a46dc93911b5239e49c88e6812326a4048487b935221ea4b7c9a912e51aa64eb86a89133275c44c487d93ae21f243bc9d710ed229e4fb88a690e727dc43948e393ee238a45bc9f7116d22be4fb88ae912327dc448494d941227424a5ca0912dd2406504890091c3282447048ab940e22aa47fca0711fd23a650388e8922327fc48848d393fe234a065c9ff0195252650789ec928f283c4cb4933941e24ca484ca1b1211233e50d88ce928b286c4ca41c9928a07220d1c945034524de4a28936918b251446248d1935a234244ec9ad1139245e4d6899a922b26b44c8443793ca10da178c9e505e108364f2820c904b27d4412491393e62092488c9ef104924264f5882491bb27c441246a9935e1aa221bc94b086d234e4a4843691a3253421b48cf928e10da1afc91506bd22ae488835e914f244c1af48a5922e0d7a178c90905e1083646e820c8393234c0e441a391a2068a44ec8cf0345032e45580ca8123229c0484899914a0242035c89d00d5225e44b806a90fb2264035400f90fa003a43dc87b001d21de43b800e90e721cc0074f5f88d61b4a6fec71d1bf9228634b88a09aff1c0c6bf4d71803635c26b7c01b1add2f7e01e8bde9dbf011c76f4e8f80363a3a76ac6971da9347634f8d1c9dbb011c76e4eeb8e563baa70cc7051c31046e01d811a867b02b419e41e78156079a074c02901d108ae015822a844f00ac113422d805608b2114c02b0451047601d811c823300ec08c425f807a097a12ec03d04b9098601e8260891700fc245448f807e123a246c03f0919115e016845688ab00b422a4567815e159a027c027009d0136013804c8ad302bc2b44051804e0142073c02901cd3d763a08e0c9eab02d47aa4e298bd638a26aac7271aa9313e0238c4e9ae700d46b94de38e6e378a6b4c0351ad112a602384a88947011c25144a7808e129a252c047094911ce01a847280b3010402c4577816e15da2bdc0b70af515e605b857881ff00c407f410180620402081c03102050d1605a8344869302d41a4434b816a0d2a0f8c0b303e107d605981f480ab010402a41f7816607da02bc04100ad30ae16e8c2a983b011c60e4133808604ca09ac043026904e60218138826f010c09b427d808a09f213bc04504ed04ee021813a88df00d42374105806204121a3c0b5068d092e019824a83e702cc0f9427b808a09ea13fc04504fd09e6022827888eb00d423a4471806a11c223bc03508ed09260198248848b00cc12242478066091a121c03304853c4e0188f129d7f148475f440d806a10327adc74310753d661ca8391049a208c7abcdab0df13d5617983469ea71e943684f5180f610427a7c4a10df53d3671b88549e971bdc1268f49871e3d1e70288549e8b10e437b49cf93ca273a151c2a309b93d0e6cc8dc09e83014c0b44c71849a31c279fc36d123b27fc48e4f3d8cb62df24e5ca0f13953cee23486d69e7320b450689fa9e6f16145bd47a38f421e8c03e4f35833e212a44fc89f01213cce17c82d29c47120c71144598982130c21784589e6310144254f2f862a0e3a796c0df080a0dba795c19f06dd226e03589a911353ca632d8f278b0a16f2792c77b0da93c8e3bf88489bef0d3408883931bee170a790ccdd13153c7e23c85ce9e3b377c60c8e5290df21bc007495393ee254a78dc30d071d3c6606a836e9e2f208c6f549519412254278ac77d17093c4e06781a702053c4623c86f29e1f38dc3fe4f0d82222bea785cc7b1bd53c2602984e29e0f30644244a0d941e28344244f0584b21a8c3714f038a4a1ec2780c7c910a52f9e5f380909dff0f944244e358f1e21224dece3513793bf62c28b7c9df71ff44248ef999ba277a77bc4690d9d35663bd88048f5f1eac6ac47ad8f5a01ec3d74957940e255a77ac6bf0d8a1a6c22a4ef384da0e824e0c9ff13821b8a778c7171bd13bbe1aa83d29ddb09cc1d44eeb892e1bda20cc1d903ba30ba20bc419013e105a774c66510ad38e671c88549dcf2084772ce9110a93b8e3738e6f9cde2702770c1491636012c5b74edf8946152c2ac881c9dbb105460e4edb87c620fc19182d29db330541b64ed783ba106a76ac7011056327c3724ed3870a0e040d981009da30fb45b14c27984e00d43694d7f8d2e35fa767c355071d27b64f6882498231a7c6084ecd84661b42607c257181e1b8269cc0451a713b2e01880350b613b262bf8c029d8f0d3c1a68b3e9d8b17742d74ec184463b0470c4ec38d2e1a645db489f940e227a760cc4106d93afe21d850091431b8445086bc9d7b00c401a85b29d7736644234eb98122046445289d711713ade1a7836c9d6b166465a86c0981f303c1c74eb3869a3012758c785108d3abe19d880497b31af44dacbd913693ab637f86bc9aab02dc05a87d91aa939de2f98e7698bf317c41e88c2930327fc4c085989d531e3c7544eab93fe2602754c4511d3b16645ec898098bf317c42f8ada98bf2b9c575877f0c5a211c5058a1b0f72317a749c9ff136922fe4ff88be9d233a4c5104e8391863a4474e8aef118601b4038862d0caa217c5758ea910aa28745078a0d1d053aa65758ea78f723a02752c34d1d2e360a751c841081d3a861fe80e31b0628444ff8981123a0dbc411859a92cb) (ReplayFast.packedGroup 6 0x2844505891d191232941b783d310aa215c6868193017a412c0e28d0a9cff34240bb4cc5869e0fcc72188490a3a323c3548195033e0f4c4cfc36f123a24d2064cad914b60d3c1f980c9133e282c6448ca507a6071442b499f869e0fcc72188490a3a323c73f86a9126a06541e946a98c7a21f44cf40c99b320fcc6248ad914b60d3c72188491cfe24d4064819f07af33141b740c98a3a0d3c1f9863d133a26844cf88c700d60fbc171878d1232023c1eb8a0502ee20ac004800b01921c3c3548908a0d300644cd5067803227aa443c887148541964168ab0991f0d3c647506397ae2122830c7c91775417e06a8ec4a0bb17742fb8afca0b71d9416150598052009c0018148a0af11ac36b505588d616aa829ceb707de414610c8bf0a09f11942d5504d869e0fbc1b7887d017a23340bb504b869e0fcc3e387d506262eac5d383d10e5e24d449b891d142e3adc5418849042e391c5d2504981ba0dca821c34f07e6226444f88cd2086390c42486390c76224c647c3ef05c6323c48c5043869e2844505891d1912410c1e950478ece0b0a822c5eb1f99410e1a78ff706de03740bb50418b0603742cd503f93862372623c663188d40f62a285bca077198c49888eea053227c8148bdaa073114c5fc50378d322ce281acb3b0f7e2cda819cb390f722cea818c0e1029940be22884bea05b1cc469b502b81c2036c814c893088e21ba813c69d0d3621ba812cba720471f245d4502187ce0d3c48c8921123632246528cbd127a0f4c1e8885510ae109421181c50626151c0c88335113e2f6c43f88d5112634244d581e702ee199c07185891bb614642ce501f97561ee45d4501d8b02160c437501b9f4e127c613501984260b42664c927143a0e4442b81071991405e07280dd1126225c435889104a2013c14c5015a02209cc2eb86731fe5404e2f484990ba5404613984a11fe5403e05480ad05394036228871d0b32207c61a500b861e0c5414a44478b02111c2cc50099a2e24d27cdc3911e5e3e6c08d50079ffe0b0a714cac3156e38a4569500588a21b1261fc177187e0b0a801cbb30f722ec2800c69917253ffe2c08ffd8d4a24427fdc57d0b7d3fe62be89109fef0d3c1f88ff581ca0dba7f9c01b002e01127f8c04b05353efe36986cf041e3efa7f7c79f1fd13fb63d386d49fd7012c2614fe98e4e1b42624c2230e36312475b4fe784461b126c2cd8510593f963e888549fc718bc7c94fe18fb21bca7efcba70f7e2eaa1f7c34f07dd16561b8881f0b2a1b027eecc4106e13f6e2c0858310d53f6632b8107185d3f5e7e589491fab16344394fd395c22a945fc4fd18e4a2dc27e7c5df1f9b04a42e84fcb8d4a3f262c589489f8f09541288bdc9f8b0f9c1b74fc38f9235027e0c6d30d9e3efe18182428aef14a42bb4fbd82520e8a1f7c3ef1f77087c1b64261853a0a6c0fd82609f7325b44494fb78882085c3694fb584ee00841078c269f6722245124fb18e761b427d7c8af11953eb634f87c91f57252450e88529f5315642514fa78e521bca7d2c465087d0bc611083e9066a0aec1784fa382e62fc245ac86f116a04627d0c51d11252b5e56b801b002e00644ca4f9f8676283a7cec34f12910bc63c482f09f3722dc4514f99849a0a6a7cbc8571f2b252450e4f9388a616627c8c69712913e3e5418f8d98b6215a7c5cd0917b53e265cc8f878cb62e327c2c5b10872174a7c1c54d0aae13827c0cb4f0f0a2d2a7bfc04b05393df63d7807d08da1b527bdc323064e08527bcc2710df53dde39886f29eeb155c2a9843e9ee7011c02185d29b471a7c6d14f7196a2377c5a74f6f8f6e1da27b6cec31ed71e1435e4f698d321af2760cec1177a1e145d94f6796c22d341aa83d09ecb19dc2ad867b013e076c3f686eb0ba53d8e04f867c8cf300cc01883848cef19e405086769ec3076c09a4c1b98362ea27aac7170e422ed202cc0b100b13b063bf878f176135265a58a83164d2ace57f8111168d2a8e5518b5c955f2aac32885aa955716c40da85aa954f04bc1d14aa390920fcc5994a77803a29da54fce43108e1e3c59a4a9b87e61e3c5418a9798aa2122549c07903112a3e02380450df5286e1088a1a95171c844154a8795e60ed45934a83844630ea53fc6ff163d29ee5a583b5160529de07a8a75870a0e0c180824494b317cc51ac735107528b62f98a298e8220ea50dc2f50485283e1aa8257071e282668c8422940f088461949ff8e0a3b024fbc6ff1a91008e536802293e729544f949f194a227c24f7ca4513dd27b652e89ec93d729c44f549e594d227924ebca4d13ad274652089d0935f28e44d749ad94ca26b24d4ca611351266e51e899a932f29244cb499594b22652052ca350149264651a899092e728cc4b94041805e010201bca2b006d24e6012893893eb0c5c7aa4059805e016202ac02f00a9015e0178056809f02a4027404d81520132028c0a900a1013e01c804e809b00e4026405180720142052ca2d0149006e00d80a4803300640524017802e0292011caaf004527ce54b802293e32a4c01149ef950e008a4f6ca9f004527ae559802293cb2aac01149d7951e008a4e8ca83004526be53d8022935b2a9c01149a99546008a4cdca7f0045265e5458022932b2a6c011499194ee008a4b9ca750045026e04d8022813302640114047808e008a022c0450045)) (q (ReplayFast.packedGroup 6 0x196c5c7511d8afe186a49bc0cd01fd082e1f78b2314fa2ae41f9834f0416447449b8856a23b0fcc50e8cdd1c862124318877f163220f45904cc58cb62c5a1ebc0e307ad305660a836e841729f451d8ab907e60d3c1058cc5143a24de87b88551a1a1ee459089371422282c48e8c8907a20f4c0e28091120e30ec88dc1fd05be0b0a49bca7d14762ae449b911a841728ec55c83f3069e082c42b511b907a2c62105ca1f143a247466e89331c86212486c83d107a61e543c7819511361aa447286111222082c114836ca1c71f1463ec47f18f9414e3898b1ca09308041144fd78e3e20a24cfc57d0b7e37c441643efa1a6218c7eb899f07dd410e6308a0aa00f41245ed4cc587e60d3c66e89331c86212486c893707a61e5454dc1950d51267e54d8cc5133e401c821893b214d410e721863b21b218e444d890707e621243bf8631069e3224652904307a243dc00382c2933f401c54d899ea00f0d3c645891b1c8f24f48534a9b95360fcc56e8ffd15c21ca4853893f127a247466e8c3b1092085c7234ffd8e161efc7a690f8933f267c662d0e3142d267e1f98e43198a196c49b8a91133e2a52647c0e302910fbe7eb8aad14d62ba464785ef07de2e1a647cae914d62ab47fe83ef87e60d3c6478a11141624746448ca518760dbc1f783d107a62154686821901ba071418988a3012221cc4839006991f0fcc1a78e43109218e431d8c8f11362fdc4e990530f3a2a0c48c8c89194a0f441e988551a1a07141898bdaa0a70d3c88a891d1ffe0dbc06e9052a22b24d450f91149ffb2e1c5748a6b155a0fcc1a7911b1422282c48e8c89194a30ec1b783ef07a20f4c42a8d0d0432035405e81c50626228c0488873220a241c5d082c30c2a3ff288dcb8715d229ac1f98e43198a196c4cf8b94a1cf23144c94fd7a1ce3f5a88cc78f10093f5e1f9834f155a29ac5748857143e287466e89331c86212483c83d107a6065428e889b13a6225c48e83f3069e2a0c61d836f0f3a086405e876510e63f5c7ff86a8926f198432f83f3069e390c86c860d0c6a18dc1e98bf7126e2f6c51290f6a0870fcc1a78c89194a0f4c87b8d0d038a410a88bc78f0ff544561e8876110a9444e50589450c31444649b8a16897b319c25e510f814204d2886c59d221732f448951098992441e21c8470a20b18fc2d751038e2e39aa454c8a90ccd39ae1118e6aa20332cc2ce50ff8ce219bc7f950fd9aa2377a46ecc0711b943ee01c803d1542088c14c50f9815e02b440150f78f8e215287ad00f04462b72879c44d097143c601f803b0b8143be34f8948a1db159c035897a97e72fcc44950eb8d321df435e50e991322f6c4d386670afe2fdc226862f0b31439e85390e59f66215a871c889214d43865418b9aa1bf17b431f905497c317845f050dd89061b8440f85bca1b71cbc41d50d987ea435e3cb88489c2b34fc3c78e151865435618783150535434e0648b32a1a31ca436850cf84ae3b3a866c6a304a21b8a865c5ab1deb10ec290847092a325445fb82211de942fe3958d4aa1271cec433506d85860f427afc7411ebd412e24184b89123224444b4ff78afe16627d8c47b217d3e3e2ef85ae81930d3c4328a9d14b62b6458d83f310ce03245bf8f8f10ae343442a904b21963ec45088a0b142e247464488891fee0f4c21281c5209b424c0f34fb194b62b641f98a9d1c862124318877b20422a0c61d8ba5042e3ec27c7c3f3069e287c50e8a25123a337449988891fee390c1e984250c6218e40de904c81930fcc1a7858f1f1e195c06486071f1217742e7899f08f2390c5088a17123a25944448a8306de30ec2118ba501aa0a3c14685b1088211ac25f8b6e9f1f163c1f98ad914b60d3c42b8f8f143e28745d2891d19ba0dbc61d83ef198a035410b82190c0e41b2865c3f3069e360448c808f1912285c1e98e43038a18c4821505b8416416a4cfc34f0c5a183476283d301aa267a864c91d06dd41261119049204d431e2ff8a28a18b337449350c38da21b543a0846e98ab315472150c198aa0dba748c7d309023a4447750bf8b0e16f285bc7970f1e42dc5fb50bd99ba332285dc3370f2e1ff285cc6fd1075428e6178ec5019a428a85bca5f0e52298a85ac5dd21671ca441d50b18f362fda857c57d0b7942ae02590aaa15b1cd469b4a358bfe28d2713c1290bd6389a855cfeb0982110c24750a98bce2f82853c3e7131142962f99054a147177476285ab211a03fc21c862b00f220f4850c5510a01427e3cf86cea13b23fc161509b977e1a645da4df581aa37d284cc5650f021fea84bc04b097d42560eb80d2a127226446c509184ea1bea847c26f074142360d380cf01fd422e499893ca113246c66450878e1e095c4158beb1d9d0fc61a783f0a10b1cac69b50838d3a1a6c28e8bf09e57038c6c243f187e23caa840c51d17ed41fe4448428a0fb11e42604fc5905a038c4fd891b1f8941ee50089c30dcd41e61fa884905c60f4283bc9b30a8a1302503c79b140d41d61aa8390a0e70f441ea835d02ed41c61aa8cc8a0df2afc00b801b00322742836cb9915b2296c54e834f07e60f245518e430ef614743168637112e3b147c48b8d10ae161450f8a1d122224cc1e986d102e61ca443986a1174d41ae37e86d08387070c06081769a171a5c38286c081932b6452d8a9d069e0fcc0648bad198a) (ReplayFast.packedGroup 6 0x3eee1fc8fba9b5b0fe46d6836ca16f09ac37c492192422972803c5df0b6125362a186e09103220449e49218022004c00a83fd124228e44a689f30bca29141a68a33145600c401790070722041c0b081e1084a24fc49d891d194a0dbc42a8d0d23ea02ec7cd500787fa28cc5158025124e380c66e891b127e287c5f18d8306da4884212885710aa3434176851d03360c3c0e08bf893b323b412f494da44600540098011124228e48e085b70bfa485c1de899b243229442be8a45069a48a442a8d0d1dd225344ec838e929b28cc5158bdb129a0ff401289271c06337448d8949127e2f8c425836d0eba401c91087f505da18e43ce49d9802a004c0088921147216dc90b83bd1336291412b8a65049e09345198a2b24523434774809113b22f6c42a87b507fa0d34018802f004a0e4490d811502c221bc0f08425127e24f448e8fff19ba3fd43eb8be30dea1e5485b522987fa0d3450f8a25244f2474701888906da0e3c1419220a44b18c432d8e871b05488e00a80130022248451c91c10b6e17f490b83bd133629141a6832f04a60e3c701893f24430ff42115051843e41427fac3fb1fe9487e4168d1308494876331847f0b7947060088013002a291490c8a5113d620b44fd8cdd123627e46528be9195e281444491cd069a0e4408b8a45069a28cc515802507fa21545f18d8306da343479786392381486e522834d020e0e42841ca33145600946f286c521061b0290cc921147217c47655217806200bc008816502d248560e6813aa4271cdc41d52118c5a3af22d6c035006217642d6520f889621ca906ca331456482e42b8d0d115142262bf8d84924300440098015148a0d3449089eb21122944904c3fd07ad422652e80150026004401a8031211226548efc63f0b6542268448015002600444908cf513d5422652e80150026004432d89f30bb23b2a490c92114b936c62ee8eca924329148448a5502220d341fe91df0bde17e45288a4d01c615f48af836f1232248447c8d251b61477e522908914aa04448ef862d1d49477e1fe8a4521122954088834d006a00c42da8a5101c6477a844c5e31d9629440718a45069a0ff4844836ea40f0d34902c0e324070dbc48e8a111b05456e12b915aa403095c2418df6a203088c38e9100a3ff1ee461251fd84ee1bea8fdc7cf113d47e601a80330dfa1b4a8fbc94f111a013c0718454a3eb0e448f9c1c710ad47c628c8846a3df02f40ba51ed8806435a8f5c10d072147a641691e79be217028f2c035005e15d42f084e2a3c700d4019873f0dad244e4898825129232f404789fb0b3a0dc435c882ea3c318e442351df8722477666d836e86230c4444f51db886213c28ecc92f072544e62bf9138a3af01440a4513981c644e28eac82b121227e28e9c3e51e7133363db869f199947463e2866310b5066621481990845473e28985151bc947368e584250336065c6ed51cb834206746ed51c986663cbc3fe50e38cc6438a8e3c3ed109147161f98f38a3873974424517f806a00cc8bf51c185da2fe28dfcf2f10a946e666e91b9108d46f62cb8370a3771f6481651b9995e25243578598a36f20b44f551b584a62f6a8d9c49914c946c638d82231bad46be0f0815ea35b1bcc8d5c6f70fc209da8d4c69b0d3a21aa8d3c075005e00cc8d2c2b3056e0c641a351a3895a1b82880c451186a0dc440f9100930b26142d051a18dfa0054009801110be008c70a878f17c629945088737233f45444cd519d87fa466e19d91998f7e3bea8cbc81f0b3946561fe836ea327439c0a4519190661a5254bca9706dd463e5088848a31b17bc765518b890638923fbc7f7053946260b48165039a07ca8c3c78f004546163a6883aa30703948c0c45308962fc28bfc77b0f1e1b54530517d9212282a8bdc69f13f945e62ec85ae9ccb089473251778f4e1e9403e517584ae1a841c9811510e545ce1dd917181f60e0a8b7c3e5070d45b62e0898d0dc945ae12b8111090636a48b4c993125e0e528b3c74709c54596243848917b9458e1c89161925e20928afc57d01c626142ce515d8aea1382254c4390951456e4df86e293ff0d341fe89fea2b31fec64b882aa2af0c4410182c0a2ab08fc368515386761c84401515187fa088c8a34e97869a3a5c5f145398e2e1e3c19d8a1d144233744f185391009453e38b86990f721af48a6cef11a56277a4a8c56712a225e28a5c40103ca10aa29cc78f10920ffc20083ed108e452428a808d0a6a14dc29d85390d52224c7788585118e27844ef8923128e187c0ba80c10b894526424884708020ffc28a90eca28f3a4c48e86bf228b20841b648dd91ba1af24f6cadb0032005c4f651438d3a0d444884bef843a2fba8a0c403227f1e6c424513d8d3a0d444a44e158f7e385442a513b875e0e8270ac7bf0dfe1a5c3c78a1f143a28847498dff19ba278c61986bd18ae34fc70a8847109243e417581fb0a32068444d88e517c6089a89cc3f30c6232ce1b78cb30b3544de0e9813288f7161c23d85c0a26b09b41d982b281b303641a9836ea2670ff448e8e9306ea0db406f80d910420d4435f86c10f321e6c2228bf099fb16bc2d881b719f92fd634f8bf4a263006400d8042a25f197c477512d8fb21bd2895c031006a16d2894c75d0f39449e2e98557189d44962368e5aa24702bc05484c31591448632f8852a23f)))) (q (q (q (ReplayFast.packedGroup 6 0x32bc48d88f923ee293438c8bf3147a0acc13689ad0906412a8fbd21114a200540098011233e27ac41689f911f215f4223892123ee11e42e0904b020e29941d183a504ea125c20a80a4a3ef00d401784dd234315d452e504b9c3e298449085c11daa32e60838cb8a02f387c530855f0aea2934228904a9f7700c4019807500e60e142084751936615a2223c0310066493400a80130022467c4f586fd106228044b38cf113f6246c6578d2b1c3e29849088a51145600943a88a6d1f7628f43a58733149a26b422886970d7a30d4176821d201a037407180e5202e145c28e8447098621ac446804ca02f28cc515802517ee224c447886b009a11f425f500d923632bc5198a2b004a16742d088231fb614747fa88929f771bf470f8a61146628ac00a8013004a00441118bf313ae1cc44d68e191a16114c2258d3f06a60d4443588731cd60dd41fc83fb112d39ae70f8a610896114c1118a331456009407191f7202e0ba414e4d3f9c3e29841118a33145600941b88fbb01c6405a5f9ce1f14c2088c5198a2b004a114461a900d1fce207c410869d0d3614742ce8ff51f762fca3a8c015002600448cf89eb0dfa20c44fc88f9140233c44fd891b1a56387c530921114a224843f78d3f13361d44111833b1cd62a0c14a89e5132e09341d08415082602943f192549a7f1fbc00a80130022467c4f586fd106228044e18921234226b492783a11c3e34fc530524f802a004400987ef234226b450089c31c3e298403a802f006649141568d3f849a34fa8d0c92100ea00bc019924ea33f29740098011002a19e44e88e1f14c2217c8d08023234e467c38b899aa33f387c53080150026004470a878f17ca29945089259233d48469088a5d0026004400a867913a2387c53085ef234220ea930c62d1b39484600a8013002227ac41689fb19ba004c00880150cf227449088d82a4bf196c2df525d9cf6265292dce1f14c21c0c34b892107460e840838129049a29542be848322d94966490802f006644d639b9134a35f2484018802f073e46bc213525592420e9437d810708f2128452a92538afa1702927c26d1de64914156524d870a2902923c1c110ad491618d8346a46b04a42f28d2ca46336645f1517f864a09e270fc0130022005470f8a71246a27449228023246245fc37e87430e52266c8ce89aca48b387c538803500661cec36952438f6e490619d83fd1df548d6490803100660ebc1c25231806a00cc369522f867647e621191e39092474e66e893ca05322244c44f2587560e1270fc0150022004c01880331c3e0f941c383fd13a1387e01a80331e4a3ce2522c20503f60db2186c30d084524860188015002600440198921148248d44f591d314da387c530838707ca291451e923723c5291600a8011002640a44d68921148200c40198e1f14c20e1c1f28a45246a27ac5198a2b004a47e44188a0113f228144e18be91112108c2128335065e095c1c78821072a1b9437181bf248a491c2a2819b0a3a2fe2814ce1f14c2474c536803500663e8639386d29c3f00540098011246a27ac8e98a6d148a2484520802f006620b44fc8a0517d222249208423065a490c4eb925914aa387c3a5924d056e09341db922e9c3f00540098011246a27ac918882d140a222492084252486275c92c8a5513f22fa492a8423249e0ba447c89fb195e266c70f832f14a2494c7d08a390bf629727d0c57d148a28cc51580250222078c6f583950b82150c127889f1f4240a292cd23124af178452e5255948a0054009801124620d641c88109022a28e42f489f2a4a700540098011246a27ac918882d140a22244fd8caf239a29742f089f2a4a30d642c18948a49f49049234e1fa46a48c44908a41006200cc2fa8e1ea49b00bc019874b0561490e9209243248f00540098011246a3ce44f55243802a004c008923513d61c64522882d140a22249208425084627e45f48a0112ce27ec6958921146628ac01282e9248e066c28e88971126238c9218395071e06fc410835906ae21cc22286c1044e0a3419784c3097e14dc44f52439466491c28e8025002a004c008923513d620b450288892482108c174842503362fdc4bc890d0e3228044b391d3061a490c19e8a5105121144925c4c3249312fc29b8568a48f4904922c0150026004491a8d9b13d5490e519802524862fdc486803100662484520838523a648d4918830d067a0a041e285f114b9490e91881e514ba17c451c5241924248fe5208031006645ba8e9c0150026004491a89eb124229040188033070e45fc8e9523da3a60e1a91dc0bb17e148e62218bf0a32f11448cb8d8ea46f1dec79c5235a46224845208031006620dc1c2523382223fea7acce0312463d62918ca5d0022004c00a8921148200c40198385070e0f949188023246645fc4245233924229045088a171a2e2224416842314e20cec1dc8a3ca4632484520803100660e1c1f292311096284468b882d246548c64908a41006200cc1c383e5246248ce42f8a70a46318b48958a510c7218ec5198a2b004a20b44fd89f9140a33746528889109221546868857084a108c18781c105d22fe2917c9af245b04441ca522ba2de212a911c44b0b31486e5198a2b004a1b94371854517b62fdc2298d0b0d7a086c28e901d0b314866318884aa42f15fc318859aa383120c12b87bf1dc5) (ReplayFast.packedGroup 6 0x54009801113361c140528921050a05044dd8c07011e28044188a71075e0ed44e889af1493088c92a42859c3e298438280a512420054009801111ea33c4500883114e20ebc1da89d1135e038c62041419c3e29845248a550b0a0054009801113361c1434b80a5124234fc4d781410446086c52083af13d637344fd8a0113f2280c5028caf138623e4692888918fe38641428ed5242e387c5308705146628ac01280db22ca0cbc14d814508510a1670f8a61043608845198a2b004a09541428bdb113e47dc070902b0c5e2fda0a0c0150022004c69f89af1c3e29845248a550b0a266c3828697014a24845198a2b004a342c61a844b13ae050453883af0bf2274480b80e30abe15d46208023131626fc4ef833b18fe386414a88031f8e1b7c08585c08283387c5308015002600444cd8d0b0896114c38286971a7e26bc5248a550b0a28cc51580251b9a27ec50089f9195e270c47c8c7f1c323af4371923f0282402c6ed8bdb0c662fda75eca4914aa387c5308dcd13f223e470c8585002a004c008899b0e0a1a5c50089c318fe28cc51580251f8e042c7dd4e19821e3862735c1710391050606d80e105320a540a090391c3319747fd4d3f9c3e298400a80130022266c3828697014a24841da83ad13d627446e691b1044627ec6858c35123638624a5ce1f14c20054009801113361c1434b80a5124239ac528894b076a0eb44f589d11b9a46c411189fb140234ac48d8c4119e2342c61a8d3e9297292452a857d1c3e29843038015002600444cd87050d2e029449089af1d7a0ebc4f58dcd13f628044fc8d2b195e33c44e188f918fe252c85886e32106043c08587d5235e086c14c8295028240e431d8ddaa107387c5308015002600444cd8705014a248475e83af13d637345008cf10c0e26bc858923f1492295434b89c30dc615f44fc88f918fe28144448a031a4a27ec6578d2b1ff6199484181e50faa486a91fc33504420a52841ca4914aa387c5308015002600444cd8705028e052c07080db085240e670f8a61146628ac0128335065e0a3481c9082a163252c5248a550afa387c5308015002600444cd87050d2e373450089c313f223e463f8a051112280c6928cf113f632bc695825504a246bc85881e3241b052c1448428a163095412891af0afa387c5308705146628ac0128bdb22ca036c2ce91f7028e114c14281e5216230ca8d7ca33145600948d7494b949229542be8e1f14c20054009801113361c1434b8dcd1402270c4fc88f918fe27ec6958a03146628ac01285c11daa1b84087810b04aa3f1c5ed844b11a2252c35e85110ebe13d28fbce1f14c215f42ce844b0e0a1a5c5198a2b004a05240a6810f021607947e3829905360884197921a9d7b00540088013135e292452a899b014a387c53089d1078e038c620896323ee275c2fc8ebca3ef1c14241902188a2425a75ec015002600444cd89d1135e038c62089df12c602941e38a4914aa387c53087051d7a008c19d90170abe1efc4015017806a00bc41a84e29d7b00d4017901722cd39ae31f8ebc9c33310469fc51b089639ac2238d3e9883387c53082231a56246c70c8d0b06ea0dc417783fb249d292662088411882181c49085b71c3e298400a80130022266c0528a49204229041d783ad13d626bc6e689f9140a3294444923f10aa10943ea81e3241940865248e1f14c21c14541891b13f620c45388db114a2181c5198a2b004a4082620cc41149247dc91fc3e7247d47de00a80130022266c4ca8c411492387c530869724ae47dc520525b9112108a8fbcc4123ed495e70f8a61002a004c0088a83069e312448c890914e215fc6d889f0a3ef01d403980310066103c1c341a383ca03840d151e5880218dc4254c418022005400980a5124200c401991e5188229041d7923d13d5310600a80130022266c70f8a6123ee310470c51e5802200540098e1f14c21e148f251f7802a004c008899b014a387c530892106c2088c8fb83b51b6226bc528925581c631ca927ce1f14c228cc012851b249b112c2238892a423198442b51f79c3e298400a8013002227ac34b89d1133646c470f8a61002a004c0088a830f0a265c8f2c83f13c946ce09883a8a35f043c0859164a34f101406f8374a33f198c47751539c2a008a825c6311ce13eee2c2925e97e7088c8808821186919e6196881c888f28ac012835306a221aa052c031006602945268bf324990dfe92b84de814b00540098011233e27ac223837f0046469c4cd8e1f14c21c4c4188a0113c6270c33c8479014a27dc8d989f28cf300d401784dd0abe454c3da87bf0de62992052d21114a215f400a80130022467c4f5837f0046387c5308713106228044e189f911f2248423c89f70b82299408384970746029433c437f86fe19e652480130022005433c89d107ce111c8cf89eb1c3e29840178033105a31245028a3d11120adc196842286ff111c0188015002600440198fbb06fe274482589f317e6275c8f28a5c814b248420a841301492fce2238015002600448cf89eb2422294470f8a61124200bc019871908a220c44fd8a051a5632bc48d888917e628f4159826d056e26b419686971b1e30d410e8225201a038c1b48a39235e496a825cfbb0026004400a803300620dfc4e88447233e27ac70f8a6124222944490802f0afa20b44fd89f91a56)) (q (ReplayFast.packedGroup 6 0x8fc1c352918e5a2f42947c33b08554a3646a81e6a5170e140668a60990f0f5c0718c86a5130ba4211528787520aac1d1528583c61092941ccdd19e54a063c286be993f327c416527f8c6a211a79ac91b19ba101479a8374a4fb15fc31889fb13f233744a38ca5108e18643af8852a4f718c47294bd98f1e2f6274ec77f1d3949e63188846a4ef474c2124d8d8e2a363293ac9df19ba394a939c45117b149c61aa903ea4df16147ca8e7aa4db03546c2526b8ef648c2934c357049e0e3a642cca5190921de43b835ea4cf128c379526588821b3a931c16902ce033409d4d078882341c423525f8ef6207292cce8319ea495e05b80b30cae1a5456d524f99861662926cbf724932f6c91fc7d510a9486e07d85aea3ef1b044108370a3af0fb459f4d7b8e3a088c6bd8a82a36f1df43b451af967e3a6c5b151a1a4b628928c6c3a522fe0e8a8bbc1b51ae644c600f8100a1170d54211908b07a142c61c28381036642c2895c3812203101c204807ca1ff0e141c086d10da606cc29690b1860a01f2841c737195940e6423884b0f2a0fdc449502b87720eec02a4917922e288a80bc329083e02843f54d8d8efa363280ac5dd0b55404629781b700f93f562c58fd4a01b18ac42081cb034a06227fac7df0cde15727f9c31910393df6749891d228a1b027b9c5d90b9d3b663998ed384d61bd26e3c7991b8d3b2e5618019002e006c4f74ebd9d3e32040ed81329c3f18fc8bc4db190aa3434923830f17b5359e016802b0d8934fe37a86f3092609cc0234cfda4a20d5c4394ce180d627543ce4cd38d62451265bc0f501fa062a4d7cab70032006c00b89ae98ff0d341c74c738f6e2ce262acb91219e2d62620c33917f1004600890fe985300448984bfb802245da5f9c01119f92fbe0089010951f00447f94a7180224052536c0111ef9026e008809a8133004404c40438022010a04ec01101390116008804494d300447b940478022011a532c011151d1ebe00887ae8f4700443d14a6180223b4a52ec011185129560088bfa80fb004403e4a518a5a11c2526c65b10a5290629084fe947b0bf41a34a3983520622515c7b50df527c617a82d093a300444e849eb869a3b6441549d18f6a1efc54789ac92430e0c1c383b9048921461fe8850923f114c2258bee8b5b15d439884dc899b17042a185be814b07040a340738442086c5f84033843a0d441b8402599c2167200ac0e31465004e62a8c3a8023387c5308921002a004c00880a5004a28e41da83ad076227ac4e8899b006629a434c8785236100ce00880150026387c5308921014a009451c83ad13a20ec44cd8223076a27ac38d883113f6246c61d883f132d00c632d8c6e804b00945208031006645bc039444792f201d602592491fd501ce00a801300220294490802514820ebc4f58e1f14c20eac4cd871b106227ec66e8dc113ca01d4039803100660e1c41f840e86ff1e6c017c3ff109100960088015002600944f8813d005d050632d8dde805f0d840a08a65014a00bc1bf8a1117c50dfe052814114ca0d8401780150026004468b91b71c3e298400a8013002249644cd91511ace17cc765402f9c3e29844908015002600443bd878f0f0a29b44f287d9005e00d63998d3c805f1f644908075002a0f1c6d8872f1fc21bd413a8345103a3b7c2668eca804b038c70f8a6106c204f40a08a65014a00d401780150026004401283f9123e246c4f18cf113f6111c4cd83c70b5a28cc52e89d70bf21cd4271855f0aea28ac011402581c6387c530837f044600944c3808f18e500960a08a6501c60dfc0528361027a0a041e385ad004a1672519c71d08a232dc5f945ad9c3e2984111801500260044411857d06e227cc48f85ad180e4404526402586fe02941b0813d05020f1c41b80e31c3e29841bf8223028229940528361027a0a041e380150022004c22889d70e6a00944ef88f5006a00bc271855f145646845364a2b9c3e2984111814114ca0cec38b8803052a20463da8cd28b5b1cd401a802f0932179c26f40259c3e29845198025195e246c1b8837510460fec2ce845324990dfe0a08a65014a248400a8013002228f41d989eb088e27ec5018d2506fd111e00a80130022248405283b3236d0dfe51e80e31c3e298401a802f002a004c0088caf1236111c1b88ff5043a16b422984510896275c515873913e612641bf45ad995e34ac490826d1c3e298401a802f002a004c00880330b3a403440f857d0d7a363c4f986fd0e26275c24c82b109ba29b440886f88283004400a8013124202940a083ab13a20ecc4f583b1135e16b45288e1f14c20a046e689fb195e280c692891b01c60fe4904844781c6387c5308a33004a208c2ce845308a2112c223888d112601440f2814c945728cc515802511262fdc435888f0216475a1fcc3f9044a0dd22d6c5ad14b9252e33a85d08b5b387c53080150026004449080a502820ecc4f58dcd13f223e450089c313f6246c66e8701075627441d889af05021a5c1c58a331456009453885ad225629542f68a4d09063b54370831507fa0364522825d11d623c4437858708f631fc6c381c701210a162c2865b1b0d050652e80a51c3e298400a80130022252c4ca814113e246344f58dcd13f6337414289d1078e17c48958a718c5a360a142c035006200cc1c385b307ca39120a0ce1f14c2) (ReplayFast.packedGroup 6 0x2b7a714c097012a024c0368acf156e392c83780b515a638a4762834d1e313a1656b80b500da2b3c05b80b31d0a2b4c2ec86950cae32fc4294f99a0de3a9e1fe834d06dd3a1656b80950126025c41689f9194a214c32d929695af02540498097108220fc56b8ae70f722bac42f8aef1d0a2b4c74cc65b19e93a1605a806d159e310605b80b30bb24a4a461c6370c6a2fda05ac06d159e18fc46140b18afa39c2036c0b5188217942fd8ad3159615f403689fb19ba35546578c5f016135562008a738c76212a058c06d140a222405a8c410bca2b4c2be89f9086a3294058813d14e6029c5188e851aaa21f444f88d903ce2154187842880db01b44168aee9aab0ffc53980a713f627e466e8ca5086a212444f879b0f1a1e5c56f8ae715d621546aa87d515c53a1605a806d15de02c409e80a71462235444981e707fe20b479c8a0505d23a0e444842a98bf18e42268598988302dc0598e830d2a195c42b806d197e2bba3fbc8410cfd02c60368aef0fee33d2036c0b3016a17f4058858f18be02dc34a865700da0eec0b3810710ae287c50e892318823fec5694c4199ba02d42fe885f15d602cc62f80b70d2a025404980970cd2310456b927b15cd01b604a8093012e41bc03683b5077a2b0c55d8e33a452215a036c0b3016201b40b48167019a040a6f6c3b5107531060598c5f016e02d42fe8695012a024c04b866915ae18c46798e848fef02d43328ad30bca4962199c3ff21ad081e1998c4082f31e5c19c87fc816b081c2be8ab7012a024c04b81790c7618c431c8ad71bda2bbc42f8aeb016a2b0c61c8abf1d32044453980a7146238cc66e88490ef61e3c3cb8adf17ee1fdc8aa8abb0676108c49f893b1c06248c21a839517fa46d23fbc7f70e822b2a719c111117a249c49e898b143a0e5421184cd10aa0c3419c87bf207930e607183fd069a477460240b59bda2bbc0498095012e05e43188ad7016a2b8c6f18e3310be30e2719cded15de217c57580b515c6378c55d833b156e024c04a809702f218c456b83af1d3238cc56f878f0e2e3a9c77d4e338e5220ec2fc8acb00961c8c7198efb10921ed450886f511ee3e6205acded15de217c5758093012a025c0bc863115ae1efc70a8adf016a2aec385833b1c663bec74cc3ed1d3130e604a8093012e41bc1058e98816b081c55b80b501620254049809707661d0c7ad82b7056a17e410b823f049a2b2c83784830e12038c1fe86e718720dd281ec0a714e628c41c88357113623c45fb8bdb072a078c906825e9bdb081c41689f90afa10d46f64e8187fe1e5c79c4ded840e2adc41689f911f232940498095012e05e43188ad70afa29cc0538bfd1bda2f6c42a87d11d0137b64168a05111205e431c863b014e28c45fb8db787fe4a2479c4c4781c60dd25fec10f0cca16fa50cc547207910d647c8ca5188d072611c838682f336dc103857d156e16dc2c780a7146210d4575885f15de496441686031b0a27ec4fc8a0501b603846578cdd194a1664425884719e6110428d82ef0ef621f45fb88cd02f207245fe8ae30e6228646f64bfd94e6029c8cf92488393043c3329247039110d621a927d15962ff437e882915de1d0439a925795be38545714bfd840e15f405b80b1105a2bbc62f85f924ae138c270844108f22ff293ec4350126025404b8db715ae081c2be8ab71fae3aa45778adf0fee38cc4238a111d5623dc2cc8d9308822afc369823f042e2aec73ac7231167012c4594e338efe3a023fbcc5f10661ca492b8e74886b081c2be8ab70b6e163c0538a3113f628046578cdd19e2259c4e1859b0b32364c425884701c2110428d8abf05de1dec3c7806b15be255436a86cf042e08fc37e8abb086a12ac3fb848315c61ca4577860324b11fde02587f7098110d637e8adf1596115c3958435085e38ca6dbc0b30c0e230c05b82070b6e025c049867f0d2a196c2be8db715be33d457785f910be2b2c7548aea9b6f081c0598607118602dc2db8097012619fc34a865b0afa163c6db8aef0c06218c416873d13f649f46578ae70b321e7c9324db7840e15f441992a4840f2adc05b80b3012a024c04b8ad31d06081c57785e30d2a217c32b866915d62b5c318857f25322b7c2bf8631254a1bf43a087290e862b2c5718abb0f7e214c50f8a211d5637fc4f192170b32433485d844d088636da952c8572547287c50e8eab19ba341c2cc52a18c62038c94fcd832537018490b529990be2bac70a8ae31c223aa45654207956e081c56f8ea31d062b4c05b80b3012a024c04b86950bc22b2c38c8451106227ec6958caf19ba4a6494d8ad7253b18c47fb529b8f0a3a0294cc4510e32363c8cb8849108e1b1434d869d0c720bac6db42079d062b4c05b80b3040e1784949c6951d47195c67a420795962adc7518093012a025c94c820715ae20b45018d2513f232944fd8cdd195e29cc0538a31108220f45638ae719e60fb442a87d10f9e18ec79c88570f1a4a4c87442078afe18c44168d8513f628044fc80e3195e33746788abf0b3248644238441089a110c17786cf0daa36dc37e8217047e2aec0258299040e08144844ea387ca0254049806f00da025c41689fb19ba48647518ad6a5331dec04a8093012e3ce441683ed13f62b1c66e88470c624a5e4208ad6a52b0ffc2115293838e07040a3814b01aa038c0258abf1576))) (q (q (ReplayFast.packedGroup 6 0x29760368a5c80ab01b402a405780da015a60ec06d183901f6036807c97db1c3c12b8beca6ab1cc43ef84970df14d4e34b87010d794d465548aad15424d3e3cf8778a69b1a04326464580da191c322807ca69706bc8b852818d324a029a4c3b11f794d1e1818386a0cf01b400d9066a68b01b411f91550da614b48584393986e2fa4993882107254d0e5a48257174d427684e882aa20301b4880534186024cfe0db840ea67b0c141818388a677474c8e3506980da006c83452b580da0e9437b92b50de94ce611f8384a66f174499ac0cd02654cce1938276a66316bc2d985ed08e14cbe03686490c9601f2996ce0113214cae0368019002e006c4cb42d186420b42994c06d08d6415436786d3155614bc181807ca64f095c38886e4931b120c82d898d0b854c962a8843d09fd4c8e39b86f498d31ce46345321825e0ea298fc2331ef54c7600f8134a593074c964531b902a1a527fac4a10ade3fd298cc1ad03e14c5e3bf8b38a62b1c9c37a531387da2ca2988c72b0de94c3e3808b36a61b0c6c40e530b892a173a984c7c916714c1e1f69218a60b23a446f530384ae0964113530187fe0ce4211509d940a22244fc8be913f624cc66e83ed06aa33cc8e390d91d9e0f4c1e8851d032a1dfc449830d040642728f7c61d0c3207148f752ff825a026297eceab1bc90e5e1aa8396a5f7114438a92f997b2207c75452f7823e026297ac9e30ff94bce7168846a5e3434c59452ef9c2a2cea976c2f306894bae0638174a5d3215460c91c6a5cf099c15952e58bc6173a969c45125a54b8e13a86f4a5c338b475852df8aae34e296ec7c911414b6e74391c6a5b31f2405a52d79c2a217c59d4f6b8d323daa96ac48325a71c0c45052d196520d5459352cfa2fa211a4ffcb6516be2c445b089ff167d4b365af8223162135266a48b0ea5972d943c78b5ea59303440c452c78f1e360c59a52c58e061bfc5bb4c2980da005c6144ead8d2e3ab2639cb3b18e62cda961cb7f0c622e62960c6ff0d2e4afe2288bd8a57b049c2e852bba07e389295cc26907414ade26f84e10a4e11d295ac1d918394ace1938a8ea4e704c42e84a8f80da2a3a4ffc78f13fd453e3819272999b1c2c66643ef85020fba80dc77d229d03261b080c89edb1ca480d4e658eb63db23f4c7891cc91f9e03681a700f9193e3f380a30fd1193632680790c9d2546057895099fb208467e52738d2e49ca958c78f1df501ce0158072923f00ac48f5165807e4592105c36104153f1e01e8fc6a2730d3c89c501ba10a406a7e9ca631fa546de34c91b6a24b1ea48924a078e0a281a82dc7092315363634c8d8c9db31f8476c42e385c6416a80cc31f203101be2a8806e93e308444f8513781a244da957c06d0032005c00d89aca55b3aa45a04d5f9abe4aae0368017003600645324d3980da34e2547c019151d33ae6758830a55323144c352a7876a431a952c4410dad4a6623585b2a52f007411c8a609c430ff471052938bd649f61dd883aa4f7083c37b525982520eb41d25257803a03fa924ca61251600748c6520d8bd2138a8eec3f3152d47661f68988a36b1d0c73b513f87fa30b442b50e581f6435e1db8384a07b0d340494f9987e62122742c3ed1e7139de2fb8e55877a20ea725c2eb05ce0a5271dc9fb1c5333748e34e11a3b2271a6f1c57d1d513106108824495df09141c34aeb87fa45448c74ae7803a040a571c74d09c52b7e00e820f14c12b6e1a6839295af1a740fd86be95a70fd489f4acf9a561af2565c01f01fd2b1e717885480db01b456d4ac3826a463255fc5f721b52aee48d8374956f0ba4177842a94630b9c19e49918d2e1b8a3fcc7850d32370435f83e5042e0e023fbc20f048902de3c98892816b1a5c38282571cde1b8a059c7b9014f3d34778409387fa38ec5f1407184ae2702037c43d094901b605b80b3014e28c40368acf016a01bc56585ed0d2a195c0388aef10be39dc5758adf1c2a2b8c7088ad310ae287429c8cdd15762f946888abe80e301b4567806f159617b492c406f81262bbc0378ac707da01b456780a714621fdc0388ad28fef01b4567809315de02d4620409583361092049c06f158e0fb405a806d159e02dc05985ef10be1a54575865701262b4c80a8441012a2b0c42b8355143e289448e8e0312ca22246268e290722109408381430ba611e425f87f9097502560378ac7016602d405b806d159e17bc34a865710be2bac1f6809515760cec04bd0e50845024e0378ac7016602d405b806d159e17bc34a865710be2bac1f68857144a2224049809513122aea04ac85f15d601b456785ef1bc60ecc5718f5b2079024e0378ac7016602d405b806d159e17bc34a865710ae287c701891d012e024c2db867f220a03541f6809515860d543fb836f20dd1fde5618e4b180a2ada038d2590be2487c79c882d156e07944fd89f9140a3374652888919e639ec211851d05d21aa2037c0b3016a02dc0368acf1d0a2bbc2f786950126025c3fb80b3016a02dc0368acf1d0a2bbc2f786950cae2b5c25580950126025c76280d510a6287c50e8a21123a33744f18ae715863e6405a806d159e3b1480a885f0bde01bc04b807101ea39542e9883f189e10e43d8899108e208e48684ae780da2b3c42f8aeb0bde20fc573877f17c62afc1d7883b0dfa1ff419d8abb1bc61d0c92b503d9c2a) (ReplayFast.packedGroup 6 0x2c249008b94a8ab1a0c33e498d82222632a28c5c7094550be0ee81d528b218aaa0dc83d06420c9404f94552866007422086fd1d7e51b4a1784d528a2085410b941b0e9a1d1c32b940b10ae287c5108e9313c61b04a0e8bb3163a3b046f4541b864a0c8410a946d08821bf410b941aa8a318aca2785aea85f51b4a198ebf013e008400e844108e201e40c4862b28a2085c32b86fd285e195c3349456a8eb1d244335457842e1bf45d2940b28ad51ce9408785180e51c650991c6a8df19a4432546d865251b42648f78a8db50cc75f8329013e008400e84410dfa11c403c94510312085c31586571ef2128c33488650e5e3b046a986c5174951ae7499280a8ab2104a2a5469859a0852a33c6572816518c42b8a1f1d26519676086bca8c72c745d78bb1169651866d28e011d355036a068bb8a8bf372c58b5455a8665154365945128b320f475f5455a86651542648021088211d4206945300f2514400e81890c5620f4a2c545da8165172a2cc01906523de4a058657042e1bf4a2c874728bb354c3608b5f17622ecca2dc77f25b5516637e941aa8af354c3605455804211cc23786cb0a425146a28945383ba07543155451803234e41908214a89f069c0c4544d8e86512e8698b5ca147428c9b75449994a3692a23c34f0549511659b8b2f1672416c5955443963e2d848538b36a8830cec3db877f1df500960128828820705940b381ad020550fe34f86e2a87b2e1c2be8b94a8772e1434f8b82a6874d0c58d543996b215f45ab543780420074315818900f211bca1ac4d50992173aa19c8412863028c050841aa85f50b4a058e931bfe1b04a15542d943e215aa13d40b284d50ae5d88b8f175e2dc4a14c48312b9509e3608e651672088c5905425977e3dac5da542393f627e468b8d2b194a2154a0d941d005639945728aa928430ba459c4d51977e2ed45dd8da51aa23992a0fd41d10a9506ea05941b283a326c830d061177d50765d887c9175d506e42a8a1f1d26345c360882917694d861dc9360a8330ee41c052dd9d822ee45de8bb3172a503c96e5417974e38545d2541586920c1aa09cb9522f72ee45de940f0f9245eaa08cbb911062ef2a07cbb909062ddaa06d01b176d502e7618bb10d3e2eba60dcbab175a20a44fc8ca518362152a04cd510d79501e34c8c9aa80b2e5c5c78b951b662e4a92ec52708dd27ce04d809d013220b44fc8ca510aa1ed495592af1b4a2794023804310ae195c2eb883d24ba27ca173c2e70d51500e28a86a8a80318fc2f68575220a4ffe98c8694a2a7454c4d453fd8c622e729fdc1691eb601629fcc73d1a954fde386882ea7eb09543e6c7cd0dc54aee34f92baa7e737942cc857f1715116e22d84dd0a3e10fa9f8c23125cd4fbe2938578a7db1c4c72e8be4a7d71cfc9a253e98bda4f529f3c35d12114f9606a8168a7c704b42eb53e18e5a4f7e1198c26a7bb177c90d500781f6401a9edc72d0de93e8e0b78fa2a70b12649c253d9864a09da9ebc77f24814f563959328a29b440c3be914ca7a70fcc7cc93d1a2220f4a9e7c8070da14f361f98f22a797176c98553c98b622aac07f53c78d061a042d553c5a65e16bc9c580fea7871c6441853c1893e011a9dfc3fd08494ef61d8805902c13b762508edd0826105495553bba5661bda9dcc72d0ded4ede37d87df0fc200629dac49f0df54ece09785d0a7633e94365928aa75f36bc19a829ca063079481853ad8fca1f8c61453ab8fbe1f8461453a991c6225a9d3c7af1039496e92d8a16a74b0eac77953a383c62fe29d0c77f273f0cec77d539d893e128400b8046a737006c00b801913e54bd63bf92f4a73309d45f785d6a72f1c8458f5395856a0acc17d8346a7270eac95c5391a72206d49978100a7234e2c080938f80fa11b42d5538b80f206b49c5538d881e01e40d781b7271715e434a538994c2040403b82449a4f012c4188d27029124160258904a70f1bd413a8d5ea70b1ce437c5383868a3b7a9c0c5f1265e16ba9bfc23907094df612090b10da94dee24a85d4a6f3344c41851fb868220728e7c7d123f543ce8e790f2a3cf15f48f38828a6ef18c430e53759036204c1835373849a095c92c8b4aa60b3b1480a81b30a5a01f291dc3fd061a108c1b68dad0506097c9828228a1031b74350923a85d30ff449f8a11143e48842128be31b060ba46d8819b210134ce2118d3306d94dc61da83b300a94dbe2ee85cea6db1d342f9936b876620ea9b4c3ab216148ee1fe834d10aa287c50e8a25123a380c66e8889071e0e446c18be31b5a0dbc522819f0a3a48ea9b3c2f705a94d9613a83a0a6c708cc36948838f92220c6d1536184620e027d4c6f51f521bda9afc3ed19e6471c21284230c6a18dc9448bf71b610f2e50f8a1d139624441e5876a918727e465290f713f6337486c88571a1a198444f8bdb118640e29aec82107a10b3e1678018a6b71cac6af535989d22fe270ec3811c3a0e1a727c6991b821e1472753578906196c5b64d7d90aa34346be528985de4a22808d011163a1c3c5d750118e021c6c58f406d80da4042815c06d205542c603690b0a25701b489550ff80da43fa008c06d00212fee0368bfa97e701b45f94bef80da2fba538c06d14e129b60368a6c803301b400c401780da005a00dc06d00351ebe03687ae9dbb01b476e47a380da1e8a6b8c06d1ae1)) (q (ReplayFast.packedGroup 6 0x530aa62c62d10c61bf43988d51298220ac4fd89f919ba329442588551da21e14a0e54c39d825306a0588471422282c7498ca5297f1af4a0f54bd99ba211a314c83d0c515216880838697eb2d445919229167527be44f8795112526b65da9485177518a64208628933727bc4f28023133626b45fa94bb9c0236924f6c01b13d948ee522923aa96f17bca2653cd96ce2efc5e093cd167952ce9a890d310522d8c5b287b918c521c65df8b7917762c945cb8b0b0d3e1f24241804b10e1425e5ba8b21176e2e4c84b8b06a96336945b0834f07e644547cc547da87a15f4a59474f943e37fc3a74ccd999a51f45974ccd9d8e082c5b19439167e2d845888ccd16c951f659d8b29164e2ce45968b0d28fa2cda9e9c34f27a50a96a54882b13f628044fc89331386329442a93091d8e0a94a4ecb61235e2c42a37c7eb2555516e290843b08dd126e2e8849b0b9d51565b087bf16c9510e094812f0086181421c85cea8374b24315535196ce082c59e4c55968a315458b474f97562e9c5d48b4917ea2c6a314d351293a106c051941b06360c843a786cb28861194236809b28b616bc31480d30b925152a2dc0f501e6102c183807ca8874d4432b949d08360c9420b874f0d96110437e946f0e761ca43a18741296252dc8bdd45b10ae52e450f8a250afa45ec4918dff111216f4a2294430906082c5aa54b996b2082c59754b798a20ebca5ac107070a0e0406a83e5296a516e5c28b5728b62e1aa5ac857143e2874755892319ba16747fd8849287a52ce3bf8b92a96319a4433546fa6a21d3ca37949d08360ca419280a329321bec37e94ab295f1cf443154ad81e2034aa55c657292331bca5450978906425aa11d28b07494d46a4e841b01463afca0d831b06420c9419484170e9e1b2c22086fd0c0e18aca2793510b5e163c232846b08da508c04d80d103060e9403e82db060e102c1d6949129321beca5394a9977e2de45cb8bbb1b4a120c700895ca94f0f944188f3913f628045018a0519ba259c69288891c82448c28e94a5012a1aa2a52d059146d524670f9490a93b028475f9452a6a3105c3a7941b0836028c19483251d7e18ac0b5944f26a2007c0688183074a5274a4c86fb106a1b2c37e94a3070e0eb4a3c81f108de1354269873d0d2a306aa51d4a1105627ec4fc8d171266329442a9309288e291c5448ac505d1527636585d70ba2132441c846f094a51e43968387078e48d4a2553518836028c75f862b289e0c6c190832506521b2c220809b201a062421c845f08c606a437d8387293a4d4439d944d0af246429a8d4a110c6106c19083290d561bf43f79350a9432e245b38bbf172e2eec59e834f0afa3e5634f8f951b49527e0b0839b02d1527637d84170d56173c2eb839b0252015c1568c5b0e76526e2f194959666082c5ae4c5b8dfa1d5c3f7935117122d9c5df8b0b17762cf41a783f31b4a316c6c05351905227ec50089f91a2e246c4b389c3194a448c42a930926a20ba4646cc8d148d4d4601f935112ba2a923a7c8410e9d4b369668b2895df1764577545d943e3a4c6ff86bd285550bea17862aa6134c2459b542fa89e16ba450c48311412bbe2e885cf1852126e097849b008d1d3ea2e942f2836110437e841b082e028c194832515de195ca4a88670cd252643a785ef0df6502ca2c85af18a2486c07a81348e9f028ca4c84410dfa1beca05874f28b2135422e85af01ea026aa4cc4c929255256a17841b15de526442f942f08360ca457794990cd2195c19280a308821bf4a4a8c6f1aa152563989494a933195c22086fd10ca1cbca4bcba51aa639945d4542f814250ba577c0a31d7e2bbc31554958df6524e21c84a2a8473b142fb8839074a034409a4aefa8ba027ca2785af09aa0c94194941b08821bf420b94910bde176457794930872508aa49c0a30946508e37d8d51284620a2577c09f289e16bc2f885d90bde1354577801f087204d437d8ca30ea92bbe04f944f01364cc40c1807b28f22bbaa48c83310c95176420945ca3fb1cdc8fe5489802e008a5fac25717e950966a98857143e345c4159424a8bb5174a44948f83aa106aa44d45d081a3b5c315548790ae287c68b88291759513e067944ea8fb0d542be8ccca8bb51f4a43945ca8cb2eac70a8ba6a8bb105ca3b832506521beca059481081a110437e946509aa522432b8857143a3374a2c948b28ba0f94a46c2171b9d522e7608848a91318ac4338695106a403406883a4a8cb1bf42209477064a0ca437d940b013e1034549862b0cae219c3348d5310ae287c6ff94652855521ea3e941b0e8e1d2423b885f106a01eca3c82450702512aa3ed47d10c5521670a8bc0a8fb51dc19283290df6027ca3e94838dfa11046a8840d284e1d2c549947b0c55509e6a8882b13f627e46958ca510aa509ca0e4a9388e611dc00f8a92a903134c2938476a8fb105ca3b832506521bec04f840d28361104a40807900f651e4577947d0c552bbe0c492c9019e328c5775481a8ee1bec206844108ea11dc00f84d509a62194a3e947fa01a1a52a3ec6fd1aa251ee32b8c6ea8f301e403d840ea8ef132421c8472a8372104a0d546d9d261af2a2ccec110ae287c50e8e9319ba1af4424945787fa2cd2a19cd891439506ea19942f00320c8469c941b0d960852a20cb3f169e2c3c1f69440a4032ee45918b7716a2) (q (ReplayFast.packedGroup 6 0x54b6652952ba04a214aa55c7c9174d206e15588630e7a11bca2d8727054a20f436586fd1036516c37e94a9105627e46528cd10dfa18ac0b594a29037206ca2794aaaa53155c2525527a95e318a625cc4b1fd5549633485d9285e3afc2a885ceaa472d847cc8b36aa431dfc3fe551f96ce2efc5928bc10f7221547d991d8a9cf2d941058b3a85cf1dfc7918e530f721ff43fd81a10a2a0b9aa53cb6304162ce298bc6570c550346068804293cf4c5c59d487192d2279a152c2ab10c61cfc393883d01423afca8e873d094a335c37e86cb2a3e21c415294e70c550a9604f827d02d6061c04c821526ce38741524871813e1c9c39f80a11d7e547420f83a904f2007410986cb08822194393873f0e7a19b46ba8a6d10320b6c336858f0dfa181ca3f93750be2529c438551f81423afca8e84a519ae027c237807b05aa547c13e82150132061ca55d4ab0c55547e03c947910ca19b4315816b030e5394a51551d83b6074c315551b81f24e02a8cc3ab0701545e19d908aaa2b4e041e25513974e00145b75511972237ac582528f962e4a3c5ca550f96660fcc5ae550d991628faa85c9c3264d54265a08d871699541e5c18b7b1b0e2da2a82d3a9044d540e012819f1ce1540636287fd29ff0cec58e54fd86aa2d4aa7dc3551291305660a882a9ccf0d5473354f9819a010a8a9c017255e00648a954f784c60852a7ac22f042953ce0c38098a9e308ec1c054ef8cd2173aa76cb4b1c2a2d42a75c57d11b90aae15588629ef3155475f4a6594ca3de4a3f866d0cd60062155c83d055553a62e980cd14d1539e3368864a5a3513c1c34ec79d8e4b42a13c3a30742010c1378c2885570aaca12c4410cae1bf4a12521584ea0ea240dd479070d202e0b48a77242a05922aec3551dde215483a91f520f234341fb8f2f00762fe2155c41f10ca531c22086fd0556539c26a84c909a61cc43a586951016206ca13827b88ea103403d862b201a15740e5801d002e09ec16b832aa9cf531c22086fd1dea11c4239862b00f2149ca3c816b2592520ca6285a70be2536c3998d51299320a44fd8a011a56337449989c3299250aaa6dc3c50706536c4fd882916ce2ed46bdcbbf16f22c9459e86990f0a35eaa6dcd2b29b6537e5af8b63259a1a6436054db9266246c6a483ed1ddd53163158695039650baa41c5d91a590aae37e84410556135426987310e961a54a419427a84e50062d780f524364034a629400a9070aac3988475081a01e431592c903960e8c0f883ad29050aae77a84710c5601e429392c907520e8c15587551dda1bbc3768275008a15740c38016a993502c35e8f81296639944228eef16c5531e31f8d68a98b028475f500996be2ed459a9447201220a2a59d4c310963ac4768441f9082107aa57d4af0f7e1ee45db54af97721f245de549b8cd61572a02c73b0e8e11c2875c32106360c1a74ecb89177e2f0474e8b969b67531c8758b8117122e1c6d98b84a1d7531ca0294c901622efc8758bc095872b0c2e75001a0022e3aa2acda50f161f447e94e3d977e2de45dd8bc1172e394c71e905aa88707646144629969e1dfc5a8441f907a18a4310841e9cbb190c03e4ac383ba19cc69c801b06521bea20fcac30d9618a43168441295e007c010843b0872117c23294db083e1ca43a18e5d28aa534ca5c8de512fa3aac6528c3714225114a2194b116c53a762be8e9ca8ab526c2e74e5d8c5a537420b83af29ca0e141f280d51cba212a95dcee7257539765088a0b1d5632942d08689a9be2e1220fc6cb0a5618b422086fd298a107c3ab8e5d0d12105a72ed4a91cba5354a21ce43202f2cec7298b388d13193c31685cf0bae0764a21839b073e04a4344805728aa1574156831b20cd107e31684410dfa1cb4a7485d703b252cc80b841f1a721beaa59c4410c5a53a4a7394b2a9d34d44a6a94b9041602c459654e7888248d42eb839f145631945b38b3d07e6539aa62c62d29ba195420b94e5298a48d42eb839b14c153167208a111d56345ca6254e5870e0e041d68100a9b752bc3148ac308ca117c21c86cb0a56110437e873f0e4e1ceca6d862d0d165392a73cb8916ce2c2c59e80e3069e2612a72c5cf29c752a4a70ce5d19e65352a6fcda51705536e32a94db29bb06d40db8386a95f18a4a57863f29ba219a20fc0a1083d537631494af15861ceca4f54dba1a62d8c5b08b6716222d543e48855194e37baa6cc39129af2d640888af6a88b511459d54af95861b2c314852b1ae6430ca5754d596ae50e473854d396ae082c5965455905227ec6318cdd18e6390ca2a54d1875a0e12561c83d1585533e0ec94cd83aa034c04c511187e6390c88883d0a98733cc5af517fa2fe13542e7517f8a5611dc2d185ce95872b0c3108628958718a4a61863f299a532ca668ac30c5214aca61863f0c5a1104238802110ce1bf43a4872f22fe106c20b81d918a253068698b6316be1e14a6054cd8c52530ca4fc63f10c92b0e314852b2212530c32385a30b9e16a431f809f06520c94a66801f0042117437d8865082e07cc433874900b220d4a4f8ac2a99b18a4a61863f0a5611c443294cb8e8e219a20fc0a3083d52f676094bca8e31e14a388c071cc953265c080b11769531e4dc8c07197a2804a62c829171237945cb540d963e50345d754c3888218a429584770c5a1bf4a6287470e6a) (ReplayFast.packedGroup 6 0x85c36252dd9cca2f5c6e0517b97222c5c5c992d91689454e5c18b15170a4b645a150c3a4c629824ffc7b7273d0a96a34801884f70a9413d89ff0e5e219a847d51d026927fe13d82a5094e107c4ff8749211e512a7b1c0a31ec5423ea02874900f61104a3c883d0dfa20d41c087f7227611ce23995349ad3505c96e4a658136027404c915293ff09ec433498d8f7e02d223ace1516bd11ce50f8e9317523994a31427b854a09ec25384410dfa531c2f784730e6a1cbc39b8ef508e2149ca62898d0cae19aca4c84750c9f1cbc41e8ec10e6e1bf442b94a7143e3a4ca6f8f690c4f082c59a44758bde441441e94c50cd619b4a3786571d8203d4532809b0f6a3dec10b8857143e288474989e30d8a54045d94473854a217c152827b0bde441425394c708821bf42398ef508e21d4c29394c50cae19ac336915308ea132641e940b28b111d607a809b28f24d82239c475054a1d34269827b0bde441425394c7083e132407981ad0d2a20d4335866d22a6026c84784728993129c152874d08ea134c13d85ef220a531c20f84410dfa20f4861862722f61a5441a814f0746505223ac2a504f617bc88280f5094e531c90d874d09a6132420f84410dfa20d441e8ec10c9e502ca57917b2936531432b866d10a6509c50f8e930d7a518a239cec7296e27fa13dc27b054a129c23987350e9a1d1c23a8079081a35a420f8441107a430e37e94150dfa20d441e83a328164b24315865728b109ee15284a708e61d1c43382a5094e11cc39a874d0e8e1354a3b9481083e1bf42208475218601ec1a5883d0c9e519c6b4827b0d29430e03d83af2276424e3fb947907011d3ea57874f10a9129e15290c32126129aa5bc20b16762cdc5868b272907095ca3fc7bf1e91424e31f9092931b19a4a6244a7931a430c15287430e521cec37e883d296e129ca0ad44d04160fb459d93ff966e2c347cf8b26894f0a9439d874321862634365846d107a102c20f85af282a129c9ff8866a89b2c445b08b6516522d8c3df93d6a7ff520c0989524894f1cec394864f0e82513425393fea82b03e407783b52a7201f4022908f042650529ffc5af08da1d0439d908d22f6266c315949b0cda20d41d180cd284d45ee75f8627221f02842a493fe931b430c15287410e521cec365841f221e45ec41e954f0e821ca42d7921b01fa2634a0d86750ce64cd425285d2931b1cec3a0846d13362634433499b8af202842a6942e931b11b42d780fd00fa03d490d87290e761d043a186cb0dfa51fc32b8835131a0e0442b83e505ee52bc4cd8a21042a278c12694112aa6220c3bf8de9163d554e5a78bb71f3e2c828bdc2a50d961cec861883d1d7e02842a9854922f6553e2d38839070945ee2d7921b01fa07c434a8866a21f33dc1d783850b4e03ec07a883d10ce443ca8e95250269443e41e862700de3afc2e7910ea1870a943a086cb083e430c6b9945b00f220f4aa787430e521cec8bd8ccd292a178c334941aa2f71cec3a087430e521bf4aa9883907464b2431586570b9245eaaa9c73b0e86554ca0d86692929554e39d87290e821d0c37e883507464b24315865722f5553e365954ea837506c2e855518afa2e32aa7d479106a0e024ffc9ff165155365d78b1f15062cdaaa5cbd70d7926365aa8b61131a2d92900d201167526365ac8af7167e26345b1522b87da3e7c5a142ab870e0e041dd8100854b0a9415586cb0dfa218c39e8d730b5218fc9158bacaa9331ec6c355479d0e33ca915c62d245555162e7847912b948ae41489fb19ba48aca9f554396ce55068218cf2aa7f212c1f68d83165153961f683fd165152c60928c28a12f212c4238ed10efe33cc5b246059f6621522aec2610096079a152c2ab0dfa20f415288630e7a1c9c39f86050aba40fc22090972a4a518284bd097295251864148a0113862e9c60793431b45425ea5490972a6220ac4fd89f91a2e33746529461176e52c459b5461a10e303a84bc829140227e44b389c317d2425ca4e9087172251265a68b05286f044483a50879052206ea2489f88abb181415588630e7e1c9c39e883d0dfa157440d503f977e2c945dd946116a53f0e7378e9a8abb1104a2d846f00f214242ae8864981f2d8c5909087169d1576334862b02d64b2469685d70bca11e42ae8b67177e2c945dd8b530f921a7c1aa8c0e8abb20bc4fd8a0113f2280c66e893312ce270c6528be91a4a448ca4e94a50aba2d344ae8b4e93e72d9c5df8b2517762e245a98b9706aa3a6c34f857d207d1816155883d054a27cc20f86cb10c61cf4393873f0c0a54945d686fd107a0aac431873d0e4e1cfc4f9841f0d960a94302952510521c9ca9d46058dfa11bca1b86570cd219cc252860521a62d9c5b18fc316c1181603c953f075a1814a3c85d3025e5392a9fcfbd249150de237807928b650dc31592c90bae0ea425280a304f127ce15588630e4e1cf441e841f0dfa206c4f994a92a7b20a4a9dc9f92a6f3294a9acba9295752ac42a49f38dfa1cf439394a90dfa110439e87270e7e181ca9b858f0e7e1c9c39e84410dfa181c20595350d9617c42d780f901de29b44f9953904264dd2a9cc3a102a20ea2a9bc58f295254c4a9ac82913f628044fc8a0519ba259c65288892246425c6d28a6316c22c14a99c3ed238e33cc21292890f16079435455318be2486aa97c19b0855)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1042155cbbb12ba2efa13dc2ab0a5611cc13d872f09aa18fc433427b88e60b5c155852b0c5a110437e883d1082188c13d843909a645fc23b44d38c5a110437e872708ca134c21c85cf0bae1c9c232872d0d9614ac31686fd13e63544a6e85e50ca93546232872d0e561c9c36584390dfa45dc9d88387078a0f941ce86fb0f6a31945928bc127422efa4f9d35129ce397ca53447788ee18fc4f9447788821bf423b87311b65134ea708e9c894f173c2f28e8e88e711cc155852b094e3544269883d0c5a52bca5e8e3d943a21526a8c441094e11cc41e82ab0c5a14ac16b8477286a210437e94e11aa1387e1fe8b3c894f129c155852b08e6134c420883d0c5a425c6b4d4af2085306e5b18da516c1129e42084a708be10e423982d7055618b422086fd107a387c6b485cf0d16306a70fc83d08e62104253845f0d960b5c15586fd0e7e110431694e30872173c345852b2896537432a4d9f962e2e445c98b4504ae50fa6b4ce3d295e5504a6a4cd7962a095c5a14a619b062ce241cd43f0dce120c5ba447390720aac31f82d70a56110437e847314c244249b7883d108209ec22e8d6894c31194530447390720aac31f85a90a5618b422086fd0e761d24a028021107a2104a608a75075e11ca549c697000920e6a4f82aa89ab1ca439a847689a71cec3a3847689932c8c5dc8b5104ae504220fd54716b90b9e191954e85af1884155c41f14c2007c010843b08720b5c41e82e70c562104155883909a6132426a87351241135654980a1013e54743f584d50e6e2486a328ba489ab1d4ca258cf723f9132621d801f0dfa1b2c394874309921354a8e8cf70e9d134e420862b201a464497284d30a4e15e4a4080a101461b2c394874309aa09e466683a907420ed48474839855610ec420801f201a1174230864f10cd06260c4944f147201dc490464f8bde266c34a42ab88760084420862b003e1cec3a387490c9e2a4c23b817f00f6091442f94790556512a327c72f0e921cec21d80211082007c80684410dfa193c41c809f2a3a09e41d4847290731d2439d862b0312513c51c80771242512a327c5ef10310b9e4208cd714c220f416b841f05ce219a264c74329290b9e17386570042007c22086690992193c3a687352816195c37e9467281a52bca6f8a1f1c3e37fc6cf913a8c9f3b0422086fd08ee193c39b8f6a8c9f01ec3a9824500f251e4155864e89930b9c87e801f08821b2c22f874300b219a432b86fd0e52027ca6f8a1f1bfe132441c83af296a33da41cc839106a1a1c86144c9a88a082ca2642e788ba11942c7865708821bf43038835250e1cdca6f84c9143e28745108e9319ba278c17352878b1e195c3038753250e215c50f8a1d14423a4c66e89e30dfa0b9ea458ed10ff2297c56e82e717654a1e32b864ea1fb3f9c43350098ab61faa7f3c66b0cda006a7b5d40b28ba537a70fcec1143e28747498cdd1af6387c5d94d7b9af63da459c4e1f9762509c59a4d7b9ed23f9c5904cd785ae20f466b872f0e76195c22086fd292d335e42f82d698b72c5c5c88e9b16890b5e16b88628c07549c41442d794c243f420f82d7107a110437e860313e72eb441489fb1a562ea47b58ba48c0710ec010883d108218ac21c801f0dfa1b2c23287270e7e512c26a809f2a3a09e466b83a928c227ca26aca3925a10b5e530801f087643f4806881909aa43f4530801f0876403440c82d70c5605ac010883d108210e420f84410dfa181c70f809f037605fca8e82d919ae316c36c8733250e11dc301807b28f20914a0b900926ea35ec5b35375905227ec5008d171a56259c7b591231552299ca10528790321fbc01084410dfa163c23085a70be201f49ba83e5081629d41e283a9049a4a1c5df8bb50f0a1a64aa58dc0a50f20a494389fb140227e4502802b19ba259c6528889224651cc6e09424a8e72aa46be8855061e108a9bac6fd26ea536c10b83a9049a4a1c5b38bbf28e62ed2943c82913f628045018a0519ba259c6928889224652949439407284b2d7ca998b02a50f2dd45908905160d316ea8e862b02d6110462d481990321a5270fc62b02d6210422086fd1472513c0c48a931c3e01dc9c0908f18b61ccc12294db070e0f1c1d14c5b8dfa1d546a8928729910b5e530843b21fa008441e88410c56007c21c841f08821aac365845f08ca1c9c39f94250bae173ca8e92c90bca28e4a27807702660e1c16b83c7074209e41938c5aa84b107c530801f004210ec87e883d10821b2c23284630e4e1cfc315816b0dfa509404f817f2a3a0b6413c807d075227cc9ba83e5105227ec50089f919ba24cc4e18ca5109252741ea88551dde1d845a7542582d61bf451c944f070e528a87ec84114c25094a3d883d0cae110437e8c6f21f951ee430845f107a195c37e866929221cb4a3d951eaaaf2e242be8b96a92320f437e94df143e345caab54878a3a2122a12ca61107a509432b86fd08be1c9ca4386570cd25242aabc829295155565968223162943f65df8bb517821df45df8bb5178243f47b4554f863e1beaa9ac57d1b0d549658f87c9164154063c28ba8a9bf52bc42954c79bbe1ee4787549b8aae156c37d5477854a09c400c546f85920852a34cbb5167a2efc1fe92dca8b3272c3b5542787fa3c8a530c84104f520e641c85fd14c1505e1c3815d0701505666e948aa6c3) (ReplayFast.packedGroup 6 0x29600780a5176a20f4a334bd78fd22f5c8a0435f8b4216640728dbc814b003c37e883d210e525441e800f06be1bf405288289f73101ca7840a5a81602923aacb3907e62d8a052c9fb1a561d5466e8607108202947dc87851036548a7dcc9fb19ba2d8c5698fb8814b27e465289fb19ba4df44fd8cdd16c62b4c3f780a49f732ce437e8fb8a6fb1e148e38c1a814b54ec140917f0c7e16cc06a80a49f73299c57289fb19ba163c7dc40a5940a22245018d2513f232944fd8ae51552299c5db8b0721d234349be81c70149525641e800f0dfa5254843cbaf210e2ec2a4ac00f107a0d7c3a586fd108220a4a0582810fde27ec50094a31a5632bc66e8967292a0d844fd8cdd1a56528ca058281292e4a046e08eb105d6527aa4bc9fb1a56528ca058b751bba363c17694a8a92b5254a5a8b751672363c8a09496a96b1e146c7881b16e552a61b0940b050227eca4e949f29472e0c40d8b84a93f27ec695949f1b1e2dcc40d8b74a93f18ec4fd8d2b246a27e465289330f0a21145728a67176e2dd45b18893112e48fc61a88ff11c6446c113835b07a1527666e94b2a92f1e143cc884515ca299c5ba8b8508a218ec6438bf7111e25e4026924aa92b34ac6578cdd1d62212c5ba8b85167230d422883690b41524607690d6a9030714454547b99e62d82a39ccf316ad3ee65f18d830f3220ac8e586a886bf0d7c41e947285572eec5df87c915da29bc7dc88531c020aaaa39c00f176a519e5df878517761f24974884116cd51963e984890dc1518612683a0a8bb10542098e5ca84b281c5eb837ea8030d748b253cd815602b42145069802e41a29d8c5370dc14df642a87d517b6227c5fb890b067a066298bc0c3028d4a568058854932309543ea8990a3e3147435e51cb940a22244fd8cdd0802025442550e999ba34ac3cc91f126a540fe01f803d0dc90d7e41e835e9c270cd494a4d518a36211a539c40514e50d7e37e835f18dd31062f68d508eab1bf42208e1308e5135617a8c4086bf43a45db800f17621354a0587550dfa20a44fd89f9194a195c59086fd06be2ea42f6863f207e20621afc36109560d7a4afc63b2396212a1afcd2b170a48d450089c3247e28144448a031a4a27e45f48a0719ba299c5548ae50c0e35540358bf71a1a257c5ed93170cca2e4c1af800d04a2122c372523588a61e6435e435f969e343466e8d5514ce2aa4572887d17ee224c5ed8fdb248e071c4a4842517520fb491a835f160e02fc0a3531784ae1b941ca85bb038e22a2874c00f0dfa43a458f8c6f175e502c37e8607105227ec3c28a6315c234ac66e89cb250239947588dc105d6086c28c81a1113601ac483897525ea308c3b787d107da0b0297ac53f23b53ee64298a1d1396337450f8e9325c24a047328dc11846146417581a10a7a3ee48ed47f99a5633743fc50e98dfa421a81fd4010b55072e0e581a503e13a76111928088ef041c0a5400f907a1bf423b8bbb177e1f2481f8bc1001e1d143ab8b249c731f2482143cb943a0f2c72f475790aa0cec311d2f51441003e23b883d177e40fc5e0877f108243f437e86070eae4f3474e823f0daa188c5bc8bbb177e1f2434f8ab114de52a45a988551c72287c50e85630aca37fc4e582ab287e3c143b5876908f211f412682b909ca13c42eb8215087e25d402180b9001d40fe420847716ce20f487e86fd0e7e1cf4592903f21d22de45dd883d177e1f2434f884116ce2bb45588a6f29520fb442a8a1f143a289447b8dff19ba22249fa82ab287e120412692591616012c9d7842503c607945ed8bf70f162122874cbbb177e1f2459e90d307e60d3c42a94a9143e24749d84c0f9772368c5de460380f64df223bc4770c05188e9b494792a31180e37e883d0c0511dea128841107a43f437e873f0e7a303c31186d50f561ebc7b584768c47090411c884108ee19147b585b300fa0dec414918d13f24b24a7c8ca509f24c5c42b447798ca210441e882928aa27ec50089f9140a32bc66e8967194a222434488571a1a188c5db83ed238e35543c684770849188e68687c90faa188c5728aa914ce3b445ba85b7238e35549448425248e43a2a2acb610f922d8aa12c83d09ab1bf426a5421939e2882a0bc63b0c72224a9e6cbbb17821efc82193cca73f0fb49cf54118bea2f1a090c12100851b2636487a521610e2607b8388a81b1efc5a654058d421b82605c91b19ba3e6461d877b18153dae07e8f6aa5a321fc4bd92d0a76348d45858d8106de2e2406a91dea6a3071c9a853a187e60d3c1e8537587fa30528bac6a322e94d460e0814aa5a312fc26085130ad14a1e0cf819b1ac947f60f28bf8a2ff18fca98503fa07e303e41489fb140227e468b8cdd13863294a4e8c0f176e2d341aa83ed222a2122607cda5181d43f63638472a1e752bc42a4e9d8cae2f045df8ddf143e37fc74e50c393961da2833c41508260062806cda5175132a665488549ed719142d94e9d97762de45e08bbf20b62e5c3348bac9cbf33747914e5d802e419a6dbc6411cb936ce3c6802e9aa318fc2d549fd848252124f9c7c913f9195658d8ba91d362d2226ac83113f2345c65284d48c47215c68688551b4a1f545728aa914ce2dd45c98d5509061994879889f1b6e224a26ac8552612134c6d28ae1154a298c17444d395ca2aa453382e888ef491ca2a42d78602)) (q (ReplayFast.packedGroup 6 0x554c2fc95af00de56cc711c83b07660ebc71155b3ab5e530434b95530bf256c4ad7806f2b6632b4ab855b38afa3b1c4888a11238e1e3c5848b5118722ceaad8d5af2b5356a45c155af90be554aad6c1cd03e12a6e83c8a9b07a556ae2ff883aab5353245c055a792220ba2acdce9505d155f607190c9a1920ba2aa9cba7107a4034a62cc192abd52261aa8949124e30127cec57d10ae3e7450e547182020e0c1c294792af94e46180807c8203033c0d38100a71b0f4c48881c50afa22a296cc5eb1ca94b4e83a8b0e981b208c606838298831a5c2288c40a5772e9458d8ba925b22d22938c711163945365c78b2f162e45345c951af966a3bc4586510b825e4632620d10b0b31080e2288eb481671df4059406f8406003c03791af21fa1d3c5d34203840601bc8d7800f174e18fc2f7874f18823bd413d852d1337266ca62522b867634ca8d7c20300de2d845dc800f0dfa20f45db94af0efe48ac3a191aea457003c0378b61107a2edc5c186fd175e48ac3a68b7308a251c2915c06f16c2080c5dc883d176e52bc3bf86fd235f4e7c58f4a09941231fa037c06f001e566c3a182030dfa20f4a2694e7295e529c105877f273e2c328adc87109813106620827b213320f43d6505b8afa0aac4884ee5a816416c4508ee4a0b738545c38b77295e4b4a7e1cec1295e3f0c5d88bb316e2416c5c74fc3a9823854a648b77281e4b4a711d4e708ea385431348a18f7e2eca419c31d0fd901be007806f1142080c87e88329143003c0378203107a1eb413d883390ce1d3e31f85ef0b55126e9158b5687970064a44406f879620f4007959b0e86080c37e806f295e1d3c9728479093620cc7378e249067554c5b1449b977a2c8c7e18b5080df003c1e5959b0e861d0410183af208a228494b8241231a04bc0379045075e178c24d938d27220e0a037c203001e566c3a08743107a0ebc1e58bab208a4a5c8c6812f17521dfc71c8849108e0f9431683830202069c315806f1066173a1e5c83d001e566c3a1874121fa080c37e86070796388c5b58b750d3e49c2711d4af1c4642645b18b11235e1dfc6ff89e12b114266a578e23213239bc6cf5099a0b6554a711cb65177a1a7c8ad43cba95e388c84c8b6916aa2dac5ba857d0d3e1dfc1e58854a133388ca5783af2b4e4aec5ac8a53152a2dec58b8b930d3e215450f8a1d14420f2c6ff89cb13c6160c2c0895d219a3dbc84c8873090225c427852bb89064ba45b194392575416e737905aab4f52bc3bd877f0daa2e145c9823928fa120c8c681070b8256964918e589c4752bc5ca8bbd287a2ddca078e230d3e26fc7738948ab470eec2fe80f703de4feaad0c7bf25d122861d788a0ab37080c23a959b17661efc101959f907a3b04974559da9f229d2acdc20308ea20f47608e15177a1f24974559985f60bf41c343119cd2438c33287bf16be2b745508a5f07da4ba442a95411dce1e5c3ca8a1f143a18ec6ff893311261b9c18883d0a8c333dc0839460aae33854acc515b96462d44ab8915aab332c8c5a89571124e433a915cb8724562c526dcc2171b7111d623a8b64840720f4101480b81f60eec2fb880aab2f38141ca559586aa2d228b4cda9022245a2409c20f0089080e007885f174e204c13d800f10be20cc39d82030b5618b4a598a0b194a4032ac9ca1d1b49228682292488407003c39d87472b2a502c3a487ef0dfa2284aaf8a0b194a39941018da516e9080e1018ba89ccb36945d8420388a21e143e48e6525a626c44dc803f08f2120423e8c37139225a42e78da318461dac2f582031636296c5ae9593160122865bf8b6f174a11445d487850f9222845c6559596ae2e145c0958d0f0a4ba2ac9cfeb27ce142c4bb8568ab23007c0995461a8c245b2938cb1316ea2da45aa8b410afa49c474d558f8f922e4aac6c7c9170950061ad9400aa470394a9153d186aa0fb49e891c69ff33fe45cb558b84821b52ac4cb651bd22c42ac3c5550a0156165dc8b51219e2c8aac1cbb7169e433c590558197263014583518b96c22d945aa8b6323162d62abfc23f1e4955f618081a900f930fe2118425061606f461f51f18a3247c2abdcb350d2e2cdaaa9ced12aa555e617c82d49edf1a7c7b75577839e07640b355758f1e471aab9c84710960fb49655187802e00648c389a8aae350f4a7d8b50aadf4b2c423556baad62eeaab6cb6f171a2e9ca9a8b7eaad7433c5a95569890e21caab3c5b314ea0e1411a8644aacb2f8c59955638dca0e344845501aa022e92ab0d35100960cf2aafcb5d174a54048e34d1582ee345419e4f6b80ee3daaaaecbe90729556e5b78451174955666798b58aa9f0f141c155338246010aa93ccf316b9548e06e891eaa3f06fc0f34dd19ba23692a71c30105fa0ab2a5ec6971bad3d062fd83b701ee07bc7a054119f9a49647de86730cea34e299ed33d0c8911cea5e80fb282211cc32254e186ce1b02007c00f10c5536e0d681af070553566798af6a99338545c354c19c2a2e52a5ec5f5243511ce99e8472a7cf3f6c9f3886aa96b0d3c48445959a56246c2ca8948a95323fc8ab549f959a1144891549786ce0092155cb5d069e2cca052cad91151003e00786fd0c0e029441e949705562ed2a4bc6fd014a31baa4ac2eb1091519e05780a915a2120c260537d943a215a843cdc7103e317a6dec3670b39) (ReplayFast.packedGroup 6 0x3e5aa28c89310d603741b7544d823251061b0883d294150461fe957ca073436481c53778f721d5a885c01d22152416392890495271c0c5494ac3893e2b0a97ac57f26ed452603692f492a3359c4a85111815e4522327c63f0c9d420601e90809b6302b46d8503b869e4442642c66319091226244903a814b2a7405244a7893e129a693c7251a4d4e2e0da938aa7f7431c9fd439384ae0e4a1f7c36107dd461e00d918693231c144c853e180424f829fac69f27e94ef69de8162a3bb0d3c8ee4a7184ea29c2982c3ad28214bd61829304a5a714bc3d84bef84ea2fba286c50d25e9476e2ab9450a2ef14348ed4a418b5245da21dc43b148101b6182806ca58b02ac056842aa08b1f0c18686e29e1b1f045ed4eb3a2fa54fa74aceb3169d388ea888b4c9c0b2dec57d9437168531ceaa88b7e83873c345bd411980de04640e192e50bc611e441d85d110be041c63983af077220f4a578e0510aa287c701907525a62d445a6870b288138165b08b65167e2c4412b870b1dc531ce08c806f0386178c41d885f1c0a0ecc41e94e718e62d84588870b289931ce1058c729c0b04640e185e30ba2041c42f883d1d8e38145948b65167e2d8c3bf8e969c0b52bc42a92e9143e3a5431441c380de070c08c950b106e20f42e88107208a0ee41d78ba71c0a2d8c59f8b1104ae565c6d24e059752388c70294aaa08b542c41b950b023217440839583208a0ecc064d2f101924b145ab5583ab060ef4a255583a58a2d5c5278acd15222cb41888b42aae355c43888709164555c65bb870b1625542e03781c302323d74a85883d107617ac5ae8ba717521f24aa092e90c5a1deca3895829c472e9c71195199692433c58d550b823201bc41d85eb28fb2dfc962d2c516b945a65ab8b8316f62bec5a18b69162a335c0888483072e45a4495881f2a15370e11f95188b1316246e14f03847243fa666c52b0d9d046608c81c300de333442f947d075e403441d94710bf21a2c315945b107a180c78186cea8fb046442f947d16c22d5c5ac9439167e20f4ab855b78e16568612b8e631c1155c65b287bf10aa287466e8d551396287c6ff8a89158a291c84b8b630c721dfc79190ef0d3e1dac1ff835906ae226c449890710d6455c2438d1ca8fb01bc0e18119199a217c41e95b92b7a554ca1e947d2b41554eade94af10aa4ba450f877b0c520d548aa95709c4708fc1dc90fe999b04640e1806f199a4034adb8e2315ee291c5628b5715122ca41fe82e92993038c755891d19f23edc1ba50c987fa4322711c06f02323334add883d1c4540362fe8dec9c470fb4adc8c731c4651f4a5792e89c470d3cade820b295e0ecc42a883b143e28742fe891d21de388a666c83d1d8e33345238ac516c22a24a1c8b2929922d8a666d5bb199a0464ade900d172a563caa98b92a01b01bcad9900c98e72cec6399553167156f65db8bb9295e554aadccb83170e2e14ac695538efe4ba2806d553201a298c5528ae12b7156ee42f8118ab732cdcada8b04ab6f2dec5ac8a5315a22a5459795b515f956c6ada8af4aaa73b1caa995af96ae2ca459f8c3915ed554e1f6900d2aa6290c5608a85164e55f457a55538afa554ca1b8927123643bc6c08b38aaa72bcc51b8a79156a2c1ca64d55305d140365278acd15222cb45a18afb02220c4208ccba716ba01bca6495b1107a56dc1c583af1076180409e8b7f14b62b645c68b6f175215f480684830f9256bc50f92e92a820d74491878b0f1a18eca9a85c110fa199445c8118ab6f20f45bf8b8d169215f41aa95aeab632dfc5c682ab0afa20f4ad7d00d175243bc50e55838c56516c36748b5890615f448e892312220dcca9a85c10d421a8c06e81c7116927a647e89e8aae3380c488869f2b0555a611c8c26a9932d7403794c92ae201bc0e194c916fe56bc1d79297107a4d145d4918d14b62a7456c8b8d0d3e1f24a5581070afa4ba4aa08a1f143a25243c6878b0c76248c1ad835d112e55a42e055af96fe2c045c68b490afa5224acfc69f2b3720f45d455718bfe49f2a64cb5d00de434ca6485ff1ca9554e34f8910a9932dfc962cb0105560fb452d8a9d15b255f45994ee58776431a711cd81160d36fe1de90c6838756bc7e181c3175e2284acf42df907a3b020e1c1c32aa64b9423c95af05be20f46df8bb917062dcc5db83ed0e2a114496e4dbf9d824b1477242dfab5e56dc0e1955325ca178c2e8810708f256bc03794c91c4638545358aad15d22d4416f8b09062249f459d431186aa566a16fcae9155a29acada8b3b20ea34444958b2313861c146df41c3ab5e554cad882df175e2ecc5c7857d038617e45b8870909060c420e1c57d175e2d7c1f695af17662b7452f806f0c0e228442a92e92a82287c50e87950f2e18ec499887d1136233448381c31c462d2a0e1ce0306aa3bbc48883d103860b8c12d839685bf56bc16f8fc388ea2d8216fd5b12b5e55c47e18bb917222dcc3c783ed0afa1c542288de3238e18ec31c8a1114163a4c6528c89200a1af441090e321ee4b6c1e8866505be3f4a7e1d5712b5e20f47e155b38bfa3952ab8d5af2aa601bcad9957117721e3c8e38a17111217e48ec8e55163d55c6ad995530bf201bc6f695b32aa617e4ad7806f1caa1a5cab855b3ab5e56ccadbcbb90f1e0fb44248a0b194a215441e94aeab6b0fb41a7957cab67))) (q (q (ReplayFast.packedGroup 6 0xd346c055fb960a2c2470a8b02abf31c24ae955f7a48e1092afac6d306061b3aaf9d4ed169957c61a69202abcf0ef47ad49ff9d8227fc5d952ef966e4bbc59a558dab1a2e0aaeeca6715522b945fc552d94be2a8456e8bf8aa33011c02185d6a4bf179c8c24e3382520ed4ae18fbc86830d0413482b48193210408c86571c6603245d38857143e380c2a6d51916b9032671988670192153442081190cae1d2465693050772179c02b925f25e3215c41e94c49c67219c064854d1082046433a86730cae38cc41e92f128fb531442b52f1875e1cec781883b0b924632719c749195a1724aee40c98a9a210408c865710ce0324af3930521a64bc45888e33167d4c163a492d88193210408c8657019220f4a96955e8193153442088670e7657c498292a701914c16420854d00b251f42f59304abe34b64a3e552daa5a282a8a9d153170119565d38b1b0e221952af7cb2b0e223a6aaf6c785167157ae0988c28abd31e145d2550b869a0ff46648cdd12362524a85884a98b32bec62c8b2cabcf2dfc52d8a9d15b22d245808b330af70d34a0844df89c2137c293857aab0b56145b255e596ba2dfc5808b3307ce3602af1c74d25b157863a183b924bd577e6d38b2cabb7576c6285305a60a04a41da910b0205577665195db9a7233daaecca8f2729575e1d99184aae355c45dc8b1f0e462dca23bc4770bad5756ae98ba8a573104c95c55d3a9762572ae8ce032b9f2d246d38b32ab9b0d3457955cb9c5e215aae4c31d0569571e2098415151e0e92ae2c3050821350e0948d42ab8734e41d255c1808601141d255bf9d56364aadec23f2831483e75589110b320d641ab920e93ff2ebc58e8bb10e1627faaddc35910e556e65c08b87170a02cc58a55ab975e2ecc58e870b28c5569e20a812b19ed047e076811f01a53bde3d48ef6ab3f01e403b87b0ab2b01dc1208a5cab070eecabed10122560e0c12080f700f9554e36a827b0da150162439404aaa32dd43888b20aa230d34a889400a9831fbc43354ab8bfe39563a68e54a943121c22a448d899a12322a6c82710821532a00c34d2b4d433e7438be2a0db53045c7449b823219b432b849b16b22d84594943916ae2a7c42f8b650f7e214c50f89232a6a2d5483683af145141b632b8b5916ca1efc4298a1f124654d45aa87410bf2380c59f8deb15ee0eec343926320da014c4108c01162141b66ff934516221c2c7044a9f96c2217c23a449ba0da500424d885f107a56f224dc1190cae433c34f885f10ae287c50e892319ba126c1d78a29153e52aca9a9550953f0ebc514881f16f62e1c7348b688937433c42f81190cae215c50e893319ba287c70188210cd619b424d94a115a2294c9cd8cf3238e0fb46aa9079061218e454f83d0a943195c42b8a1f12461a7c40f9535107a2dd43a09552a19f046432b885f10ae287c50e89231bfe337486783af14525284a559535172a0fb47919551907a2e4aa55cb7707da3c8c41e8b74a9432dec5c3955116d1433e42f81190cae215c50f8e03093652845a292db219e1dec58b874322a9528641e857d10ae287466e8f970c52471a24dce05093617f4a30c743195928a62fc8a28a8a30ee43a19344a883217c5dc54018232195c42f8857143a33741f692d7907a522a836c1190cd619b432b8a3f157a2cdc596906f06124b5c410869f0d46217c59d903507da551c96d88590f2e18e431d8a1d112624cc47f906ca5af0464336866b20de0c245978b370cae4b5c596857d157a28fc42b8f97143e2c9c491953516564a9ca008af2a5af2cdc96b8b34a803248c48885bd17fa50027cbc3551f2d15362a68baca4bf08fc7818e41856e0acc18c827e95373aac2cd454d974e567c5d38b5d15362dfc2a68866981b32bc66e89491c8230322a6c1191ec63b5c32b8b33288233dc0ed8c290a9a156c67b913b075e2e342be925f16de120ca3086fd0e0620ec5d286011e06054c13c823f29a1497e2be81070e8e20ec2ff85bf2516262c1078cdd04f2471c14f925ea883195ca20544d8e8e56aaa20cb8d2b2a52827cec6ff1de226f47044a9ba8820dcea26865729563e74410837316c21a843518b57158a291c544885f16ca1efc4298a1f143a247466e83fd17c635546c191ed0a3a51421b9c8210cd619b432b860715360dcc5318ae1255e0c24aa392db10ae18e431d8a1d19ba24cc83c93a1153f226c48382e286e7181c32b8a9b0d3e0dcc41e8b932b062dd2254cc7b2a690dce303865715360d8420588210cd617e442f88570416287c50e874d123a337449986870d021a1454f83f3238e1dec36786d108d212a422f8217047a08cc270837300fa010406a818303712a7e35186a10d2e20841b08add1542297c5d98a9f07e629cc83c863928a15446840838e9f3b513432b951117062e447ce8b60aa235134a5586572a222d64a1c957d16ad55463df9550aafb55f45aa9583aa6a248ca16557d87fa0d8442f8b6508ea1efc3a08853143e2444763900d29922bdaaa8c70900095446a268657069e181c54d8f9d15a2294c54a954707ce18e431d8857143e287448e891119ba24cc2c185810b2641e41e88373112e07f44394a9b869e2b3452783e72a8e4b6c42b851d143a33744998a9aa95752acacf8ba6aa17164c1b749d7802e006c00c89d6a95751345ae8657069e2dfc5c694a18afa) (ReplayFast.packedGroup 6 0x215c50f891d232b3b1c8ca57479276329449f8e0310ae3f641c857459c060e3c5a4574380f201ec07f801d04915d06b9d9334ae7f2cec6d38b50ae7b18b480a51278bba449c617573b8142076cb9ccc4f26dd5cde2d893c9019a007cb3dcc2f2a52174a3c8c5f72cf502de3c880b6896b248c70184b4ae6b0084b99c20f1f515cc61368c68ae5f088c38b878f228d5cb623e848117b95cae217848a89a3134402c537b8cde4deab94d1a90d4a1e72b93d13d06a21e74b92c6a712915c8e39b96629e9b3d346f45721968a4f445ac571f898e11bc25185a722f15c763158d7503064aac1389622ae37154428051fd8846109419791fc89bb124c22f84dcae3315fc2be8b8a88b7124c22d57179de609b495a57159a564a0410e87e919ba1a647588dc123e20d8c2028949112e3f543545713817e06745f85711ac7a2072b87c0fd075e21e41c283830d9606dc2da534b81fa0eec2fb934b02d15c362e881272a315c2e42b8c192a7d22061fe833b1102108a913c3fd1b060ba49138a16ae133014b83ce0305d15c1659f8f99164d5c0e5b391dd16795c060df8390adff1a944a448e791ce25eab6dd6db1711502634c877d2812377a9cfd1c7273e28445908b1d16263a4c6c656fd84821b421e5c01b0795328e6148a8f19455bee3169282adf31cb48aa4191837a064482656f795ee57f459456f58f161e3444b49e58036005c00c89e4a3c31e548f056f3a2223abab78c1e708515bbe1148374addb1a648be56eb8036599a8b0cb8d16922ea45808ba506aa50dc34c91609f5f3ebc07356e98f562072b73c7270de5577eaef8b428a9b15345d356e5989e1b3a650cca11051546600b9518a82f471c5ae5039a1b2505c81c4213842609dab71c89710e604541c855c1802e57026e6cba71b9a2e9217ac2f505a55b8613693daad370494b4d5253807e00ec9298a94a3cf00fc01d91e715295b7e38f872116255b76160876ead6b099cb09568da0a62f04b5a8bb2a0a73d548298b24ad175a2c5e08bb30e322ddab45d68d2d162de2b6dcb7908a22ed2aadd55b16fd5b665ae8b4917522e943c293d0ad1b1c4cb4656d794ba08f403e43e987d22fdab6ac7292c29328e8378ca320d15b4e01d8eb8ada31cdc76956cfa38e2d5ab66d69116e65b2e38c8bae9e872e245c28f4317015a16b428b5ca16f1ce485b56c988f21be2b63d69916e61c7c5dc4ddb9bb62dfab62d011105559a6b34953ead871cc400756c18f5e4fe2b5fc701174d0cfe19f874b04c608bc15756bd9e725aee1f68b5cad730ec40298340a1eb2af487a8ab8ad6f1c045d256b58e362c8a9a3c06d268d4d8e3a29362ad671cacafa4c1f983e308ab58c493087d5abe59d871316695ab602a84dcad572ce47918b3aad5309047f656a7971a2a4c5d256a58b122522b51c82307a55a862bb881cad3f5a44386870f0f3e4554589569d862e20728e9d0d923a64c02b4dc3ad07455a66383870d16ed12d62418da91046301223bc479096a11dab4bc34304760adab4ac84508455a4e11b86d0ad231c043868b70982f373460b9352ad1f0edc9a25415a82a27ea292c5511d7e1b3cacf8524ad1b1c7c5b8568b8e2a2ed2b44c6c704f55a1e4c48b12ad0b3b3c5a45683977e1e145da56818e321c6c589567f8926136aaf8c43d0de5462e1369394a18337fc8c549ff87fa57c2428c3fd10a20d3486041f3a8ae27fa0d8c1f3035a06c42d7567d8e2e2f62ae4d5d925665722b3dc0ef0b614cf62fb921b01f60eec99e85f707762f1c13d883aacf31e3c5d25677971a2d245ae8b012ceb50dc506c3ed141a249ab39c77f175159c62f98d10acd33b1c508891d2cd22ccab37d221166546568ca8b32acdb0ee47dc566b872234649df4e119c22208c8b5554daa9a2d82b34c3fd06d938462418257022238449934ed38fca3b4ab33c4a32c2959966138fc1048601ec23753b38bc64ecab31c26d07664ad47795635ac26125c2b59634acc31ee45c98de316e9597e5b28b1116c64f5c594565d96aa2d943918b10acb7154421e9614acb31cdc13683b326461bdc60e8ef2a7134e2453a56578d0620eab2ac77b0d9e3b02b29cb651d9e2d42b28c3bb1469376e6ed8b8cac9f536c0f9564da9fe108ab25c49d0de5592613a86f8ac8f380c6d356459aee0062717ce2f10a5590e3bd8fe8ac83155c2ad86f2ac7f17f4af3563d863a0c6437a563b863e0c8c37a514da29a2e52b1ccbb316122c8c00a8b76ac2f585c5c3563789424b92b1ac5f909c20aa441d56339d261b0c1b38910ac434a04b10563196ee1ee45ba562f99ba38d27a8c0791ea158b69148854ac571a643dc9624ac53585469c8c1d0de9589e19487eaac4b1da4a108854ac47011402386f6aa33006c00c951894130cec5045621a00a2dd2b0fcb35069a2d2ab0ec34d1691586e37b86f3064e1faab0cc73704d61bdab0bc7b91709585637b92b30de515462aa85510de5584e37a85590ded58461b98c77985231da1b9c3b32571046606483730cd2210408c560f9c2a02d4591560d8d3e1daab05c70b1bd158267498f68ac0f0cec5875605869a095c7a456038e164902b00c77b2b8b1ed46545271ab3e57126b0cd6116e249c45d755ff9e0e215a24dc0211f810dce064882710820dcc24d4c77876631dc69c83a28a4b57d4367852500f941b68368b90abfb)) (q (ReplayFast.packedGroup 6 0x1fdc86d83bb0e5e217c0af8b1b174a0a1c6b78ec5202a03d42208a691d7a35dc5b78a5108e21c7403d8527068a20743da87d910aa2ea450f86990f0a51b23fbc85f12ca057c87387f70be617742fb924b070d3c5e78b8c048fef25942ee85f30bee1cbc42f862d02be1fdc01091ad087216cc925c0d518891fde7d487f7041e0bec1818edf2359439e4b285f30bba057c397883721ce0df41808a750fee45860108fa8a1cf217c4b285f70bba20dc0af838501aa17cc622cb4916022e34b3b811117323eec8738ee097cf10e48d649658e5e217c0af9161252616dc3f78a5b153a2b6458d8b0116922dfc5d297490c0e21045ae835507da029431c8965126a24fc50f83d31c26215c68681c523f925965a48b5d06aa2c045d28ad9153a380c4b2968523d609341298c4516de556c025871d097e130c925853717cd02965a483552dd6551caa08a110a8e380c8f58f2f01495d2642f815f174a2dfc9618b990afe5bac5088a0b1d56329442a87b5205a5c765bf955b0b315baea9395a59d625692ad3d54719062d743c295a5907e2ea28b0c85f02be45844208f89258656945c68b0125fb2dfcb2888572ab64bf450f55a590be45844208efd1f122e345a48b991bd6560e4918a1f1cf54586397815f10be31ccac1965116362d245ae91610fb25d2aac1c85f02be560c09e8b8d153a2b6458d8b6f16922dfc5d2955b16ba0fb41aa95a5126a24fc50f83d107a6109442a8d0d06260642ad2cb4916ba0d5456c8a9d14b63aac701892312221674b42926920ea487434d80bb04a621cc08b88a2ab07217c0af872f0c020a1aa56cb4316f6070c5be93a7ab4a3eea77ecefd2e322dea9a7cecf29ae0e52726cb9b0f0a2e7a69fcab31715171e5a181c30729131e3188ca883d31144436415f90be057c11c8fe90e5e3c0c1dd83af14ba537441b880703d23db407e8ec483d353740f480fd0b5d07a6a288b1b2e962d220afc72f098e007c42f8e4d0b8e21e41d7966302be3e9c98a8d3f093e10e424e82750c02016436796eb03d21eba0afc85f098e201c0af45c7898e171c24f872f098e171c21c86cf100e4c5442f95831691171e39796e72e92171a77ed7191df946ae22f84931cda171a726c4c70e5e5654892846500fa1b3c55580fd106e36ae2d9806d0705171e8d596e6898f171c397962328a23934050809f269e52b409582770dea1bdc40384a30d9e131c6d5534f9c9a027c05085c70e5e588ca2895950f5e01f436784690a42128c7f086f704ee569cba688429c9b171c397962328a25654959934f1c9a1ebc03e86cf08d2524c76f80a306894d3e37a96130fc2005a959d6e70fbe5b52726c72f2c4603c403c85c728a21bc472683af077609dc09c80a32c76034c0c0818309fe4d3c4214e4d8de203c403c94510e5e56548598383220206a499f80d31c9a3b946af8139064a4d92726c4a323b6028c2a8862b068a210c3cf8ede8b8f1cbcb118d2f0b8e3934b0a80172c524acc24c963d2c764e9c3bd87af0f3e1ea4078971b2e3a20dc2e583830352034ab8ec72f10be03c49598bef049a4a4cba78107226e1734ba988432e3a18b45a48395124e33745ae975787da2132baad59710a95d4e20483e2ae9f034c2e881830cf54e9e40e885f0aed39363978d2f28a2565404f812d068a3934ba894ad210a15dc9d345c78e5e588c37a86f70f6a1f849ce812d18a25d44a5687af2e9e171aa56c17b29595d4633890958bc617422e3c72f0d9e126494985c7212a436a2e3c12d0bba20dc2e3846f00f207dc0ef818528e15d3e09684170832077442085d10bc64b0c5bf8b990afe4f8e95188549c9b04b437882772e9e4f8a0afc7d90e5e1b3c7bc87e10fbe4554aca843908be118c00d86f700b201f413b8879075e536c0af8e4d1ae204c4ba7c1dd19ed057e092815e83d304940f4815f81ee057a726ce4d08be1802ba6c12b030e33dc069945301e214ac03e5749900e4552ac1c24d171a0e2c39780210872124c73686cf163609dc3d787a906125d241ca96850222560c5805749831e2dbc5c68ad9153a296c4938e03195e24fc50f8e1310ae34347748f8917b63dac5fb8b7f0afa317a6d5c85f10f22d2441d83bb16022e3408887b510aa287c7018923180a0e544118bf1849a36ac37b428790be21e45a4883b07762c045c68111195a2c6c56c8a9d14b62e94ba487b50fb20a1c42a8ba9143e28743c286991c063374654962524d230141bf8dc103421464218835917e15d2642f883b10f20eecba4574b96022e340888ad9153a296c5bf8f59127e284450f8e1310ae34347748f8910822d74a9383ed0c7247f2ba4cb4916022e3408886f5049a0e547018a1f10ae5a867c49677974a20f44208ba90f0a59da143c7b50fb221545d48a1f0f0a1a647498e031ed21b0c1438394a12b3fa4697823906f6588c84a9615002e12643f0963d2d41425609690950ba158763a48cacaba32cac8ee8b54ab87449c62780a1266946561da8fcf1f7a04a46ae85570832570a7c6c3fd152d3e1642b9647143d336e7c28657185e041c7c6953f0c5a3b1406a95cf19b646527c6d5d114213e162ee974901aa16bc316970a81ff177407f85af0b6214ac238801f08723e1409981db0b9d03fe2ee8f8d0cae4dbc61780cd279203fc21c807908e13e367c680d516660ff4b0e836eae93) (ReplayFast.packedGroup 6 0x576c765804120d229a49cd8019002e006c93380230dfa1ca43a092af2382275a053c04120d2006400b801b24ce008c4d4918713a2029a020c9af20de499c00d8019002e01041dc95d90e861cdc53249af94d24e6c4f6801b0032005c4b98041127200dc614938918ee3b2c1a693212e1203544d783bd0bfa05929c4c019002e006c933802320d20cec4e8933f90aa4bf67d992209cd3161432d8e6894d329a42f189ec94d3006c00b801914d145ae97e8a289c23384440f916aa6770d34b84531f8bf24c7a999c01b00325702990c34d219128261fe8a08a63f1d1c8ae52fd906a1a1427052f181f207bc0b0526790be27b2925c5872dfd476e1dc8044a35b51d441d518f8b62439e2958ec49a3f178468f50db836e194a856c12702465914021509380c2360a847c5cd03b65852838c3e52431259602283af12c941061dd8e271f7a073cb274ffb8e2a2df422892c325f13d8e24c8e0f215a153cb0d4f61a6763132785cfa71dc34ccc37b4ebda02640b409393aa9adf208c1b74d6ba522127c136872d2c265b8499096231dda4c7caf54c6b87220d341ab839504a65412622c3b31eb5067666e8caf0afe4864423859905de067428d889310fa01ac458895513aa31ac6b580e706ca3114b9489489ad7002c05f91b908ad31ae657857f0b32146c4a3845108861e7462280e7017e02f44a4876325e9311665785990a364104b93886a983f3b142d8846d0ca129deb44874e947317dc9a5933d200e486c4c9c52b0ca116968a3918e850f3e9c24f90850e523db410782a12cc9054e2f79104823f01dc32840a5808a0ee41d78965014a17cc066885f02be1cbc5d282872dd63a7c505865718d5029602283b9075e25941dd80cd10be057c052884114b62a7456c8ba516922c6c5808b6f17325bac025871d1422282c50b8cdd1d2623dc7018ca511124ebc42b8d0d0cae3e243308c2f0bba041c66483951042094c6e38bdb23fa10045fb40a5808a0ebc1dd80cd10be057c08f8607174a549c5ae8b01142202947018188823f01141d7872f0776033442f815f023e054ca938b5d1692107e66e907082a73e2442b8a1f143a337442594b329aa2e348eb87d902223d6208fc04507720ebc4b283bb10be17742d24045819a217c0af872f21b6047c0a9841f00890fa61f583e8808b195c5bf952716ba284450583ed1d56380c6528c891326181c51c8b8d1bb6379406a88552ab61ed4b288189070a51c41c18301267e5c5c3158a75003a011251cceab16fe2b6454e85e72e3a207c41188551a1a0f44189938c93272dfc7c48b990bce15fcb8e441f82a6047c86d885f10823e242f3899316fd054e08f885f16fe054c86d80cd10be35ac20f899390be057c5d2811f019a210441f8b99175215fc75880612e39054e0af885f019a047c97e8152925f31ac4be41538b6e057c08f872f019a217c0a98b4916fe551c5ae867d125e284475589231bb63fec06a8107119229d2497c85f02be2e9406695a48fef4d54614467d84e6172695a83a082a716dc5808c731e16215a08fc72f21b6033442f815f157e177408f8b49174a2c045c681112d42320c42b8785143e2ea43ec8f58823f047c86d85dd019a217c0af81531f12569c5d245a59f12215c50f8e03171a06265a48b01286e2d720a9d0db157e1cbc42f815f02a606243ef87e10b92008400d8a770bba296453a80d50b4a307c62245c994b2177453b96231f5209ccb9a924b0709062653b85dd14b2062437a86f31026476c251838101420e144208a390b4a18aa0c4c5dd00421bcc37a8439093a172433e8a772ace169442081890c55172653b85dd013e09dc60f85a52acd054e86d85dd14b21cbc0a984d5abe21544933415382be139442f87b50fb221042e440cd90be057c397862d0fee21e41d780cd157e17740a98a7713261354420883d183e139449780458dea1bcc139843d0089307e847945319ed13563fb83af02be03340a98a7713261cbc43c85dd14b22afc42f8f89171a307c95a841504e6011453a80fd10863f843ec87a3087a1de426a901905ee0e0260fc3af227633dc139810714ea035453888bb194a23e442985c30f6a3c42538cee11601264e3fb83af02be03340a98a770e5e21e42ee8abf026a576c1d287df04e6592c02241538fee047e3979662819b1fdc397885f02be0334b3192c310820ebc43c899302a60e9467b811f04ea523a4c9d65110f217ac1d783852e6a29d208fd2c310820ebc31683a519ee09d41398ed7083618ac08f883d09ca011421e86f3125f1ed42e4cba9174a307caaf40cd90be1fdc1d792c310821cbc43c815f2e2e033449785c90cea29c41d240cd8e5e217c31687f7075e4b0c42094712e2e057c315883d0aa203341d282732712007cb8d807b212503361d7815f0e5e0334b22827303b244ea066ca75019a4e22497c3af1ec63b5c89d8cf704e6567400f8f608fef217c0af872f0fee0ee4656892f25b21774961884125e22e94961884116ba181c2db862d0cae51c4315883d09ca2ea4aaf86990f0a284c4e78c230ede151c15e8a9d15b25204b6c492f8e5e1fdc656892f0bee057c42f8ba5258621045ae8b4906aa31cc41e8ba92dda557a497c85f02be1cbc5a48b01171a24bc5a48b01171a04447dd9677173124be0888993124624bc50f8395102221523fbc62d12ca)))) (q (q (q (ReplayFast.packedGroup 6 0x156cb444759958a2a24048450d8a7e0b04483896f0122198428640978eb2358c5d9833b1a5a2e6c66f8097170218c441f979f96be530c1f6925a812f0cec6178657107e2d7c1f68096af3b2f8c50b88892441337e5d9833b1d822ec4801952113be277466e8ca524f2337c5c04ef78e7a3bdabcdccdd128e212c30d83e502d60f8abcccb210f0a2c72bcbc6a3129208143724a6594ca2beabcacba11cf62e52bc9cb231b2a2c82bc8ced708361a5405085789dc33b843794389876e0e22876c53521d95e3e08893a6af1b015c8d2578ba26e14946db862aa34b0ee411f96f9056e0bfc8d25789aefa20ea8d2c23f2349137e26f85ceaad30084ab44917922e1862bc3c46300f95e1617d8344af0703dc1d68382af0303c404c525d898a4972bbfc3bb0bfa42cabbec5e310cd5dee2fc85e316d239a45bd4d058e460cec1f68d0511655de639b92d8aeef27c43bc57758b563afc315577384da1cccbb8c3ab256a4e92a65c5f32651204ea65883a8fbb052c0a680bb01d1126eb0986f71f52524c24d46ed8042007440986ed0da11f6e3ed87dd002d0fee1fc837100660dd41a983fb23015dbe0e781cd07515db68898846aed71ce41d9883b276317e443347c18dfe1f049d887faaed31a5c34e825e803324fc50893011aaa0062266c78f143e28747498e031246337460284cd17fa35548f0837f10420d5c1ac8bf723022f6c63586c2aecf2c245a88b952ecb04447c14e3590aa2b1c50e863119ba2e8471a8b9a951f0284547576396622cbc596865b0c62320a559cab31d2e2d1a224c86f08922fda7a7c7e31e9d5d8607c81b70b5d0a5619d871705295d7e2fb83bb01f60592baec4a12c824dbabadcb7716e238545b9525fa4be015abaccc7b05095d3e3df8a4cae9b06ac03e574b8bde4e3c2d7904f01e703cc04c4e0b869a382a0b9d0f71a1a0f4c0e2817317b55d2670a940f1a895ca642f9727907e537aa7ad4d1070629d411a840e8eeb1b3c3bd83af1e0608fc9ca918d10f204d404c85e30bba172c08c843f0eea53d2ae4d29b24f153d65d38b7f17322ea471c9278a72b0ebc8c6809f03b209e489d52398afe485c2cc8c5f01c2036c91c4fc9907a4c943bc46a18d423f229b1d395013e5722534c46b26c508be1178a6929e95c5e249970988ba136ab7fc01704e20b3c3f2832aaddb09c47bd86f4add7127cb50c5cf0cde5a225e6c471179a0262b47c07b059244041f156898ba6423c2e7538fa65e4e3ab42c0172cef19c42e8964f839a1a52b25c5af268e4b4ab11c6d10d9e0904236807cabb303f432585aeab831ee458355a786060912ad2d6412c29559e3969344aa33359c52f54db84ce0852a6ac7e5002d523e3188b8aa90355dc69c546d8dea584c3f549318f722f0204dc5851261026604c809a813b23e46528e7b1566170204dc09d0136005a733c65b0b0a399a3d0c65b1d0d147e3ec807b0f42207428f946c941b2834767546d907e51b43bc54758c623672a36d0192259514e1368733225951263f087df002d4eae00885d6a30f2c9c5948ec7230e24229cdc4971eed4e3666e871b17b621fc5fb89db0f3243a43eb88472713145475752cfa8922d82957cb9b0e2e2c62955c3ad1f79499e2d585af08ce03f403e51c18bda415278dc3550ff61ff42b18f1b23d62f6a7a5c7b51e95048e69785cf0ba2048c09396452781461e6528be910ae16e483a49af8bf6014c4d7515d803e4f22870d4db03e141be1078276a0d315fc9674f839cf631ec7dd49318cb624c473d4f1586aa2fa41cb86dd04b23f544844ecb8e8a5a3a60ed6e11ad609b49488c1d03b20e9274ec03b007a2b6c542417390de05cc1e949f38cb627ca731ca4d168931c63918cf112ce37cc63884be9cbb475c8d0885499471d04516846b2056138c34690a498ef2c841d98b4e988f1fd42154c29a1c22c620fac1f503712b8e29685aa951f028c20e4a6588a22be24f2c3af070527463df93a69353014c571499d8bba126439a8e9f09bf3e0c26f4995969e36345a549739e2a2e02011c71b1d39006e31c878b108d00668f08bf6802f26a44fc8ca51cf2005c95592ae802f010472e802320d21c3c41889f9194a006c00c801710ae25cc9cd8da513ca39ec41e8994932f012c96849738cae54622a1c8ef0fa6150c373493990420d441a988731f8e228c3ea86e28f6f17b48ae43cb8f6e582a1d3c9f917d2095c50089c30e1e398c371434785fe0d1a023c61d0a22211a01bc99d0a3a224c31e82ed188d008e00c801b002e299401b89d1004500de00d8019002e00dc49c89731352345c1748281008e328c20e404794ca011c95787d5135227e46528d0d10ae28144448be913f624cc66e801b0032005c4b98939006e0e9c76583cb132e0d541f6935f23ea10941e988a9151e06421e5c3cb107e2792547c8f917d23014088882306b20d5c8b285c0874f26a468b801b0032005c4b98939006e30a454783a707560ba483743cb935227e46528d951b4a0f2c9578047935227e465280190036005c0238a8f0e6639e437c4a6985e60ac2532c041197639724f6c7b50ef126be2ba874b09c126a6020882d1cb9029e48a85be808330a44d7906f2bb63b2c00c80170036499c0118047008241a405389a91e164abc3df870b13af095c42a8f4900e3287c41080709353029c61489af20de) (ReplayFast.packedGroup 6 0x31ce0ee962895471cd42aa4921842e44d2322c0fb231118862f988128ad7217c09644c5825a061c3e4885f174d0cae2ee961c825b061c09687ad065609ec3a7892083ef3c040fb895c865704b4760818706560ee41d992ef2be60d34433815301aa3e32195c867025a17bc41d41f78cae11e49b74187825a061c2f797cb03ed08be83186c483ef04b463481870be6015c2f785dd045e20dc0fb431da8921be20fbc73703ee219a117c187025a093413685ef166617bc5a485ef18fe249c7018cdd07fa2124af484d283ef0ad41599161068609220c3c1870f6a04b439b92130766420c634831d10ce1f7c0fb8e95045e1bdc7598fa8845f093411786571c5a21047638f491f025c12117c24d045e18b44208cdf2a7d08be2d7908d2ee907de0c3873724260c74433880d03ee0aa437884e083ef1cdc096818724260c74433880d2e2e203ca2483b318d21ed484186f7098a210411781f709960cac158862d042e59a2117c01d27923de423384cb045e19146ba807c898b1cdc09681872426219c40783b30f6a420c310832b8b5616bc26580d510820ac410b88551d8e287c48e837116650c760c3812d0e6e484c1d9908318d2054c3a7863f10be03548468f790c563b0442086572c82402433686692b4a3b1c135831d2926132c158821710ae287c48e83710655061e09692130766420c39b8c691d1e31cc2b580170aaa1bd4379824d04ce0a9c2498099030e131431f866d2ee9131643381f7098a20743bd88411546337e5088e0319bd07de04c81870b5616c455594f903ee2104310841703bd15ae24b86f9055213842b5856d10cd3a3e0968e9518e63a3a74ad2130766420c63480ff0cd218fc8514e8f825a1cdc90983b3210631a474788670dea1bcc1538e950142128c759d49322b93a5600b96410aa2127476f88410ef62944763942f0b6218b406a953f1f1a282c0959187165d3a3e0a9874f0c7e423477a862b1fce5904336966698d317dc4a5c3bd242504b608c812d077a28d408c873718d231cc69e894a98e709ac991494b9296046439b80172c82046439b812d1082252c00b896f10ce476c697855118e525be1de896e929704b41de811912de0464096894b18d21cdc420886723b63a3c32b947c9d1f028437984a3087a31ceb6c816b0c5618b47638ba9174a1a646398eb298d321043da8c6910be3a3a4a5c5eb024e252a747d4c510a931a609683bd0232219c4b7c5fd242515564b78d36825b04b408c8c691d1e155485493850cea51222aac8410aaa04b474a832d10be557c50b88892cdd3a5602b8e8f0aaa04646349723025a1cdc15a885f10823b1caaf8b4919ba20dc6644e8f908204642aa97231d8e04b4126885f2abe5d145084c698aaa04b4420885f174a557c5088ba90d322dfc82d8b8c825b155408c8841025a5dac7608c691d2a3b1c19582d981c63e32096c12d1d82155408c884106563a3c74a82d918d331a458442d985b2038c8ee8b649d2b2d5cb0b92e89d1f400c9748b5e98d357049748af685b3038cae884510e2a0b62195d03325d22ca216cc0e305b247745ac42d981c615f467c886d12fa1a645f497231d2904b616c801f003a3b042aa81190e6e210443385e30cd22f8469696372766015c0968417002e09acb1d963d06560ac43da824900f601dc280941b09f318b465442d9908231a408c8e8f2c323b042aa97d10aaa3b043d681190e6e31a427c8e8f2a1e0084b0c931326462104379849304d63f9c16c965900ae40ccb5a82b7065a5e72b5ad0331d8e085c049565990820a84153840b060e36dc315816b2e4256bc97493d320654c4e42085551d821ed442a8a1d19ba522c5f19312ac33046439b96591a7a028404f87ea9d1f008439b93c12b0e586437b826d1d1d543e2aa88412a1e5f22634c1191d82155439b884101325ad413386f50fd60c74b13809f18d25aecbe44c698232026413387372fa6178c6348d2d00ae04cc1d982b4afa7046439b809904ce1bd43da8841026a3bb4be8c855143a33748e395af16b11556be8811923b6219c1dc811921061cdc8ed88410d0617e4345805727e2026427c94710c5513e627c8554afa30ee408c90830e6e476c420801f2f9a1a0c2fc868b0bc651c431585512f9f128cb0d57cd82325f2e8ed8866af933b044248a0b194a407c42a565b8bf2015a4cacb51132a2d02af8c3b3242552265b28b9516122d44a1e948897930ee45e445558aaa57c4b8d5587893e1bca2aac5550fd6561c04f965aaf8f0c9413e57c596a25f0e42f8b4893af1b64586903513ad5f061a6838b1e920ff466b8257158e18c458c504d9416285c652888910ae343442a8429033219843e3904caf7f0d3491357bd97ca0ff4b978a10a7bf1d0c9ef529fa5864a7abddc63111015ee64f1960a97ff40c43198bff11795ede3cb83ff23315ed61058af6a40f0ff490357b38b3632f447d525f8e864b64af083b924bd5ec61338c689d1f40243f580a11d1d4d662769358af5f2e742bf8b82af5b2e6c2bf8b80af572c642bf8b14af532d142c28b46af4f2c4c58b8d87163d5e96598857f16595e8e73d8b2ea28f24741118eb7228e2c4438e8b54adef2c845899429162d034e0698098a06f2cfcb7b8b56825740dc59a40438256010abd0cb910cb62e7288fd11f1735337e9a78b4892df179c39a84992152)) (q (ReplayFast.packedGroup 6 0x3c3a0c1c18301313c56781978107053ae65ab8b8716862e0c1aa947e99fb539479c4c75846653da5e6d7b515e52f262be84349433345c17447918afa493a239c45f2cfd0e9e00b87e31abd0e4e2f0937a871b207c42385910d790b7e50089f9074e270c5f488f907264c9c08b881f104245d450c8f2f114505a60b485fd175505a60b482df02322e842398b7717720e344c5879110170a145ca47918f224a4c4058b3a871b32bc0b482df02322e845c386310afe04f45748aad14d62f22061c821090615fc4c589bf2a6a31d42e080050dca1974061838d062a3ae2081c129076a0164885904102052f260ce859a8f231bf40b482df02322e845c386310afe11cc5bb879116a22f245e69547107e2d925e6c16908e62ddc16f8b8702322e842bf86310dfa1e445a88bc9177212a45ca8ae9155a29ac32b865f0cc21744083883f16ca55045e687d511452f3667995411e2a282a5e4cbb915d22ab45358bbd295e43ccae98f95158e32a450e847d080233f4b7a479182d22ee42398b7705be2e1c08c8ba109522e544058b3b10ce1e440b48bb908e62ddc16f8b8702322e842548b95255618c4aa38b65082a38cc3378fcc8953196c2548e7a901729ac5748aad05be2e1c0b48119174215fc5dc86311b062844701951116a2282c652922510ae2e543c8c6571f990b7e2fb82df16a21e4459d880b1742219c5748aad14d6441406a932090171e4459d82df16a205a45dc85f715d22ab4535880b172a161432d8857143e380ca88480b96a22cec1a68ae9155a29ac6648cdd1d651e462fb80fb0b6211cc16f813b0f2203ec1dd85f721ca45c45e4823b01321184bb0807c8f2317dc00e801f0f22524490d823f0a562f3209dc0fb077601649a5813b1ef2202c236917127220e1209dd75f077617dc71881cd0f22401c09d42df8bee0b7c8318bc71675418e16f85f720c62e5482d8866a0c711cc5bb81691772120c2db836105be17dc1da883b0dfa2eac3a79795143e37fc4ae8bbd20c620fc3a194e685bf17dc1da883b05be1b2c8548b3b02d211cc65c8b9521fa2e842c287430dfa196c1058b65107e504a854c0fb29a10b7e5d9816908e632e45ca844116ee2ee416f8ec1295e4b5216fc47302d217dc1da883b176632e45ca883f05bd32e6094912685bf32e432b865b05bd32e65bb8bb909061c0c65c883d174132e62c28e7b143e248c6ff85c519725d22831c1690bee2ee43a78ba120b62e5432d85ab0c5a551c41f8474a0b74f1c7e644d1af362872239d4ab164605a45dc847316a2095c5748aad14d613447f38ee516753f9eb838c7e89a311cc591816917722d442688bb3016a3d2e41f94ae93530d347a5447389a22c8c953847316762ecc11183fd02d22ee438289a88d27460c1ba4473975605a42688693172a0ed42ff887908e62e845918bb9254e2ecc382865b2e5228743fc8e8f907e2ef25fac3db07011a4e1da85ff02524aac8c6906726f6204a268cb6507da05a409e869316ca082c59d83bb0bfe05a443c84d1174211ce239811889a34a9c2ff8b6504162cec43c84d1172a0eec32d95470c5a18c45c380fb29ea16d426c934a89a32d941058b3b07760fb42ff8169027a4a4c4098693025249641d1937b231a09bc76b95db0baa1344abb469396ca2c8c5dc8ae9155a2d44ac2835504ae3d244938e030fa61f54499893f07a6064421242df80de2e820b4cbab02d23aac4be8ca51d1e2e5409e85fd0d262e1ca1e843505be5dfc8418b2320b63aac5088bb306fe35544c3888912fa32945748aad14d62d94ab983ed10ae18e4332889317ee227c46b832f03ce109a16fcb8714222cec5f183fd24322e8483182de8d2717f43498b3b1fce2fd45d9469398d205a44be88f91d1e2e54b2883bb267a03ec02c8ba1214605920b4c693167659441dd8bab0bfa484c02c81691c621a3c90d41698d262cecb2883bb175617f490980592efe2ecc5bb8e8f172a2e1ca1e84511bca167431880d5174205a40b2884103de07b4a7a813b003a29d2851c1071f751a4e1b08e8f172a1a4c5d98bf5170e418c9128ba0a0c72104a7383bd1eb617f44334bf586c23a3c5ca85f718d242cc1da94e717ea416e4208e7b17411a4e3498b871fcf31a4591822306c2539c7478b9507fa219c4208ba10cb63f9c5fa88569fcf1aac80686fd135316944a5c83f1d811a4e1b08e8f172a2ba45568a6b129611042288b770bfe219c9128ba11082539c1de976b1352014c5a8869327ca4c824a5ce8f172a15f42cc83610c62219c5d085fd1082252ca734f4b84463cfa747caa30bd63a3c84180591e963de61dd85eb243628e43478e309e973a3c9498729176617ac37e8b77154e2d445c384511e9618c45d0884116ca0d541f68cc919ba4b5a7a5cbb3083e20fc5de8ec10d32552c758441f96ca107cab94e8f954e2d4459d834d0bd62ba45568a6b1d1e42cc5d982e907fa332448e8cdd1d6621245c38cd32a153a3e1de8aa70bd63a3a79fc2e907fa3cfa747c83516462d4459d834d1992337448d8e8f1766088c7104e8f96a22cec5748aad14d63a547478eb39b064c84316905e9d1f3a3c59d4e958042127c7854e8f984e085c7104cdf8e6a12647a58d36954f0ed42f58fcd17aa3a3c5538cde9d1f17ac5ea84a11f9a07747194d75ac52584cb20839f2731337e9e085cd1dd9) (ReplayFast.packedGroup 6 0x2d545b0966f167e2d945ae847515ee1efc42a84b5143d59be54f8c452cd717bc5ae5669a24e16c2b2cc3b32359336e2ee961d10be336a54fca9f16b958662fb883a88eb2d8442f85fd077a3d6c23a5613843a165489e5603937232f46f255e98a8e0c3c44f47938e2a1e4c1109004abcb49649cc82690021137e2f38d1100aa383c39a849909be1a1497255df90be2d72ae8c63b2b6303846c24d51905a27ec66e86391aa21e42abbcd550036224c8e78854aabf0254926d0e92499543e87b8ee917f1542632b85cd1456214a0ceccaf033a485aa7bc35301ba0dc22cac81f10461652a7ac8f104bd534681386bf0d7a087422454c597f6588aa17c5d91a5a19a431f951d285d0e5e5088a0b1c06329442a8811072d524611994daa907176c994547d89321784b50541b8cb6551aa09c1d701a54f7e02193c582f6034a9e0c5f10b5e413c077454b8af2152c33785cea7673dbc30588469bbf27844ee8dff194a38946ef84790cae173a9ccc5e51f9926062bf898082072a9c0814bff81c22ffa993c34d2cd522ceab888b28b7f16dc2df47c18d2e1f028a3c281228d4a6e014971293e71a7c4f951ab804246aa7cec6971f392f9e0108be6a4870aacaf2519d8e16490a4b2c02127bd062eb4f969881eb476c4b2409981ea02620c0c181013105ee0bd8098830b061404c412f825e0262075c0eb013103be077809881db03b404c40cf819e026205cc0b90131007e00f818a803b00740c54133803a04ca09ac01d026904de00e813691672c7c5828b7311662ee28cdcb190c622c5281bd09707da2d6c3188b5699ff4a6c90c4c9d892a17a42ea477581c62142317c1e10d29131e2bf862f089a39c2078c0f90c9633fa061c83d0f3e1dec07886c71ab6131c0618c9d0eea05a264ecc9d0bf231142bd8775aec64e643ba4c9d8e8632746229037170e2e0cbbd8b7ca06f40dc8cd937b15f22c147348afea33740dc77e919b16620ff45f194c91421466e318865b2b924a8c071903510a540de5978b8b264e2bf264ecefd0af65d8c3ba93b30f7e2bf464e8b44916b196c5a340c396fe2eac9618efd0e86211c5088cdd1d56247481b813d1b7e166c2cc802908821b4c10b8b8d17322a745998ad9174e2dbc71083fd116a1c2406150379dfa304c2cd4f8d994a5d3a263c79f10ce03c436385e3188a1d0c96c883f1d8e356c3cf883d0ef63e3401584c729ca57fc42486571422285c66e85d1123a380c4448cc9020e40dcaef8e9d279a56c27c6c77b0f3e20f40788d5b0d8e178c62284c7107e3b1c0494d5b8d8e1d0c0788bfb0f3e356c7c692d90bba5cdc622912710ce192c8bc95c3266a19c49b74f8d8d8e46d43638d5b01e220f45fd879f0ef6467432585ef0b5e311406a883f1d8e3e348cd93c10b0a2cba405c80b16ed437638490dca7834ecc5978b4522162e529d9d3b30cb62acc59853b390ae287c49185be9ab71d0ca6546c7a14646243cf8bfb107a356c851919d107e03c43d3877b2766461c9e086c6a76752e49d9865b232b2cc41058b5a8d8f00742f7864b22f21b1c8ca936f278a06b42a58eb8a78320fc078877b0cae4ecea7295fea33b1e7c43346c78bba2aac363883aa14720f4078879f0ef6428c59d8b31166e40d45868b2d24f25ee450950a39ab620f43cf877b21464a9c3a0919d27664f04584932717414ecebd78b9d22ea2c149d99278a7cb167c9e4c4410da6085c92a53c18ef64e629d9ca1101c60ff4755891d06ea3edc2cf53998f7e410c5f15363907e2d6a993c0e32b9146763cf877b170e2e0c58a87bf2c05428e3cf877b2ae2428c5c38b83233a2c52851c79f2ae201646ad883d17f61dec4339363264e49e450889232146082c9bd919d272320fc588537b82d22c22851cb05076a17f40f78e2702ce428c5c853638ef61e7c41e957101c65724993cba1163246745ce531381aa485a96bcb1929062e72263cb31206a131c5964d5b907a03c43cf877b1ab655c48ae9227a44e29ac5568ae917722cec5918b5104ae3f9a913d227164e2c3c8ce8b4ca44f442c4eb8b36a2172f8c74b83fd1416041caff8ca50cae2154617910aa2bb55c42bd915d168e2c9c58797bb168545768ae90350f7e0d345528ae114c62c7c8ba9226a2bb32a48ba97c113ad15ee5358aad15d205a459d8b0916a215ec5c34d5b8f3e03c45fd877b107a356c41f915d29cd356e2358a2d0be60efc6ad8866a2bb5394a69884922ba4ff450592d58f7e3182927c989163d466e59891dd16b546263a094ca9c4703e42fb81608b7f388ca8485bf1b0e044457c51878c965d2a8c1c33b1ec13d3611c821481e320fc0784eb9906e1a52662cb1524f22c623bacb8327fa5e8464140f181e22fec3cf87748f4b17bc433477590ce17bcaec40f1907a2fec3d2879f0ef6514475c86c921621b34a288eb910ce28a4ab8883b0bfa5e2477e82171e063d343ba918d01e2041c1c183e510922844491916923063314bd351839f762e448cd8b94a2d32e8458c8aff16b634145b64f4daae245a48ae86311e9a4ff275cc3af22ba45d475c863117422c643858f4c9d73335c75c4f4d97422c643df8f4ca2eb4ff45c1515d908e32a45088a171c062224ac287bf16c2476458f510b8f7e5e8287ed7671741418e3858b18a0832d745998b0116fe038c8ee4f2fac264d8a787d0f70662))) (q (q (ReplayFast.packedGroup 6 0x2c4439497bd16bd3d165ae80a716ae18b41e68a47158a2a2459f8f4516524c8406a82e902a645e47018b5b16b2369c73d94d7245231a45884f4596ba0f340538b570bde217c7a295d91fd61ca4a628525285e210a7f5c3cd014e2d5c5ae85ef2106217c7a2862d24363edcb2e8af7202a110459f8b11158a2a245af92cb1dea50bc5ad86370c6a3fac50f8e931c061af436288210d3601cc08483909fd740548bc85ef10be215c32b93372c6e4fbcb3b4fb790be137a7a2c3cd014e2d5c5ae85ef21062c4442f8b65148e2b145ac8fb70956328c5af80b30a722d8c73d8f449f6f2d6459f8b5d079a029c5ab85ef21062c4442f8b650676291c5628b550276597457b94d700963e0c5ad91050e9e03542208149118222fc4b3893f1fd6066470985650d512fc63918eae896b083c12140a78b1e0f345ae84b510be2d9405387352ca217e443c8b3f0c622d6c54f8b592872535c7d98a1f1c06248c5f8934e9f672cfc1e68a47158a2a2477490f710aa47445ed87b51eb20062053cb55079a2d7425a885f16ca029c2f1908316223ecc5af87292efe2bdc089863114422d6c41e8d9516c53ece0538b5508a20f3425a8b5d0bc6420c588885f16ca406c3188b631e8b20f45ad40a7879a2d7425a885f014e420c39b85fd2f1a18c45ad883d0259029e5aa8b590b1e50e41e68b5d096a217c5b28b112cba0cec05387292efe55a457b804b0226260c7d9859d01aa3edc73a829b042e09346138f450da53ede1e6885f16ca2c44394977f15ee044c4a0804b067623ec4b484bf08f23c2c1d7838307ca108a7d9c3cd096a2d7442f8b6516221ca4bbf8af702262884460804b148e2b1454484410b2e1b4c3678149042e1dec0878e7511ee2784ac491d10f8e3dee00c8bda8227012c6788c711f6e39d2053cb1116b2163ca1c8b5d10be2d945238ac515122d7c228863b0c724b2c8718f79180e278c3c986bd2b122fdc44987c717b646a43328ee90226029c5114f79942628841bf950e9bbf042c06d8cb98b3a4aa40a44c7986764ac411788490f8e08845088bf712462ff45ed44b5879a12d43948b5f0e5e2d9439b8b1112435ef459444b596522d741e68a47158a2a2425a892116b2178cb75863116b619a46969637020e2f2c59f964705d12f2e1e6812f026209ccb2296630dea59743da93ad2cbd248663c85fd096a2bdc59480570b1e291c5628a892b5e0ba459483cd123a2f2c490925498f312d42db8b29079a291c5628a890c7618e463c900d167e3b1cb3782e91e7e09340fd891d1c061bd47d487b5085a5b8c42a8fb31b5931e6594858f148e2b145448af72b5e20ec1d98c78896b0f342fc863116b62a7c5ac8b29148e2b1454484b5201a2bdcaeb8c7985d22f2e5948eab123a33e492a8441042e1b4c9664a9f893253ba25acb29079a291c5628a89167e3b1c7f38f3f2822093410b8af70dea1ed442a922916220ef45e543cd896a2d5c08c8b5b0c622d7423a8a9f079a1d045b085f90f7e31e443c8b3f10aa287c7018dff2b6e32b45884c7996c211d43df94e5158d11d6aef8b64879b12d408c8b5b16ae18c41e68b5c820717ac08143cd896a04645ad8b5718f241c41e68475075e577c5b28b55096a2d5c08c8b5b0afe2a7c5b08dcf070656f410b823901aa2c448c68cb915ee04a47348b5899735ecc73a4c7994163294aef8b651a422d8255dc2171ce911d6aef8b65079a12d45ab811916b615fc5b08b2929ca360c5088a0b142e3aac65288891b222bdc23a8b1100b20cec215974f03c2389c5ac43cd96ba0f3423a8b1110be2d9419d8b3f16c2095c5aa8711027a12d408c8b5b16ae291c5628a890f7e51fc82697b71dc60d641ab8d5523c2224c23e886a879b2d8459f8b55096a2d5c08c8b5b0afe2a7c5238ac515122bdc02b885f16ca1c241e695e11622012c12b8df311ea32bc66e863124320ffc91c86a306ae25221e6c85f16ca2bdc5b08b2929ca0f3225aca9f1bbe356c25a87411a9512d654f92d516ba217c5b28b61096a2c443858ddf1ab62d5455d8b59090632e463c95531cd22d6a63cc441042e1b2c8068af7009631e473a4cb995762d645aa84b516223de45948b5d29ca2a7c6ef8d5b16c2217c5b287bf0e161d3c36a8b5b042e5d3c50f891d1bfe45140024abb96ba17bc96a8abb1972416a55dcb55096a2c447bc8b2916ba53942058a9f1bbe356c96a85ef10be2d9457b973708da1194893854b2cfe04c47bd86d12d26085c9978e7522f223d406a8aba9ef720f42f7885f106a1b2c1a4932f271e45e40d686950cde4ccc21d82cf1ef61de21a4c2cb060e085418c83489ef32a7c5ae92d50bde217c5b284b516c20ebc65188792e1e2d5402c8a7716b639a45ac8f79271e01ec12086030a96373c1c28465224e0bdc2d4809902620854870826f0d2a19bc9954ddf96c22a7c5ae85ef10be2d943df84b516220cec3858b632cbe548465189e11bbe4302b3fc12f224d4b565ae95df16ca12d45888b3f2cfe2d843858257153e17bc6518b5502762bdc0258df325aa23cab3fcb61096a2c44aef8b65167e2ca4b02c7bf2c0959be59f8a47158a2a247f344b5acde59fc5ac84b519b62d9225ac4b507722ca4a72966f077a2bdc5b083cd879a2cfab3fd66f096a0ee459483bd167e2bdc5238ac515124cea25ad5df153e1d0c6728b59145a) (ReplayFast.packedGroup 6 0xf345aa85bd154e2bdc5ae85e32be22c44266872910f2044c509953e899b2d54aef8b6516be1c5414a8b5708a213340538bd88eeb0ecc60e45bd96ba0a545ab8b55050e50e459f95df16ca029c1e68ea916be1ca48068af700ae16f41d9826d1e5e34f22decb59052a50e45ab8b55014e0f34aef8b651d522d7c39492a31dd2291c5628a89162259744f744cd90420a1c59f8295014e0f342668b5f0e521dd45ae884d16b616f45ac85e32dd621e4a728c271652085c6a7484d907a21322dec3cd099a2d7c394877516aa0a545ab8287167e2d748068af7103e577c5b280a70cb64a8c42987b51f4e34f423c8b110b7a044c4c7484d96c60a545ab84cd16be0f34394881f2bbe2d9405392a31b291dd65ae84cd16be0a1c59f92a715ee0f343948821052a2d5c05385f910f22ca4a729204899b0a1c59f95df16ca0f345ae97231622133439a85f910f22482266c29516ae2d5422886ab103e577c05385991d562844ab74287abbe2d941e68287052a2d5c39a8b550e522d7c22886fd014e4be2143c3cd099a155442695df099a1dd4bc483cd15ee2d9414a8b57014e291c5628a8916aa21449518d9510ae21545b187b51d163db4143823f107a2c44b2e8b5b0cc227ba428c29516ae577c5b280a7079a291c5628a89104615fca088b5b16520ee45888113107a284c84b477595ee577c5b2829516ae029c1e68b5f25961dd459484df25f62d52266c29516ae213457b8b5929ae0e2ca1c95df16ca029c5238ac515123ecc26692a316bd21364288b290776213441d4851869a0d841c595df16ca0a545ab80a7079a1b645238ac5151227b45af92cb29ca2f94bde88511a9e28445098cdd01ba548c10e8e0313c62afca1c96330d5a409c8e488eb04be59ba55fc34d0bd633224f6c34d06c20a545ab80a729ca212c6a78a11042e3aac369844113da17ac6f28b5893db579c4f68b10909b17f45ae4295abbe0f3414a8b5d109a11ac85296b3265d21367ec8b1116ca0f3414a8729157e2bdc4268b29014e360c82d8a129fb32d744268b29079a2afc57b80a7148e2b145448fd8852b2afc57b884d1652029c1e68a47158a2a2414a8b5d1fb317bcaf88b3f26765c2c7528fd916b111d632b8e9e852b21349668b1116be3fac12690e711fa0a5423a4feb9fd6439e50b884d1652029c6c14feb909a2ca405383cd011e5ef4a728b6506ea0db48a2872f225a03544118b630f0a213c50891472c6617cc70d4abf909a0f3463485f71fd60ed455f90b316522d7c5b297bd16213d7e10b8f5e9fd72cfc1e68c691622213459489ed814e291c5628a892f7d21361e6884d13da31a45f8d651027527b61e68b5d10be2d942f789ed07722c44815884d17e21ca4651965d1e8a1dec7f587a716c61ee46ca8e371bd13fae42689ed20560ee45ae83cd10be2fc43948f451eca1b4c23685ef2bb201f27b2c5ef06f60904366932f0b693d163689623048208e48c349ef86763bd447a88f319e233746528941108e43dc6869289229627ba77ac04b0e5239d46f98217049a1b44b008e8a97e32c445b2833b15ee2cfc2c780a7148e2b145448b5f25961c5cab98a111426285c74988f71c06278c44495891d5e452c29d8ac31c262fc44a88bf700962f6c1298df297e3157c05383cd0aca144c5aa967d1c1e2084a6c4ac383c610a24f6cb5d079a29645aa804516ca2bdc0538a47158a2a242f7908321662c44b2e833b00964b2c654956f0f8a1f1c5088a13142e23dc4f18889275e2fc421481990aca4e8a426c0a7079a0ebc0228a5916ca2b0c2208f450b4e03f484190b3162259745af8ef51eca373c1f292cb2cfa213434c8a1316c6278ca3c840f2b1242c417b89ec9ecb0f341d78ac31e8a169c859804521062c445e38af7042e0f3452c8b5516ca029c73a88f519ba55ba7a2c3cd178e2b0cb3583af070a0e0c1808a59210642cc12280210836439c2384bc7875e296463490a922e60164180934b28f201f2561cac30bee2f1a561d66b158531e61d783a118a2076498e441b875e09cc20d4ac3879a16ac2d88ac3013209cc5ae8bcb8e9e4cbc421823505960852561c3cd075e42cc2d580a7008a4b2c4238a1111ee2bdc52c8b5521062c44025965d16ca2b0c1268df2958721e41d78045074231440ec931d093e2b0c9b786fb0d023d9220dc3a118a2076409a40a788362d645ae80a716ae17bc7a28bcb079a21e43948b5f10be2d943c7873516aa1bf4af88b110c5a291c5628a890b56486c2208af720362d8c41e8b5b0b0a18dc31a90e31ef231e460383e514a35234362441b96ba029c5ab85ef1e8a2f2c1e688790e522d7caf88b1110be2d9431690150882406c5b1841b08724dbc2e9866f0ce24eb4848932a883717bc43c87290e6a405477a9179075e02642388a5104e6149c1d08c512cee106c19093ad0ef12f2e1e680a716ae2d742f78f452be22c4442f8b650c5a2ca47f597bd16b22d7c80a8729209e4fa4236975d2d42152c5e596772c5243065f783a89fd7029c5ab8b5d1e8a0f3442f8b2916ca291c5628a8905025ef45af8feb21ee3ba48608b5b21be20f4b2e8b630f72597a860c62d0c6e18d452687b50f8a3a2c5ed827317ee0b6cba54feb879a1ca40538b5716ba3fac57b885f16ca18b451090a520b7044c5aa4feb814e2d5c5ae8f45079a217c5b28c69201a)) (q (ReplayFast.packedGroup 6 0x472c42a8e13062a1f4414d8a6700962252206d5011bde27e45008967081a32947748725183a13f4902840119d5103647c847f116e103260ec7990f162ec227ecdef13f232947748a031a4a28044b389fb19ba540428e84fd1c9a22dc9028d550336067c84b917f1aca3eca45bcca50e4a11fc5e489b30982425c025917f1f65133e6f789f9194a3ba426744fd8a3a161431b84352409133e4fd8cdd1b0614744fc8ca51a2e472c2698d0d10aa1f44902415d899e53ba08ec8b709fa128423c81591d8204745f7801707520c24083931d02521bf439787331f665a0cbcc804b1bde349c50089f91406259c6528d250982343442b814b0a2e4d440cb9204823b04c465384fd093e22dc09883a904da5e6477680b902b25a0c6f789f9194a215c32b815d030a04720aed683116e04c41d4826d2f3205646f789f9194a34340dd8a05111227ec66e94b32396211428e815c916f13f425084cf02b23b0495b8017082a22dc39787330dde5a0cbcc8ff51bde0cbc4fd8a0519ba2224b4a8c1c916f13f425092b7002e07540ee8131093e0564986826d04e65e6405c811d81a60354a8081310ba206ec2db838b27325d442ec8fb32d06425c4168d2713f627e408e8caf194a22dc90b8d0d10ae2694333530d899e1bd295bc4cf061209d420986f51feb3b043998ff50e5e5a0a7fad799099e05646f789fb13f228148e58cdd194a222460e8d0d108a1474afb92049d470e7c37d44fd899e540427e85d7212224863378671002d13f676084cf1d465e640ac950110be5a0c6f78a031a4a280467889fb19ba37544908fb30e4a012c0838131025e052c37d9091049a004400b829b15de3fd4210909709fa48647264ea38e6609b437c4ca7aea25402267d5011d82217c3da950e881b3ca472641599d82416c0ac82f38fbe4e6a0acd05b1d8205649d18ec109261cc437996832656439c3da96150f6e20b4726884108190566760905b0e620bcc0ac94492c92005a0acc4cf02b201547518ca72d0610344164ca7994e3b02751cec10e624cac87388410de639343da87b72d06329e98f950098930ff471747b7905a329c526440d83764cac87384cf2f3227ec66e94b30a3a2114502888913f2329442b866323960576211832f2409056676087311ba6133c0ac80ed075a29d20accec1081a05743988dd30f6e0e8c1d483b504ea5a0c00b95010aea17ec0f684e102b23304a4e862d28261a523dbd30d2a0105760ae95c7074505763988dd30f6e0ea413a8017030a034c0ae815901de4ada3dbc399082a0c72179d05b081a4cac87384cf2f323b04398877b0f6e54042ba885f2d063a8c1d68fd9261a3bb41d480b904ea1bc400b881d065a0d1417982fd1892492e0c283e298930ff4925878518922d8a925c3fd17622a8452f8add16be5e7c3c582e9069e488448e8d33127a0fc49259050a61b3b0442f96830bf615d426787310ef64c3420a951ca61b51249868016aa3b3f641fe979903da077434a862d2a7e33ac5638a0b0e3632245d88b5f0ec24e82751cec12a02217cb4185fb0aea103426797990e621dec1d183a50de209cc69c881d18e607b420a832d0d2a058c31680ed2f3e539438d8cea8f6f416ca808ec10f6e3a8c42f96828f6f3b042ba8fb308f24cac87387310ef6217cb4187b7103a0cb44168a051112547484b85ed1d3210a472681e10c7e1a52a8ec82d140a22242be91e90852108c09f88451b091ede3da8cba881b4cac8738ec1081a11e424b84930f6e4e8cb4147b7820e20b48f489f911f2170c32b95011d8215d4398857d0b0a425c72685ed0c7e1a540e6964529f24412206d32b099e3b043989523024a015437987b5020e439c76087312a024c7c3db85ad2d06425c20684410f224e9c316951d1c99548e76094491eed4cae76087310932374ca9181312655548e24c85d30bc25402267cec129de1ed43bd84cf0766543e65d9682a9df00d476044cf84da4d543988ef319ce076400b944906360d0485b84cf103919d6b4896ca8ce719d43398016a9b32ebc3c28bb6a9af17749b58cdaa91b0ebc022542f8c620672a08c75f0c314fbeb4193e59d824e8e42f9500a667434c053532ba892561c097531d893e4bee25081312c8a04ba97cc3572e494aa61d892a8a5ab174c2e781272b4942b624f84a121594b2ea24881ca55304a46735205a37a2ec43cd95dca37b1e343c2952ca28f1e143cd8ae5249a2eda873cb930f0a2e3a84bcb850f0a2e0282dcb750f0a2dc27f5c85f17493f66af68b349f672c1c3c28b029e5f3cbc0e9801c9e5f03440e9801e99d32d0c93c8b4699232e1493c8b9e983b425c98a94b297ab176425085ce957f224c05b82250d892536295847091df23bc3e9894c911b27e46528a051112557c4fd404d88a21c6440f8c9b1b1e088c112821d1fb62234449851d0a2e168426180e3009927be0538d9d16cd27b64148ce914e524862f28bd48b7b0d348fa44cd8fa632421e6c6971a5633744a48cfb06c6212214ac3fd24310a1e35991bc814f2d7414a80a70b7a577c9658847142224741e68287167e13344288af70e6a2d5c2fc95d710f22ca4966925490a30ed451a484d81c64a7a2ded5df10ce13341438b3f254e2bdc1e68735052a2d5c05385f910f22ca4a72953f01c628449018eab123a208c9f244cd850e2cfcaef8b65014e) (q (ReplayFast.packedGroup 6 0x178c26994ff16963134343893e89a7134c19d8b0f2aea2844343ce030d0d134e1f684d28d0f41d40838d0089a7108c49e8cdd2ae905560a881550d0e1cdc97788e91b6e57cc1a685e3199205440aa86870e6e23a46db95f325de05a42f18a7b0ba2041c6d38e03143e365441f84d294f757cc48d834d191633740b4865710ae287c5128e071c06222401e8be5279a29ec5d74db78bc622349cc866f2c2129ee6c195111d664c842c995a891d305440aa86870e6e4bbc2f194e511d257cc44693990cde38ca474c0a7069e05a43138cc90f1e337456e8aa114be2ebc75988a1023238d45c0468782a23ecc0aa81510ea62a9c37e816911d2178c41f8ec10c4e1a1c59a48e996962c3c593878f15d51a1e6a48b0c82ab178c09e8151107640340b492d902aa252c3438d6311d229ec586883f1a9302cc59c4a7b9296189e1a686268d0f29ec59a961f0c4f42f45f1415582d2029c7638155238e1e3c31341559422337448e8cc91a9105460b485e32bce442c806915d2d425bac250852902a20554340932f0ba2049c343953282ab178c41d96eb2d421284762815501f203bc338938f0d0f005c11b96ec82a3442c2f1883b02d2579c806915d2dd65a84250852902a20164b328c27143608dc107834b1d1636dcb3b96292dfe210c0aa86870b9a05845738f1303660f8a0aac5e30ba2055475c4db7984e08dc9a68d730ba24af436792052dfe4b4a0a8c5e30cd234b40aa81511d7244146db8d732be94576ab8919d108255c491392b722b9489e41f9277244d442e2f195e700b205a441a8d010252442a982c2f907c5442e98286fd0e5229dc4eb927322162c3c5a6931d9e1a4c3641f8b4ea21749cc95b910aa60b1ca408c915d24e64ade41f927793ce18a43bf8b212c0a2eda939c0a704160fb49ff4d019a0217428cec0a70416275e59b89d7164d3c363bf919c8f871f0c7865239968e18c45a152058652510a8c1cb1723062e528f2cb9d260e2e0a2bcd4930da514a62948578a28f2ee45db91751ca53ed624d8fb50146027c13896672daa10e47e04fb59f6a126a873c6312471425e57f80e316f9416e5949015088220fc80d8b38a097210459692791661399659a8b3b0f1e471c50b888907922cec7328b0c9f67539c05386270f1e3ecc8e34fd99d263aac35e859d01b646a27d9c0a729ce082c5868a1711123996a7289889c6f1cdc69e4ce39bd238dc5264c1d966a217c65688792b552a1e6958cdd0d7a211c220973c91d304f41de83bb161e2bac543489596e22c4c5758b2a8ceb210405344fda7de0476413867520b6225408e940b1d8220b44fd8a0113f233744e18ca509fa1bf4007874b11de3934bcc921123ca23a227ec67520b63b04a808575105a281444489f9194a28044e189fb112a0474a05877b183a5e6480884fd11de23a4923885508521ed433c4c1d912a20b44fc8ca5183a1c047324c1d8502225441689f9194a28044e1811d281623bc44a882d13f2329491f8a051112338c60e8ec10fde4f348e5928917ee4814486840da48e1032798c4912e11250e33793ca911b19c493946759e6212ac08e93e52d0619d444a940b19c620a44fd8a0113f2281468b8caf13863294444903f111a01fc923885505d2215ca0e8fd90cc23934a8089431f6645fc84b842508a23fd64228598928704744fc8ca510aa50743cd88951b4a472c4a1488d912a4f94b4189f9194a48fc255811d0cea502c50089c3099a40fc4fd8cdd111a16dc60e920500b6100442586371152215a7c0c6e5062a1b82798c11d112a4f94b4184ab0cea223441489f9194a27ec66e8f811e62212c17784011b4a215c4a186571f664e64a804f31a7ca5a0c44a84ab023a19d4a05888d105228044e184cd13f232947fa8845247e40fc50288890b6e3cc496295f711512236255811d27ca5a0c33a88952816338c873882913f628044fc8cdd12ce270c6529467207e0014a0e84cd1dd21e6c9268401111a212a7c0d3e52d0612ac08e86751f0220ac502888913f22fa46528a011386208c44a940b183a13346d291f5237e472c94495dc9feb182442b4f31a7ca5a0c255811d0cea31ba653c3ad22e1250e44a84ab023a4f94b418675281620c450089c3099a40fc5028889140634944fc8ca513f6338c60e8ec10fde2b945d88bf7249a48fc48681e310ae5584214432ba4ee212a13dc27b0e9d03fe195930501fd23a608e940b112a40fc6718c1d240a451c9fa8bb0916f18dc7984895a9b204769f7811d09fb472c41644cf880221545638a250336250a08eccbf0239103619e8428823b3074686811d00fe0204902411d905a047450288892511047660e8ec10fde338c5fb89790ea2235c44989a3118e04747c088570cae343442a9501105a27ec50089f9140a251c4b38be9111210340458087237e1f4418a830f10460d541ac835717620e54211842910d605d4083884503ce050c08890e70cce347c30e905b08621c64261440d823a3e044168a05111227e45f48a0112ce215c32b8d0d2a021b646718c1d1d821fbc9028ee9248e071c8fa90e708520e541ac8357081a2f8482d440d807a224c5fb88e910d625e412f87510e4a0a24260842f098505662bf84512095047608e90e702b230740ae979927ca5a0c3928def140227e45028cf1194a222477484cf1fb21034040832f0852) (ReplayFast.packedGroup 6 0x20ec2fc8b32931b0efc4c689f5165628a459949f5966e2bcc5868b271c222cbc599885f206a20ca4c6cb0d164e2cdc1df8af3131a2cac7088b2f14f6178c599498d966e0efc5938b0d13ea2cbc2f3898c93eb2cdc5868b350e0a55ec4fa81192f4a2c9c12b805515e604448b68479137a4c7c59949f5961a2c9c59b83bf13ea2f2c2f9898d966a20ec3a3898d16752f2e5938b0d077e27d459b8af31656384459785dd14f720ec347875293eb2cdc12b8af3145a2cac388804b1c222cbc2ee973719ca449c39d81071676275e6f9955d11e520ce5868b2713ae2ce4419847913ea2cdc12b8e6f1a3927d64eb883316722bcc586868f09322cec59580b3166a215439481131441275e1df89d70d1e2cec42a8a2113c62ccc2f190b3166a1e3c8d749d7961a2cdc59382571e9220fc7634833877e2c345938b3910662cdc42a80b5143e2cd46ff8f5d2bdd26f659b8b0d16761c2c4eb483396720efc586868f167602cc59a8f5d0e523c2c74a8ce524f6309a347c85f1665149e1fe85270d1e3c8a293c7ef170a2c8429388808d1f284c4e78a0b0efe1a7c7868f6f14762ae453e8b192f5613b42778ca521ee2424908835306a22f72293c52723350b9e8a38d8323360b9c293c63117423c345cf42e7970e3c345c2424980ae4bfc09784fb020e0b9c41f8249014e40d4aa042e788f20b9c5958b3b167257e459b44fb8e5242cc9ce963d077e09ac1a4c23d05610b9ea5790f31952287cb23862884932fec41f80a7081640ec00982b9042e1de41838559275a20ca0f9c1730bc6025c0f986810c92192c617936f126e441c2d841f3812e05cc02b901522f242340f9843908e201e403d97431ea2495ca7c8c2f224e5d4432b939d04921cdcb68826b1d820ac492289f507c64b6c0534249a02a07cc21c917902e6025c238807924ae53e489380b90a12358c124427f907e2ce2124cc2f0cae5d442f18d2d04923ecc8bc80d5202a11041e4883f069109263378bef074a0ea441a8c7283e705cc04b917901aa405422085e325ca174c1a5866f0ce201e403b81b3002e4cd42388021049209fc41d9689076655c497784fb163a07cc5d9833b107e0b9c05344fb87fa4b742308bbd107e539a230ce152f7a2c7a13fc0d500ae20d413f8737257209a415692ef014e0cb4173c34f07ce324c1b7427fa11a03543a9909105ce1f94b1383e31d8209fc053434b9596495ca7443499d820d2458e8b2328122c821a4c34915ba2a8452f8b352c3e2e6c5d89003152e10144298a1f143a24747e5905106e10d266bd89b113763294047834920b62cea1a4c22306e20d347b8427fa3ba399204bc5e32bb205cc02b809725ca174c33786710d024f1c00b9179266a0ebc43c827f0ea609d49b292050df509fe134939306360ab411d823100fa118409740978bc605cc04b8879195a358c13f83490c5a0d2c41f85e306c23b0460e940b083f43cc5438a1c869757cc0538355250633221a4d0152b8645e213fc5e3012e20ecb7584a104fe40548bc847106f602642938347adda5a1213fc5e32dd632b441d88792bb205cc316863f0d0219249978c2f08e2041c79785b106f20dec04c933708325a3c053884306921dec1a5834704fe581a1a5c41f16a10d1e13f91d723f109fe1cb9756812f178caec817300ae20d404b93c70b621d3c2d58c2f265e3cbc13f888d068e1d4c5ea849f0dde005c1a5809908262f2a1a3d4f129c609a41328aee84ff1d3c32493250bc657646178f2f020e4cbc41a8057266e028404f841906961d4c252966d04760084053827f055a13ec3f6834713ea1de227dd5f3295e3d1c83a434ba65e127c37780992d1e2f2a04bc6fd0bc605cc2209109087201ec32485270a5a45e413d809909f6195c33786710b9a1294aed87370dde0d2c347883f054a3b0410b80971aa61b1204bc09716391a3e20b96ff108513ee2f195d9185e56b48c841738bc605541dd929302e6486c80380fb0d1e1a0432493fb22124dba0b9c15525261bf42f183bb02d205ccaf3977f2b46016408c89bd014e29ec34380c31a02335c11c82412a6601f427d8db70f6a1efc3bc8b1f169a0fb415c95169b6f2154512888907da350e56391d92335335e0b481550bc605ccaf3977f2b46046402c89bd014e29ec94986fd0d0e030c66b83bb0701335e1f2840f04823fb417b945b0ef21ed4563919b22ea3e7c91c4a7b877604a467b9259286252024ded77f0bc6579c94986fd077605a44de81291a0126f608c883f0d0f52bc269919b22ea0cec34386312876335c5c288830efe182cb124687968e2e7ca9089bd1d35134e2698b0f169a2d3c31492750795134ea5790f31952287c3bf8e031bfe2edcadb8b2082e7134c0aa92930e6e05cc0b4813d0d0e29ec41f95b894f7210453d919b0c6202cc553c83f173d29ee3c78841108e282c6528d95107e2c845cf8ae515520cec8264687908204f456e8aa129fe2e045cd8631209a1a1c42344d382e62104ad484d3175e2e6c450863119521a1e41f93e489a721040b48e150f1e45d47a58ca882e7029c269815507764a4c3a988e92be60d54ad481190dfa05a4bad83ed0d0e38d43df8baf154a298c5708b9d23ca45d434e869b1416572c6528c8902e523a66a195e48d0f0fb471a87bf175e45d495f44d382aa4a4c1dd873700b22a9c39b80a702d2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22243f88c47095a18d46e28637260257726e2c1e3277d311e0a980d523ba19d23f8c7f50f2a1e5c623914b03c6577225ec7b907fa52bc06b87b517c6522c3bd87f30fe23e9c85f857708f23a2c368963108820a8410b8b211cea012c25e4cbd88f23ca23c9c12f0ba515960838f82895b2e843dc8b9e82db043c73540d7a95e1ca406b900302da1eb47608e250dfa1ee45bb84ad1ed211447038b86895b05b43dc89b912d22eac06b816d0f7212b45ca94af0e6e2c8c7128b7726f6012c39490030f5a1bf413d866925ca585c23c902e895b05b43dc80d7095a21045b244ad82da1ee49bd8e2516ee52bc39b8b230096035c39490031d821eb437e84ad04f62eaa256c5b70f722ba455686992c2e50f4228886d1ed223744dc8c0706b632f44b48a1318be37144248ad3253505b6a57872901ae400c76087ad1c4a1cdc37e8bbd16ea2c843e387c5175209ecb0b884108a2029c0b68b0702e62e4cb3086390c763b4496d822f0cca0884aee416d9082029c5ba845116422b945338aa9009605b45c9866925ca11e425f8e2912c505b62288de30afa18e431d816d14223a4c7ec8793112505b62be9039113e3f64332942c81af52bc394901f20061bf47128737095a1a647608565155a29ac574937b16ee2c8c5d0804b15d61f443e78e331422282c50a8e93194a4a047b48dc7242229ec10d8221088a228c4498873080218dc0f2816d01ae2272719d37b15d229ac556884706fe49e431b863510fa2fdc44988b117b629ec0f18e33143d1596a578729203e1bf471287370f7212b68018ec1177a2c845cf97bd06761f143e38b39095a211c424837f192218dc31a83e503e657745c991731dd2570451281e320fd12b65de8b751422284c5058e931246278c65289451d5e159425686bd0d8a088471a86371d2b4844aee4e358d36207c5728a6715524844aee887f17b625d481384f302da1872256cb7508a212b45c28f2903e62e4a719c8bf0fb919161dd85f726961912712c735295d381e13d901e9b6f17bc13d883a9a3f2d445a78e25169930762f192e50ba619c4ac846738e523a522bbc7290d9d0a7e06a8d48830f17742f385eb0bc60a7c5d5857717521dfc3dc8d1f030e4b0c42080a716de2d245bf88550c7618e450f8a1d14422c0456c8a5b153a2c6c7018cdd13c61c8c78d90d917ed15de2f185dd1b6d0a7e2ee85e32586032406685e70bd630740c3d2c31082032431687372f9a381c41e818712ca34bc2bb829f0f6a215450f891d24850a7e41e81871db21cdc69780170ce64c54ac38f6d29e60a7c315881d0f525c6a703d2c32f9a2eac6db92c310822ea43bf90409b6f20f49614d1f8bc6177496180c92e46347c0648d53a91a219a6a4c3e513c9347e60e92c29a035e040694cd78146098c1524c938f7246da5f9c7391af1295619787d1267d086610c821f07922ba45358aad14aa18d431b9051112613bc47f82c114f6287451289cb11121dc494291ce94f7484444f91cf224129565748a6b155a087c1e48d831416285c65289451112484452a81e5277d29569ac861d0c3205d432f8f8a8a0b2ef45d986990bde13f46e08a111d26247428284410b6203541ba8223164657c471c8bb88a0b1b0c35e82230dfa4dac59144fb814e0d3c1b08ae914d62ab49bd820b2b6a0ba486483b3170e380c5a8973f286e04fc5ca97471b4109262ee84fb0492413ca7c85ae89f717742e885d30aae1414235846508da449c02b872918e629542d780f300fa219cba88017242a13ea52ac68110cd14162ee85d10b562aac340865100f614bc52a4249849216c45558acb29f10926232846d0a0a219c232846b0c5a4cbc325868104924dba4fac38504822fcc1c145e999021264270839d101a1be2273c7c50cbe350223dd63b25da2072217c4650da90dae80985e90932421439581270b9e156c9dd4253961a20cc59e8253166e1c3c5938af3105627e45f4825706d648b4597436b93f232946688b3d1402270c4fc8be906d6041c3878257071e208465586e486d7095c1ca425390662cf45798b27161a2af451f8a81085e11ec41689fb13f228146578cdd128e329444489f5165e49a49af8857242234348e58e130cae2ccc1b5810707220e54411835904a622645ed88cd17ee21bc0ba863509ce18721b5cabd147e2a0468f8b2b21ce0dac59649f593f223e44c6c1111f7511ee4198ccb167910be4198b3d161a2cc44c68ccb164e2bcc0888b3d19761ed455e8a3f1502301493483951042208c1ac824d062a20b44fd89f9140a34ac65288f9086a222477485c117b6227c23c886f0df210bc23d86fd16565b0c3958b3b166a0cec35e8199016d26365988b2f10662cf45868cbb0f6a2bcc66b898d205a2caa4c6cb31157a2a040258725106227e45018ca51a4a20f459c87d10f9e215c9a888a890670efc586898d14f62cbc41989f51662324c66bc83d2065324e42f8c1da1a619d24fac3bf131a2c3453d89f50d1e2cea4facb2f13ea1fbc60e85dd216607cc5994c1d8c0e2cbc4fa8b2b165a5e9459985e321662cd45e5c6311d5129ee5798a7b165a2bcc593811116663e0c2f7885f166242cc59d883d1a922cd253dcb2713ea2cac088804b0afa3e0c5988841014e41d4495892d1c0633c448a8a1f0b82215423c87b50df61bcc12686fd0e5e37cc59d49f58e6a) (ReplayFast.packedGroup 6 0x29c08c82b920320b4489d83ed1c5256145c38ba10492249a714c3ed1c522c7c8cd87bf2a8138a619d908b281a39726dfc5e722d6173a3f6c7ed2eed34667728dbf254e055c0b48e291d16093441f80a704160fb45868b270676108c68c8ece9c53055c0b487b5107e029c703c3ed15c91bb678586f71f4e1dcc3764dbf82ae05a4953883f24e5353e97f93c48d27088c1fe8d8315d6353c508879b06a60d4448e86931ef9352623d8cff868a01ec7e44cd9846e01f264ec0fb13e90a7e90c829f242d324606a89e498f742cc0af83be98cf20fc0534ae590aa082c5129029161929161fe8a2f8c621e9632d8e2e8f43028c04f867e82af05a43d2858f0f42035c95385ff0e8236fc43696512166055c517877f148a210497480a6948b1dfc4db976290db0464343906317391e9643380d7254e17fc3d28ca3145a0ef44368a2f969e2ce4b168b2090db28b41de85ff02d24a9c06b886d136f410ca13486d99464f544de47a582d2035c5c2877f25d221540538a1d19ba2f8c772904a8f43163c0b487a11dca1dfc3188e53141632940a087a5254e05a42ff8e5509a51e9606b8607254e17fc3a090b31caa055cbb18e63162e2b445298a952f7d1e8606b8631158e0ff47728b3882af12647b1961b02ae590464e4755821e042c5ee46838b3211042bb464f8be64f5227dcb6b16f63aa45c74347876a5862199cc671be5037e2bf90ee81af037cb0b833326f6035c81980e315d229ac55695b507fa2d944208cff0959035e06f961706662ef40b494af01ae1ed41a384fb1d1609343278841095a43f4a28857f0c625e247b6837720de58ec19292a307c6215c89b8bab0cae4252327cb51014e594c1aa8a0d07da380c88a44fb86664dec1a38b5109f62e5408880df2c2e400c7608505108212b47dd8f2124f114165de869902d2522227dd4af09f60ee490985e3203d13ee80180df2c2e0ccc0b494af09be58c4228937b177a1a6476080d70f6a2c8c6b1804b0d7a26e44b48f11097d0d1e06b88792efa035ca5787b50de60ccc0b494af0836037ca1e83471d8213ec5de90030d32035c43c83af2c2e2eac2fc963100ae128c22880a3231629d46b180d510d913ee1998bbd20061a6406b83af2c2e52bc3da80210de6561c2498e37287a58c46b18a7501aa07a21a3c0d7075e037c1998169295e1ed47d390ff048211e4bc48b95068e10e4b2a86cf2b3e44c44f283e5081e21244208a11095a248c79443478666037c06b83af2f1250f45ca887910ce17e43458683295e1ed47d384791e061494b0b84a309f633dca7c8d49068d13ee06f961701ae50c442084ad097b18c49518e7a868f041c06885c10c56262c256824999ba486206fc33302d252bc06b87b501be40cc3d2883b10ce09245ca95871f6e57640f98fa71e8a4e3c2508f652c9657d429485a9068e0262124c33301be40cc06b87a510f22d44a57937b0f6a044412484ad0b0a196c73d8a1f1c06248c1ca8cd90b89092642094af01ae1e94433874f0666037c819887916a22ef405383ed20ea0e5c7018dc1127e287c801842510ae1494651846d03c2195c32740df8f4a0ccc9bd83fd177a1f445748a6b155a52bc36c80d71076092414083b316a24cec99082e91fce2e5406f891d148a097c31388ed2de9092619980d7295e20ec27d8841095a219c1fe836102d22ba45358aad0f6a0efc2828fa71d1611e41398249172a3ca449182e8866752bc3dc8333097a585c63485f7164226dc43397bd0f42400a25ec7b90eaa0ccc25e89b706c2529c42084ad0c62220459049b781ae49f481947a18666035c3dc8ae514ce2aa4a5787b52efe3a2c8069033049a3f9c5a747558666035c1de8a2f0666163c3dc8b93097a579c760812d19221e8425644bd866617f480f43338f7252bc06b8ba9097a585c3aa83331642420c2fc85e32f1a400c09696610c6212b2199c0d7295e1ee45d48755097a585cae08ae514ce2aa43e287c70db20ccc1c588790bf2178cb188b930e46012c2be89b717fb3ba463d8bfc936f0cec0488bdb11e2006447b826086671ee4ae084bd2c2e2b945338aa90f8a1f1c5a787f11c0626dc49e893b19ba32946aa91e110ae381c19995dc9c0f19840868b9f20ea19d24dbd4af0f721d545a787c70f8a2aa45338ae52b8212f4b0b87f11c0649a4755833b158647648a59301014e577442087950c7212b464190e70cb62dd426f8b928fe30cec49f801915862f6a3aac4bd2c2e1ee4ae087c50f8e40cc4db8631173e21040538755069e038c6c091dd123624f43f849b7a06612f4b0b8ea12b8112f63dc8ba92b822b945338aa901ae17bc41d84bd136e40cc5308a171112381c63b93211d4a389609f93be9c0f26dc81984bd110126de06b94af0f722ea42f7883b07722c8419d83af169e12f4ae087b50dea09344db8ec12006211c38b8a11188f285c47b8e03111237cc1ca8143085126de3dc80d7295e2ea42f7883b07722c8425e95c119463d14b18877b0e463bd44db8846897b035c3dc8ba90bde20ec2c795c10f8a1f1c25e83b916420cec623893d127633746528e071c520ccc7124e29831e1004424948b0ef6588a712cae514ce3a543544e078f2a18d44248b9f10823b42623d3010846452c56195dd1da218d44208b9e897b035c3dc8ba90bde20ecae087c50f8e40cc1fe84bd142e)) (q (ReplayFast.packedGroup 6 0x1ac4d08cdd1b0624cca23819517c614741a789490c2218f242cccdd1b0624cca23819517c614749d0834f20f20b8c48d83f306de00a405e889b1126239448388c7181636fc5f28eb703fa21641144dbf970e36049bd48599b0606541b083c90502539ca1390a7223624ec04587c7194a05dc3068858981733745f18d830a3a24cca238195069e41e417183f312364e841b780291136239444980d50c5a3b1461d81fd07de08a461e878f155a5a945ca42e385c62b346058aed015a02ac48d8cdd07e60d3c6c184270c5a24ec6528f191d8a2b4473d8ad902a62b52605c05f00b60204041805d00fe302ca9680ad0156246c66e83f31f3230ec21586b726f1350e3088948981733747cc877b05c62b3448d8c3b1816085c220846b0da21bf44158a0112ce448a171ccdd05c6390a61ec6b120910b8e66e86311f32020403f805b1266246c1f9834f06de4e84a2380dd0b2605dc4a488cd187a0b8a522ca451b0533a639284be998b18dc6754c97a3de167a623c3b32689306661388070da610e437945a38b52168c4fa448d85d65414449807312ae042c24691e895cb20a4570cc971009291631685b4936b1a744c8c35b121110c634c889b112e241c4398431236e1dbc3de82c08fe321f444b88cd10e610c48f7452782520ea413a8527002d1d069b294b10745149e2f2888c8a0b0c040d9807c87973a1cab942e784320b9c39a9651064e137c1e58bb321fa210441e850487970f2c06b883d07961f143e387b505ce0864b2884df0e6a0c9c25587410dea09343f88991143e2874510892319ba278c293878f24f2331452b92af2de51fc65c78a5315a22a5458b8afd17162d143c7833b0e2e49e462387f093233ba473d88b595322d1c69f8f5914ae2b547bd4741959a293c58a8b7b16fa2e0429c8e7a87970b9c10c965109be1cd419384ab079621543a08acd149e2c545bd853917011d0650f8a1d1442248c66e89e30a4e1e3c7788cc48a4f447c5818b4b24662e3a1e5c841014e215450e8a2519ba2224aba83ed2c990b9e10c84ab023256a417387410796214c50e8a2119ba251c4f18d5523c2149c56e8b9b175e2c7452f94ff2f5a18c438597b7100643b430c43cbab521efc9fe83cb175d1d06ad48119174218c4aa380a70e8221b641f80d68e83551c0538bb325c23a3a173c2192b5204641738aad14d62ba45918bb326f62e845dc8705284a1a5c330865f0c6215c4363889f0a16224a363c9910faa39ba2b8c799136a48d2285c1e508020caa173c2192b520464255857127fa2c7c5ce8a6315c22a945d787170cc2197c3c785271422284c5058eab13c625146f48eaf0f8e227c5ed89770ace114c28592f52f5e0b9a2b8c2192b5204643df8e15173618c4aa080a7129632a22a4d11f1c2a5e82293ce150f1e4ff442343cb8f1e320a173d67d0b3e02f481342d19d8e52da10cc7411a32015409c82d10bce219c2a482190aaa1b1c368883f143636fc05394e729ca3f243da8ae484330b4409c8d1900aa15c408c83cb0a4e2c8c58494e7170e2e845de8bb914aa038c2bf863107fa0b9c34f920314220d4c48e821924a9149e45a886d0a4e2e0a45ac527173921b6318852711022c7a1e5cb0d16762cb459889e716722cdc93c8ef907950b4668c81390e8221b406b88b510820b4459d8b2d165e2cc44f38b390282306493c42d185a233a45c38a451741312632d8c4899d30ff46748b8516fa1dfc783814099d30ff46748a1114163294a648a4d15fd33a61fe942724322e7a168cefd16f62e2c57e83fd2432284448e93c905a122d606b80a71c0e539a436c83d027220fc05394d32972082c59887ed8c62506a168ceab01c65324a47859e8273346402a8741064e04e406b82d1023221042b880a710aa287c50e8a251c06337444486ed07da3c8c211833b16411bb65848b51286e2e52168c13901ae1d041938d1900aa0b442b887ed0dda21b45d047ed970e2c545c1870b0d0d1bb62bf863127c515c63a08f6285a334643a0832721fa04e406b84ab05a210ec42a8a1d144233744f1857116322e2c52b8b9f0cc61dfc19d9111100115c632d86311ca62e4a168c1391a321d041938857143e248c50e8cdd05a20e9c8cd862d144a222451089e300aa219c2fc80d706761dfc791960b10020f9481b91750abe28a421484e103c2125c75c867f18e6075c04f83e3042651b21d3cb9f0c622e12168c8470c5243f47298b85160e48cc5c9413990ce1d0419382d1107e04e411c86d12dda2fec1d394dd03d61bb43a082390da220f43bd86d30042029c514925d1d721dcc32b8e8b10ae093450f8a1d1c0633747678ce882731d04193883f014e346402a85f90a920b44514883d1e16124c24c84970ae21fb41c38139048205ac03e817b002e1f94b1d8e8b1f9209343bd9721141a22d496d47ed86f65e045fd86d0827301542a48387048201f40698139039a027c0dc82770c5a4c443da95408ae30f941bb90db0da61b4492e877b17f606bc75c86572bfd15262b8846909c510ee79e8b7a864f4ec443c42d1907e346436387410da21b3c1208239064e11a408c8055014e0b4421d87791f92152427085f90bce4b0c7c4954688771ed42ac854f2a8213842fc92c2864f046421d883f014e1fb416887790f6a0c9c194913b10aa287c51283ed1c0622246a1958485a3) (ReplayFast.packedGroup 6 0x1fcaee842b09851be64208ad489870ff48f192c48857020c040807f00be016c3bd90d12379091e09c824715da10ac1c383e5258a25044f184c28857091c57681390856130e26180a515d1130e02e808300be020402d807f2bba1fbc06b84c2885710ac55a80d5015202ac64a44c3815a02bc40090f90ef61df437e86d115b910ae09c824715da0174041805f0102016c03f95dd015a02bc1dd8a3501f601145648acd15d2035c391880313c23a4c6c68add0e5243fa123c05d00be01fc040808300b6130c12380d500ba020c02f808100b601fc09c95dd015202ac37c882d0856280c5748d2514ba053407b8ab48df302b405786fd0e4e2ba43bf8ae4898754b46e58a0511124f32123c82d140a22248b792c48273130c09c8aed048e2b742158ae90f3e427c7f48441042e39743928ac923764fe45688acd0f2218c4719442b815a02bc3908c311516085c50086d113c63562123c13915da02b40578dcb0e3628044f1824722322ba2123c0ad02722bb4054871b0986390c6e5413995b2091c140885f15d210ac38b872315ba2b2409c85f9194510ae42f8ae910224b141f68d1284972b845454247848e2af4140883f1cd5091e123824b1fde2b72125cabd098644b4126824b07fa33c44a092c48497088c05680a90525091e55e84c30502020c040807f00be016c02e8a1b085654b4123824b041e01ec18187ff15d21f647e486f88fff130c05680af0f1e1c5c37a87b50ffe45444f0442b8502286c10b8abd098602b405583fd1cde2ba4618842b15da24f41538d129cdf1e7c290909e9cd7082c56245218fb220f43bc8521264a3f82618c72118622a2a72ec82b186330c48074811898602b4054893f128223dc4f190f910220a6a721ca0119e20a6c71ac24d225938a656485ef293d344e41f8ac48987344c576872f15d2017402f807f0102020c02d84c32a5a1bf41408e2921ea23dc71a4e299a262bb43978ae900ba017c03f80810106016c261952d0dfa02b405480af1c52093414d88f713c24462714cd1315da1cd4564872f15d21bf405480af1c5223ec47b896913c2130423c86fb0f6a43e2714cd1315da017402f807f0102020c02d84c32a5a1bf41408e29201d38d64f080ad015e4462714c6fd0e6a085c3978ae91c5220d41c24e299592085c71480ad015202ac05780d51c6a448c26084510d7611e456686fb02761ed455a87ff192b32540a64e3581aa02a4055896312d632bc462814d156a03ec56684511c6938a605680a9015602bc6e7913b075e31441f281d91c0e11e42608e8312d5344e02e805f00fe0204041805b098654b437e8281015a02a472e8a0119e2259c87a829b201e093410b8e4315d2344c71483869cbb017402f807f0102020c02d84c31b9654b2689c3e51a25390e37e80a9015e1f6439886fb20fa2b22689cbcf1a264b1271ac59d0afe38ce41e8ad49c5338a406a86fd015202ac057882f13f628045018d2b195e278c692814d156a03ec566919715921cc47578ae89c531bf435d882f1402259c89187310f1e2ba2261c7290e562b2439386fd15d22bb405680a9015e37bc50089e319e2259c80784c3042e11046ac86d49c0f1bec9d683a49b7f2a645268a9499630b8c6584545a19a09446a28545091506fe0a481bf0299350e6a186370c6a226a6a1c84b108e10043cc889a9a3701f49978d1a98971b3c368846d046608f48c3807c987b26c450586bf1092085c1f29418985308cc11e974a8ad720f42b54993877a03ec8b8921b267a16c4bb08992981703d44334a9f8bc22a7a3b2c7af0f56546a1f7cc4b1bdd0b8e66e83f31096246c1f782e287e317c42f2955685c70fc41a782e3181600ac66e83f310963e6428e863d12920bb4499891b06de164c354861107a50fbe6058cdd1f320bb41f9884b0a3a00ac1f782e31266246c1a78a83288e0dbc1f88ce10eca164c30886a88ecb33747cc8933069e25243b293a087df33743f783f3109624cc60583ef18520654a234c29805633747cc878f07e6212c28e91ed05c624cc1a7889b11ca08a40fe83d098170fcc48d8eb697bb1a7c34b83a70f3e274e5c08631173521665588a6f17b918f617693a91879147eb208c72854f24cc66e834f17c6360c3bd93a1288e0ae442c863d0d5613f44e982a70a3e2e0c08c86971a862df228fccdd17c618f435584fd107a147a5fccf190b5d147e66e8d8317c61dec49993a10572216431e86ab09fa0a9ca23851f0d56246c1a78361079230a4aa686111f21147e42c83c917f2217c28f4bf98e92535a28fc8590e920d3c66e8d8317c61dec49993a1057218f435584fd054e511c0ca851d20f20b8c6958f89171a215c50f89231bfe147c1a3936d174e2dbc2418703050a1a5c7c085c31d22315c54c8aff021e2fe228fc857143e380c31e8cdd1b0624cca23819517c614749d0834f20f20b8c48d83f3191630ec6698e9d112607f4b5242a787921cbc3ec912d1fc21de441e843d1f92154403d851f06320d1442f9453054e4b0c66d8a590945274e66e83f3243220f44d0c85f173118f642c87ef19ba360c4999447032a2f8c28e877b069e41e4171891b07e6322c61d836f1136085c4e9879d0eb613f47f4863d0b1e164c08c8f9522e918f666e8be310b21fbc1a7893320f2360c28e82e3288e065448d8c8b1136274c3ce93a10eca))) (q (q (ReplayFast.packedGroup 6 0x1dd63ac8aa1007a00e401d97bd150221e44eb8a848eb3001c55287290eb222d42aa8775075e2a3453e8a81106e2a7442f888d2d422ab46ba8bef0e461bd41d487b5275a49043bf8aa8916b22d454c8a8512b62a0474e892719ba246c6c182951d4e18b482f8a9092b71d641dc8a7d000e2a940af8aad077600f401c803b072a24ac6788df30e462a747db8a8c916b2a140038aa5007a00ec4ad88b52ea9256e5408e9d124e0a9c33a48b582be224641e80d68eb3001c55288b52165130e337939889771ea479d400789862ac401e803f1daa008c4e28a8115421d6454280071522130c558803d0072289c01f886310ca271c25d882b13f628046578cdd19e2270c6aa903f1a3a207c554879f107a21d454c8a7d0c62486493c82991c960f946708217070e146c6fc44bb938a2a0425d8a9509862ac437e870d0e1e2a3453e85e1047e0eac4748f0328464a2c13480110ba11d662618089956200f401d8ccb0729001e01e803b112227e45f48007010f0e5454240858bb6331a003c4c3156200fc01e8ed5154222445018d251402270c67889d3126a27145408089010e00e4003808513d229f4387829b053240fc19a88210d3e08ac55488df11ca20fc47f87592236256a4f4c039007608fcabf90e501aa052453c49d39a2e22424e2c4c3156200f401f89c51552327c68e49c789862ac401e803f0e0e1efc83d8bd2938b22444fd82e3107e2a22448d0650987224455084c31c2a2ab2448c89114fa00f401c803f153a217c55687bf0e161b9c4e388fd1be5224625d8a9511222a04a3088b58bc62a72448c4bb152a1b644488a9102322a64318803b1d4a2a7454285e31889224601d85dd188a2a1474e834d1d4a249c1fe862d12362fe225dc4bb1532161401d803f0cb6171448a8a0320ca2a7401f84bb1532161401d865b0b8a248c50f85b71b7e1efc438c85f15591be655684c390be2a7225dca9d09762ac42db803d007e1be454684c31522494c4c789c31a3a20f455446f9807a00ec01f870d105228044fc89c311f21b9440f8e60898712ec558803d007e437c76a8aa089771b6401e8039007e046454e85ef0e9e18fc220885f155a1efc25d86e7138a25a470a8aa120aa12fc54644bb8dfe1c245509055151910ae2db9252815f20bc6f890f0815b0d5cadd40ab84da5dc2054cefd0c622e2c57f8bfd1169020e0408be513a50206963884680ff1b4c21c8c2680bf4ab45a5405d8c723e4a02dd2ef2ce25d6a028c023004e2244028402380ba016c02f807f0102020c2158aed015a3f4c0118ad502322b640548ac921be28d443840a980462b542158aed015a046456c874f0882054c06a89e909862b4403f808100ba020c02d805f1fa602a405580af090612ec4b588c50299008e56c807f01020174041805b00be02b47e984c315a210ac57680230bf22b2473486f8946b10ac42f8aec8df3217c574402388562bb403f808100ba020c02d805f015a3f4c0118ab9146a2b04622952d10be1be251ac9e909865d9456849e980fe020402e808300b6017c0568fd308562bb40118ab9156a0ef456c85fd10be2ba470a8f5b15b9130e0118ab908562bb44f483b9157a0ecc560834d077a2ad41fe84c3127e24f448e8cdd06de360406a8acd1c8a3b124f4cad908562bb403f808100ba020c02d805f015a3f4c0118ab910be178c5748f5b1c2a54b2438d52d0df3385457440ad80462ae42158aed0df22af48ed886708562bb40118ab90df22af48ed8ae90e6e32b40568083010201fc02f805b015e01742fe85f92f1a2b24a96878f0e2a38a443888048df327a4568842b15da02ac9df893d12760a9c6528ac51cf61be24f4c023157210ac576873715b2178caf88cad15822af41a689e9159a5d1c26149e988562bb40118ab915b2178caf88ac10e6e32b455e80ab13d218c456a8d2d020e4c9a4f4c42b15da008c55c873715b2178c6568abd2be22b04bbc920715692046389877d22b110ae05680ab085620b23ffc0fb21ca08ec9c0442ba0fe2812011c07f01020174041805b00be008c7e980ad08562bb4387882b140a222405584288f231c3c41541b18bee3f3c71381d1036110ae2158ae900fe020402e808300b6017c0118ffd1fa5130e1fe92c488bb373c4f2913b19ee083c13c939529f20c7c1f18841034e007a14bc3af21fd0a4e22e85aa8273127c60e4023852604e45768023042e017402f807f0102020c02d87912a5904e609c805d00be01fc040808300b60a4ca968023042e577414b871715d246f405284c315790a5e02e808300be020402d807f2bba403c47a8d2b25010a4e0118217027202b405480af0ffe2b244f48aed0e520a4c57480d70e46204414b824d0dee11e48ad90f893d31ffc56487250046085c72e481193d243e23ffc023042e0a041498ae90ffe08646188aec8fff1ffc3278aec8fff42fc3bd829315d2008c10b80ad015e1c8480788f713c22012149c29315da10ae42f8ad88527008c10b80ad015220b450089f919e23294149824b849a091e73c931480470174041805f0102016c03f81392bba091c55e842b15da008c1258adc8047088c38d80231a76403a125c05d0106017c040805b00fe04e4aee842b15da091c55e824b15d249ac7f4424b815a02bc390877f04951e4638d8e5c885704e41238abd00ba020c02f808100b6) (ReplayFast.packedGroup 6 0x1aa438c023112d21b60118bf6906f008c449477580463f1a3acc02317bd1d067008a928a63119c29846f98e761ebcb1140058e2200122e1c023000e294c5978b172f7e2d12291c023000e2cac5258b132f7e2d02260c00710ed12feb408fd1163910ae3bc85231f910dae398947c866717ecb5642e1a65e17b4933415da65e45e20a7d37b1cce2e82066d4fd16cd03165b38bbb176a2d4c34b8f9681833d3ca6a40af8e1e2ee2044c1d707c5021e011800712660d5442a885720ea46fc8fa85471f36024406280c1120e252477783d905c2411a01fcba10c622e1a01ecb150e422e1a01dc2410b461b5201cc0f302f606e2003c00701122a12003c087019a2ac401c803b007e053c53e803d152a2a742ec80af14f2001c54687251a4e20c406a8a0112ce386c6744007810e17644468007154a033455884991d3e250c9ea8657002e2a8413a871b14563502057c0870bb2223453e8007154a3574261815d02522fbc00b925907522a046ba84130e4e082c544403d953a0334558814f14fa021c01c803b007e00f4550815d1b961c6c53c8a01140602bc4b38d250b0a052454c80d50c7e44142d985ed088233a4546403d810e0ccc53c803d151a17b41b5403d800e2a940668ab1007a00e401f87251bde2414500821719e2259c6f98ce9155a11047d04333810e001c55280cd156200f401c803f0be20ccc54687251bde10ac500821719e2259c6f98ce9155a11043938aab14b90cce04385f1066510ae0668ab1007a00e43928d571bdd0dae0438333800e4f54552415d810e0334558803d00722a846e5871b140233c487d82991502085c854414f829e03346678ab0829f053c0038aa52dc21ed4630414f819a2ac40038aa515420ccc5468719029e20c40ae89f91502329446493a51cf23a8a0a7caa1000e2a940a788c9150205760668ab115420ccc5468719105627ec66e8007154a218c5f1945302b9053e0668ab106662a3438c8007154a00e401d803f029e29e44188a9d140227e4501896711f2349425f8149088203541b584a10262005c76c886286d7021c01f8a951e52477c54c414f810e03345588039007600fc0948a95105228044fc896711f212fc26085c31e5211042af8a9d0cae2a642f8863f0d2a053c2da4333800e2a94136873906660dac24b842b14f20ec495a874088572a540668ab1010e00e401d803f153a20b42f689f9140623e46928f2902922a6406a910486d7001c552873917a10cce00397311549021e0668ab1000e2a9401c803b15220dac53e808714f220b454e8a0113f2280c4b388f91a4a494c0a486f901aa2a040448a8504da55fc1d588c9274a2a840988333151a12645f093851c0e19bca24962681130334044408788560dac53e8a91000e2a9401e803b13f22fa447c92532552021a199c0cd156200e401f833288570334832436b819a2ac46678759019a2ac4215871b15421c945468a91000e2a9447c836b24a51d660668ab108561bf43928a8d0e422ab41408a91000e2a9402a882d153a27e42ba88f924a612642f084e088572a440668ab123ce0334558842b10551be601c803b191d10ae01c803d140233c414c821713f232944b38007154a2a440668ab1007e37cc55688550f6a40b45468ce908a22a84b73872700fd0cce38c902e819b2a742158be9000e2a940668a8d0e6a00f401d85f910be2ab41998aa10f1e20dc53e97bd150221e40434333800e2a940668a8d0c9e0ccc21588f924a62a42215ca9d08562a1447980cd151a0ccc01e80390bf21be4540885f1a222ab453e82e71be6328c38b8aa08df3008c54a893b141600f401d8a2718fe3e146c18be3264e24b432d819b2512147448a92530d5110ae5058007154a0334546873508562a742fc88792be22a0442f821917c62ab43c78aa08857001c55280cd151a1cd49b685f310f22a0454e80cd151a29f4505885f155a5ef46c18aa102a718b485240cd953a1be40668007154a054c53c8c6914fa1c8c01e8039007610ac394977f201a2a045428df31a522b6a215c6f902a629e40668007154a31a453e87ef09560ccc54a803b15425ef4540933d02762a645e3886d274d054e0668333152a00e401d803f0856196c54c8a9d0e9e054c22080d50eb212fc4b588c502911d6606685ef0df21bf438a8723154229f4625877b106d10ae1998a95007600fc2e1898f19e21d645408a9d0df203340038aa5007a00e42f7908308551d6601f8333152a00ec2e1898f19e21be40668007154a00f401c8df7150a2a742f795f1085729f43918df2819b0ccc54a8039007e2a440668aa108a22a74215898f12ce12fc38a8870819b1be40038aa5019a29e43ac8a810e5200f454e85fd201a579c5428a0914f91d660038aa5019a29e4bbf8a9c819b12ac09e805706662a54548857d000e2a940668aa10e521d64540815f234a2ab453e8113131e43c23acc57d007200ec0718149117623e487840cd86662a54548857d000e2a9401c803b007e114465c80e31502033453e91db155a1c5425f896111f210aa066ca9108a20ccc54a8007154a00f401c803f0e3a12fc4b1896b195e23f46f28df3019a2ab2199ca9d0eb22a840038aa5007a00e401f885f0bc62ab43c7883714fa1c5cbde877515021cd404b8a8d1522114419984be906f001c552803b2be2420c5428e971501)) (q (ReplayFast.packedGroup 6 0x3c1c5be8ef516da1d0c52b8aff00ae425c54c8b99168e217c1d98ba12f122e2c51a89e9014e0dcc8c58b9d0f7e120c3848ee69e0f3c1c62285ef17313c1e77a91b500ae3c1c59883852bc13c1e57f8b4714ae0d345468b8b0bba2ad685e8ab49deb295ca558f0716623bd45a3834d15322b047af90969deb0ecc77a4f0787723bd65148b989dc737fc49190dc98fb2954190896118fa225a760c89911da097275bc1ed25ee0582759d7330da13a963938e6e9d3b2b3441b4e95a05a3a7c64087310fbe423a16ac2d504c1073e98c81cf039a0e8a747ce03286d3a0e41e8b4e86975d04893426b8aae4cda008d75d04ce09ac008801725fe30ba166c017082642341a580f303660b341f1434b869624dc86084a49cd70ebc120912a9ccf01ac4aa41dd8ba2314467b85d303ba4b7a730cb4f0c5237a44eec9e113ba37fc65281f69cbb04bc8c64e4bae76449a722c1fd0455390e6718b2e9c6f17dc1dd8c9c9c6725b441b4e298cf65ce2713c7bf19c5047e03d811e9c3702642d74e078146027cb334df9877e33926fbcb01171a2d2408895ce94ff37dc38b8a7e9bef2c8c3828bb89b7f2c5c38b8b949b63127c7d24d8d81f60edc99c493188da24c26c0c5d1271624da6becb6b0e462e526a1cd4316dd35665b587111721355e5b78b1b0e462eaa6a1c711174d34ee5868b2b0e462cea1a4cce92bc10bfe17f83489a53203c71b4d2784ce45821cec39d01a5344e03b96e905f629721c2c23f21060ee473685a7070927d607d83ad0bbe27d2674c73f19c30eac9a24ccb8322109265cc0fd2b1601f264fc10720e93156697944925c6005a41cc73d20ad0c0e07c81b884c717d42da400fa1be0be4181800f08ca0c141c38099107a085403d917f0b4e266c336866b002e098cab8826f0cd2093432b94af29be287c7018dff18aa4d3c41c8b4c801f1d3c00795f4933718fc4cd910f0a01266e31f899a992b20f42e5c0d70b9512ee11f83ab097644aa498c7a90dad21a628c86ee8eef0bac377c1a10d511bae6cc86248d974044715462589fa211a2e5c931177d0f7e6e08bb487bb4f7c5f743218f1a1e2c41b42d591da22620c6c4a1093e063404c80fd192a08e419086d30daa027c3778bfb1e9a0f74abc418d8942127c16a87772c521ca4396818d025e54cc2e583c513e9063624f82d50eee034c1ef86cb0b6606ac312818c8d970b54250849f08da1b2c3754777a5fe533216ac4a104724dfc1908387013e07640ee841907b651e42e886eb0bb2177c16a94911e9a09cc1e242d580ee0b543bb8fe910d1325604c85a7064207640ee85d08643005c69c83211e991bae03e8241070e521417b83052c46554c3758fc91085323ea9985d08d97034c0d4817b070e1b2cb144c6b86fe355441b4c61a59e2e42168c2d1014d30e66f18bae986330dc5f495a085cb095c0258eab11ee37fc14c829b1e0a0b945524c1d85d2380c5044bf790d620da0e1c1c31f052f7e0888c391f062cc25edc9bf138633745108d55242212a644b883680e305a4ab88bdb0f7e12a458b825728fe01c442a44a989521efc12b8ee326ae216c50f8e031bfe56da5edc05917222e74bd08b1f06763e0c42b8107144a059c44481e1085112a658c8b1309522c525e8d1931f752f1e5298a99165d270650f882113812bb658f8b9d245239ea574cb1716322c7c5918e6916252b9658f8e15163915265c88b9d2f1e2c12056d06d0cb615245d04007800e02b2011c0231a85216601188588c7b008c31e4ae180463382246c00700461232218c023000e10c23f8c00700461fc2026c0070046013256ec02328052b6e0038023285d1d5600380230ea92afe0118abe95b3001c011920a94f7001c0118a7a8d27008c00386928f87001c01187c29433008c0038a1895ab001c0118f7895a3008c00394d0959b008c00395e89593008c003924c9353008c00389a8958b001c0118fe69583008c0038f3e957b001c01197be85bf001c01182de833b001c011819c9573001c0119576956b001c0118eb28a1b001c011850c87d3008c1f440b7804602da224c023000e112200cc02300312ac6011800720a12ab600380232e590fee011800707f52aa6003802327192a96003802321cd24e6011800712712a860118c6a953b001c01191809533001c0119320806f008c01b4a95800e008c8fe4a918046001cb8a4997800e008c4cb4a8d8046001c99d4191800e008c0c84a8980465412542c00700465b8a540c023207129f601196f494f3008cb694589800e162251ac00700464322188c00700460c42515c007241d289e01180072801282600380232a21081e0038023040d27a600380232b69275e00393e69153008c00388a893a7008c00392d086bf008c003835e938f008c84049c58046001c6be498f800e008c7d142e98046001c174496b800e46a24b0c0070046473a4adc0232139230e0118007118524b60038fd4923f001c6d84073800e008c0394915800e008c48f48f3800e008c89948c58046459229cc0230a7122ee003901c916b001c7ed48a3800e409a354c0230d51227e00380231f3521ee003887a90df001c4374873800e21ca435c00710d5226e003802317b5226600380231145225e0118007113d21fe003802310fd224e0038023113102460038023012121f6011887c90ef008c44d406b8046) (ReplayFast.packedGroup 6 0x33741718dc116662e941d78a2d16de00145c6487b819221040538867291a434a064c87b2e46032243dc8671082029c1f6883d0e9239dc9b680571752236c5d38da5143a33741718dc110f5236e1d987491a5235e243dcb33188e2e9230ad1c727a2284430a89108adb21eca7a44978a9a0ef40c442c596de5a9c5d341a582c2069406942b590ee243a159c4970ada1382148c3fd06ea451406a86c108822912106c2b305f60ad20a5c8db011b02a45d1882d140a22244fc8be9194a023477492470296215c42a8429084a21140e387b5041a0e541c8824d0516095c1418821173a375c98a8b9a841b02a45d1882d140a22247098a5713f633746aa89f9194a3ba4046814b0c7221f4458886d12b2491c21283ed10ee10a419688550f6a215c0e386571a2e0ba44228b8b1406349450089c31a56163c5a3820d27322bfc9a881470522012c146859713562db436289490aea40b45cd8b9d0e7a2f7440e420d8b264e640a38afe829702a45d1882d140a22247098a5713f633746aa8b8b1a2e0ba44fc8ca510ae071c923842507da2d6c4d2887d116220dc47f8657085221540458a031a4a2804423814b168e2acc40f8823116a4e6457f9351051a0a24106876105892ace52b887d116201ac4ea886d12b221dc3da87ef01522e8c4168a031a4a28044e189fb1b0a26ac8dc9129129126ae5c580a91746208405f88a501ce003410281ff26a224141488b6d09161b948168b9c829720b450288890852280c69289f917d249a41ca8391116a0a241ac8d850296039a4d2c0a9174620b44fd8cdd1229236e0548ba3105a27ec66e8d55140a22244fc8ca51402259c5c58a571342199c45489ab134a0cbc91f88db18a62e747098855085201ac3da81e70c7240b44238b6d0a2e1c9485549a1815233d45d1491580362a9a3dccacd08511c261ff8ab71e710ade50c882c81532e6455982b70152029c58c80cb173614d61f6833088631f1c78743318f1e48ba15bc83f056e2cc40658b9b173e1a6472683c9173202a458c8a5710be2e8406b92af0676406c77892b113c2277c1ff84011d2633744e587f92502211c1d7821b23e22d1c377925108610ade5cf8b991566032c5cd83c901522c6452b92af0f72440c5eb89b1180e34ac4e48a1313be30946498e531e46548488b850f080a0cc429a883711fe25b4160800d09e1061e3e2889a8153032c5cd8e4117421e3c4d082b7258631445ce873716fa18ec31c8a57122a2cc4384908315fe061c2fc8b8b1dfa2db402b8bfd0e2a438c1038ad5180e278c80287fd042e1ed43e39135015124564d082b7258631445ce87372b6639045d080cb1736268415b8be5142e22245058ca51422247475583fd16fa18ec57f80d924aa371448a8cf90c4539064d082b71c4b217c9614c5193420adc96180cb17363854559c85f174126860658b9b13422bfc6348e77173a1d244e0ce1517410d2e80a834b1d89268609e80cb17362e642f7885f17421e3c70a8b9d210657c45988b4707fa2acc74b8c2d021a188e87b8ad8856f26845d080cb13822cc43118b7d1736295c3c78c51173a31a457f82b7142e22245cc85ef2be22d1c54c8e251d2d31465d080cb1c2a2e6a51ec5dd202a2aac32849c193420ee43118b7d01962e6c5d08b990bde2702311cb990c462bfc42f8ba10bfa0ef40658b9b138338549098b9c8e13217c5d085fd01962e6c8418e151739188e7508b310c462db468885f91731188e384862291834cb442a470981962e6c384858f1ff6032c5cd85e31bc62e2a384cea11662032c5cd961d21062e849608b9c856f032c5cd8e891741056e4b2823f28c20adc02b815b21ad1b9e95385eb188a01640d881028197032c311c9a11741092e914824b1589032e3848b190fde219c31189c1173a1c2c06546238fde219c3118a570f6a1efc5ce87292efe1bd48068b31049a2b145a340cb8e122c6419d87ef10ce27045ce8e591bfe188c46092a716da05cc5c580052f6e120c3738255049a208440f9405219a04f452b8855144228944f18889100637a491084230852066428b856316620f940c8883718a22794435810701aa032a4e0c6230e122c64394977f201a2cc4b168b468c472e6442f8ba10c462e743df89c110a928a642f9189043127063848b1915fe2e6442f8ba10c4623045ce87bf0e160cec52b8a1f1442289447b8dff13c62224866960b217654848a58795173e21dc47289c106c220fc8ca49c190be2e843558b3104560ebc73a8a2916d923065ce87bf16321c2c5a3825725ae270442a46238e122c645cc885f17420cec57f8a570e52188c5be821916da012c08988c11282284c510903123c22b0c7098d0d21ee12a2311c7291732217c5d087090bde42cc31186d1217e3d1410b83bf22d228f441f877f173d188e5cc85ef21661ca43848b1910be2e8419d877b147a0efc6518b6d0e46188c6e7d5d92989188e5d08b9f01ae188c6ca4a3d973217bc85987091632217c5d0833b075e2cc45f18a13142e278c44490a7014e1ca45d09329107e2db45cf80d70e465482327c73b0c9e057c7f48a1b1d4a210c51e8eb304e65d7462a9067236528f60af8fe91436090c18082fb147a10549254a3d8e764acc62a8ede8e131c24a288b30856f08fc3a183b905660adc18c91a5147a373c72047098e12579c2fe8b988e13)))) (q (q (q (ReplayFast.packedGroup 6 0x343487b921111350a5e3038297165e2bcc5ef8b26852f0a5c3f8d22515f90a5e31880e3052a27fc50895bf1689020607a885f0102029c3f8820b01021fc407a858f052e236c05485f91492539490c8a0b194a284448e881519a22f823f8c0f50b1e0a5c46d80a90bf2292404094e5243233740538e6525de57c4763877599922c9a14bc58f01ea17e45248081014e539414b92ef166a2cec59787350f1e55d497492db14221ed432d8e03066202a458686f515aa09347678b26852f163c07a85f914920204a7280a71f66395414b82a7143a24f43a695fb160657c43c78af521ee4f446868191277d1d361a789e9005a457c529429794d605a44f48b088103163c07a85f90e9a217c5248841015218c43ba829701022844505891d194a214472a87f1015121460548631052e163c59a878f2ec51fc61fe8e7b20da2bf4af895fd16890a5e5ca8b3b02d20a5c584477581ea163c3a6885f0bf2292442080a90c622144977877502d21fc2428c0f50b1e1d3442f85f914922104054863110a2304c3f8c7f11675304e42080a90c62303432d883f053530366058b2e90a303d42c7874d10be17e45248841015205a44288a7098172e3cbde8b1694e318c40408a0b194a39ec2e14a499a220b9a3f8cd8307fa2844755891d0fe2364c92a8b8f04462c5a3f8d37b15e25cbc581474d81ea217c2c780f50dce210405486310bf21fc43a692ef1b060ff4508891d102921361a68cc8902b575caf195f32bfa57ea3a6c74d28f91fc6551858f01ea1b9c42080a90c624bbc6c18a11123a1dd40b48b0917662924591477591022b92373c5f91a22217c1734457805a00a42cf43859cce115a0afc15f07091a8e03986be8d0749942cc464d931e13022ffc77b0d05150e05e819302e90a6e06b8e2d0c4907d60bb8d09113506765158898820713bc00340f590ce040c2c7819d01ea2a8c08c40f5820606742f3874701ea596458d8e0d075e2ccc1da8c1316024dc42c780a9258615fc14a8a111d5624742cf92550882085c1119167174a205436b40f59692150c1aa80a702061d1c0ce8e0d05362ccc1dc858f01ea2e9c0fa883f257507d65a4854306aa029c2c781030e8e067414d8b3301ea046432692c31c1a0ee4aca8ef7220201f40fa877b2146409465441f5a526383436786d108be08e41bd81811a9e07d22a1c58f02061d1c0ce829b166603d408c92c31c1a0ee49a18b1b174e2d247a48c012046249c66e883f2a4d0a6e081819d1692296c1b08a99069a2b1460994ab19be4d0a0cec19d174e0a6c811858f02324b0c064954718cd0a6e0ce858f0232040c14d8b010b1e4b0c05480c9171a21347178a4d274e2ccc1f28a1f02223aac5a48c911bb50a6e06487470bfe5134a558b4910a60eec58d922916650a5e8498d92833b06742c78b8d01ea150c599419d8b1e032442080f5014e1804599410394b6067459981031602304c14d8841052d0a6e2c7929f0151040e2c786a30bd60a6c5a4965902050a6e0ce8b3314b60d34a858ac51582189c4e386b1174e2e940ce94c117562ccc52d829b0d461b9cbbc8b4904962c6a351c19d16662e3406485431082029c300c2a726f9150e91280a8853706745808b330b1e0a6c420884d01510a6e5998b0114b60a5e4f480a6833b302c0ce815f10cd0676605858f023202a4a608bab0e7615fc9618ba716de296c0ce8b0105360ebc14b8caf19ba251c6068c5f242e16644238d55109633cc35180db05de1fc214bc3af0b1e0464054860116022e9cab48b6f117a23d450e912f2422514458d918d020e29c402580db075e2e9c52d82811a860a5c72e8217085a1dd414c429b97561cec5d3819d00ae163c5808119015215fc96186ab16de296c5a495e126862c6c6a1804b17fe311c47a892712c626fc50e829b071e49a42a19211065e0d64628caad132d311e2bf8caf19ba251c62f92170b32211c4258cf301b60bbc3f88ae106ae3e52300cb01171a1804bb28879169106762c78119258602a452d813d2526311c0ce898a98170d842c78c0b02322e9c05492c3174a2dbc38186970ae215fc2c7955b14b65c746bf8eb5188225f4755879b03fe3294508912f242235546358a890d8e225a605c58f1815311e064956c97bb287c5108eab1bfe278c86690bb15492f5e5ba8bb705ca2c82492c391124a05224e4c5e325ca174c32b81071cae2172309c9c91212184c6494ad5ae460462522ca4503cd2ace42f8172953f2a8c0f9499d933a3a7c3428e0e948b224c46c4a2d80d625ea4d5c5f3230926962ee95d9075e4e3c72e84650c05256611b969305f20852138cce50d0219bc338834b002e58ec1388f4d18ea0efa46dca9f023117fe2ff8dec84270c7c1094279841e09e243dc7a9199903260648f8889b313642da47c98efe273450893b289af1b8c0bc9302870b08fc39b8cad234a1b4c1c284d702b5131606e80e517ed03264338841014e03245a487c90e9221ec0528b33054e249c50e8c7f10aa09343da912d27b613145d4487b90ce1f243a480c91082029c08c8e7710f62ccc15389271bed21ee3e488670e92046473b80c91082029cb3880572bc220f45d484fd098a4ba23e4c841014e03245a4835510ce2c6c86980a5174e095c7a4883d20450326acd80c91636210405383ed10f604645d3869f0f92369450f8a1d1bfe) (ReplayFast.packedGroup 6 0x1ca441e8d2d0cd25e2a08ac08105b201c439480130b1e21440ad95691e1601fc10b80f52efe04545a28b6b14a62bf458b8e75022635f419d804b11f6260c4958941144225a49348ac31c26215442b90f720ee2a94454411581ea0b64040801300e25dfc394858f10a2056cab48f0b00fe085c2be82970152210441e80a701ae21541508a1f143a0d547558e0319ba24441c88d032b022a0435386a5022a21aa14bc2d90102004c03887290b1e21440ad9569052e3c2a038c0130102163c428815b01ea0464ab880a905a217f41dd816902e601c45a08b4d1cd22d1216cc0130b1e214407a82d92efe0464054863105ca196caa380a7053e2874b9342e581ea020400982d92efe21440b481730b1e0464054815b053e02042c78119015218c45c887bf2a82029c58b833b10a255c44ef9521107e2e4a16cc013075e02042c7885102b603d416c8729216643fcb2b97890d16085c19780a91dfa0a7c47a82e5172a35b457e8e75162d0cbe39483af108220f4a3885250c550b9639484bc85b3004c1d7858f252e0204428815b023255c4924918d0152085c08382d916462c245bb8a6b1772012c14f88bd11ea258c50e81491efe0a64897921101b60cbc1288c5085b3163c08c80a9053e004c2c783af010221440ad9249042e23d450e8d2111650a7e0098caf19ba0a7a168c08110a2004c2c7815b023202a4318857f0d560b445918b0916ee29ac5a88bb904ae012c5ff8c47124e26fcac2883f181d0b462c78119015218c4009808110a2056c269883f014e4c1c1f69541142e1efc444924e85432d0457a8d05161d0a5e2c78013010255a4428815b0afe18c495188550f6a035c7458277014620fca4980a70aee39ec3bd918282cf07b40928166818319bcb1b401381ea217c009408388a21c747b44013802602040608d630106210405394e7107a030e27e80d7273d020e00980810182358c0418b7716e21e3c44a4083815218c42bf80c10186004c04080830c6215fc59a8ea91675020e2c7963901063aa45088b031d563642060c0c30182004c2c78ad52e4602a4afd92a125dd030e06080130102163c07a85fd10be05a40b980c315aa57c4054975b20da18c47348c388187020407a885f02e605a40098c131f65030607a885f0182004c040858f01ea15ec06185fd02e60a5c42080a9010629c450583bd194a484c0568856852f020407a80130182030c0b985fd0b1e029c7d982a7077a28749098857023202b2061c58f0af60a5c08c8841014e3b1c1538927143a0a841c788550186082a150cb4b15ea1e3c16c42978102163c07a80a9010615fc318829719ba178c426805e8183004c040858f166a2cac59388510af64bbc3c780c110660a84053884101525e945e542a1a5d22834061c7b5049a4c8a060c013166a03d42c788510af61e3c5938081165628fc09e8173165e5d8c2be8de321c6210431d8639014e53948e392e925b64f4450b87c70cca06444448207084d004e2c780f5102a02a431887f110be15ec06080131ad20b92009c0c10fe2148c07a85e305a21d0c40a80a90c62030c41f86d1014e54fc7638217002633743ba40c181ea148c2f1885f0fe2163c168857b1eb602044b28743102a02a4b7596a105421ed437884c901824bfcba844c98c62410c172ce5314c10b46040852301ea178c42f81730fe20b441df90b285a303d442f87f105a220fc1728a1f21e50b9607a80810a46163c40a80a90fe2217c0b982d1107e035c264865725ca11e4ab88dff1a3e1a1c318857f1d56115cab88b0916ee2c8c1728bb8899355c4318857f29be132450f8a1d1d56337422b88471ca618a45eb8b068a47148c428c85f01e9148e3f8881501522144291889090a303d4b1f82968a471fc440a80810b1e21442914891815218c42e145238152020432d852302d24802291c081015218c444888db1cd2148a46dcaed169922464be8b2a8fe32054054808111221ca439d88db0fe22cac5978b3b12fb39a459b47f181ea224439488db0e861cec40a80a90c6202043f8937b12fa17f41da83fd052a28445058a171d5622242bf859b01aa4fec1e781e1251d25f657e8af91cd22c123f8c13d0fe1236e448873b102a02a404080f502e6236c39d86310afe0a545088eab12fa3644584497d8e8618c444092a115e1236e04088910e7603d40b987430e521bf440a80a9147e2cac5868af316762cdc81a8bdd10a9224640a80a90c62020407a88910bc6217c62288db161a2cec69d833b12fa20fca9f94e524b525f659d80d71672405c77c952091b703d442f85e3188a4034040820b014e20fc06b92a115e22be49bd8b070e464f5a448c0f5201a205405486310fe22cbc1e7897d1416341c6f247f1815218c42bf829514223aac6c887f090a31ca47da481581ea217c40a42a18e524f6c7d382a100fd205642094e5014e20f406b8e3d19ba0a9cb5540818b1e03d42fc808110be0864aeb94ab14922054054884111b6029c4488855143e287470182a7165e2bcca1b8b26902b03d42fc808110be163c52482192bae15ec31888152a7e394c41f8a60902b03d42c780810bf2217c10c95d7149218c4a558297102a15ec5058ca51422247442b88550cae1efc5f08b4d160a0ff4afe4815902a282c652885710aa195c5f09034902b54fc41f9016803325f47558ca50032)) (q (ReplayFast.packedGroup 6 0x47ac56c442788620a048088461175e14746e589fb123634ac1118a6307fa1e6c1b6914506ea0d441a986c1033e2a744388b8310e611145b98427174d11865758bae88632eec0658ba6884f17b42138baf044620ac4fd8d2b19ba246c1484427a4c247045d343e18e7a11ac2f685750796138c11e8054879717b49979054872f20b4502888913f232944fd8caf1dd23794422885710aa2b3421141f7937e28740fb42e58bde311451442d9938637fc51087c929bd0a5e34f86570cc2197c3e485cf1bfe244423c86e90b1616343ac40cb80e217bc00c82d9175e298c0658b4d10be2a645dc80d50f1e441474b90cf020e195c61797a08197006416c8baf00e217bc14b95d701950a5e16c8019052e01c441e80a905ca029c1538a1d1cf62e4442f81f285cb20fc14b42d990be0a5c16c820b18cd0b6600c83fd00e217bc42f82d92bae52acaf995fb069a30b442a87bf14d62a3455a906c85b301c442f829700325d6c0f9906d107a02a473d975901510a5e00c84fd17c6282c652885f21e5032e2309440803301c400c80cb02f31d0c6ad8c4a819701c42f78019188a46d442f83fd02f22c240658b5082f30ff4038885f00320a048da85ef1eb605e406b89b682f331dc58380cb985a43ca00cc07110be0ff42f7836102f20a5c10580a71082032c41f80d705b20b941cb8b2106761c2c00c91990f2a4bf4908912f149a43dc42995dd1726195c0c78ec51f9e24dc6174397a84e3c345088a0b1bfe32945268b1703ee4154ab842e580e20a5c42f820b014e210441f82d901960ff42f78169161229ac5918bbd14aa0cbc19c8dff05c90ce60f18dd0865f0ff45088a1f1b06212407a863706410b9648e892305ca429440542e58d3e2c8c5358ec520aa03545bb957106de2574266847d12710b6642f80d707fa18b4563429782f201c442f85ef17722c7c19d829f014e0a5c316883f1b06035c5db8a130efe278c92088010dfa55c485c855f08d64dc4271429780e2217c5dc8b1f053e029c41f8296853f0a9c7234297963e2ee406b8bb70efe4904852957082f301c442f820b014e21040bc8bb914c62c7c5a68a9911022bb406a862d22f22e420bcc07110be082c05383fd0bde0d8406581790c5a360cae58cdd0cb6170c4268b51107e134a0bcc20b014e05e45a8931d161d05e61fe834d010200ac535922b1475020654c80d50b5d01c600981191706020403881790026030c0098b1506c21fbc78694d3107e2e120bcc01316fa1d0c42f803f0f7e05e45a1977b188905e60098a4f06c2307442a8efd25b23162038c01300e103d6908912f112d020600980811706217c5c387bf0efe55046338b848103004c0408b828187217c5c3408190be2e1c3df8ca880e3217cad4405f9672038c583401986725eda009c851002602042c780f500e200642f1817300be02a408c88411a5a420c0538d63107a035c0618e5909fa041c42880130102163c7498e032c42085c94583af20ea2652061c4fd1ac64e7c5d9405f8026020442880f5003205cc2f180710afe017c5088a131416285c75588f713c6329444480c316e22ecc581921718be038414b9083195a2ebc37e88a1225e484487b81792a590a5e5d98b710c6215fc22b8d63163a012c73a8df303f64c0455240c381022144009857f0c62030c8418d6308ae0a5c57c8b7716261e3c19d8ef11d5e452c3e2929d08a6159c4bc930110d90a5e3188ec88187300cbad405f8c6221440388625107e55ca00cc07110a2004c040858f00320ebc0618b95171e2dac02f878f0e2a11440548efd24f218c45088e931d5640146dc859e818701c442880810b1e030c5d98b7708a20a5c054803f27e6045632d892e8187006402f80a91cf60a7c50e405f803201c442880810b1e210456a80a7107a358c061401980e2004c040858f01ea045402f813d0bfa0eec41d86fd003204644209213014e0a842be82d91696290c5a091d7161e1e3c2288de321c610c431d863905c90b6642080a70542214400983610102209c16c8b1d23b224ec6528c9510a90b96aff822f0cca088425442d98f1e0d542be83ed2aea4b6c97493d11422282c50b86630cca1f1c0c88e93191226d4444889707a24764213968711be0b74113900485432e3c29a8b16803303d42fe8013077620ec37e80810b1e02a477e863105422e3c5a28b6b14a61e3c22892791952320c5ec8a110f8e1f1433088210d3a1a6c00c8e03113221cc2cf80bb81760e42150c0a90c62214432d829b107e0f2a02fc11500e202042c7829701523bf431884fb00be196c42b8f83143e04447558b0314ca4fca14bc07110a22104053883d09fa035c974411580e221442c78169176643f442094890d3220f45de407190a2004c04080f50b1e056c16c80712efe1ca4ab48f0b08f204545848b51052e43f4a1e8b95108220f46d480a701ae2ef4491835507da4454974429790a203d4009977f01022d44394858f2ad23c2c03f82410bc60a5c054803f0afe4a8c42b88550cae035c2e8883f020e029c1cb8cf2822b004c04082d900e21ca42c7885102b655a4785807f0482085c07a977f022a178cbc4867301820dec1bb8297015215fc31882e5107e029c1508355199232bc66e85ff24f10b9642182e50ba2034c32b8c7307c25e6c9be42e5a26e4bfc9ce82d1ac5258ec1f142978bc6) (ReplayFast.packedGroup 6 0x3c04b8b4d2f8653b2007cb49001e2c9c04b80ca801f5f1404b815723122d040aa8b45169a1fbc73480a9169217bc53b88412bb23d14007938e82ab025c5a68385161e055439d8b510f7e0dec41f885523ae0cec8d0437b812e2d340aa873b16a21efc1c28b0f02ae46245a087111cc105560ab8155070a33941df8157012e05548c482d5069629041bd93472df90dee0ab932f16910b5667285dd2e6e16c41bd86d2812f055c04b8729089a12c416a81f31691025e258844d05aa1124050853909be004c5a185dd169219c404b97512bb23d1429481cd298a4e3cb258eb90b5257d226fc4df05a9044e08989408a730e140aa82d5077e137e41d85e3169112c616a838502aa1cbc00980a51bf22d0a226c2d5070a055439a8e0d077e02940aa83850e6a0b5470684df077d0b565a4885f05a91126be1838502aa2d240098b430bde112416a813903e6030439490b3002e0efcaec8f45298a3d94b2596ed01310b562248b4100262d0c5a8844d0e522d2c3c782d5213209ea16ac15515ea2d141c28b0f0e46012c19d86d9168e5ea473d8ce321c62ff450f87c711ee0b52226c15515ea2d141c28b0f067611345a38e7b0cb6287c50e8a21144a23dc4918cdd0226222473a8fbb1f622d2c8a5810b00e61e3c93f444d82aa0e140098b43161e2bd4025833b0e9e11044208c7123ae2504211444980262d0c2f78b5102aa0e1402a8b0f148612ac4ce8a59168a0efc6518b4b0a7239ec054874f0882406c74143859692024e1c2815515ea004c5a185ef10be420c5a88b27089a2d2c5f28a17111237142588aa3070a004c5a185ef21062c9c0aa8af510be2d442268b4b17ca285c4448dc5141632945a290f723a2226c1c28013168617bc8418b2707fa055457a885f16a211345a58be51422247406c8a431146285c4448e930f1e161c04991a70d860d4498084488b0f0e140098b430bde420c59383fd02aa2bd442f8b51089a2d2c5f28a11123a036452188a31202282c65290f7168a284c4e78225043a21bc2c389111d8e0d3c16091ff261912c61fe815515ea2d445a58be51422247406c8a0b194a3a4c3c780131686290c5a081f30e2a2d1447990f7043a321444d886f1146111435e444d870a004c5a185ef21061cdc42f815527aa015c625844d0272030400882ff265e0574ba582711b0111361c2873700262d0c2f79083164e055457a8c4b0ef62f8c50b88891b8a282c6528a11123a4f541fe885f16a20a045a28d2721ee321444d88e1089a4cbc42a87a701ad113635585ef17f25d2c2d7835105b60354b77438582ae2d242f7885f2be651840658b2682ab05541c28b2682ab05540ab8e37089a2fc409d87472be511360ab8e37169603ec0aa88350dfa17dc3a4921316a22d3434b921b0b6218b42208bd8870b055441a81570bee0e14909844c870b055441a81570bee0e14859844d81962d221c2cb0f16965ef4be2415582ae17dc0aa883a82af004c5a14155877a2c3c1dd8b2702aa2d2442f8b51053e19d20aac5f7077a2c3c1dd8b272f862d44bde8b4b169205541c2815701e22fea0aac3bd161e0eec59397c316a25ef45a585f707fa2d1c5a480cb053e029c226904f02aa126c5a28e0704ee39ec7598a1d0ef63622226c8270c5a4cbc42595f5141611ac6528155107e172c73143859a96086206fc7491ced002e06f8b888003002c0008384808f266450880468887310c49643a784b60e3a1b1c3630c6a18c4527886c86c7295c5be825d8c7221b20dfca05111227e45f49701084901360548ba3004e2c645be863b0c72295c961877b108a1dfc3cb878f037e0d8c1d3886d173645d44758bd30e0e27ec5008a05195e270c444804d04ba2cc411f86d50882110c5a3895b26c5110e11f83ab2afe03542ce881f1dfa1b8c474824d284509765e98a05111228044e189fb12361c1c4f5836d228a0d44822825d0dc50d8e3c78b9b0ef602a45d1802716321cb48aa8b3101522e8c52b82b6837f2df431d8a570c721e5c43888e30f1e2e6c3bd80a91746009c10b822d0c7a08a41a8906b26ea164c8ea404d8fea108a01bcb7d01c602a45d18caf009a166c2ce8443006e2084904403796fa18ec48d8cdd14ae25240ff836306a621ac01b8848809b272c48d8a5716fa02a45d180e3009a2e6c40f88230b02160c6b78f2d06e2100c0df8ba10b8611342588ab10e7e2c622e1ccaf0b8512c610b8a570882113436b887100d61dec3cf887312ea2e7c0fe876b0ede15048bb41bf92362df407180a91746208c1b882171ade100c79685830b02207c66e8caf14ae01345cd871f1fae47845008a030b862ac44368871138634942208591163221cc42381fb0ef61b5c3968b9d0dca1b8c25881bf0f85170e0548ba316fa038c2ce88232411013638c8451105e27ec657859d1ce618ec38c882f13f628046958967009913262f084c88af739bc3ec847a8a6b281444489f9194a20dc4368855159a235cb7844fb8e1e095c4158beb0729009e3908a8b067628044fc8a0513c633c46528889004e148c2928423260210a4422886d1bd23abc46b89790a76159c92384fa8a4b1004a9745238f2a4e22013c02700560a7227dca8b140233c44fd8cdd06761c840f384fb062a3fc227dc7f30a76212444b83ff106d132624c87311ba65bac3c9446195fe2d6ca1b83550863))) (q (q (ReplayFast.packedGroup 6 0x18a4a298e4d1b322f8c0558b30895b02a45d18b9b105627ec6958cdd06fe12b2314c09d16fa1cc42ba80a9004e01b45cd8ba31632158c6e589fb1a5633741bf84ad0fb23f8497186290ef6352440e462981522e8c6e589fb19ba471c9b144ad81522e8c5cd8a57173e04743128dc110d23da2116c83f095902760548862804f2df40368b9b0db22d1c04e8731004e2e820a1c83f09f902760548ba3168e2df40368b9b0b0e3a7c5c586d914ae027458c8563045a372c5d089fb140227e4502857519ba33c46528be911123ba442a837f23961ed4314877b0f321e1440e887d138a0cb446c900b21aa10a40f38143154118a60548ba31632372c68b8a5705d22cc44fd8cdd06fe34ac5be85631b2e212437783e50a324d8470e409d968e161c74f8b8b14ae14e44fc8d17194a2fa4174885516621ed43ff8aff1a7e30141ca8823049a5b2404e45ff81de02641e345c381522e8c5c58a572e323554226429184460a42149c2931c351646342881c8b0f195c4d0456787fa2b141a6923a8a7f41d48f581090eb114561a691be89e31dac3b686a50a1e14fc71984f0896302a45d1882b13f634ac5cd8dc719ba295c5cf84fd0c4a370428a9280891b120c91f8996872f02a45d18a57072e086c258848d0d3630222b1c0a917461c94387871b16da2e740368b9a8ac33a6c5ce453b8f3221b228acd8f0eed144e6ea8ea32755118668b853886d32d6c5f48ca508c20d548df431399de386a185c4510f1e0da4362428f8d2e23bc564422d9c2a009e0548ba30e261e3c4158a0113c608b414791171c7e1454013428f81522e8c41589f917d227ec6958312845b1f14116402794ae02a45d18713105627ec66e878f17c621241ff8e3f034228044f189f917d20a3c8e48d2b10da23ac0138c330616097c1c7430b81522e8c389882b1402278c3c78ef11d5e14ec116428f81522e8c389882b13f63374695878f104238fc42486bf03420a3a116c0a917461c4c41589f917d2329450089e313f6272c66e8d2b14ae256c3c7822d08020ffc18590f70626144c410828f0d7d144e1c791f51552135e4ec889886272b5c1ab838e86171e3c72992811ed21a643de8519106e23fc4b691770ede0b060fe82c0851f02a45d18bcf13f634ac175878f0e26295c41081ff06b238fc35e8a9d23e21bba116d62f13f507d634b911709ae144c473856683271d14994417787ce02a45d18539140a2224212834f13f6246c1b781970326429c2118dad187624cc52b83d1288e07f40de80bd061630fc0bb88cb119a238c43e8893045215843dd881083270f9c1e480a917460a3c42a88571a1a064c2128423248e0c3c44989a70a7208b4333419387ce0d3c49f893d123a24cc1b783d1288e0c4c0e280bd032607d2147c3e7069e287c50e8a25123a345c499888918760dbc41583d1288e10946d68423051e065c18581bd017a34522a0c2e3198108b61168c6c8917242c19e422d96b60d3c1f389fb12360dbc502888913f23294499866508461094a238197123e02f473f420181522e8c38d87011632514c5ce403781522e8c57f882d13f63374657858f042e080401b83fd17c62db4643877b0e7a4a92100c6ab0a5216dc0548ba315fe20b44fd8cdd1aaa27e46528a011386259c4e58a5709160bac1f6883710ee2d6c472822d04563914100883f029602345cf896110a614fc3b8448b8d5633743f7821701522e8c52b884b1e721dec1768fe9106e21b443b8ae1173a255c4bc88e50d3e08b4115870f001a07fc0fd90cd0dca25243e5859100ea122a22dca5705da21f4458886d12f220dc4b680a917461aec35b86ab1c9a1ac43c2858f174220b4500896713f632bc54488b50b3212c42ce8949258602fc1cb845b10d62e2c03a8b6d23762e742a084850295150650089c313f2233c6a3854109e90e5e0548ba31e720bb452b88370afa0e5c220821701522e8c52b8f390ef60bb435d887715c22e6c47286d704561bf40ff86a723a914e6054882d174514a60548ba31b3218e4679891516b5140e5f08b6c89631aec7fa43698f1e02a45d187131a5633741c68caf14ae317c4248451232e363c17585992a060da434e8027804e2a2222dc59d2a06039a226c82d13f210d46a884a888932d0c5938af51f8a2cfa151cd9d171101b63958d4b00da1e7c226413789be0f8a036c72b265217cc9f488610e56352c09b87af00da11ac8928a692d66137c76c844908b60a8c24980f32532191c42142a3826e1cac23586d31a965b9c9dc88090545116e42083292d6203cc0c080d303b20f8a224d44926b50ca62a8850280db06cc0369298826f1cac99485f527d2520c23586d31a96116c3d78449096208e4108820f026e4d54a2588410652591433b817d07c606bc0ef44b188921cac6a5845b0f5e4ca42fa85f308d63f0407e85b300da553a224c72b1a96116c3cf87af08d65acc22484b11f8203f47b585b3108606ac26f975307321054a24931489bf58ec16944b18e56352c22d8273100e4c5222dc72b089b4ca42f993e910c10ca6775872b26220ca46a58773100e1faa224c72b0b9211acb59872b0da6352c1368273096a4ca42fa80551b5603f404c845b00f90e7e1cf92b4870b08cc39692e686f7082c58642078fb220720abc1db2c9d05562b18206812f1a5c6a28f811d81011e31a8046801f) (ReplayFast.packedGroup 6 0xadc598408d963202a45d18ba100a22e6c0468b9d0e1e20ac41f8069940a22244fc8ca5004e35542c78b5b07da01a2046c79f0fb24c54752831f107e27c47f44051974202a40bb8b471746009c52b882d13f628044fc8caf19ba33c46528d5500a216dc2be805d06fe31ac5e48ee9023a170c55c885710aa2e7418a8b9f159a14d4100945316323fc4046411d9dd22b22046c0a917462c6438d8ba1004e20b44fd8caf00a215f402e85b719ba35544fc88f9194a28046788d2b023a295c36c808d06fe170c42b9295072e14d2028c0a917462e840bb8b47004e20b4500896714ae2e2c29481c115fe01445ce84c916da114438c822d103e1a640128b9f01b6514c4518447163108b60548ba302ee2d1c5d08b8b00a22e742648b6d0e32009c294882d13f633746aa8d2b023a1aac6ee8d8f0962116ca29821b163101465c581c1004e14a40bb8b4701522e8c41689fb19ba3554695811d1662163c2c38697045a11e40288b6d1bba363c10b845b04362c642eb83ab2515014634b80a917461c045c581c115fe009c2948ba1105a27ec66e8d55140634944fc8ca51402270c52b84ab06fe31ac477923f00a108b634b80a917461c045c581c115fe009c2948ba1105a27ec66e8d55140634944fc8ca51402270c08e8a571daa3e04116837f18d623bc028c8970296215c0289350845b02a45d1882d13f634ac6ee8d8f03f6116a0e0c177168e161c9cc411d87fa1aac5d080a902ee2d1c5d1802714ae20b46ce8f3913f618ec31c879b023a34ac48d88370402334cb0988b523aa0d4c54e94e1004905de0548ba3004e20b4502888913f22fa465289fb19ba163c52b8d5510aa215c03483ff02ee16dc7748d510b8614d418a922c82ef02a45d180270b1e2e8441689fb19ba27e46528a051112355403483ff1a1a215c52b814b0a5220dc43689a3121a199c045840c80d31094424842310964a241b1891e804f009c2468177140233c411685610db21234034833b004e2db40548ba30e3e27e45028ca5111243dc0cc88571a1a10a40e0889711322354476855c8ac312340138b9d0f7e318c0bbcb6d01523f5c5d1406981522e8c2468069173608b45a38b1902ee2cc4670872d1a462e72256c5d9271d05de0548ba3091a009c5b6871f105627ec66e817716b60ff47918aa6891b2e840348b9b045a2d1c2468b1919d22cc40548ba307fa295c416863d1b3912360348b9b045a2d1c0548ba3004e2db45be8725091a2cc428c8aff106227ec5018cdd1a4a12b42009287109514662f883ad193912b60548ba3004e2db4392882b13f23294500896713f633741168b47091a2cc40348b7d14ae12b4425884707ca0ffc6538aff00961464438806b12a625ec3a884588a331c9428b851b07dd12b60548ba3004e2db4392882b13f633741168b4716fa295c256884907ca0ffc3778ca715ba14641f78afe895b1c9441588450c7912360548ba3004e2db43928a5706d111ae55686e480d301a45ad802716da02a45d187190d5612b2034c02716da02a45d1871914ae20ac502888908d60fb438c882b13f23294686885710aa281444489fb126634ac21284230382247c187889715b2235448581e7091a01a441b8daf25120b749ae86be80d30c3c38c882b13f6337403495750679123638c882b13f232946868a0112ce27ec695833b091a0cd44e2886d0d321e1a235c22d168e05dc5988b7d004e0fac21281e103ca2bfc2f883ad0ffe01647184369943220aa116c02716da02a45d183690e3e1fbc52b895b10562d6c4fc8ca5045a21521b4cba101522e8c0138b6d16fa295c314853913f628044fc8d17239634ac66e8967194a2fa4174885510ae2cc43da846b0b76211c3bd83690e321c342b18b9b1fd22e721b4cb7d174218a41b4853913f633748e58d2b1402259c4fc8be9194a215c52b8d1705d22cc442a87b508d616ec42383ff07ca270c256877b17420e2c0548a570d5619cc07e807d10ea14248928b190ac22b82339c387070608fca8a45bb87fe0f945be932f004e2db452b88450dde2b74284851900fa03f48bc83871716085c2b186c509722e6c23c84830b762e741ca872719a9158e0548ba30e32158c5cd823f163111ae52b846b0c7b27ec502867319ba2224944884886d302a45d1802716da2df452b8b5b06d205dc1aa83ed166218f441589fb0ce6337449990788c7b02a45d186fd0e32158c5cd8b19246e4552314c63d07da18a45ad463d8c7a0b6c0548ba314ae20b4339c9fb23963374a4386a88c5302a45d1838b004e2db43148b7c8c7b02a45d1838b004e2db45be836908d618a61f283fd166218a45cd8719095b20fc256462980ee1ebc12088751c3911ae0548d9b17450da60548ba3004e2db45be8b5b02ee0fb46798b3119d6282c38c856306d22e6c6c68b1881572e6c4e08b9c813b02a46918ba2804f009c5ce80a9174602746918ba0813b009c5ce8b7d0bda15d404e8b9b0e7a11ac27180ab0ac62c6482a8053265e0f843d5905681571cf4235909f173e15d42f684db08f202a45d1882b1402270c4ae409d81522e8c0138b9d14ae1c0441589fb19ba02744248ceb0f361e648e586a8813b02a45d18027173a1c0434b809d07da4d8a04ec0a9174620ac4fd8cdd1a561aac52b8b9f0c4a4a046e091f10eed009e5be80a9174601b4013809d0e62)) (q (ReplayFast.packedGroup 6 0x2c5201fc1c1007e2cb441f8b8501ae26dc5c3403f807e2c5442080270032003c84181c316fd00fe140803f165a02945c387230e2e2da410c8b80807f0a0441f8b850032003c1b0803f0f0a555481e403f8032003c41f8b85149e21045c08abd2452092c6ca803e8653184c4d841c38026178c2fe81c316f50c2e10993d907c50b762ad854f0d290b162978ae2834f17748c741418bde1a5200cc841003103660db841081832ea45d38b8d0d3e544a046c1a703563b1200cc08d0182050400c883f01b21774b2c81fda81613f45d28ba9174e2c6c382837281b313f406c8a1f143a37fc66e9025058a55941d7862081b30324a95408d907e030443380c10282009c00c873b068e07f48128ba916de2e9c04685dd01922e34bac8f00811b2e9c34f8b0116de296c43c965916662c6c1fe8a551a860ce4197891d1bfe0364866808c83fb1ceca6541418182009c00c814100da1ca4b31883f10ce523416e849b1f7e1194327877b16662ea45c681fd0f6a3e9c23c8f291e422f8a16ec0190e5220fc89283292cc60d8c62a8db12366193c13987ab2292061409b41fd96660ff43948347160201b45b78b1b14b603245c685851c5e2ff431b81fc828320fc01380c102860504ab28a0b194a0b74185840d9cf62e321fac3fd16650c2e00c872f0bba0d8c18594490fbe46cc378968886c71cbc00c8ce5082a104c1cc803700810c2e397958700320d1cb9180550bba33942f48c550dea09cc0c2836308e201ec185439796662e945758b1a86c7006480a8a3d023e0c2e7a8813685bb030443341419aa603060138019104e17bc16e830b2be2217c0608143163a2ecc0a083af14b242e40f98b8f19c620fc2e54141976657c458e833b0286009c00c8b3517c6284c50589e3194a20fc5d880d7028254849b890b882832ecc58e833b1762035ca9081411ac6267460540c18032217c2f795f100da1ca4859834710f220fc06b80c1093609d413983991f7e119420685af0c5a0d8c59d8c4917290d8e1fa83630e4635f41cb8b74881b423420680f305ae1b42206cf3324e20f8a16bca1b05ae0f8a1b1c3f506c61dfc4f38c4917250fd65908b17072f196c78e4363a482390a060c0190bde1ca443c806d068e223406096eb2d4235d41668bef02ba0ea44ac812e861700642f7802701960c2c622885f05ca55c41b18b37206a2cec586883f0676279c59c87fd13ba390a1b1c0190bde0ebc1b1932f2e964dfc07e938e86c701ec735430b8032032c16e85ef004e2cd45d7885f10f222845d986fd06162c740a18e271bd241b44ee883f17610c2e42f8bb3175e4db402d81f31cd241b216ec0190bde009c355883f09fa0c2c065940b06c60ecc42f883b25de1bf416e90f286c7009c42f836286e72a1c0fb4363803220fc18580cb0d5617bc53f92ef06e621e48368753111a0b844a184070082104c22e430b8d5613f42f7972310be035c185832706c60dce06b86ab09fa196c526829b143e28743168e9319ba16ac424844107ca29446bd436381ae1aac27e8b95162e2e4c7788c0d13be0ebc3fc432790be2a7a185c6ab0dfa358c19385551b7e293414e8a1d1b122cea16ecca518790a765268a1d144233744f18be3235d08b60658b7e803320fc00c420180262e0c4e88b86803300640098b150402056c42f822d04322a8cad4422d80262da45c28b872c2e05cc3bf872306762bec6f492411df6278459683e511ee0ebc55d83808403210400c815b002610ec5c28b1504022cb442f82e7170e0cec5b4877f0e46531a100c841004e004c0ad8b7b170a217c5c3877f286605020fecc7d219d006600980190383217c5bf40198032004c1b983b302b656a4af8873723164034b2d415b80262dfa00cc01306e62dfc62280130bf2217c00c815b165900663a18c45076640342fc885f0032015c8c54177805200ac1ba41558d3258ac61286bf0c1e13bc0fe8fab1856001c481414b814e2d9a08ec4ef09d22fda05dc3a515be4632054c0bf0175027648f84211a1221b416e9072810f09cc53a8ced01d900266868355010e002444f40698e420a72012c81f0d660092028c58911bd01363c683f51e7100de250831c804f2e6403480a9174600dc0138051166220ac4fd8cdd0b1e360c0268be2811b2ab43704051811a2c640548ba3006e2a2c502888913f2329419d80510b6e188c9238428811b00dc046809d17390236034805101522e8c01b80270b1e161c52b8be116da3f5c4fd8a0119ba278c294808d173608fc736872d2df214b4237877b26d2561c25387b503761ff43fd8d5502a9023601b80a91746009c7eb89fb1a560c2c034c051006e161c0548ba30e0e1c7c2818b9c80a300dc0548ba3004e2e2c4168a0511124c044fc8ca513f6337477490f70b8500de01b8b1901522e8c034882b13f2329404685b71742009c686814a806f05dc5a380a9174601a441589fb1742009c48d808d00a22e6c2c3873f27322bfc01b925519c22cc2034c08d00a22e6c0bb8b47174202a45d1811d173a13245b6882d0e4a27ec58c8cdd1ad64a4476e8068811b02345cf802714ae2e2c29c89fb13f233746528ee91b662ae208ec6fd00a22e6c5d080a902ee2d1c5d18a570e1a1c3c5b68b19023a14e415b806909762cc2046c08d023b1184508408d974201445cd879f01522e8c52b808d10ea) (q (ReplayFast.packedGroup 6 0x413c2d880d5010a38dc8da8fc10e7646d471b862d019d02162ee801d209e18b423285b1155620fc00c8acb0df2210406b8085196e4cdc32b8f750cf6010499782c7080e09041f190eb0ef64bca042c01d08ca00fc2ee8aab0b622b2c8c482d51082413c010883f013e10640428c2f2ea2075c0464085813e210455585b1107e006489b8085011b194408f82c505a61b541be83e2810b4cbc41a8602803b00fc00c80852312007492f813b011a04cc05081db094a4dba046c5dd2cf5007604291890bba00fc00c801d2e6e449c7258132803b0214046823728de0b244209189003a177401f8019236a09f4be380a3013e0f8c25283050b9e1b4433d873b02a102360468841004e00fc00c91890bba20fc007807d271e11b416285ab2e6e1b3c316873b01ae05a4599834d2ce64bcc5d48a5b052e2e9a067c03f0032003c4ff89bc811b0214420803f0032462400e85dd107e01dc55591271c9604cc8da976101f216bc0ae862d1c522a3c1f1821101121dec368873b09a605a2044c0190bba003c3138b32810b00742ee803f107e006404494f925fe02142d885af011a01dc32381b70c9638a405182d3083a0f8a046c08929f2069c03e89fd011253e442085dd0b5e18b401f883f183e032c42f930913ce32a2044c5dd007e30bc2e985572312129200ec5dd007e007406780d1010a59a200ec08d10823cbc00e81d7185d00fe00c803f01fe0224081877b01b2050c03687290aee1b442368465143605542ee81c107c60634b4987e72e9a16ba0c6c0d901fe0224081877b028600fc39486d114360064036857708ca05540e083e3108206040c641c1aeba1064b14418d8bba3cbc0678c2f183e1a042d741559d66126c70382768287050c08140d9907e040c27e81030ef6022407f803f00da1ca42bb86d108da1194282830104863acc06c8ec4820703fc01f883f020605540368841031a035c0e0418d81fe00fc0aa806d00b21ca40818089003206342ee975d18f65a2485681230a3e19ec0e881d71c460b5c52e418d8112040c0648e872ac90556081808901fe00640078ba514b62ccc4d48b1a820721040138019001e20fc01f885f01ae17bc04480ff020601b439490b3077e05440b4849b10aa093450f8e0318fe2c3469d8e428207210441f803f10be035c2f7808901fe0064007832702aa1bf40c6883f01fe022442f8841004e035c081418d804e0634579978f165d0636013834d031a214c526911f20022e4c58b8b950652440a0c6c34d0b1e287c50e8e93123a248c66e9519108e18b40c68d7b152211045908df50b690636013911f171e392458141559082009c00c883f007e217c06b85ef011203fc41d83bf0207453414e8168811300fc41f8233020602240a0c841004d040e3bd84fd0e523d12044c6070032003c11980ff007e2fc442f883f01ae17bc1258857143e28845128e0313c6222404492f30c5a040c0c682d102aa1ca48278fa9049a0e54088937b15e20cec0a04155811220fc119885f0032003c12588571442278c30380d725e618b408182d1143e248c70181551e2e4dea0aac019001e08cc1e4883f01fe00fc42f80d70496215c50e8a2113c64bcc50f8e930112358ca8c86070c5a040c5128889139605046f494ff02aa2c82081c857143a3374081803f0466217c2f7801901fe2fc441f904f0e52386cb2082712f9d040e77f8019046600fc42f81f30f42343c41f90090bde040c0eb8cb70b5d040e01f82330bde03fc00c83e3042616ac37a86fb29365262044c83f007e08cc42f80190496215c50e8cdd0c0e03fc5f88fb70e6a21241f281030f42147cb20946d002e084c0444103807e08cc42f8019001e20fc2f78ca3049603fc5f88fb7053618dc31a8857143a337442489cb143e380c06b83ff03c22ef45358b9526f62ecc4388c050206308a0f0c83f007e08cc42f824b10ae287466e80ff0bde328c42483ff053618b414981f9144a222451089e31396035c1e48141067653fc51d8b2123fe008c4838c2a82832004214855f03c20502125c607046600fc42f85ef003203fc5f8883f0cae196c1258a2113c60b446518fb7223e2e4c58b80b317290b46119885f107e035c07f818d162e2e546be8de8831b00fc119885f0bde006407f8bf1185e4dbc0f995d9226e1ca49c7818d1e8a101c982424b8466217c41f80d710a908ce052886683832ea45d58b1b1aae1d5a07fc03f01fe420c2f797ca81ff0704551803f0bba1cdc634883f0032015c07f885f03e604e40088c4b058a086617f87b081ff00fc39b85dd0032219c07f91251a5e210476c8aaf00821194b6b821904ce08cc9e793da843303cc6a741c3965e44fc57e41c1807e31a400c8737107e003c0e085ef10be035c42a8a1f1c06070c0368c4b00ae567c9c782ff049a0e3c1a68b2f245a2bca0e1c019038220fc01f885f01ae210442a8a1d19ba13f442483e50c4a18b450f89231c06009c2f78c690e6e003c2d785ab01aa42345e385850cb6086498c81c308721bcc16e96148433028404f961b28da11e412685c5071e0444ae641c38e6e070c05182d08387217c39b883f003251b400b841d04ce58d409b807b08e107064208027007e31a400c800f171a5d94580403f80262dfc00c800f1082009c0e1885f007e20fc5c280d7170e21543bf89b714422cb44f190831bd2) (ReplayFast.packedGroup 6 0x17bc88280d5107a13f43d691dd04f636dc04688790776030400740ab80de07cc2f7801902d22e5406894e7075e21e43a9841b14ea02640e78c7904ea02ac01390991b6d02ae00c80a70bde196c7c19547020e18b467b83132f2101c641e802680df02cc03885ef0032033c52c883b0156215487988570f6a195c03780ad25ca30bca1a84912b3a40549978649046a0b2c8588fc8815701c40678a590032029c06f8b2317662ee4a1286c70d2e29ac9bd83ed0bde20ec37e80b3143e28745128dff19ba24cc4448dc12916471cab98425107a02ac28e862d03c6008c1498a95120e07e43e982c30dc20f54242898e81bf0fb4572833106762ebc21188a10c09033e00c80a701be0fb406740df8032029c05983af001e0d5481583bb00e217bc9bd8a6b16462ecc1f680d1133a5d1c6648bb9084a384c66e960f03c6471cab987d301b3147454a40d18032029c1f68a6b172a1bb44938e0319ba24cc49f8a1f238e55cc21184251dd239ec28e819b0139033e00c80b3075e003c1dd8071014e033c060c0c10541033e00c80a701660ebc0078355205601c44ce974723b22b92060c0c115e22c74a1b90c52ae9030619891d916063a3c49f40b380e200647d9408d961a0cc459a408981964bba038c5ef194601b406582e51379016e42f85e303e605cc02d95d9271e01ec2a5803b298a5aa4394834b106a168a01dc5e32bb24e3c120888d075e21e485986c921c2269401d82cb042a1a54137892080b70064053820b29ca2c345958bcd167634ec025833b084624fc49d88f7194a37cc42a824d0f6a3a2c81a40518032029c1c580510276434a028c019014e0d542ee8cc919ba0e2c1a5862d003233cc053403f96660b8c493401d84220bd200cc013003200fc02886ab2b5220fc0288019007e2e14420801d2b1a10ec71292e08033014400e803f107e0064046917b0166023400e805b01be0224064883f00a21aac27e8071007e3b0c00c800f0e06070ca9b8c3c811b022441f805100e2023438184832ba9023604680b3803a0224064883f00a21aac27e8b6f2bfe59c41fa408d811220fc02886ab00e2006495d408990be016e03880510d5600fc00e883f01ae022404680cb21e641b43a0805a811b00745c6805100e21aac41f8089025a2eac37f808d004e035c01f8ec3003200740078585019202ccb388c3d11f216fc2fb89928167161437f95651422284c7498dff1dc624444f18c331d5a0d343e081f4811b0144355894a811320fc06b807100a20064b07800e80e300fc5d38051107e00fc5db807117721df476186ab0bde032c87992ef194a02cc58f8c3d0dfa32b2038c85f007e2e9a028c019001e022450f8a1d144a2474701892319ba222403880c1011a033c1a68d8307fa48a463f8c8b1c4236b42b3862d185a096450482290102014482e40cf907e1a3c4f3408d8112287c701892300e2030441f84fd231200640078089143e380c4918071018220fc27e8e371bfe00fc00e80572bc2033c06b957101a2367c064808c819f006441f807109fa00fc0448a1f1c06248c0608e3700ae578442f8b6f0032022450f8dff007e20fc42f8654818320fc27e80130032003c00e803f1082293c5c18efd087628245969507107e00fcac68841003a006477294ac80e300640078089143a337450f8dff002600fc00e883f00e2033c060884116fa293c5c28b8316f650ec423884924de3c14b12863707fe0d6408e40c1907e00640448a1d19ba2f8c0388a1f1bfe007401f80c128c62cd4b38942a8183022450e883f19ba2f8c0678071143e37fc01f801d0182217c068944502a632a2068c8410bde37fc7018019001e007401f883f1c6e518465185492b425bda060c089019e01c450f8dff007e007441f91890181033e01f883f104e172c42f9024811300fc00e883f21e6215c42f80c8810b2ec471b8b0680e3287466e80130032003c01f801d107e211c42481a107fe01c4420958d16fa293c5c28b7b2876589431a84ef24de001c4384071943a337442483ff108e06841f2862d17c6272c50f8dff003a02248b980710bde17cc06480cf0706219c0428ba4819f007401f8019001e0ee40468d59162d02364918e030b7e3c5c4118af118022c12038c6fd00e220ea044c62d007e007441f83c926122cdc59c8b35165e28fc34f960d214a5894595850f090620dca548d1c80e300fc1dc8071214a413cab88e1b0392021607e86f880e300fc41f80191fd656aa00ec085011220fc00e803f00e2217c0fe4089907e0074009803f003201c48a94085810a01c401f883f003a502c00c95ab09fa29fc20f4085907e035c038801d007e00640078013170e2e0c58a8b8112e63e72038c83f0112035c046803f003a01c404284fd0bba502c00c8bab174a2e9c59986ff150e34444df89df13260d2c5b787fb0c5a468c5ec4089807e00740388085107e13f42ee961d0111023600e883f00e20d8401f808509fa0222042c85f03e612ac065805a80e3007401f801302b6178c0388b2d2c3a56a200ec01d1082009c01f883f0032003c04680cf010a004c42f8b85170650ec58a8b872b1a55c416c8e08819f007401f8019019d023600e803f00320234067d25f002608b4596408d9eba023400e8019077e1b9c0ad408d810a17acaf3885f1a3205ca042c15b003b177400e802108ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56a022c011008a219a044c011010a2e9c40f805b007e2c6c52d8019014e02245d5833b0e163f7c42a8a1f144228946ff89e311121b84371960b1006108c21482550a6e145c1f481e311350226008801316fe02145d3803f163618845b78d4300a22e342c28483004e574cacd4085807e004400c80a701120114869403f802200fc042815b002217748d6408580220ecc01f801900262dfc66d80110032029c1dc8b3305c624f449383b3001e024c5d2805b17561e3c6d0808523b9024e01f80110032029c3a1801316fe17746228cad001e0aac59982e31991021609f8da6807f016c09e80110032029c0428089002603245bf803f1356024c02b83491666215c1718a1c807f02140088b8d0032029c1d983b9007e125a049c011174a004c5bf80c90032029c1f68b8d010a2e9c52d89ab16de120caff88572a8e026c3cc879b143e2874354892312660654b518d8681130044433408580222e3402d813d0032029c0648857143e287470182e30312354c599405b80222c040098b7f0112016c5d3803b2ca2021409d408980222c040098b7f0bee0ef48d6405b80222c040098b7f0db20064053805b124e15341da8347010a2ccc044805903620236064860081131bf40088b010e8e431c9bd9679072d02161a385f70022006432280fb215201644f2934109b1016e0088b0100262dfc2fb8019014e33741718b330776191471b883b00b22e943a3957526f5014604280510e7600640538ce50022016c8694085802600445bf4051802600445bf8011174e016400880411472358400c80a7010a33940288089127a28740fb8ba9107a009c5d2912f14b62c6c5808857284a0fb49088657152a4dbc28491091479022600885dd1ac202243ad883d03ba04c45d28019014e1a5c543879919ba2b4c6958c57004e24cc0088b1b2a4e1b1c1f680230c5a18dc4839015106e110471486c10a66446c44b817107a9022600881fc80a3004402840858082004402dc3af00a301440074041802200ee00c93328023004c00c80a7104e00441f6803b00822cb402d80a502be420c5c38b810bc61e3c97495ff0b9620f421d405b802604645c1802700b6178c2fc8b7b16d201be241809a80b7004c42f94612b51010601d80130022293c065804112de2bea020c019014e0a9c49e89270e6e0fb409e8423084a0cb402080932be2596c6f04041a0ea04fc54c403b8032029c0098011162a00ec59682a7127a429c061403b8022004c58a8019014e0fb4527836100761b9c5b48ab315f6012c42f8b8706620cec8e987231a0a108c49f893d128223dc66e89e31be633cc791852303f62e14115883d11ca009c31b88768077004c0088b150032029c1f6803b001e010457d805b014a2e1c173833106762da45c084230e52044a02dc01100262c5401d800f00820ebc5bd81190176009c083885f040101060098b7b0032029c1f6900d0dfa217c5c3833106764ddc5c08423170a5dfc41e893b17063e34013403b8022004c00c80a707da00ec42f8b8706623e7c5c0977f170500ee1aa838b16f60fb45278e0515f6249c7018cdd126624fc50f91c719e641e46868ee901b1004642f85ef0032029c01d804100b602146228743236a003c763806f2e8e3134196819300ae022409c8c4b00220bfc158932f1851022601d804100b6006405385ef010a3114763800f236a01bc66482a729ca33740bc96aa810b00ec020805b00320224b918c690e6e003c763806f03e6126469b87b5139101be00c94e5014e294c5978afd178e0a9c188813f1ca1016e2f790832ce251840f9906c808300ec2f7804128c215ac00c80a70bde00ec0209461210659c40138e7b143a337450f89232eb6026c142940f2aea2eba020c03b0032029c02080892e4631a40078ec70ad6016a020c03b0bde00640538c45236a003c763804100b7009c73d8a1f143a380c1538c0515e501062f78c45001e46d43a1874f21be11b402b883d01ae3d241268219189500ee00c80a700de00ec105804129ce0dec69d9377167220f419d8019014e0fb402d40418076023403785ef010a01049bd8b77009602ac00788790e5229dca07809b004d02ae9bd85ef0032029c1aa814f0222441406a8924810b38dc2db8019014e17bc578808510f2003ca1b8e03143e373cbc940858e5229dc57440418032029c1f685ef0676010443c8a7700b7009c8d08e7a8083006405383ed0d56003c4c4893f1276380c65294371b2a39ec03880848077023403785ef008200ec0138a77015621e458b80ad17290106046806f0bde006405394e700b62c5c5868041054e213400740418bde006458b8b0d0156032c44687292d425d745f780410dea1f94421405b8032029c037829f1a762cbc9bb805b167100ee3038019014e0fb4046806f0bde02cc01d8879162e2e54394833b1722108c3df86048167181c00c806f01662e5402d8842816717bc00c80a7001e0d541f6806f015a2c5c02d8cc91cbe2c82056c5ef0032029c00795d906aa02341f6882713123e7c49d9747172232943948855298a172a055c5ef0e9e11b431f904f220a00640b98669107a266a01dc1730bde0064aec938f00f6152c01d8842811b02ac03781f30032029c1f6808d004e02b458b8331171d02b61f6865b1cf64b6c512878f11125932046c019014e02ac1f6806f03e6) (ReplayFast.packedGroup 6 0x380c7ff893d24d2473454242298ef60fd200cd0750032380c3ae8e5881d312ac3bd8e5b0882010411f8727026609040a580b901b2040c08f812d01a2012c074842d08c60c9c03e80df031e15f408882d506420064353886a81d304eca3880d11cb6516c08180cd08de35cca3c841101aa249408880df06f60cd410040b98206010408f812d0ef6163c1be80eb27de0f1c1148361083244943938fe92df20fc4b119595047204cc04c818f017205740e7938114fa037c88080d1115e0444066804b01d2249220cc229078e4fbc1be80eb020601043bd80cf0832033443a81330836090411c932f2a62034470880df0bb2413c70d441b90ea050c203840914d91066114877b27de0f1c1be80cf01d6040c43a81330e22095c0678103023e003c6084229823e4fbc1e380d702a2040c1a6878d0d5604b43bd8ac515322b04174821703f6380c7f480cf1ba230040cb822911c629f21bed3ef008203c41e3405ba00e11942ef9007243614ac1be94dd035608e402d441187060e1c11f813a87f73574a948fce87eb1c9c5f386ce87e3119436743ef928a50421d0ced9082609d409c83a087c3258442a43dfa74a2324399826d286204c49029645276a04ba043c3ad25560c9492c81291dae021a1eec92d10e1036e06d829c87975b7c591872516ed0f1e08f877f01fd0f1627e91c68787154c1b143c1823a187a1dfc69f061a1f32078c3bf01e25b021dfc3e107961eac41c43bd928e4be48778359023a02ea1ddc82d01ad0ee62bf917d24310ed639885c8806f1ccc136803687671784490930b002d0c9692c832525550ebe0f783330d290e7e490939886231c1418840bb904602ea17fc72705fd0a1e410828685bf120c16f416d83c605b21cdc39b073d0e963378bd4872f181c33f437d8c0e19421bdc60710850dce3038652803f181c00f43638c0e13fa1a5c6070a0d009ea7980268307060c01343498c8e009a0bfc17f004d0d1e3368026868319ac01343358cd2009a199c643004d0cc63208026865f18fc013432989ee009a193c021093e3b8218dc7ef01910c460068544860b30dcab142ff8f3e15ea17ac3e70e990b9e0108eb285cb15fc5ff42dd9ace2b4216cc02d07f5030e061814a82db19740b642d58b06377a169c5df02450b462c289f285971cc48d542c788725c7a162c9c7158902c6058812c858717b468d42b38e7e5b5a155c70129790a9e01484c485471cf425d42a18e4a0fba14fc33309b5000e0018754853b00b454e429b80562a2214bd45f01bd09f64908aee84f71cc41594271813e335a12ac5db1e6103c62fa80f084971cac23942338e561372116c5f125e108ae3a596b883171bf40c54219910e04b2108c7a72df90836b5780d684172f1406c41fd887249720b3c0530bf6059c136805303f907de029873903ed0806315802683fb1ce467381f706821fda0fbc26d17e608349228ef283eb050459441f38e961d1497741e1a7322484134812907620e9202dd53300b5077618d83a8801f003c83041d1801e17fa0e7c00f0ce5002e007800a8387003c15141c1801e5a320dbc00f07bd033600780cc8363003c42c41a7801e0fc2062c00f0189064e007909a831b003caa14189801e5a2a0bcc00f2e0505ce00796da82d3003c7a1415f801e414a0adc00f28b90556007956a82a7003c7fc4151801e387a0a7c00f1359050e0078e1c827f003c7aa413b801e0f1209cc00f078d04ce0078b24825b003c537411f801e2efa08cc00f0785044e00783c08207003c5a940ff801e2f02075c00f16f1037e0078b9681b3003c5c440d7801e2cf2068c00f1615033e0078bba8197003c5da40c9801e2f0a061cb611daa2d7a060c00f10c902c60168a5f14c6293c5298701016102ee30c861d038a4baa05bc4f30c3902ce04c8e1b129a16c2056d6b7174d029e3569144814b13f4ab24093801e51a2046c4fd1e7102260078bbf1c9e2ed2042c441159d016e07580d280a321fc4ed4045818e13bc274864c8083003c5d6403f93de2ca201dc00f10c500661aa91628027003c6f58b968023432c3bc400f808a004c1d7801100a22eac00c80a7007e2c6c02d813d001e2e340c48e03127e4762009c011007e00ea007c03f008201141d7800f0032029c1aa8011007e2c6c0288bab0676004c626974716fd0146022805b002200fc58d8a5b0032029c00983ed16fe02140448ba700a2434c1d7800f23124d0c1aa8a0f2e8e2e947a48335084a28343e981e30f322a52044c019014e004401f801316fe0214022805b163604f439780a505562ccc1df82e3143a022442d86571ae24dbc97d8c2e81131cbc00c80a707da1ed4ac38089123a2a0c1b78c3b174a035410b93152dce297413983dc81131cbc00c80a700262dfc1f6893514220f445f18d8305721d843bd862d1752148480a408580220324a16801100b600640538045027a2e347018189075e02345994045802202145d38045171a022400980c916fe215c3108a1f16de248c6c340458022011404990b502b5024e008803f012602aea608baa808b004402d803f1636296c5d28045174e1c14363809317563f7c19d8855143e28845128dff13c622244fb960b100610a40cc80b70a6e078c44b4093802201442f38812808b00445d28019014e00fc58d804505562ccc1f382231a660cec5d5872f19ca)) (q (ReplayFast.packedGroup 6 0xb8c8aa80d683530b440a0417f81be2934700800480734fbc1f480390e4e0bec03d877b0082006420d809f003a06a40d5817f01421c9c72d82c708722234251857503aa20720bfd3ef07d200e411b823d0e4e565403b877b0082006420d809f014206ac72d8ebf02fe03640e88921035e0d1a0e8c77b008200640d593ef0e4e0fa420d803900ee565411e82370352027c00e80a11cb63afc0bf80d7042e047c0e9814b06f630ec100891902d63224a23417f81420fc4021817f03be034c10081d106f6056c1d141df804e06141bd417f868e075c28f82d706f500e61f4877b008200649f787270836027c00e81a903560b5472d817f224a01f40ea81eb1ba600e20bfc77b008200649f7872707d2106c05081a9013e007416a8e5b1d7e06ac08f81d51ba6074c1bd8347040205fcbc3802683a703640508141082a18c41f181df03ae074c2eb80de83ab028475f86f103aa105419d83e283ab0dec1a3820102fe4b240ea83a880730fc401c42d58e4e106c04f80a1006a0d1440e85750d22223416a441ba89200d497180170ade5e1440e43e9ac864fba19dc1d3075106be0d780de83534fbc3bd8fe927de00640d580410ef606a20d7c63107d106a63938e5b035234bc1de81310ce222342eb841b058d06a672d83010e4e0fd40508ebf035e118c21c807d25221bdc0d484b522020dec1a38200835f0c0472d83f501420cec393843b0aea3bdc282807d035e4f7c11c8dd31d9a19f416384cb0272055c0b0443b81425cd42378043083751e47a8815b06ee0e8a1fac727289200d4b7392e31abe524c24e938286771c9c078912507e23fa4180850500fa0574b9a8fa91c0e4f7c1368345002e51242b7881c8663005ca249090835701040d5856f00321dec9f7833b0d020cc219dc0a30fbe1c9cb70881d1a260d12198d3ef0356028c05080190082047c3bd80cf001e1a2c198833b065e4cbc1fa8f7304fa11e4b4986fd2ba50cee020811f003206ac067868b066203ac34f878d014604b406c80e91d56248c6ff833b0afe244420d80df083e2a941cf80d0883f081478f8d1c8837196ca9a433b8c5a0cea198c00f27de01040d5856f0c5a00643bd80f1031a0504316818d0e7a028c198841b05460d1440e855909c2136c02a8469083b0eb4abe441b82a22b1a20cc57f0d3e3aac6ff8911154a16641028da3095e34721fac0eb01be0fbe2c28a4d0cb655220d5c0410d0206aa1f4c11f01b2077c00c43739322275a198c07b00ee0dca0d5c33103564fbc06f80d90c5a0064020811f03be02e41f48cf3063d0fa600c811f03be15f45058141029606343ae800f296a1c9caca80d6863f05040a541df8afa04b432d95470296056c1f480d703be0f942008321118e215c50f8a1d1246251cbcd861b0c321d8c4a480c702ea06ec70c801701a20c7c1d695390705077e32d87a503be212a1f4c65b07fa360c3d281df87de282a0d5d3ef00320cc43168041023e0fa405c81ab002e0ef4067800f031a056c0ef812901a21a2c2e784790d1a1a7c184878b0f1a0364096877b07ea1064191969c8833550434f857f0f161e3420c8d1d08361344429441b8f1a197c3308091112e241c19091570802355407081e51426285444e89cf0c2e1dc220cc57f137e2f6c32f979a87eb04b437e873d0dc203ac5ed865f1d21077e34585d0835701043bd801906620fa405c862d023e027c09881df03560dcc29580cf023e003c0c6815b07520e8c12683f5109628446ff8cab1a390fd60a883ab04f21b520d5c1bb0c5a04b40d541df803204c40dd8331008218b408f812d07ea06ae0c781eb03560c840ef815b02960fb44b08ac687eb1c9c1f480b910f60dca1f4c62d00f601dc1b983e90d1622321f4c3bd0677003c0a0818c866318b400c80410ef60cbc325932f27de03c41988fcf0bb23dcc446833b077b1c9c62a433b894a313c21785b104822b2a198c0f10662037c075865b10a6287c50e892319ba0a146c180cf01ae09047f443318f6a003c16ace5b29265b9a05cc331066601f200cc0190172050215ecaa501d502e605c80d90c62047c1e384fd0afe00641e4812d0ef60af4007875f1cb6110416a83211aaa1004508832b1d56065c2cf42d58fa2258453d8661122d0af6318878d0afe040c096877b057a2b1c42a80cf0802287c50e8e5b06423aac701894725f21104463859f015204748f742bd8f1a040c0968ac710aa100450e8321118e0ef2127c0bd0b3d08a60bf8200833310f48504109926a287c08440198032035c0a5811f27de1aac171893d143a05c6081812d05d2369448e8566803300649f7410987a60f440b8816f0ec20af441b885d0cbe225a00cc14b023e1dec00c83c71fd208a443a81328033040c0a580cd0172036408f812d047e04cc00c80ff0f061e0419d85cb1b2a3d2450f8a25049e380c7ff88890722108c0cc842907d220dc46b886b0212547a00cc23f0266052c08f80190453033c0aa8e0301d3287c6d24019847e08e41208103029602e406c8041023e04b43c6878b07da08a407480eb1dee01f40c7978110da235c1b580df0afa006408381112a3e034c1958631030503a608f80b901b2052c066823f008208a41f6878b0f1a04cc11c8103025a03a407682d501be54cc2f2837b06fb0cd42e842d58afa006408380d302d63bbc49a89331d56) (ReplayFast.packedGroup 6 0x293c5c08b69105a1c6428bc9fb15220b8c5c28513907e2d5a284c4c90a12514c25f882f13f620fc28982e316bd144e17192cd16222bdc5aa859500291426264850909fa143ea2b8f388a1313f42848b0715f21a646c5450989fa20b479c89fb1406100c2028d2b195e3374692805f00361894a528033106d13fe1fc84c90b6e1b643f78b35165a2bcc595871908a220a44fd8a011a5632bc4b3908709da514c3ec8b0d09b20a8403a84790a6e25dc37d90911baa255c9d5848f085a04ba276cb3509fa04ac6c74033905a27ec48d8caf01c600cc45a859d050e13b21fcc4ff025a032c06b80d901a2037c4f4814b07f2141e41f800087f3038c1fe8be3152e28441a883531d5624746c98cf907f218ec14e44ff89fe141c4168a031a4a529450c4507965e3a6403844ff8a0a13fa0b4c3fd02d1141641689fb19ba140e27e8be289ff20b45018d25294a27e465289fb19ba2cd459c8b2d15e62cbc269837f17fa2ae227bd5c9165913b627695d106a20d4c14e44ed81c6244a275c7cf09da34d4a10876889d3032c06c817329d513862f684e284f30c9413c925880bf2ec45ba805f232d13765af8b571b1e2d521ebc3d715e9135e26b859c89b32bcc58690211655135e55f80dd12d5134e596857d165d132e2bf8f3686e31c345b44025854e0dc4356802487d30eacab340b78afe32bc2cc844b0b3631741f4894712920d5426588cb12e2150c05b411b9172046a268c7d926290c46188821b1bb9132e4119223000d13168fa8ad88987093498a44919a5612443f48caf0d32584c45a894906a60a742ce8367280d12ee2c185811402270c4fd8d2b106e01cc4ab88b5186a0c4225ac6990f12088435f44b1aa763732248cdbb092112be0168029005647dc51f4219843228fa253cd0314a512866958caf129236f43614497a75e21b2115c22b073d12565c78701172112463f48836891b2e045bd8b150e3600c2221cca517d2121c42a8d0d242248fc1c8838f1132096436f86dd0db6110c1824487994a2fa49088485a37e2712240c9fb13f2329434488550afe53eca2a4473a61e2cd214bc297171d11c619a939888c352bc65d443b8bc21cac21d445da692104c1cf445b8cbe14f430c443d866a173a21dc4992d4110a60f38ab6883f10a451884248833126485b892117c10b662be8eab123a24441a6810303ee03440718cf90d720b62206c41302b61f8c25085131e9d0fee6528be91a1a43dc90884d718fd0fbe6958caf129236f461a43d582d60f521f4c57f1fc50f9e3328117133d014602887d687b318ccad843c787ce0d3c1b68d3312320cb46528e1710390cee24284eb11a10ce6186856c86472e9438c8b6e83ef0ec40fb420da06608346324317825649bc597431383fe0a6a16bc9f9140a329444482d58846109442b88551a1a491c168c30f11510b3673d8afc858f11fc32c8f26857f326436242bd949a2e32157c9f9194a1032156cf8719e90a96a9d882c84c703ec13142a3862601f2131c46704c50a2e0078a93019d09ae050826a84df130c0ad852684b7000408f80eb019603640b996030105094615682af0e96015a11ec9331f9618d42c6861110e221cc15f83d883d718c483441d58faa096c46041d18bca0742074c5e5124203a20e9c6570cb6037c2f280e981d2323a0c3c7c7030d0746490970c835f014c3a2920c83574e3c07c815c81d31794b7540ab865e4702022c745265217b4055400180020f1a01cc48710d50066948872d29261b3a005d3652bd60e8a000c0190082047c3bd81ab00724fbc3c680010016038402280d881c34e6407885d922f2223482785cf263212942b78694808b00e4007877b008200640d593ef0002047c3c6800b273203443c580cf008a0384096831f07da21544f48a2501ae222443a813306722a52070c11f003206ac01c80cf27de1dec02080010f1a002c00780451cb237fc42a8a25111203a468e80e1063d03a623c84810b9e178407540e192ba0fb40d781d3026501169cc80d10f1a0114074857f2732034434f812d1d5637fc48880e1111a173c20f8017092a0af2070c631025a178420c80ea808b1e340968309008a198432f80e9112e3aac19080e1242d0116318818d082615fc1c5812d1e023eb47178a1f143a0ff40a88dff128e4e4c30c911d0266011486686fd2545002e067838b023e04b432b8921066a003c7808a1f143a37fc66e894703520364005857f0c620a540c6911d0c32104c022979b040a0c5c191943f0dfa16420d4c3350cde248433880f10bb245e42d5904f189e0feca74826f06f60a9411c82cc800300e408f804100324fbc067838b001e074409981d50352000406c41a98296037c07880eb09061c440d440018266037c067869f2976000400280ea800304cc0ea814b01be1aac06784ab0aea1cf40008479053e03a42208eab0afa05043188598800304b406780df0afa1a7c07481530f161e346d295d3143e28745128eab1bfe33744448d1d1aaa0a2c12883212442108c4558845017e00042cf41d581be033c34f812d07da215450f8a1d144a37fc66e8889000a03ac07880d902a635541ae835b064221aca0284871a3a074e145842283a31dec0e880f101b2074c0d7814a83a7037c151815103a507460d781d10295074e517814083a303ac06f83ef028106be39f8855143a))) (q (q (ReplayFast.packedGroup 6 0x1adc1b64067819e1a5c096815305d1018601a8015019e032c06c835f0e0a04cc37e85750d2e035c030879b080608948a08a111d26247436183750882038c06885fb1e11018601a80d7069a040c1a983511046005406780cb01b20d7c3828133025a018414e815100ce08ac06880e30b3a261c755808f14220dd435b884880cf04b406580d902ca01861a8882300ce29cc31d80e5055601820b2c35306a2208c09980cb01b204b414e81650763167475582e882cb037c1a681031046036409680d501c603442fd8053135e0ec40b28479020e170449182e886bf033c065835f08a111de2c188b5053a20dc2d08cb52469114606b84510d2e11f406b8473025a054423b85830b0221c4439821d06da2474174447d8c7215c223bc69712220ba2239c4050c76039490142ab880a18ec155859a86bf035c065835f08a31e6c1fcc403044a16921afc0cb01ae208c1a98351025a0d7c2258453053a0a9c174863b15350d7e06b834f029620fc049406180c20d7a189c4050c76039465942ab930e3aac0478a1106ea1aec42742a19a5632bc66e9613129245045398353053a53842ce417980d620dc4bd886b0ad2111423e84b8812f1c044148a01138627e465288ef13f633748a08097104608840bc8ac8844319946374035806a2e0400a8b83165a1c045278517105105e62028ceb033e305204bc701105228044e189f9194a48fc47789fb19ba450447c891b23aa44f4774834d06a6231456485c1012e29e411191a6816318c405880da806b00d40bc81f3905a27ec66e82e3091e140a0f5c631028105e601a801502f21c040f0ca63056d05e601a801502f101264fd9613009105e641589fb1a2e34ac44582e8809320a44fd8cdd228234ac4f69235106e22d48ea8353053a525c64d4035802a1fbc51f8b3508e62cdc01a8049105205e44fd81e1027a0fe20f0cb37165611ccabd88291402270c2668b351bba2cac41489f9194a48fc502888913f633742288c170f320bb451f87ef03c20a046aa886d15922434923841e83c32bcc5958829140634944fc8ca51402259c4fd8caf08a228fc58684d904360a8403a8aa512ee0cd444b924708ed012659a801508e62cdc01a8a3f00922c9c41581d513f627e466e90e9194a05e4038921924f20bbc6aa80f5106d01262f08b3708e655ec59a8a3f009204a41be81e10c6220ac36589fb140227e43cd8cdd1386329447792111aaa2b2206dc221105101260bc80490afe01c2024caf3071617842ba8b3708e655ec59a80db050207cc8ea88291402270c4fc8ca511de48fc5018d2513f643a469595d103d6110427184db009211e46a297971d824d4463741eb99364d4c176831282f311cc0b4c82913f23294984885481b72bccabd847323aa20a450089c3166e27e465288ef1406349459a89fb21d234ac25585b7147e2c34ae88a07106e2b244ab9247062205a40bc80db262e0a720bcc4a11ce105a6239957b105228044e18b3713f2329447789fb1a562cd427e93090d7a5cac6504035947e2cbc2698829091227ec4fc8caf19ba32944af8ee915921e6ca4a82aa802b05a406c80d70196005401a85e51d7a05e4081834d09221ccc96a84ff215a00040c981ea8923032c75e849102f303ac2f2812d255204a4099837d0e3a18c4349403582d2036406f857d01ae032c096803502f213a4081834d146a0ba45138ac11d56450c34d822500ba0a9a274d453026603ac38e812d0d261286318807082f300d40b4817901bd12460998435820604b44d4417980e2560c248403582d2064c08f800101b2037c2be80d7019604b400a817902e6128450e84e9026610d473c803489d303ac0c9800101b215f406582230e3a28cc27483650b4905e606f857d025a05e40b38435944e040a0bcc0df0266362450e82230afa3ba452a8be31422282c749891d228610d436194f7089606c20b4c179165a05a441689fb05c6144a27fc7d90e663b4c73e80e889e320b44fc8ca509db3ba4226448f907e2d7a0bcc48f02f251d403844918fb201c465e8f76891f28fc0bc8015027a1fbc41689fb07f32b6c03841eb83d60df2160c82d0432088656d89fa82f314140bc41678762059a0bcc82d13f634ac66e84ed165e2ce459a8a3f13f627e466e8ca500673ba41bf8ab880371c645b4401587f2006c09680d701b203440718033002a2a640814015a37603ac06b80cb28a620fc099814b002a0d3c1f9881f1bf900ce00d80010065017e0718a988067006c06880d901ae038cae4814102f1006e110801b149e0ada00dc22109fe006c581961f2411006e1fc801b237608840198a3715f228649e1403381c620b44fd8caf242e01c200dc22109fe00cc52f8bb116062d2c27e80e3105a471479c95c913f627e4201840519ba246c4e58ca517d2189400d8e0b0b7a145443b883712c2241c42982c109e100ce11084ff07f213f410c882d1e7227ec20184051a5632bc66e862524f218e419a883717c200cc02f8af90e321242110c4ff07f21fbc59a8b2d164e20b44fd8a0113f234ac6578cdd12ce2fa427687d923762cac38c908704421ccc896824d107e3b3c59442219656114438c8af3147e16dc36c8b0d09b20a8403a84790a6e25dc4bc86fb12ae093424789050b020884a81886c89db13f427692791656142619a8be089ff0fe426484ff0a12) (ReplayFast.packedGroup 6 0x246c66e8d2b0521069e58f84271b0503fe05280ff107e2ca20c4c82b13f2329407a883702d3100466240ff806a55ec8088b37105628044e189f9194a23bc91f8b0d13f634ac5038a051112278c51f80a50eb60f24a7288552bee472c55440a5806a00542c780ff0149057e41b811d11fe5b7207fc4fd28164044b6291b113f628ec5488b20814b00d48088168806b02940388cbf006a03fc9f68d951761029607f8035014a4fb45d240a581fe1fbc01a815f031220ac27389fb13f2337465288b723da05940d38a5f0149069e07f93ed006905963ca86351c55057e07f8035002a17b40af873927da05941d284992d11057e07f803502be20ac502888927da53fca2b842281ff03fc0d341bd905a086450c41a782825394046c071011905e62ec8178830f0cbc34a81cb040201c42a88ebf0b55019e03386a882cb3a645c740ff905a03fc01a89fb1a2e3374171816516ca0ff441f948a82f31cccb7587d91fc23b4c73e939d12424bfc2e84165923633745f184fd28a60ba40148ea71485038e39985ed0aea5c5cbd880e3083103fe01a80ff0a1e2ecc52f877b09fa1d6c0b286fd097e46ec5c785850cb62e942ba818702f2147428891131b05061e58e821f078e123a0bcc65b15c23a1c45b416589fa32c424740ff806a03fc918412ba4220f8207fc03509fa03fc38d882d13f60b8c9c840ff905627ec68b8d2b123612bc17440e587c220da034c7310aea1382033c19f03420dd201aca3f166a019c5938069050200d43f780e500e20832072ce3f0f1e2f3c4fd8cdd109206844fc8ca521ee28044f1871309ce18d40728bcf13f2329487b8be90f1e0bac6ec882123ea22644769769071d00d607f814f006a20b207fcb3b00d20a040338b27166a28fc00a80ff0e322cac0bc8187143e28745128e0319ba251c4e5888906fe008c8e38907121e05944238637147e18d4438883716660a0459c812b000e1ed44b087d10832198420f8b2f062e06f42c2835906ae0f02003c76b0ed2455c2778007071d061ebd1847510ad05e659a8719165613f40b2d1bb01b903fe5938a3f0db220ac59989fb13f233746528be906fe5e8c42b88550046176432b88f10ba2041c1ca8391062a081412f40e399024bfca244069966a28fc00a858f161a1c6c6e589fb140233744f180e30f1e38fc034884903420dfc56e8eae81c72cd45868dcb13f6337407f814f01c621220a7c07109f904fe8fa848481ff2cec59a8b0d1b9627e465289fb19ba34ac38d8067147e1b6400a97a304a60dfc5999211074a34348e58ebd03a22cac18489c5112e1a646e3883680cf2cd4033878f1c7e2f3c4fd8cdd1092068407189f9194a28044f189fb19ba1c4c51f863506fe43dc072d21110da0592034ce3f0f1e2f3c4fd8cdd109206844fc8ca50e26139c31a8069014b20dc87b9211112d01a65e78a0119e2278c4fd8d2b0e260bac19b86c5100a01a425b895080cf2cd459d80670e361c645868b2b014a514c27e8f3901c70504a7240a5a8a6038c0528a111a2e0eea071c4c901bb3a645974067966620ac4fd8cdd13f22cd400a80671c562124a728141034253941bf8ca5147e18d441b83cf165e17641d2888d002e0c2453d827e80cf2cd441589f9002a13f43c2806700e1029e2ba873108f5019e65286d924220f3c59785d9074a223400b8309138900960d086bf23e20bac3544015802a00940a780250082005401280ff00ce04fc0c481c101b2035c0658be51422282c48e815101ba142406f80a705b1037648e8eab0db203fc2bf914301ba03440fb83fb02050376318857f01c6495435c859e80cf0094065801501fe1e3c06c80d7025a019c49e89df143a05445f285a5142208741128e931d56037487b95f702c9037645d80dd0c760394239859f06a6112c43740dd84ba21b416e845301ba167a0b2c89b030e26cc88b4067804a032c00a80ff01b2035c0968cdd23c21e3c4238a731a560e3448d8caf05420a1c26b406181c62b6a012c015004a2cb45c093ed170d0096012804983e62cd2012c015009200943898a6b056d012600a8b3b0f1e38fc5e78631006b27ec66e91c703e9005601a8015008100d60308015174a005401a8b330646009641689fb195e246c66e9141004a34ac2578048804b20840124035806a018600a8b7e806b00545d28015105a27ec48d8cdd195e2ccc0309141006a543401296bf0091018600a882d13f633745998be309fa20b44fd8caf2376129c50c4049809220b201ac82d13f6208441196bf0541009640f869d0d3601740124015806a032c00a80cf01b2035c03080eb02e6019c06787030d2e04b43f781650b0616040bc81a7043a21cc153822508ee18e443842a7880a18ec4c241a79fba30d20bcc7ef025a05942bf857d01be0cd42c0870301c6164c06881a71f9a040c8a7879b0f320a9cb098259124e0e3a0b2c7030d2e0fbc6208313121223748868963137e18e44d8879b01ba133461a821d02f1019e381869701b2208c1f789bf099a258c09687ef07620d4c1a888230e061a5c06c812d01ca0d9c1b282031efa18e4508914102f101860308035002a032c06c835f019e1c14099869701b2035c096806702ca0aac51a436d907e052a155c57f0b6e038c2c980d11b0608ac5088a0b0206380c65291f5074e2b620b2c0d71212282c48c81511092)) (q (ReplayFast.packedGroup 6 0x23c6528c8910ae18343049447104a2d8452382c5167d05c62ec85ab08da413c8bc80e10cde06a4627836302e100565b08a4716ae2d549fb870d002a27ea0b8c79f0fb61de416794e881f303e4060800b01e20a8208bcb5928aa1eda07cc0c1001603c42ba809d0bc203e45948b2d29ca18c4aa382ab065503e6060809d001603c42a0803f96ae18c401f409d8282027414380d702960b8c07c80d10182045c0c8800b02e2028450e834f025a1c9c42a8ac10f6a085c2bc86f28323035c0a582e3124e04b40c885d913d203620c8c88d06fa327c08140f9850e002c060809d01ae045c0dd814b05c6287449e834f0e4e04f412f80f901be03642be83132442215c0c8885482e3052c171893d0e4e15d40b8862d0172063491087b5065a5ba20b8c06d01b2142415a82f501a1045e14380d702960b8c50e893d07e60d3c096800b013a030408b81710c5a0cbc06c818d08e657dc910885713d206469df8acd251905c604e9449050e035c171892700161c9c060817101a2064408192e3002e035c171892700161c9c2b78d2f0682037ca1b81030dea5b8426a86f304e6080424e81831a26090c52e4171850e027406b800b0e4e030409e825f01f205c20c8c4c31d9d05c606c80df0afa0b8c4c580eb243a287449e8071023e000442a93bf27a61f440c84117a892052c1718a1d127a249c1f987270db21aac3f7908501be4e1c08190751d9e045c42a81711a1a0c3402842b58aea0b8c50e893d0bf6215c9df82ab8cae18ba143c141013a030400586ab0fde0a1c51f8b290556539415a858f105a3ce44fd8a0523963374444953f25120ade28e86a8856b2cbc51f8b2d1aa220b479c89fb13f228148e58caf19ba222415a928915c10ad6652804d165e28fc59684d312be3ba47f2844c8557002c39385b704be2bcc41689f9140a32945f4888905560ef40dd94e510aa108c1878ad885573b1c59391bf086103e6892832f0be21d942d78fe9278203e466c425f8bca5a84856837c813b050404e825f01ae033c06c814b054f0b8c50e893d07e60d3c096847313d22154afb84251a1a1f54522425f84be0274150d4e5050e28fc5968b37165e134c41691cb1e7227e45028ca5111248fc94484f084bf027400586ab0fde539412f8287147e2cb459b8b2916561c3441691cb125227e45028f390c7232944448291a512369457042878a82291c15b425f818217842ba833529ca097c59b8b2900e24c2459c95411ba209be316862e837f27e40df8ca5247e2b6212fc071105a27ec4fc82e3194a306a12ecb610f222c42112d5f715b1027604e814101ae052c1718a1d10aa01c4007409d82820272111c70f0e1a2c4a0decb911b462e4a04ec1bd105a27ec4fc8a0519ba24cc6528889044628fc5948b2f29ca54fc4248ee9243e14748e5809d0845088e4fd891b191a2862102c765043e4f020dec0c1065e002c2ec9179066a03847638205035a087c0de8b37161a2fb4593421f8e7e3b320d6c7af035a4c6a102c32f0bb2413c19a917929f21742054ca3f15b62cb2044c32124fe20da01acea514363fba00ac6310afe37ec56d400b81521fbc04486fd006a081406b80cb025a00540a8821f0296088c00580df0282196c41f8001219d088e0968103069a08941748001032624445f18e972bfe33742dc80df0bb22132054c0350196033c06b80a9043b000408f8e3917c502a606b836d0fde04b41f9821e811300ec01a815101ae032c09680150b1e022436c8223020610d41a68ac515320ba40998ac11d26380c399821d01520894000811f03261af45488a27127a10cc19c4225825a38d45624223806a04b406580d702a21fbc10f814b044600d400a8205025a032c06b81510fde087c0a580890016037c2c79453023e2a4450e81f59cf60502005c5d9074a09bc446815b0016005c76c8138811300d409680cb01ae05443f7821f029620fc0444093901a1a52044c035019e054406b80cb025a00542c78001023e003c04983f90b4a2a446108089043a24f44df8a1d077e07d2111c1330a0e2baa10fc34f05c624f450e88572442215456095f7159a0c3c1118225091508361f1908d22f1081601a804083eb143478041a79e02220c50e915728b101263cd853a806b00d402440679056350471589fb0c16430a01ac067006a2e9c03380350e0220ac4fd8d2b11162ccc380836880cf00d400a858f00ce0a040fa80c925de20ac4fd8d2b1116069c0fb8697105627ec66e91411a561e3c71f83cd19f621248f8821d03420f7437741f580ce00d40fa8701105627ec695888b0fde0a040fbc701105627e46528a01138648fc4fd90e90d2e34ac66e81f3140a222404a924723960ad420f40958e020a3c200809519d507d66608035166e0ff466e82e31b822d8441f8bb683e71e6c42482eb0d7d03fe380882b13f2329450089c313f602941fb8cc4814b33745698701012f1a5c47792111591019e07f80352d8a27ec66e9141202234ac44589f9194a246c05280150b1e025c0d38e15247e43a459182231b06062403341a7a7da2ee204bc0352d8a27ec66e90111a56222c502888913f2329450089c305c600540d38097272217640f940978d2e23bc91f87ef19ba45040fa822303e617c479a828f012e371457e40978d2e025a0faccdd22822c5c7748d831592225c245852483e7) (q (ReplayFast.packedGroup 6 0x105400c81390cfa0e8c7e0846500850066050806d0e4e006469e407780160054060801d00be00d41d08727107e449404e9449002e1bd4b7096e70ade09cc24e8d131f82137c03e83f5030203cc3bd80d3020e0e6c1f183e51e72037c4248f211f7500d6005801500da0074393809d006a34f43ef8019900e006201ac03506f5017e393806d0be21d941f88fe905ce048420d80ef03da4ef201fc09f00da1c9c02c803f20de126a01fc5f10e4e297406e81db045900760058015013a030400e80f9012600fc03b81390456094c03c821900be040a03cc00b0182005404e801d01f2024c03b803f027219c43938d7104562f8404f882d13f2329442a87b50dea41bc6134077807e002c0608015013a007407c809300f201dc10c810301ae017e068805f01b101de00580c1002a027400e80f901261c9c3388be100ae00fc03c8119070a20b44fc8a03194a3494a5280770ef61ebc73c817d105a345cac392ff01a6035417484f680ef39e403b4079882a35aa03bc7272b0e39f40c292ff01a6041403c846f1cb500fe00580c1002a027400e80f901261c9c3388be102ee00fc416816113f235c4652824700ee1dec67e4077905a27e45f481610272093476780771d8e05741294077826209cc1d194cf020a01e403b846f04861b5a0bbc0d7056a052a0b0c82d13f232945f48e790dea34f41268ec7071e11220aed1d70521024e338809f0e4e3af42f281ed024e03a42ea93e100fe01641078161262a2b9c0da809281f3002c3938d2f2892005cb0a9645210a561c76c963d00161c9c07c87a908de3f0207cc00b00c31c9c40e81fd1cb500763938d2f224a01b42ec96eb00c2027c338888d03a2174402b811903b2073497f8385006a037400e8237265e057403e837b0366083206ec7271fd20aac98d40618e4e1764b758d2f2892005cb1496451db200d41bd806101ba1ebc3d580f302b90376393963b2c7a3b647f4881d04860c04346820c80c31c9c69780172c7a51243b2859105a5005600a806101ae20fc10e80ce81031a7c4fd89f919ba272c65288470ed2182c7804061813a0184040819101ba3a645c840dd905a280c06e8d2520b2286206ec3fd13f627e45028cdd1236329444488b71b062f8c0bb9211247e03d431a88d5085220da040c061013a0304005819701b9018604e81af0102018451f8b3716562cb43868631105a131c67589f907fe32940e14061810202741628081035e005404e80c100c2088c41589fb19ba0a5407c40618fde0a9c41689fb14063494a52806101f102060d7801501022cdc595870d105627e46528da504fd020606080810bb2223400581e114c62d34174834d1532345c56080d51056085c2d786fd055507860d781e1018202042ec81af0ce20284005873f07fa367479c862d0ef6413c2d7821f2dca53e42ea42d98a360b061ff8ae0845704c420a83a28103005404e81af010228fc59b8b2b0e1a20ac4fd89f919ba329491f822b165a486426383ff031108ae4158a0113862cdc060883f26122ce46a0895d0cae11e47b94081835e02041158a6316e62c7c50c8dee845702040d781e1844620ac4fd891b1a2e0ff40bb82e8838748fc0c441458d0205c2040c1e1035e005404e80c100161aac3f782a7010220b44fd8a0113f2280c5028cdd1236259c6528d25111244bca52806115f62da40e18dc507fa2f8c91f870d0c6a225c0c4894f12ee1c24176856906ea051422c40818016176411583fd0582292c5a083fd05d2345c0408ac5105618b436d8ac685831cfc3868ceb1e7218b43bd904f0b5e16ac76680f308da0aca115c22b02e10a9e00587ef027a117415382c101f32da407c870d1a610a9e102822b8c92192c15941af802a0f2404e80c1001603c41538a3f166e2cb4318857f035e2c34387879119d638ac4fd89f907fe10046578947194a48fc89792110312226c28d85111a12325a0d7c09d0182002c07882a7165a15fc59b8a3f002a20fc9848b39035e2bccae8882d13f627e466e8ca524f248fc07a8320835f1a7c04e80c1001603c4596857f0c6228fc2ba822b135e06bc5938479088236947ca8ac7099e32a450f835906ae0ffc53e8873023a234a162d47517050a9e00580c1013a065e078882d13f6345c66e829501f3293c174408f94a62dec030ccaf00c2485a00ac09d01821fbc00a808f025a035c067814b069e0b8c1f98927127a28741538855158203643ea84231cf636bc07a80df1216176419e888d02a9023e07c809d0182002c35587ef29ca065c51f8b37011e002c2ba873d01e22cb431892192a82285c3da930911121e7c33c8422832f150407cc09d01822ca452380f905420da200ac09d0182002c00a812d01ae033c0a5834f05c60fcc49e8a1d08160a9c42b921110aa036473d8a3515824efc2118daf001e037c06a8217032e0cb456688370f3e05741838635057240ea15ac0d922720342155c64b14b90a865b0870d16a9005600a862d1b3254fa148c3d7168503e600580f1007d005604e80f9002a0a440c8cb371656064459742918a820a1e5b08b5916aa06461428df127ed005607c809d00161aac3f78015147e2cdc594808f96561c34415892913f627e450291cb0c6a337465288890522471a00ac0f9013a1fbc04785410029023ea72809d0182002c8bc80d502e23b1c1b792031232) (ReplayFast.packedGroup 6 0x5d2031c00b00121e7c3ad87ef011a1aac9fc818b105627ec50089f919ba259c652912f242248fc43f89d50126030c8e3806300ca1e72049c00b0f3e4fe444287ef050e2c445aa89f515ee012c4e98b5d08f2176444681450b9d023601d808d01f2024c5b08b83169a01c45db80d7172232ec4168d5107ce1f3c3e891cb009a3f4a06bc09301f216dc06b8cce812703e40388093199e03fe6528be910aa369436d94551d9e2d3a07cc0f916c20fb45318071176e20b479c89f9140a472c652888906422154afb896081f3024c38786fd001201c40559525197502ae670800a812701c400486ab105627e46528da516c6299c061408d801603041979531001202ac049882d13f22fa4652858f0fde03e4674888518c221546d2958f28aa2d3c0468b0681f320b45018d25294a281444489fb19ba002435580dd01f22d8458f947b238e472c70982b681f320b45018d25294a27e46528a0112ce030c5888af716aa2d64774923f0096120c079d19f13a503be2538a4e815f02bc59140dd84462dcc3928b1e8127176419a8093065e413c2d785cf04d61292056c35d10d500260048baf1a4620b452f8b5f13f627e450291cb19ba329444480ad2985030e691882b125227ec4fc8a05239633746528889015b471c6d2808fa51201e628e8ae0801300245318b6107da20b490f8f3913f228148e58049194a222448f84228013002434b8701105627ec50089f9140a34ac66e89c3194a222444581f3247e01e4047809d96b250e45ab8d5509d901e6380882b13f2329434b8a01138648fc4fd8d2b19ba07cc4458a05111201e4047c0ff011e3ba48e5828e811f0fb411240798016163c380882b13f2329434b8a01138623bc91f89fb1a5633740f9888b140a22245018d2521d200245ac80791dd222641478953080233ac316819f0a4a066c5ae953115ee05346b2828d05121b04a5080c2811b20b45f59436802b002c2f682928013023400a85b700122ebc5af8b4b17020fb41aa882d13f609240df4009811a005406e800914c62d345c1808f01920c6cb6696bf0bc215d407783ed0b6e0cd404e8a0b127651ec13784248013023406e80150b6e1c0441589fb13f234ac6528be9111648fc004808f015903765b08a47167e1c0403c882b284a13ec4fd8a0113f2472c4e18ca523e60a3a06bcb61169a02761aa8ca517d2215c8df8d0d013902b65a18355098902768fa88a8811b00540468b5f013a2e02046c015011a2d845c1809d87da366c79c8631029d023e1f6882b125227ec4fc8a05239618e466e8ca511122b4c42b88552bee3a74211408d8e0220ac4fd8d2b21d2222c04680ff011e13f407f8070811b01dc34b8701105628044e189f9194a48fc4fd8d2b19ba07cc4458a031a4a43a4046838b002a16dc5ab807903123554238885715b221c443b84bb15ee078c0e38c531292051c18880bf1149023e380882b13f634ac34b8cdd03e627e4715884926a60fdc377844b106e0e341b9408d811a4044b6289fb1a56222c5d38ba50b6e2d7407f83ed05ad005606b8015202220ac4fd8d2b111627e45f48ca51266337404785b710ae02740568009169a51ec1f6860d1ddd027680885d9065e16ac22080710139035e0478093002a404441589fb1a56222c502888913f2329466e80ad07da035c49440ada02227ec695888b13f232945b08b1116be43a491f8a070311024e2ec832f0b5e024c2d540a9801608ec118932f0545005600580dd011e176405680a92bb203ccb6682c305b60c6c0778baf169600545088a0b1c06329476786db10a9005652f8cf3238e18dc31a801509f903be1f68701169a0d5441689fb13f2337407740f3905627ec695888b13f22fa46528cdd01ba02b405485b7118600245d78b4d06aa0fb4077cdc1090d002690880ff225e2d2c42a83551d9e0024350853e81bb002c04785d9015a02a4aec888d0756037437e80c92d9a0b0c2ba89430476095400b8f25067e026206ec82b13f634ac4458a05111227e465289fb19ba0fb467980d7a38e108c21286370c6a4a24436891e815b0a0403c40a980160a0404785d92bb20cbc19a953100f202a406496cd0aea1a54b3b81f0815320ac4fc8a05194a22242db83ed05a902962a382d0813b13f4a0594be81270cd4446843d289e08040388ebf06520662047c08d20222d741f68093011a5b144fd808f16b90236140807907da02340568093905633ac4fd8a0113f218dc4e18ca5174e296c0528ba4811b0fb4046408f99ba053c8e340799f862d845238b5f0fde07da03bc3610015010e87b804280bf18d44c783d28017002c01d404389ce0594254401d8f5e3cec03e4019976e299c5c98b4f16ea554459082df105d00563ad8ae08017006400e809d0016005474c80d7244a036200ac4cb01be2cbc57e8b7b0c623caa005c0150032007404e813d0016010c06b815101b2037c14a8a2f14221ed44918cbd2dcd010e3f7882d13f627e405483cf011d00d6a249386803300740058015013a030400c805f0226010c03680590069017e00c800b002a449400e809d01820acc32582050087086402180d701a2037c54681028087086441689f91a2e329417497a2807f04ac0444035806a07b401f4035a24a1c9ca2485f124c607bc3d7807d2d26344c34693c08033002c00e80150e4e030402f803500ee))))) (q (q (q (ReplayFast.packedGroup 6 0x127c05982cf0856004209fc033097e20ac5018d2513f232944fd8cdd00e2505c580905916ba484458d8929140a22244fc8ca513f6337431a8845174a0496686837f1529027e04f8b448227002436c8b57013e2d0a080c82b13f232945f480090db22d2404f8b5c81ff002c955925904e634e407694ce813f0d5409f4033807603042ba8009022600cc04f877b0202015409d882d1e7227ec1f2816501fe002c39887af04663c52080c09f0ef600240a88ebd020220b44fd89f919ba32940a288468203002c0608575022605440198009013e3af42fd81010ef604943d7824b03de03dc1998f3907ca06e40e4818282031dec3cf817502320404423417580161e8c07b879f0ef6105c00483af068e0d0440b96ff2b4e48f204fc00900660304053837b013d03fe66e84fd238e03fa04fc00b0012054404f882d13f2329408980330276015406080a70aea1cc428481251dee059c1198f0310ae01f405c81830cae5c6c100409f8012030401980a702a21cc475e809f024a059eaca800a813f002c06085fb00123af401980a702a215d439881251dee396c7f4824b00fa110411c81670996027c31680a3905a27ec6578cdd0b3251ca04fc00b03de03b434a809f068a2074a2492f702f6058c1bb81b8813f028c04f839682cf0ebc1a3834128925c4400b41019422282c68b8ca51cf60a5a053c5750e621f641038fe1014e58f467f403382a2044c06080090e62059c3bd816502de20b479c89fb13f20f9476891d719ba32945f488470066002c316843b1cda4d3c0a2824d10ae4d5432b84111d7e0404100416f801615d42fd8ecb076e014cb4b84e30a5a1eca0b3c00b02a20024b7c816509fa20b479c89fb1da23374a598033806618c4b6740338012054406085090065051e00585750e6217ec1db8053135e4fc413d8493028e03b475b416582a200248dd882d13f627e466e807102bb32941e781452ab1055e005932f04c601f20a8c0090182044c0a8815706f605720b0c5750e62058440e87b5289207b40b384f9001617b400a8695046a195c0b28dc882cf002c0f685ed265e098c34a807d0cae075c181816587ca57fa0b0c00b01f61cc4acc932f068a35dc00a415d801615d439885ed065e576400a95310b560b0c11a813b030e119c0a190b1068e0bf49654157801615d43988157040e0b8417e82fb0285055e00585ed2bb21e8a0a8c00b001203042ba87310bda5c5c65f88550f6a0534997823b0686207417c934729b602620a6c7311cfa00520a3d44923f6005a090c00b0aea1cc42f697170fb239f400a8099265e56649a382068227002c060857500121cc4264810901ae044c02a882d13f627e466e8ca502420bfcaca8ef7046600d4179807d0a02027c1a2812f1d1a051631881399cf62dea097c0b9068e08a2090c0090182035c41689fb19ba1324090812589fa3ce47688033905a27ec65780ef13f233748e38ca516ae2d640198b5e8243035c08484c90aea1cc43ec8fe125c601c408c88470ef6081c0538cfe823318c424641138016002406085750e6217ec1d680350cfa027c0f6969b024a3b5c0b1869501da18b4249824b1fc21bcc27e95c481af04242f680d7020a015413d837b0225045e2f685750e62005413996452ede055c34a851f1dd9044e2f685750e620cbc0c38015068e5912084c00b04da0eac1da4105801615d439885ed2e2e44b401a8273002a02649ef932f0f46566410340d7801601b4398816701ad03fe0058b6316222d7c38d87f881af03ec1d6867d14e9030e0b7863307d6068a049d5310015023ea0a882a811b002c07d85f5198d02062bf868280cb0d547678391021a1d62031cba70e1e2c6a026d3eb001500c6005873d0aea427c10886d1103a117c11c8345063204bc0ee400980761fbc04680090062018c5b08b4d174e0fb41aa804d170618c490c83b92a82282c64484870ece3d9a026c35507da298c0788b7300ca2edc4168d9b1e72013468b86350211019600587ef0eb622142438b1f13f237ba031c031011a0024031806507da0204049882b01fe282c49d9219238e33cc5278b43170a1a24944863706aa287411e8f948103002c1f687ef0d561d6c442808f0f222c3c58a83552432110c505406580160024046803100c62cfc032888516c61a7c240882c80c700c4046800900c6041400586ab0f3e22149fc80dd1056030c5008a43149628ec678897e80c70234004806328aa0204632873f0542520c08b4063801600c459f8a47011a00243cf888527f2097458880dd16aa27e45f684fb18623294410882306ae0d6418287d524222ab2018c08d0012018c5b08ba707da00c45c186311b3500c60058ce901e203740188929172218b42ec888d02e1018e046806301ae0416049882c81f30e4c69c40d78016002404680d716ae01943188dc307ca366a06bc00b00c602340048ce90102024c4158791044603c458d409393f627e450291cb19ba329444491c719e644bc6d29211247e4a2428e95dc81030234523945516c609745888a0101021c3c4e1878d0f164fd40c4406380161fbc04680090d561d6c442806300ca20b4047c3ed13f628148e58cdd111248648e38cf3149e023a032c08d148e2d5c12e8b110c6215fc4fd89f91a2e1c3c6758e2b195e32941ff8401225e484491f81891126011c28d88cd049e) (ReplayFast.packedGroup 6 0x3040bd80470012013c02687ef027a0eb428c80b104f22fd47de404d80160edc02640478016002402780c10bf615d404e817b011a3b2c35587ef008e02f204ec00b013a1cf4765816704963bdc880807d01ee07240c0830b26aa046c988920501a5046e00591011db64c42023c13d023220b403b86310afe00241e489fb13f2345c6578cdd128e32940234119962a1c3c5c140bd82f6013c04687ef027a20ac4fd89f9195e329405e80ef01f32b6c09c40bd8016013c7658009013a20ac4fc8be9194a05ec04686ab0fde04f42db8ebd017a2c545a18b83242248fc600912f023613ea05ec077105627e465289fb128e33746578d17027a00241e4857f0c62011e22b927924320bbc9088d5515722b84023851b0a22167c8f780bd1f5d02760058ef70839014e0ff8298809f0274029804f097e20ac502888913f232944fd8cdd001205ec094813d0c6218dc31a8a4f17020dfc908887d106e215c46c885503ce1ee204ec00b00a6013c25f882b13f633740608009031654c2049c00b065e54c2027c0c100a605ec07c809309561fbc0278ebd0232061c75d404f801604f480896c5031202744fd8a0113f21b2c2db8d2b19e2270c6528be909fa222c3ad804f163a2ebc5a59373242248fc897838f072a046e44983590235013e67582ef027a48442008049051e223c58f89c5009e435442a40938016014c06085fb01f6064400580fb00a60304049932f268e029c27e816083230024b6289fb19ba16bc0c5c62d025320fc31240f982f6030402987ef0012048c0ab80f9013b404409e809c81f3002c1d692591f7a04a411580f8831340443188635149e2c545c08b83284a1b1c0c44157801642a465383010812055a0c3c77b014e13f20c2cb150e362e02091c00b0e6200d404ac4152d35014e0bd80c100a6002c3ff87ef027a025400d857f0c6220b46c289fb00522b6a04ac00b0ffe1fbc09e882913f2329404a8123005b18c4016412380161ccc3ff88571cf6195c0918b7a80a703040bd818500161d2c2ba85fb00a6138c22081470ffe036c3188cc31fed061600587ff028e1fbc04ac13d105227ec50089f9140a34ac66e89c3194a22244458adb17022e0c908837f012900b62bf802c8037006c5c041838e66097a091c5e5024505f62b9869482f7050400441799302284206dcb830e022e02016ce71005a036a07fc0ff001505be3839396828f002c3998f41028e1e8c0b74163801603b497b816282ef34040054127824e42b4a2486f281ff3ef419294311dae04a467680fe82eb0f7c00541658ffe002a0aec657075d056600580fb194e42a4180938082a3002c192839e827f002c3ff85ed05265764132823105860d0c128411380161ffc2ec888d2bb202a41c0840f06860944132826904f902c641489fb13f232bc47c80ef01b62e0c5bd828516d1027663780b10cb62dea028c00b010e1c9c0b3912500fa03f41a485b308ca040413981c91aee4d9c7a64033aee6002a004c03b00120144043837b00a200cc08980090e4e021c09f96bd105a3ce44fd89f907ca3b446578cdd194a2fa40a8815904be03bc0ae91d710aa1ed43e89315049a3b3c1ff809c82bb002c09297830f5d056679c882d13f633744238a031a4a28044b38cf1001200cc02894a5238e068439387ef16aa2d5c5888af707fe18e4392806b12f601d422085970da6359410b84211efd049600587272ad2396ca2d812482a3002c1f2872702ce0fa4b7c8e6d047e1ebca2d8c2700fe04bca24831d23ae561c1268389269d04fe00580510066044c00487272ad2021c3bd8e5b28b6030441689f9194a04940058e5b2df21c9c42a87b51dc24c540fe8ff304ed0496393816701723fa472d841b068e04bc100807d08c6077a089c03b02260144004808706f5044e01d800b00120144019872702ce021c892807d01fa0d242d98465105a27ec66e8101047207247f483e51a9904060c180d32e360804b20908f03b6599a05bcb690e4a2c52040c77b0101028e2598b7a810f1c9c0b38ea520321342028c0510066021c66084fd1a5633744248ed107da2d7c34c84dc810f014427e8033010e028c02884fd105638ac4fd89f90c6e34ac66e8ca52a32212476880ad82560ffc04440a380a213f401980a3010f3a1404340a38b1e014427e882b1c5627ec6958cdd2a32212476880a316be1a6401240a380a213f471d882a810f2d5438c8b5e80a300ec0388051010e20b44fd89f919ba057204fc6370c6a20dc056805e810f00cc0388051010e12fc4158a051112280c69289fb19ba27e4157809f12523294908862d0c6a024c16694a5079e2e3c58b83ed0249027e1e78b58810f1fbc3ad800928a6333c00486d9194a2fa473d809f16b101460388033014612fc41589fb19ba021c05b91c7140a22244fc8ca50fde1d6c00486d919e64844422885510ae108c2a3830f00a102de5aa8b5702b22d7a051c08700121fbc038875b28a61ccc76c8d2f002e06ec41689fb13f233746528be9022634342bf8631243249e405194c323ae1abc05b408780121fbc038875b00661b64043813f097e20ac4fc8a05194a2fa444481010bb2215442b8d0d2422195c02885d1062a0c3c083839523ae108a080c7ef0eb6040209fc1790181021e00580330012514c043813f028b002c3ec85d9074a576444687a30662)) (q (ReplayFast.packedGroup 6 0x146c35a82c08087009400c800903c6010c24a8097105a27e465288f9283e1c045828b4d131a050204bc04303c60094b66901101920024023819103ce20b44fc8ca503ba0502021c1e3004a5b3480880c90dfa00242ed84b10aea06e412a82c3015201ec0c8818901320b2410a827112860aa400b84e30b5259da015c72702ce002c1de84c9082a04c41158671035e0ea46b881df073a03b409b402583c605ec021802b02f6078c00c882b1406349401294a513f232944fd8cdd195e1aac3f78169005f00bc04b8b84805705ec0f180191056280c6928025005652944fd8cdd13f20224021c169003220ac5018d25294a27e465289fb19ba010c0178bbc81131c9c0b3912500fa063c65281e1005f04ac0448321005d07861e78b93037a2ea20dac7b5049a3d5a021c0191056280c69294a513f232940b480428343002c39387d905fe427c0fe86f280873a0402140978c62486493c82d91fed00ae01d80970fde00240a0882b13f232944fd8cdd195e009435586310afe486493c845705de35547fb851b00562b82079d21907ca4c4c0ec4097905627e465281e30d12025c0f1882b1402270c012800902de03cc0d0882b13f232940fa800883432e44ac78d9e81e70024012816f012e078c3f7882b13f223e46528a01138600641c5817b03ba03c40d0921101e62c7c5db8b9116e63f94163804b036903ce4fc8ca51402270c91f96f7103603ca0eed025057906d600c882b14063494a528a0119e20244449889711e222c413091cb036a0c842108f3881e727e46528a0112ce2dd45c9804b0906088407941a1960a2c1c57e942915f1025e0f1882b13f2329401280190012025c344816f0276068415281bd8bb206e425641a180f6023408d416f809e1cfc0ee89310f5e02b607b8188812f078c41594a3004a006400481412a7a03c42ec888d037205c43d784ad0c9202340c48a4103b5019e2bf83d8804b00ec0f184fd004a20a48e189fb13f234ac66e8ca52a3218940d0817b0c6a18c41ff8b85005704ac41b402583c613f44158e2b13f627e46958cdd2a3221240d0817b0c6a025c056806703c613f40158e2b02f618d441589fb19ba21240d083e51a5654644fc8ca50c5a00942ec85ab088205bc0a1821707fe1b1441b812b176105be2ec81b9074a0064004888d0662315400b81f1093e2fbc40c84130166542477640ad80ce05ec0f184fd003200ac41589fb19ba21241f289f9194a38ac3168055004a17b40348e9504f6110408b814303c2085c15f406783c613f40158e2b02f620ac4fd8cdd10920684695951913f232945d28b1b175212d401f402b83c613f4012801902f600ac0338057010a20a44fd89f9238634ac66e95190c4a18dc31a809787fe023e41b8ca502560f3c5c940858e661764b7581b9016602a41338e7d101e0ac2033c009105638ac4fd862d19ba0054424804d04ce0f94073946f01ee0b0a015c17b03c613f441491c313f627e46958cdd194a54643128637015a2ea2012c17b03c6502c27e802500ce20bc3658f391bae27ec50089f90c6a18dc1ff802b1386329441b809702562eda012c0250502078c27e940b010a1fbc0b781ef1056023c7158dd908020ffc4fd89f90c72068c6958cdd03fe0e34484408583c600941408009105227ec6958cdd111618940f58084813b18c40bd4085970207dc5c14025810a027414081e32816163c4158e2b13f628044fc8d2b19ba270c652888b10920684a0f91f103e61afc0d181fb03fe24240128585037907be5d98d23175d021604e81e3281605ec03380850bb254f2033d40b1762507403340859c5620ac31689fb010a16aa0f3d32f027d02760f184fc80b7027402d41e3907e00220f0ce7b171d05be6918b82815f05bc0574043a422010a00cc0190075062e077818b1f1d002e1f4800a83bb21d400541db9972002a0ecc411001507469ee800a80b7016c00540b38166002a0e7c88500150736765800a83933c54005407780ee13020e3cca70015070ebc0800a8133026400541bfa152002a0ddd2ab001506e6aec800a836b01dc3ee41b3ac46002a0d7d569001506aeb7c800a834b0b2c00541a380ee0a6a0cfd5990015066e9a3800a832f1fe400541919f72002a0c4d4850015050e0a1800a830323240054161a00e002a094d3a50015049e880800a823744ac00540fd9e06002a07dc077114d03e6736800a81ef03f400540ef81f6002a076c379001503a603b822681cf0e1c00540d38706002a05ec07701cd02c6203800a812b1024005408d8482002a02cc2350015013e11f800a809b08c400540478756002a016c3ad0015006600580470012013c02680590fde04f400c86fd01ba030404680952ad202c441689fb13f232bc65280ef01f2050200cc00b008e0024027804d00b21fbc09e817b00321c9c060808d105627e465280952ad202c401681388163002c393804d1a5e179419380e9024e5a2407687e12c7a06943d78060812b002c04687272b2a03ec8929101039d02360058727075a107487f87a9012a106a00cc17b008e0024027804d0fde0304046882b140227e44e18ca50162027441f801910ae196c62d40b1905627e45f48ca51402270c0588a4f162a2da45a18b83242248fc12b9269180220841ac846a816304f4016409d8016179407d9007035611b44fe408d8016) (ReplayFast.packedGroup 6 0x32a4b128a1f143a18dc307891119ba4be41ac837f023900962ec81b90152011c44681912572046c0f8932f124205f200ec00900320a0406880cb0d2e03642bf8631003a009408180430cc2197c28580670faa32a442a879b0f32287c515887080cf0064318850b0afe226444d804900ce49e2021c6310afe215c6418a1f143a1e6c755891119ba49441ab8d55053a3fda012c5e1008e223495c83b2803b002406c86310afe032c34b80eb02e6007401287031fee080c3cd87991d5607fc5088d55034500f60048039019e032c060803d02660544021406794562842032c1410071010e08180b5107e003a01ec0190012030409e8039019e1fbc0b280d9028220fc56d9593023d00e60048019019e032c34b814b007a04cc38294250d8e00e4068804301be00fc32d8e7b25b6551c50f8a250f3218dc6ff816d10da519444d40438012006401c80d10196033c01e8133284a1c14060814b005e0fb434b804301b211f401f863124320634aa38a170fa61984031c88915290136aa591c68087002400c80d101961b1c382814b07da1a5c2ec807100860634aa38cf306561f4c32b86611422285c0f285cf11363a4c6ff8889009211e421186bf05061b92021c0190d8e50941f686970c5a18dc31a85ab106e21c422080f5143e28745118a251d2624cc4448d0b250a086c54a892d0676027a01cc009007a04cc060814b019604f4021815101be056406c87ed0032002406f857d019e1c1434b847d0d8e052c017875b00720634aa38cf30fa619945088a13141621fc0a989b512ea0d7446281b109ea112c21b40398012006406787050d2e11f406f86c7284a18ec43680390cca198c44d40438012033c09986c707da040c0aa80b5124e380c3e98933127e332c77740398012006406f80cf0d2e215c96d9547143e1e6c3cc863b1246054c41b90af06ba0d6c01c403d8012033c0658043007a002406c814b07da1a5c1dc86310afe48641ae835b031a551c50887d30faa198475592230361010e00c80090182052c1f680cf01961a5c01f804301be161432d926f1cf64b6caa380c506b6287c50e879b0c5a011c4918933027e027c7d880ea8087002400c803f029600bc060816501a20fb406780cb0d2e17640dc87a30086040c066804d01d61c0c0ea80630c2a198432f889b009218dc0f2832a80c7002400c80cf01961c0c081814b0d2e215c0628e91143e16342c58e0300c901360048019019a040c0a583ed0aea1d2c16182db068620743da818d10aa3d2450e825912661a8404f4043808e044a01fc009007b052c038802f8012000400792e8803b002400e80d8804b002406c8c4101d500766bf80ea8037002408f800f25c10066004812c802b21540da83948013009437e801b001220b44fd8caf19ba05ec3188081108d0026004803f002a00f401240098012007400c802f003620b44fd8caf19ba03cc0bd401d807e005405b80248013009437e801b003a059c77b807d0012049c0178015003204ec0d281c8805f006c00e87ef007e00240d08141105a27ec6578cdd018200ac01788470ef6396c2208ff7014500be00c801b105a280c69294a513f232944fd8cdd195e00fc3558637005d00fe00c8009003a006c012801500da0f2c4168a031a4a52944fd8cdd13f205040f180888037005401281e30036061404e86ea8037005401284bf0382006402a801d0dfa002401f813b003617b42ba80692e2e119c093811b01a603dc04c8059058500fe00a801903c6009425f81c100aa007400d85ed04f600fc08b401b802a006c012403f8c5a1baa00dcb1b0e362e9200ac03b002a007401286fd009e00240d5816f1832002400a801d03561dec005882d13f22fa4652804f0f52062406a80250dfa297407c81cf02de0a0422f81c32f62010cae4817a802b00540bd801b09fa20b43758f3913f627e4318863707fe33746528a4f007e2e1200dc17b003a00543f78025009a46ec033801a809b1fbc41689f9194a019c09c40459dd22582021c019003a1b6457d8b8516f62d0c7f28ee9180a171c686809106ae53d200ac01503c61baa00ac17b003a009400c86370c6a005402b8323010a078c27e882d1e7227e450183ff1a4a529404740158c5a007401286fd00123a5402182ad0bda15d400a814d2e2e013413387df069651bc4038531015a01f2021c01d02420ab2014c0d501cd00760218025008a0074057820b009e05ec2bf863108c2009437e80091ea649b40c4401d808a010c35580250fde007408c817b0afe18c40f1882d1b0a366c4fd89f9005210046578cdd194a00ba00ec045008600640bd801d00c615fc31880ab105a36144fd80d519ba41c40ec40ab804a1bf4055804280c700941b88b82803b05ec021804f003a039c06a80632112018c02181cf008a009437e958d19521dec76680c880c7010c004804f003a039c031817b039e011401286fd0c5a18c4ac687b716f617840648ecd04e224840d640c98086013c01286fd003a1b4c22f846901ce070c159401d804a1bf400480b1012a0072031c043039e0a92022c043004a018cb638045015d018e0218025001205bc06e80f100c5025e07b87af0365010e012804301b60c6c004882d13f6337403384fd24f20502033c019105a280c69294a513f63374657802500121d6c0a0863115b63fdc90c927900ce))) (q (q (ReplayFast.packedGroup 6 0x1e002800300da050402840038012001c06880230006040c00d8009002e07e400180070206008c0608011019600142ec8e95001e20fc07581330276047c00081930e3a13ac0cb8a1d1992215442b921110460d643e886570362173c277844508f23da446889b8802f002400181030046001c068801700375d9406f40178006030400380050bb23a54059849f003a19c42e740038012008c0088007000a009400b80df0006008400d8eed020e04d49d380a10f6a128c6ea401b800a09cc20a809b08f24eda001c0090196009407580050046005c06f8007005204cc38e80d10096161432d80c1002220fc08f80010326007c316932f25c2211cbb680b10f9e1f4450884ef1d26006c35f821b0005007e0048011000a20fc000811f019600940758023002e037c01481330e3a007c2d984411ed20f3c4d8401f8012032c0088023002e037c01280eb000a001c01481330e3a20fc08f80c1000200bc01f842d01a2012c2c2865b01aa03dc0188bd1020e042c01e816b0396007c0eb80330072169c21c869510322034379403380120004bb68635006500fe004800502b639ec3ef849d143a1bec1cc8196807b002400c842d0326000408f80cb0e3a161432d838b07920ea41f1824d057200f401c84411ed223744dd807711fa014a01ec0090326000408f80cb2eda1dbc31b8635139a01cca35403989ca10fc23c809a806700240c980010196187cbb689990c6e3a4c351403181da0f6c1d18197020e262c7dd402f8132002406585b32662110403d8f69048a301c0738a1307ca06da014c5650301005e0048025000a03040088007074a1764446815b0372512400b81f104ea424497193b507521734059881928ee016499740258012008c06080070196001439881091d2a15d42f6810500aa037c13d84e3023e196c08b862d265e16a4970819f0336379a011c1410021007624f95910ba5006e74988bf2502052410b80288023002400c800701a2032c2c7814b01820fb400d8103019a004406f9437124e380c66e8933143e471c1bf8cf31dde39ec3cc81950d510046004810307da00142ec8e951992337449991c7078a33cc1e8877b0fb218b415c80108037002400c814b07da006c09980c1000e0344065800501ae03ac00e80df004601c41e78f830cb6026c505893b021e551c23f837f0c6a2a52011c0090032032c38e83ed023e00040c983c525d24b6c0268a13142e1f3c332844f05e2018a00ec0090196006c09980050182035c075871d029605142ec80010326013422085ab06f60cba00dc0090182052c00380d1001a040c00780df286e249c7018cdd143e0f1473d8070801f001400380e300ae0212006c0330009001e00480190196003409980c10126003c1e4801b0206007406f8e7b143e28747018cdd139649a41bf8023120e009408f80010326189493786370c6a0d64438883702be001c0458960804b20fc007401d8012003c00681330196001475e8161031620fc07584411422047c000871d2c11006e00485f101de055c0e381bf01d60f9409382170e3a192441f85b500021104117400f8012006406085f10126032c0a583ed001e040c066801b01be196c9378e7b2a8e4b6c34d869d143a1e6c499805e80370744b7d8cc8801f0564060400d82ca0302002c0090036001406c8631003a00040078ca8800b0024002801b001a033c0b78133003a047c007869f008203c4075817f0012003400d801d008203c4002816f00b606f403d80b10f5602340c4814303b629040d480e0803b20fc002c0090032006c00680cf0296001406c857f0c6206340178cf32a8e1ed43e987d50f3e073c0608a11142e198432d889b02663aac47b8e031112037c0aa815100620344075804b0186317c3888496800b00240a5800d019e007442a8a1f143a380c6ff8cdd126600bc00280df001200340e7813302aa03042ec8025111a1f6a00ec00900360034067800f0f3e4fe4075801d00de037a00ec009001e00340e7879f0f6a006c06085d9037a01ec046842f004a050c17b87791f920072012c00d0f3e06f4046842f1fda01ec2ec93f9003622340b885a901ce0bdc2158779003b0f0c2e74005801200641f686ab0fde1d6c3cf81cf27f204cc0758005104233cc8e3907907a6065403c401b828200fa006c009003a032c00680df00ca196c06c8631003620fc01c401d8012006400680df00ca196c2c280390792033c06586970b1e20fc08f8001001e006c7808fad0c6e18d450f8a1d1d2637fc66e89cb05160dfc011876b0ed201ac4728907041213bc4aa81a708aa1c1407486c2801b002400c80390792033c0658697007a0344032801d02661c14a1286c7004a03642bf863108fa010c00682570a1621b441b889b01ea0434acb400d80321a5c382857f0c62010c23e86c7284a142c436883710e2226c463896d01ea198450f8a1d122233744a3911d0176031c07d800d1d6213ca021d12f0fa6287c50e8dff128e116c37040258012032c067801d02661b1ca12870500ca030401c85d9001200641e480cf01961a5c41f811f0002003c02186370c6a009441b866111fe069a021c009023e032c06786250036284432b8dff2a89009600c86370c6a21b441b889b11fe197c0d3401d8012006403280c1007a00e406780cb0d2e00740128103107e047c000800f1b4a) (ReplayFast.packedGroup 5 0x2400b4013800600140038727001a06bc060800b034200ac1de81310ce20dec6b88125004e05dc3d7400d81820dac0024007801200640068103000e000c06c87ef0026037c73d8f83143a044456d40138012000c06c80070c62001400e8847195228443da902d1d56004a00ec009000a000c06c80070c624fbc8dd81731fee3aac5088cf306d9006e00480d90c62551c1b6400d8012000c003800d003605cc06c863102f2211a00dc00d000e006c00480df000a0424398800301b218c44238a111d56248c6f28441018215d465e829e8037002400284c900810036004800301b2001c318800527de514c0608133030e03ac0b9801d0036003200ec0090032032c38e80030f32036400386310fde03440258ff705ca260c0248967088d006e004802d0376103407f401382e63fda006c0df022a3792003c0090026037c00380d1001a040c0a79675063d005600481031422282c7018923194a0052006c0090006001c00980df01a203642be8bfd001a04cc038831f0012006408f80d90afa032c1e28a111426282c50b8eab05e2329444491cd00ba0392009c0090026005e08185b700e2000418f93d11ec24b6c97481c50149004e004801900060304002850902e603ac00380d1019603643f78071023e00040c980130266012c38e808308fa26e46038d2512d2284c818807506fe28b2009c009000a06040948175026200dc0ad40078012000c09e800701be004c0b9801700e2002408180d90afa032c08f80010326007431c863b003e0dfc5088a0b1d562444652859d06b2006c45680bc803f002400c810301b215f44388837115e006c50f8a1d1d56494405e859c802f002400c800701be000c06c801301d605cc2be813d019601c408f800103260034099871d04b6020c46e847d03d218ec60380bf017a284c458837f10f9004e004800301b2001c06f857d018200140a381870022004c0a08016803b002400c8193023e03642be80cb0c4a32a46418a110fa21f3c332819c8037011442a40178012064c0a580cd22fa0f12009c009000a051c2fd85750282029c0a587a302ba4b6a008c009000a1cc42fd802d024619f401a814b03da058c97484931b69001e00480c10196000c0028ebd030603ac0b981330e3a01c40008193009a0c7a001c009000600143938167018206f406f80070b0a025c32d8011020639ec50f892300264e040684011800e000c002872702ce030499781bd224a01f404b806d0b6611947d4827327be0fd43cf86cd03120dea003c003000a1c9c0b380c1265e06f4892807d012e01b40498007002216cc232810101fa349c09d4011800a000c007c141010d)) (q (ReplayFast.packedGroup 3 0x1ed47558ca51912135462f80e504020aec1ea400b8012001c00287270006036400680df0afa002c081801101a204440098001002a471c18f40138182001c002879f039e029a008c009000e001439381671dee01f406085750bf605040e683af0296195c96d877b014e0002005c009000e001439381671dee01f406080030016068401a82f3000204bc00881991d7e01542d6400d801200140038727000603640068013002e15fc318801b254621543da93152dce01fc027906f042658f4752800106f6572403080d50f5e02540ec401b8012000c06c8013002e18c400280070e4e00340d780c103a6320c00d8000802f) (q (ReplayFast.packedGroup 2 0xc06c800d01be15f425e81410012003c000811f0016000c06c800d01be15f40a580cd07da471c9748a1114162444644876707a1003e002800f000d002e0048019001a037c00180d9001603ac00380050e4e059c06080b90afa06840a08125023e00040a587af07da471c96d92e9031e284450586570cca) (ReplayFast.packedGroup 0 0x76002400380050e4e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463722 : (runProg 6 (evenMask 217) (s2463722,get4 s2463722 0) p2463722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h31 h32 h44 h48 h58 h59 h61 h62 h63 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463722 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2883 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u62 (R u32 Z1497 32) 62),Z2271⟩,⟨⟨(R u7 Z286 7),Z3331,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,Z3947,Z951,Z951⟩,Z1752,(R u128 Z2464 128)⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,⟨(R u70 Z1100 70),(R Z4024 u48 48),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨Z612,Z3710,Z612,Z612⟩,⟨(R (R Z1317 u89 89) u122 122),Z4116,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3884,Z858,Z858⟩,(R u32 Z1601 32),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z979,Z3965,Z979,Z979⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨Z503,Z3569,Z503,Z503⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4136,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R (R Z2143 u44 44) u58 58),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3150 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3908,Z889,Z889⟩,Z1693,Z2357⟩,⟨⟨(R u1 Z379 1),Z3436,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z3985,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1824 u44 44),(R Z2565 u58 58)⟩,⟨⟨Z529,Z3617,Z529,Z529⟩,⟨Z1196,Z4065,Z1196,Z1196⟩,(R u7 Z1974 7),Z2687⟩,⟨⟨(R u7 Z695 7),Z3787,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1423 u96 96),Z4162,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R (R Z2194 u44 44) u59 59),Z2812⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z924,Z3926,Z924,Z924⟩,Z1724,(R u63 Z2398 63)⟩,⟨⟨Z434,Z3489,Z434,Z434⟩,⟨(R u6 Z1065 6),Z4003,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1850,(R Z2615 u59 59)⟩,⟨⟨Z575,Z3652,Z575,Z575⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,Z2014,Z2704⟩,⟨⟨Z739,Z3828,Z739,Z739⟩,(R u125 Z1474 125),Z2254,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2888,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3868,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,Z2277⟩,⟨⟨(R u7 Z294 7),Z3339,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z957,Z3951,Z957,Z957⟩,Z1763,Z2472⟩,⟨⟨Z477,Z3531,Z477,Z477⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,Z1905,Z2653⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4120,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2080 57),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3896,Z868,Z868⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u125 Z2318 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3390,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z985,Z3969,Z985,Z985⟩,Z1798,Z2511⟩,⟨⟨Z510,Z3575,Z510,Z510⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4142 u48 48),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2161,Z2791⟩⟩,⟨⟨⟨Z141,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z141,Z141⟩,⟨Z896,Z3912,Z896,Z896⟩,Z1699,Z2366⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z3991,Z1035,Z1035⟩,Z1828,Z2580⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3625,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R Z1214 u96 96),(R Z4069 u48 48),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1988 71),Z2691⟩,⟨⟨(R Z709 u31 31),Z3801,(R Z709 u31 31),(R Z709 u31 31)⟩,Z1428,Z2203,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z929,Z3930,Z929,Z929⟩,Z1731,Z2409⟩,⟨⟨Z446,Z3498,Z446,Z446⟩,⟨(R u6 Z1073 6),Z4007,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨Z579,Z3658,Z579,Z579⟩,⟨Z1286,Z4102,Z1286,Z1286⟩,(R Z2035 u48 48),(R Z2721 u61 61)⟩,⟨⟨Z766,Z3832,Z766,Z766⟩,(R u32 Z1483 32),Z2258,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3876,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1533 u96 96) u126 126),Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z970,Z3957,Z970,Z970⟩,Z1774,(R u128 Z2478 128)⟩,⟨⟨Z484,Z3553,Z484,Z484⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1915 6),Z2657⟩,⟨⟨(R u6 Z635 6),Z3722,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R (R Z1345 u28 28) u31 31) u59 59),Z4126,(R (R (R Z1345 u28 28) u31 31) u59 59),(R (R (R Z1345 u28 28) u31 31) u59 59)⟩,Z2122,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3900,Z873,Z873⟩,(R u1 Z1647 1),(R u62 Z2335 62)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z3973,Z1000,Z1000⟩,Z1803,Z2548⟩,⟨⟨Z519,Z3589,Z519,Z519⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,Z1952,Z2679⟩,⟨⟨(R u70 Z674 70),Z3775,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1409,Z4148,Z1409,Z1409⟩,(R (R Z2167 u105 105) u122 122),(R Z2803 u126 126)⟩⟩,⟨⟨⟨Z164,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z164,Z164⟩,⟨Z902,Z3918,Z902,Z902⟩,Z1707,(R Z2379 u126 126)⟩,⟨⟨(R u65 Z405 65),Z3458,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1835,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨(R u57 Z1225 57),Z4073,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1997 71),Z2695⟩,⟨⟨(R u71 Z721 71),Z3811,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u31 31) u61 61),(R (R Z2219 u105 105) u123 123),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3934,Z937,Z937⟩,Z1742,Z2415⟩,⟨⟨Z453,Z3505,Z453,Z453⟩,⟨Z1079,Z4015,Z1079,Z1079⟩,(R Z1874 u5 5),Z2639⟩,⟨⟨Z596,Z3665,Z596,Z596⟩,⟨(R (R Z1293 u28 28) u58 58),Z4106,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2048,(R Z2726 u61 61)⟩,⟨⟨(R Z786 u96 96),Z3839,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2262,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z2902 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3880,Z847,Z847⟩,(R (R Z1583 u96 96) u127 127),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z975 u28 28),Z3961,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1780,(R u57 Z2493 57)⟩,⟨⟨Z495,Z3563,Z495,Z495⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2661⟩,⟨⟨(R u6 Z647 6),Z3737,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1353,(R Z4132 u48 48),Z1353,Z1353⟩,(R (R Z2138 u44 44) u58 58),(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3904,Z880,Z880⟩,(R u65 Z1670 65),(R u62 Z2346 62)⟩,⟨⟨Z368,Z3427,Z368,Z368⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,(R Z1820 u44 44),Z2557⟩,⟨⟨Z525,Z3613,Z525,Z525⟩,⟨(R u32 Z1178 32),Z4058,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1967 7),Z2683⟩,⟨⟨Z682,Z3782,Z682,Z682⟩,⟨Z1416,Z4154,Z1416,Z1416⟩,Z2183,(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z190,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z190,Z190⟩,⟨Z913,Z3922,Z913,Z913⟩,Z1718,Z2393⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,⟨(R Z1056 u69 69),(R Z3999 u48 48),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1841,Z2594⟩,⟨⟨Z567,Z3644,Z567,Z567⟩,⟨(R u57 Z1232 57),Z4080,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2003 71),Z2699⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u31 31) u61 61),Z2250,Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3324,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z947,Z3943,Z947,Z947⟩,Z1746,(R Z2431 u127 127)⟩,⟨⟨Z460,Z3512,Z460,Z460⟩,⟨(R u70 Z1093 70),Z4020,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,(R Z2645 u123 123)⟩,⟨⟨(R Z605 u5 5),Z3690,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1307,Z4110,Z1307,Z1307⟩,Z2060,(R Z2749 u113 113)⟩,⟨⟨Z792,Z3858,Z792,Z792⟩,(R u32 Z1492 32),Z2266,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2884 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u62 Z1499 62),Z2273⟩,⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3948,Z952,Z952⟩,Z1754,(R u128 Z2467 128)⟩,⟨⟨Z472,Z3521,Z472,Z472⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1902 u69 69),Z2650⟩,⟨⟨Z613,Z3712,Z613,Z613⟩,⟨(R (R Z1318 u89 89) u122 122),Z4117,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2757⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3885,Z860,Z860⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u125 Z2310 125)⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z980,Z3966,Z980,Z980⟩,Z1794,(R u57 Z2503 57)⟩,⟨⟨Z504,Z3570,Z504,Z504⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨Z656,Z3750,Z656,Z656⟩,⟨(R (R Z1371 u89 89) u123 123),Z4137,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2154,Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u125 Z3155 125) u126 126) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3909,Z892,Z892⟩,Z1695,Z2359⟩,⟨⟨(R u1 Z382 1),Z3437,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3986,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1825 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z532,Z3619,Z532,Z532⟩,⟨Z1202,Z4066,Z1202,Z1202⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u96 96),(R (R Z2195 u44 44) u59 59),Z2813⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 (R (R (R Z3312 u96 96) u126 126) u127 127) 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z3927,Z925,Z925⟩,Z1725,(R u63 Z2399 63)⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨(R u6 Z1067 6),Z4004,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1851,(R Z2616 u59 59)⟩,⟨⟨Z576,Z3653,Z576,Z576⟩,⟨Z1274,Z4085,Z1274,Z1274⟩,Z2017,Z2706⟩,⟨⟨(R u32 Z745 32),Z3829,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1475 u89 89),Z2255,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2890 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3873,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1529 u96 96) u126 126),Z2278⟩,⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z958,Z3952,Z958,Z958⟩,Z1768,(R u128 Z2473 128)⟩,⟨⟨Z478,Z3545,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1909 6),Z2654⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4123,Z1322,Z1322⟩,(R u57 Z2081 57),(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,Z3897,Z870,Z870⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3405,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z986,Z3970,Z986,Z986⟩,Z1799,Z2541⟩,⟨⟨Z512,Z3577,Z512,Z512⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,(R u70 Z1949 70),Z2676⟩,⟨⟨(R u70 Z668 70),Z3757,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1403,(R Z4143 u48 48),Z1403,Z1403⟩,(R (R Z2164 u105 105) u122 122),Z2792⟩⟩,⟨⟨⟨Z161,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z161,Z161⟩,⟨Z897,Z3915,Z897,Z897⟩,Z1701,Z2368⟩,⟨⟨Z391,Z3445,Z391,Z391⟩,⟨Z1037,Z3992,Z1037,Z1037⟩,Z1829,Z2583⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3627,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1215 u96 96),Z4070,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z1991 71),Z2692⟩,⟨⟨(R u71 Z714 71),Z3803,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,Z2205,Z2818⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z3931,Z931,Z931⟩,Z1733,Z2410⟩,⟨⟨Z448,Z3500,Z448,Z448⟩,⟨(R u6 Z1074 6),Z4008,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1863,Z2626⟩,⟨⟨Z580,Z3660,Z580,Z580⟩,⟨(R Z1290 u28 28),Z4103,(R Z1290 u28 28),(R Z1290 u28 28)⟩,Z2042,(R Z2722 u61 61)⟩,⟨⟨Z769,Z3833,Z769,Z769⟩,(R u32 Z1484 32),Z2259,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z2896 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3877,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,Z2287⟩,⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z972 u28 28),Z3958,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1775,(R u128 Z2481 128)⟩,⟨⟨Z487,Z3557,Z487,Z487⟩,⟨(R u7 Z1126 7),Z4036,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),Z2658⟩,⟨⟨(R u6 Z638 6),Z3724,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4127,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2124,Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3095 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3901,Z875,Z875⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3422,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z3974,Z1001,Z1001⟩,Z1805,Z2551⟩,⟨⟨Z521,Z3591,Z521,Z521⟩,⟨(R u32 Z1172 32),(R Z4055 u48 48),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1958,Z2680⟩,⟨⟨(R u70 Z676 70),Z3776,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4149,Z1410,Z1410⟩,(R (R Z2168 u105 105) u122 122),(R Z2804 u126 126)⟩⟩,⟨⟨⟨Z187,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z187,Z187⟩,⟨Z903,Z3919,Z903,Z903⟩,Z1710,(R Z2380 u126 126)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3467,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),Z3996,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1837,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,⟨(R u57 Z1226 57),Z4074,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1999 71),Z2696⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1451 u31 31) u61 61),(R (R Z2220 u105 105) u123 123),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z939,Z3940,Z939,Z939⟩,Z1743,Z2419⟩,⟨⟨Z454,Z3508,Z454,Z454⟩,⟨(R u70 Z1086 70),Z4016,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z599,Z3668,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4107,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2051,(R u125 Z2728 125)⟩,⟨⟨(R Z789 u96 96),Z3840,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u62 Z1488 62),Z2263,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z2903 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3881,Z849,Z849⟩,(R (R Z1584 u96 96) u127 127),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z976 u28 28),Z3962,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨Z496,Z3564,Z496,Z496⟩,⟨(R u71 Z1144 71),(R Z4040 u48 48),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2662⟩,⟨⟨(R u6 Z648 6),Z3739,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1354,Z4133,Z1354,Z1354⟩,(R (R Z2140 u44 44) u58 58),(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3905,Z882,Z882⟩,(R u65 Z1673 65),(R u62 Z2348 62)⟩,⟨⟨(R u1 Z370 1),Z3432,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z3982,Z1013,Z1013⟩,(R Z1821 u44 44),Z2560⟩,⟨⟨Z526,Z3614,Z526,Z526⟩,⟨(R u32 Z1181 32),Z4059,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1968 7),Z2684⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,⟨Z1417,Z4155,Z1417,Z1417⟩,Z2188,Z2809⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,(R Z3923 u48 48),Z916,Z916⟩,Z1720,(R u63 Z2394 63)⟩,⟨⟨Z425,Z3475,Z425,Z425⟩,⟨Z1057,(R Z4000 u48 48),Z1057,Z1057⟩,Z1846,Z2601⟩,⟨⟨Z568,Z3645,Z568,Z568⟩,⟨(R u57 Z1234 57),Z4081,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u125 Z1458 125),Z2251,Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z948,Z3944,Z948,Z948⟩,Z1748,(R Z2432 u127 127)⟩,⟨⟨Z463,Z3514,Z463,Z463⟩,⟨(R u70 Z1095 70),Z4021,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3696,Z607,Z607⟩,⟨Z1309,Z4113,Z1309,Z1309⟩,Z2061,Z2753⟩,⟨⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),Z2267,(R Z2880 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2885 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3864,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u62 Z1500 62),Z2275⟩,⟨⟨(R u7 Z292 7),Z3335,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z954,Z3949,Z954,Z954⟩,Z1758,(R u128 Z2469 128)⟩,⟨⟨Z473,Z3522,Z473,Z473⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1903 u69 69),Z2651⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,⟨(R (R Z1319 u89 89) u122 122),Z4118,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2076 57),(R u62 Z2758 62)⟩⟩,⟨⟨⟨Z35,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z35,Z35⟩,⟨Z863,Z3886,Z863,Z863⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u125 Z2312 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z981,Z3967,Z981,Z981⟩,Z1795,(R u57 Z2505 57)⟩,⟨⟨Z506,Z3572,Z506,Z506⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨(R u70 Z661 70),Z3753,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4140 u48 48),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2156,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u62 Z3178 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3910,Z894,Z894⟩,Z1696,Z2360⟩,⟨⟨(R u1 Z383 1),Z3439,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1028 u5 5),Z3987,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1826,(R Z2567 u58 58)⟩,⟨⟨Z538,Z3620,Z538,Z538⟩,⟨(R Z1210 u96 96),Z4067,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1977 7),Z2689⟩,⟨⟨(R u7 Z701 7),Z3791,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u96 96),(R Z2196 u59 59),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 (R (R (R Z3313 u96 96) u126 126) u127 127) 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z926,Z3928,Z926,Z926⟩,Z1727,(R u63 Z2401 63)⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨Z577,Z3654,Z577,Z577⟩,⟨Z1275,Z4086,Z1275,Z1275⟩,Z2023,Z2707⟩,⟨⟨(R u32 Z751 32),Z3830,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1481,Z2256,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z2893 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3874,Z814,Z814⟩,(R (R Z1530 u96 96) u126 126),Z2280⟩,⟨⟨(R u7 Z296 7),Z3351,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,Z3955,Z963,Z963⟩,Z1769,(R u128 Z2475 128)⟩,⟨⟨Z480,Z3546,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),Z2655⟩,⟨⟨(R Z630 u69 69),Z3719,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1336,(R Z4124 u48 48),Z1336,Z1336⟩,(R u57 Z2083 57),(R u62 Z2762 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z871,Z3898,Z871,Z871⟩,Z1640,Z2329⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z3971,Z998,Z998⟩,Z1800,Z2545⟩,⟨⟨Z513,Z3578,Z513,Z513⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1404,(R Z4144 u48 48),Z1404,Z1404⟩,(R Z2165 u105 105),(R Z2800 u126 126)⟩⟩,⟨⟨⟨Z162,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z162,Z162⟩,⟨Z898,Z3916,Z898,Z898⟩,Z1704,(R Z2376 u126 126)⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3993,Z1041,Z1041⟩,Z1830,Z2586⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3629,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1220 57),Z4071,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1993 71),Z2693⟩,⟨⟨(R u71 Z717 71),Z3805,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,Z2214,Z2819⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z933,Z3932,Z933,Z933⟩,Z1736,Z2412⟩,⟨⟨Z450,Z3501,Z450,Z450⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,Z2627⟩,⟨⟨Z587,Z3661,Z587,Z587⟩,⟨(R (R Z1291 u28 28) u58 58),Z4104,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2043,(R Z2724 u61 61)⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,(R u62 (R u32 Z1485 32) 62),Z2260,(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z2899 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3878,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1572,Z2289⟩,⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z973 u28 28),Z3959,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1777,Z2483⟩,⟨⟨Z490,Z3559,Z490,Z490⟩,⟨(R u7 Z1129 7),Z4037,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),Z2659⟩,⟨⟨(R u6 Z642 6),Z3733,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R (R Z1347 u28 28) u31 31) u59 59),Z4128,(R (R (R Z1347 u28 28) u31 31) u59 59),(R (R (R Z1347 u28 28) u31 31) u59 59)⟩,Z2126,(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3096 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3902,Z876,Z876⟩,(R u1 Z1650 1),(R u62 Z2337 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3424,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z3979,Z1002,Z1002⟩,Z1806,Z2553⟩,⟨⟨Z522,Z3593,Z522,Z522⟩,⟨(R u32 Z1174 32),Z4056,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1962 7),Z2681⟩,⟨⟨(R u70 Z677 70),Z3778,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,Z4150,Z1411,Z1411⟩,(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨Z188,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z188,Z188⟩,⟨Z905,Z3920,Z905,Z905⟩,Z1715,(R Z2381 u126 126)⟩,⟨⟨Z421,Z3469,Z421,Z421⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,⟨(R u57 Z1229 57),Z4078,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2000 71),Z2697⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1452 u31 31) u61 61),(R Z2221 u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3322,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,Z3941,Z942,Z942⟩,Z1744,Z2421⟩,⟨⟨Z457,Z3509,Z457,Z457⟩,⟨(R u70 Z1089 70),Z4017,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3670,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4108,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2054,(R u125 Z2734 125)⟩,⟨⟨(R Z790 u96 96),Z3841,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u62 Z1490 62),Z2264,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3882,Z854,Z854⟩,(R (R Z1585 u96 96) u127 127),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z977 u28 28),(R Z3963 u48 48),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨Z500,Z3566,Z500,Z500⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),Z2663⟩,⟨⟨(R u6 Z650 6),Z3742,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1356,Z4134,Z1356,Z1356⟩,(R (R Z2141 u44 44) u58 58),Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 (R u121 Z3148 121) 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3906,Z884,Z884⟩,(R u65 Z1679 65),(R Z2351 u48 48)⟩,⟨⟨(R u1 Z373 1),Z3433,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,Z1822,(R Z2562 u58 58)⟩,⟨⟨Z527,Z3615,Z527,Z527⟩,⟨Z1186,Z4060,Z1186,Z1186⟩,(R u7 Z1971 7),Z2685⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1421,Z4158,Z1421,Z1421⟩,(R (R Z2191 u44 44) u59 59),Z2810⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,(R Z3924 u48 48),Z919,Z919⟩,Z1721,Z2395⟩,⟨⟨Z431,Z3483,Z431,Z431⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1848,Z2607⟩,⟨⟨Z569,Z3647,Z569,Z569⟩,⟨(R u57 Z1235 57),(R Z4082 u48 48),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2005,Z2701⟩,⟨⟨(R u71 Z732 71),Z3826,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u125 Z1469 125),Z2252,Z2836⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z949,Z3945,Z949,Z949⟩,Z1749,(R Z2433 u127 127)⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,⟨(R u70 Z1097 70),Z4022,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,Z2647⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,⟨Z1312,Z4114,Z1312,Z1312⟩,(R u57 Z2067 57),Z2754⟩,⟨⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u62 (R u32 Z1494 32) 62),Z2268,(R Z2881 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z2887 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3866,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2276⟩,⟨⟨(R u7 Z293 7),Z3337,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z955,Z3950,Z955,Z955⟩,Z1760,(R u128 Z2471 128)⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨Z1105,Z4027,Z1105,Z1105⟩,(R Z1904 u69 69),Z2652⟩,⟨⟨Z619,Z3715,Z619,Z619⟩,⟨(R (R Z1320 u89 89) u122 122),Z4119,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2078 57),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3895,Z866,Z866⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u125 Z2316 125)⟩,⟨⟨Z315,Z3388,Z315,Z315⟩,⟨Z982,Z3968,Z982,Z982⟩,Z1796,(R u57 Z2506 57)⟩,⟨⟨Z507,Z3574,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨(R u70 Z664 70),Z3754,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),(R Z4141 u48 48),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2158,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3911,Z895,Z895⟩,Z1698,Z2362⟩,⟨⟨(R u1 Z385 1),Z3441,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3988,Z1032,Z1032⟩,Z1827,Z2579⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3621,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1213 u96 96),Z4068,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1978 7),Z2690⟩,⟨⟨(R u7 Z704 7),Z3792,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u96 96),Z2201,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 (R (R (R Z3314 u96 96) u126 126) u127 127) 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z3929,Z928,Z928⟩,Z1730,(R Z2404 u48 48)⟩,⟨⟨Z442,Z3496,Z442,Z442⟩,⟨(R u6 Z1071 6),Z4006,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1857,(R Z2619 u59 59)⟩,⟨⟨Z578,Z3656,Z578,Z578⟩,⟨Z1277,Z4087,Z1277,Z1277⟩,(R Z2033 u48 48),Z2713⟩,⟨⟨(R Z761 u48 48),Z3831,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1482 32),Z2257,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z2894 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3875,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1531 u96 96) u126 126),Z2281⟩,⟨⟨(R u7 Z297 7),Z3352,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z964,Z3956,Z964,Z964⟩,Z1772,(R u128 Z2477 128)⟩,⟨⟨Z481,Z3550,Z481,Z481⟩,⟨(R u7 Z1120 7),Z4033,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1914 6),Z2656⟩,⟨⟨Z633,Z3721,Z633,Z633⟩,⟨(R (R (R Z1344 u28 28) u31 31) u59 59),Z4125,(R (R (R Z1344 u28 28) u31 31) u59 59),(R (R (R Z1344 u28 28) u31 31) u59 59)⟩,Z2117,(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3899,Z872,Z872⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z3972,Z999,Z999⟩,Z1802,Z2547⟩,⟨⟨Z516,Z3579,Z516,Z516⟩,⟨(R u32 Z1168 32),Z4053,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨(R u70 Z673 70),Z3771,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1405,Z4147,Z1405,Z1405⟩,(R (R Z2166 u105 105) u122 122),(R Z2801 u126 126)⟩⟩,⟨⟨⟨Z163,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z163,Z163⟩,⟨Z900,Z3917,Z900,Z900⟩,Z1705,(R Z2378 u126 126)⟩,⟨⟨(R u65 Z399 65),Z3456,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3994,Z1043,Z1043⟩,Z1832,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4072,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1994 71),Z2694⟩,⟨⟨(R u71 Z720 71),Z3806,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1445,(R (R Z2217 u105 105) u123 123),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z3933,Z935,Z935⟩,Z1741,Z2413⟩,⟨⟨Z451,Z3503,Z451,Z451⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,Z2630⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z4105 u48 48),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2045,(R Z2725 u61 61)⟩,⟨⟨Z778,Z3837,Z778,Z778⟩,Z1486,Z2261,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z2900 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3879,Z845,Z845⟩,(R (R Z1582 u96 96) u127 127),Z2291⟩,⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z974,Z3960,Z974,Z974⟩,Z1778,(R u57 Z2490 57)⟩,⟨⟨Z493,Z3560,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2660⟩,⟨⟨(R u6 Z644 6),Z3735,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1348 u31 31) u59 59),Z4129,(R (R Z1348 u31 31) u59 59),(R (R Z1348 u31 31) u59 59)⟩,Z2135,(R u62 Z2768 62)⟩⟩,⟨⟨⟨Z88,(R u128 Z3097 128),Z88,Z88⟩,⟨Z878,Z3903,Z878,Z878⟩,Z1661,(R u62 Z2339 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3425,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z3980,Z1003,Z1003⟩,Z1812,Z2554⟩,⟨⟨Z524,Z3596,Z524,Z524⟩,⟨Z1176,Z4057,Z1176,Z1176⟩,(R u7 Z1965 7),Z2682⟩,⟨⟨(R u70 Z679 70),Z3780,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1415,Z4153,Z1415,Z1415⟩,Z2170,Z2807⟩⟩,⟨⟨⟨Z189,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z189,Z189⟩,⟨Z907,Z3921,Z907,Z907⟩,Z1716,Z2382⟩,⟨⟨Z422,Z3470,Z422,Z422⟩,⟨(R Z1055 u69 69),Z3998,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1840,(R Z2593 u122 122)⟩,⟨⟨Z561,Z3642,Z561,Z561⟩,⟨(R u57 Z1231 57),Z4079,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2002 71),Z2698⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),(R (R Z2222 u105 105) u123 123),Z2829⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3323,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z945,Z3942,Z945,Z945⟩,Z1745,(R Z2429 u127 127)⟩,⟨⟨Z459,Z3510,Z459,Z459⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3689,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4109,Z1306,Z1306⟩,Z2059,(R u125 Z2735 125)⟩,⟨⟨(R Z791 u96 96),Z3854,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u62 Z1491 62),Z2265,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3883,Z856,Z856⟩,(R Z1586 u127 127),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,(R Z3964 u48 48),Z978,Z978⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨Z501,Z3568,Z501,Z501⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4135,Z1365,Z1365⟩,(R Z2142 u58 58),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 (R u121 Z3149 121) 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3907,Z886,Z886⟩,(R (R Z1687 u105 105) u113 113),Z2356⟩,⟨⟨(R u1 Z376 1),Z3434,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,(R Z1823 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z528,Z3616,Z528,Z528⟩,⟨Z1193,Z4063,Z1193,Z1193⟩,(R u7 Z1973 7),Z2686⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1422 u96 96),Z4159,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R Z2193 u44 44) u59 59),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3307 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3925,Z921,Z921⟩,Z1722,(R u63 Z2396 63)⟩,⟨⟨Z433,Z3488,Z433,Z433⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1849,Z2613⟩,⟨⟨Z574,Z3651,Z574,Z574⟩,⟨Z1237,Z4083,Z1237,Z1237⟩,Z2011,Z2703⟩,⟨⟨Z735,Z3827,Z735,Z735⟩,(R u125 Z1470 125),Z2253,Z2838⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z950,Z3946,Z950,Z950⟩,Z1751,(R Z2434 u127 127)⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),Z2648⟩,⟨⟨Z610,Z3708,Z610,Z610⟩,⟨(R Z1316 u89 89),(R Z4115 u48 48),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u57 Z2070 57),(R u62 Z2755 62)⟩,⟨⟨(R u1 Z800 1),Z3861,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u62 (R u32 Z1496 32) 62),Z2269,Z2882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463722 ok2463722)
