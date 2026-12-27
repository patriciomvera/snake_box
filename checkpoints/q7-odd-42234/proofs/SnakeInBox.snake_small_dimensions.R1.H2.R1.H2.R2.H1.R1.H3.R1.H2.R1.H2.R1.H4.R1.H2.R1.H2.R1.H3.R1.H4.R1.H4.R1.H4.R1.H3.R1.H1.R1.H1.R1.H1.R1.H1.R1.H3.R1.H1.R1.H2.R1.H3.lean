import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2172510 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 122610245099727)) (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 8121032807)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 1008921229322158224) (lf 1657385142991847472)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 52233044189211) (lf 17249018081))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 14631305306) (lf 56628003266595) (lf 56628003266595)) (lf 918844288368394372) (lf 1585320401457348640)) (node (node (lf 1319057) (lf 3506533) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 1679437) (lf 128108608430249)) (node (node (lf 119307280507029) (lf 14630821978) (lf 119307280507029) (lf 119307280507029)) (lf 3825639465) (lf 1531270608053633044) (lf 25233924200)) (node (node (lf 10805829787) (lf 15033573472) (lf 10805829787) (lf 10805829787)) (lf 4228341807) (lf 53332555817037) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 117661971955796) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 46730922074131) (lf 3506545) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 990906280989769924) (lf 876621)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 1540282755446358038) (lf 8255266907)) (node (node (lf 106113677910169) (lf 116558433779736) (lf 106113677910169) (lf 106113677910169)) (lf 1144019871287689374) (lf 15101305045) (lf 3293455))) (node (node (node (lf 1286277) (lf 3375445) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 14630551642) (lf 32438747504683) (lf 32438747504683)) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 14966972619) (lf 69826438324271)) (node (node (lf 981886983952629915) (lf 14630469639) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559963) (lf 136903762043033) (lf 1720444884832075838)) (node (node (lf 6644097059) (lf 123156577386536) (lf 6644097059) (lf 6644097059)) (lf 9445602264933595545776) (lf 69825498701855) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (lf 401453) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 963853893275631750) (lf 12080685108) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228325415) (lf 5704933443) (lf 811091)) (node (node (lf 8117414157133615939732) (lf 12483436602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107381) (lf 104576584825608357357895706) (lf 1157564758855778496))) (node (node (node (lf 1351813) (lf 3359035) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 15705047146) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 123710025212121)) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 5436448837) (lf 136355079848104)) (node (node (lf 119307817394325) (lf 1089636) (lf 119307817394325) (lf 119307817394325)) (lf 8120639529) (lf 121510330671253) (lf 206716307046456)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 53332555767885) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 126458065109076) (lf 128104984289445) (lf 128104984289445)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 46731190542357) (lf 3473779) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 6376005711) (lf 827437)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998273120764056) (lf 14564384919) (lf 2097372)) (node (node (lf 123708011454621) (lf 10201366552) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421881) (lf 14832804045) (lf 3522835))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 139652607492186) (lf 129204361732267) (lf 129204361732267)) (lf 128107132035269) (lf 13208364209916567142438)) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 16040845519) (lf 140203773485287)) (node (node (lf 6241361947) (lf 819207) (lf 6241361947) (lf 6241361947)) (lf 104466222637210) (lf 136903762026697) (lf 17249067247)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 9445602263833815416992) (lf 69825364451407) (lf 3277089)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 810742502202318980) (lf 12483067962) (lf 810742502202318980) (lf 810742502202318980)) (lf 55531042086981) (lf 9371954918371161194654)) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 18143619768341) (lf 1572997) (lf 18143619768341) (lf 18143619768341)) (lf 4228276247) (lf 5839151123) (lf 2089209)) (node (node (lf 4228128799) (lf 13422960712) (lf 4228128799) (lf 4228128799)) (lf 106115557138589) (lf 121510733373595) (lf 3219847))) (node (node (node (lf 188423) (lf 3178813) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 117661166649416) (lf 783718705347707014) (lf 783718705347707014)) (lf 56630151028807) (lf 141302345474265)) (node (node (lf 3422773267) (lf 3391851) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 630853) (lf 109412288176132714901618730)) (node (node (lf 6789122479188201341064) (lf 15704563818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 120960574849172) (lf 16711884985)) (node (node (lf 14966579351) (lf 16644186232) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 123709890978005) (lf 3244301))) (node (node (node (lf 237585) (lf 3424585) (lf 237585) (lf 237585)) (node (lf 128105521160329) (lf 119861129461846) (lf 128105521160329) (lf 128105521160329)) (lf 1646665) (lf 6778806341)) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783085) (lf 6375989319) (lf 8523735147)) (node (node (lf 120407060603027) (lf 1572871) (lf 120407060603027) (lf 120407060603027)) (lf 67624193466427) (lf 119311441764553) (lf 1802428)) (node (node (lf 8265006124671624773776) (lf 139648178307096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744817) (lf 53332690034775) (lf 3277077))) (node (node (node (lf 385041) (lf 3424599) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 128107668971721) (lf 16040911015)) (node (node (lf 2080579607) (lf 3539327) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782372) (lf 6510223439) (lf 140203773485231)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 123709622395033) (lf 141304358887615)) (node (node (lf 29139809902627) (lf 109963242962996) (lf 29139809902627) (lf 29139809902627)) (lf 5033746499) (lf 105784551419033653416149022) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 139650460008506) (lf 56627600613411) (lf 56627600613411)) (lf 112713432342723) (lf 1843297)) (node (node (lf 270353) (lf 3375461) (lf 270353) (lf 270353)) (lf 12685025453) (lf 129207314768067) (lf 8121032745)) (node (node (lf 10330428900450345598984) (lf 14228168788) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1396146674166186006) (lf 46734814781461) (lf 2089175)) (node (node (lf 6375596059) (lf 14362484822) (lf 6375596059) (lf 6375596059)) (lf 12685058221) (lf 120960977551514) (lf 3350935))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 126457259802696) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 14832738507) (lf 130857655943338)) (node (node (lf 7969822190145161576584) (lf 17046741118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 52232641470487) (lf 1153058409375531192)) (node (node (lf 53328528793625) (lf 98966247473176) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 121510733455517) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3195211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 128657222615126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532526851584983048) (lf 13134550210374361710628)) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (lf 864788446912512144) (lf 14027448519) (lf 8523735119)) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665770) (lf 136904298930391) (lf 69827243663423)) (node (node (lf 3422855203) (lf 109962437656616) (lf 3422855203) (lf 3422855203)) (lf 141300197728433) (lf 53332690001999) (lf 3490073))) (node (node (node (lf 385055) (lf 3359067) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 16643981412) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 7047274597)) (node (node (lf 5838659603) (lf 1187845) (lf 5838659603) (lf 5838659603)) (lf 11363464596172608667668) (lf 6510223433) (lf 909393)) (node (node (lf 10537361557) (lf 17046683655) (lf 10537361557) (lf 10537361557)) (lf 1423171021246464028) (lf 9150593986187843240088) (lf 17249067257)) (node (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 123710025195679) (lf 3375401))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692867) (lf 140202699612375)) (node (node (lf 1433745) (lf 3342685) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 12175256455500821782594) (lf 7047274569)) (node (node (lf 118208171548823) (lf 11274616837) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 1008921229187940496) (lf 1007715)) (node (node (lf 12684861589) (lf 12080021521) (lf 12684861589) (lf 12684861589)) (lf 12953559227) (lf 51133398278219) (lf 17249018049))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 6912532515) (lf 15033958496) (lf 6912532515) (lf 6912532515)) (lf 954873085387358340) (lf 12986944728738600452128)) (node (node (lf 1450129) (lf 3539301) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 5436448843) (lf 136904835670185)) (node (node (lf 119307817394327) (lf 15033171973) (lf 119307817394327) (lf 119307817394327)) (lf 3825639449) (lf 1531274456545656852) (lf 206716307046456)) (node (node (lf 10805829783) (lf 819217) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 119860995244116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 46731190509587) (lf 3359091) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 1695823) (lf 876589)) (node (node (lf 50031738740763) (lf 10201653272) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184553) (lf 1540278906820018198) (lf 8255266875)) (node (node (lf 123708011454623) (lf 117657945423896) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 1417349) (lf 3391829) (lf 1417349) (lf 1417349)) (node (lf 32438613270563) (lf 126458467762266) (lf 32438613270563) (lf 32438613270563)) (lf 128107132035271) (lf 13208364209916567371846)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 16040714443) (lf 69826438291535)) (node (node (lf 2214830107) (lf 14630838362) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 123709622493385) (lf 1720444884831944766)) (node (node (lf 6644129827) (lf 11275108392) (lf 6644129827) (lf 6644129827)) (lf 9445602264933595545760) (lf 52232909938767) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 117660227125306) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 140202699579551)) (node (node (lf 1695879) (lf 3375457) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 129206509478091) (lf 8121032805)) (node (node (lf 963857191877664902) (lf 12482723845) (lf 963857191877664902) (lf 963857191877664902)) (lf 4228325399) (lf 5704933395) (lf 811059)) (node (node (lf 1302559) (lf 1572881) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 104576584825607806998102042) (lf 3162371))) (node (node (node (lf 1613957) (lf 3391803) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 16644571256) (lf 127004935774371) (lf 127004935774371)) (lf 47833655337027) (lf 141302345490653)) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 6241787981) (lf 1925227)) (node (node (lf 119307280490633) (lf 15435874309) (lf 119307280490633) (lf 119307280490633)) (lf 8120639513) (lf 120960776315076) (lf 17249018089)) (node (node (lf 12819095707) (lf 15704342545) (lf 12819095707) (lf 12819095707)) (lf 8523341871) (lf 53332555767837) (lf 3227913))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 128657088397396) (lf 128104447385737) (lf 128104447385737)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 46732801155093) (lf 3506547) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 7449747535) (lf 1639368545190641708)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120665752) (lf 14967038151) (lf 2097340)) (node (node (lf 123708011454617) (lf 126454038577176) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744829) (lf 14832803997) (lf 3178773))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 15033204832) (lf 102815948431523) (lf 102815948431523)) (lf 128107668906181) (lf 13208364209366475784230)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 2214830101) (lf 1106020) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 119311307448473) (lf 17249067231)) (node (node (lf 11476983971) (lf 139649252048936) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 69825364451359) (lf 3359011)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 9371954918371161129118)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 18143619768329) (lf 13422362629) (lf 18143619768329) (lf 18143619768329)) (lf 4228177943) (lf 6107586627) (lf 2040039)) (node (node (lf 6375612447) (lf 14227767313) (lf 6375612447) (lf 6375612447)) (lf 12953559221) (lf 122060556427466) (lf 3227907))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 119860189937736) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 761933) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 16643981317) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 990910679573102740) (lf 141303956185305)) (node (node (lf 14966841503) (lf 17046683665) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 15101305051) (lf 3260685))) (node (node (node (lf 368657) (lf 3457353) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453701) (lf 55531981545509)) (node (node (lf 86321931657363) (lf 3408249) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 7449731143) (lf 8523735143)) (node (node (lf 120409073885339) (lf 1572999) (lf 120409073885339) (lf 120409073885339)) (lf 67624059232299) (lf 136903762043093) (lf 17181671612)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 141300197744801) (lf 53332690034767) (lf 3211543))) (node (node (node (lf 647185) (lf 3473751) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 139653010145376) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906121) (lf 15503777959)) (node (node (lf 47830836387863) (lf 1105925) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782356) (lf 53331750395977) (lf 1144045712696983758)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 136904298930329) (lf 141304358756543)) (node (node (lf 55528088969251) (lf 116560312827956) (lf 55528088969251) (lf 55528088969251)) (lf 5570617411) (lf 123710025195735) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 13423345736) (lf 3154452519) (lf 3154452519)) (lf 117111478853827) (lf 53332690051153)) (node (node (lf 401425) (lf 3391845) (lf 401425) (lf 401425)) (lf 12684992677) (lf 981897982156300482) (lf 7047028777)) (node (node (lf 10330428900450345582600) (lf 14362001413) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1396149973103722518) (lf 51132995510293) (lf 1892567)) (node (node (lf 4228112407) (lf 14630469649) (lf 4228112407) (lf 4228112407)) (lf 12685058205) (lf 122060489179290) (lf 3416479))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 128656283091016) (lf 26940786663461) (lf 26940786663461)) (lf 98531217785703672605851654) (lf 9445746396616225063072)) (node (node (lf 84672462880915) (lf 3441009) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 14027432133) (lf 15772237994)) (node (node (lf 7969822190145161560200) (lf 1187847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 47834326425623) (lf 8523833451)) (node (node (lf 53328528777241) (lf 102264782405656) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 14832853197) (lf 3211535))) (node (node (node (lf 1286289) (lf 3244363) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 136353804124246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101532530700077023240) (lf 1892455)) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 14966989007) (lf 8523735087)) (node (node (lf 120409073868947) (lf 14228185172) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 123709622509721) (lf 69827243532351)) (node (node (lf 6644080675) (lf 116559507521576) (lf 6644080675) (lf 6644080675)) (lf 141300197728417) (lf 69825498701911) (lf 3162395))) (node (node (node (lf 647199) (lf 3391835) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 17046683748) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 5838725143) (lf 1089553) (lf 5838725143) (lf 5838725143)) (lf 103915996881045) (lf 114912858317001) (lf 909361)) (node (node (lf 12684861595) (lf 17046757502) (lf 12684861595) (lf 12684861595)) (lf 1423171021246398492) (lf 9150593986187843141784) (lf 17249067233)) (node (node (lf 55528357437477) (lf 12080414772) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 140202833862871) (lf 3408169))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 12886425658) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715075) (lf 122610245099679)) (node (node (lf 1695889) (lf 3277151) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 139653681234026) (lf 4094009387) (lf 4094009387)) (lf 12175328513094859710530) (lf 7047274537)) (node (node (lf 118208171532435) (lf 11275378728) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 5839167571) (lf 1007699)) (node (node (lf 14832345237) (lf 12080783412) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 104576584825608357357961290) (lf 17248821441))) (node (node (node (lf 1122437) (lf 3506487) (lf 1122437) (lf 1122437)) (node (lf 6912598055) (lf 1572964) (lf 6912598055) (lf 6912598055)) (lf 954875284410613892) (lf 1585320401457250336)) (node (node (lf 1712273) (lf 3359079) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 5167996997) (lf 136355080093896)) (node (node (lf 88520954912905) (lf 15033475168) (lf 88520954912905) (lf 88520954912905)) (lf 8120639541) (lf 121510599237829) (lf 25233924152)) (node (node (lf 12819112095) (lf 1187940) (lf 12819112095) (lf 12819112095)) (lf 8523341883) (lf 51133398294605) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 123159530176596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 7181492323)) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 5436465227) (lf 7181475885)) (node (node (lf 50031738707987) (lf 11274616839) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 1540282755446259734) (lf 8255135803)) (node (node (lf 106113677893785) (lf 119856968712216) (lf 106113677893785) (lf 106113677893785)) (lf 1144019871287591070) (lf 15101305037) (lf 3358995))) (node (node (node (lf 1679493) (lf 3424597) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107668906183) (lf 13208364209916567371814)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 14966972615) (lf 69826438291503)) (node (node (lf 1946378261) (lf 15033171975) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 136904298930389) (lf 1720444884026638398)) (node (node (lf 87650737709102135901454371) (lf 126455112319016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9445602264933595480224) (lf 69825364451415) (lf 3211553)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 119859250413626) (lf 774711505958748292) (lf 774711505958748292)) (lf 55530505183301) (lf 9371954918371161194702)) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (lf 368677) (lf 120410282221763) (lf 7047258185)) (node (node (lf 963857191810515078) (lf 12483338298) (lf 963857191810515078) (lf 963857191810515078)) (lf 3825524759) (lf 6107619411) (lf 679987)) (node (node (lf 2214846491) (lf 1573009) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 122610379350219) (lf 3187075))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 17047224446) (lf 127005338443943) (lf 127005338443943)) (lf 56629748359235) (lf 141302345490649)) (node (node (lf 1812127763) (lf 3506535) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 663629) (lf 61030076801099)) (node (node (lf 119309428007061) (lf 15436128358) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 120960776315028) (lf 17249018073)) (node (node (lf 14966579355) (lf 15704662122) (lf 14966579355) (lf 14966579355)) (lf 8523341855) (lf 12839366271999406604316) (lf 3178765))) (node (node (node (lf 7379382255801213173892) (lf 3375433) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 136353669906516) (lf 128105521225897) (lf 128105521225897)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 5302214727) (lf 1957999)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 999917878962077846) (lf 17181671612)) (node (node (lf 7084274890716363292816) (lf 128653061865496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744825) (lf 8265136760400524181660) (lf 3195157))) (node (node (node (lf 918828892453732484) (lf 3359063) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 119310502109321) (lf 16040927463)) (node (node (lf 1677910035) (lf 3473791) (lf 1677910035) (lf 1677910035)) (lf 33538930286613) (lf 1712209) (lf 131407411994799)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 103366643761306) (lf 136903762026649) (lf 17249067199)) (node (node (lf 93469629776035) (lf 102266661453876) (lf 93469629776035) (lf 93469629776035)) (lf 5570601027) (lf 69825364418639) (lf 3391779)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 128655343566906) (lf 25841275035683) (lf 25841275035683)) (lf 97926681079912863791333380) (lf 9371954918370892693662)) (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 18143619751945) (lf 13422862408) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973103820838) (lf 6107586579) (lf 2040023)) (node (node (lf 2080595991) (lf 14228267092) (lf 2080595991) (lf 2080595991)) (lf 12953559213) (lf 122060556427418) (lf 3260675))) (node (node (node (lf 581639) (lf 3309885) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 123158724870216) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 91277957943850287122169894) (lf 14027432139) (lf 15973834954)) (node (node (lf 7969822190145161576596) (lf 16644087928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 1761367) (lf 141303956185273)) (node (node (lf 8191210140627843104918) (lf 17046839422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117051) (lf 121510733455565) (lf 3293453))) (node (node (node (lf 630801) (lf 3490121) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 14362116182) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 57729259987013) (lf 57731139018789)) (node (node (lf 99516071190675) (lf 3424633) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 7449862223) (lf 7449927759)) (node (node (lf 102815008776339) (lf 13422362631) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 119311441764505) (lf 2089087)) (node (node (lf 2617548835) (lf 102265856147496) (lf 2617548835) (lf 2617548835)) (lf 141300197728441) (lf 69825498701915) (lf 3227927))) (node (node (node (lf 385031) (lf 3490135) (lf 385031) (lf 385031)) (node (lf 129205167055019) (lf 15435874404) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 5838675991) (lf 1089543) (lf 5838675991) (lf 5838675991)) (lf 11363446580124630417428) (lf 5436448841) (lf 1144045712696983726)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 136903761928345) (lf 17114587327)) (node (node (lf 29140078338083) (lf 117659824472116) (lf 29140078338083) (lf 29140078338083)) (lf 6644359235) (lf 123710025195727) (lf 3211559)))) (node (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 14228652116) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (lf 846773498580123812) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 88520954929301) (lf 14362386518) (lf 88520954929301) (lf 88520954929301)) (lf 1396149972701069334) (lf 1531274456545771588) (lf 139654621610198)) (node (node (lf 6375596055) (lf 14630920282) (lf 6375596055) (lf 6375596055)) (lf 7084401006900703232156) (lf 1810525) (lf 3449251))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 136352864600136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 14832771277) (lf 130857655943338)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 52232641372183) (lf 8523833435)) (node (node (lf 10625473221738958618640) (lf 12886147096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200551866527) (lf 14832853149) (lf 3244303))) (node (node (node (lf 1417361) (lf 3260747) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077006856) (lf 61029808365639)) (node (node (lf 99516339658901) (lf 3539321) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 16040730831) (lf 69826438324327)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 136903762043081) (lf 69826438225983)) (node (node (lf 2886000675) (lf 117659019165736) (lf 2886000675) (lf 2886000675)) (lf 141300197630113) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 647215) (lf 3440987) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 128658296356966) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 84023517438318590189256710) (lf 1187973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442524836) (lf 123709085556937) (lf 7449944145)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 9150593986187708924056) (lf 17249067201)) (node (node (lf 55528894308389) (lf 126455917625396) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 140202833862863) (lf 3424553))))) (node (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 113813212455107) (lf 66527500755017)) (node (node (lf 711652314142883974) (lf 12080021509) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825623063) (lf 6107603027) (lf 1007667)) (node (node (lf 14832607389) (lf 12482723857) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 104576584825608357357961242) (lf 141303956119745))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 15436611686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 954875284611965060) (lf 1585320401323032608)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 630859) (lf 136355080093864)) (node (node (lf 101715631349909) (lf 819205) (lf 101715631349909) (lf 101715631349909)) (lf 3825541145) (lf 121510599237781) (lf 206716307046456)) (node (node (lf 14966595743) (lf 15435874321) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 51133398294557) (lf 3178761))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 14227898452) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 5436465223) (lf 827469)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 12617996332616565440534) (lf 17248788669)) (node (node (lf 123705863938201) (lf 123155503644696) (lf 123705863938201) (lf 123705863938201)) (lf 1144019321196232862) (lf 15101304989) (lf 3490067))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 136354072559706) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147913) (lf 13208337187768711561254)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 16040714439) (lf 110621361574202983892762670)) (node (node (lf 4093878299) (lf 15033491552) (lf 4093878299) (lf 4093878299)) (lf 104466222637226) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 9445602264933327044768) (lf 52232909938719) (lf 3244321)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 123157785346106) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042054213) (lf 8265145767599913156766)) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (lf 499757) (lf 129206375243971) (lf 7047258153)) (node (node (lf 1253401) (lf 1572869) (lf 1253401) (lf 1253401)) (lf 4228276263) (lf 5839151171) (lf 1666398938913718322)) (node (node (lf 2214846487) (lf 13422362641) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 122610379350171) (lf 3195139))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 116561655005256) (lf 127005338427555) (lf 127005338427555)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 5570224147) (lf 3539303) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 6241755205) (lf 61030076801067)) (node (node (lf 119309428007049) (lf 15704342533) (lf 119309428007049) (lf 119309428007049)) (lf 66524279119913) (lf 118761551593620) (lf 17249018041)) (node (node (lf 12819095703) (lf 16643981329) (lf 12819095703) (lf 12819095703)) (lf 11732696719070832476190) (lf 12839352759550854397980) (lf 3195149))) (node (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 139652204838996) (lf 128104984289417) (lf 128104984289417)) (lf 8486466157489704943750) (lf 106993846205060452603936802)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 7449731147) (lf 7449960551)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399003) (lf 123709622509781) (lf 17181671612)) (node (node (lf 8264866511433774596240) (lf 136349643374616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691323553) (lf 1826911) (lf 3227925))) (node (node (node (lf 253969) (lf 3408215) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 47830433718291) (lf 3506559) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 53331750412361) (lf 140203773485263)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 104466155389082) (lf 136904298930377) (lf 141304358887647)) (node (node (lf 1351717) (lf 12886376500) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 69825364418591) (lf 3522851)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 136351925076026) (lf 2751782947) (lf 2751782947)) (lf 97926681115943859833552900) (lf 9371950412022486253726)) (node (node (lf 139273) (lf 3309923) (lf 139273) (lf 139273)) (lf 11879686309) (lf 129207314800843) (lf 8121032777)) (node (node (lf 10330428896601853558792) (lf 14227767301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1396149973103820822) (lf 1744981) (lf 2089191)) (node (node (lf 4228112411) (lf 14362001425) (lf 4228112411) (lf 4228112411)) (lf 12953559197) (lf 999920078253801626) (lf 3326211))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 13422592072) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 13758980293) (lf 15973834922)) (node (node (lf 7969822186296669536392) (lf 17046683653) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 52232641470535) (lf 141303956054201)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 14832853205) (lf 3326221))) (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 126458199326806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077023300) (lf 6778560549)) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (lf 864788446912544912) (lf 14027448523) (lf 7449927727)) (node (node (lf 120407194820755) (lf 13422878792) (lf 120407194820755) (lf 120407194820755)) (lf 67624193450027) (lf 123709622509769) (lf 69827243663455)) (node (node (lf 2885984291) (lf 12886278184) (lf 2885984291) (lf 2885984291)) (lf 106115557105825) (lf 53332690034719) (lf 3424537))) (node (node (node (lf 647175) (lf 3539287) (lf 647175) (lf 647175)) (node (lf 129205167022243) (lf 15704342628) (lf 129205167022243) (lf 129205167022243)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 47830836371475) (lf 1106053) (lf 47830836371475) (lf 47830836371475)) (lf 11363464594523139899412) (lf 6510223437) (lf 1144045712428351662)) (node (node (lf 10805813403) (lf 16644104312) (lf 10805813403) (lf 10805813403)) (lf 1423171021246464044) (lf 9150593986187843240136) (lf 1153061708313116862)) (node (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (lf 6644392003) (lf 140202833862875) (lf 3227943)))) (node (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 14362869846) (lf 6912548903) (lf 6912548903)) (lf 117111747322053) (lf 1585320401457348688)) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 84122774184073) (lf 14630469637) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 6375858207) (lf 15033171985) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 53332555817045) (lf 3482023))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 139651399532616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 14832738501) (lf 876645)) (node (node (lf 32437539397651) (lf 1187975) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 10625756950164884652048) (lf 109961363914776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1144019871287689390) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 13893198023) (lf 69826438324303)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 119311441666201) (lf 1720444884832075870)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (lf 7121298999747529801888) (lf 69825498701903) (lf 3244315))) (node (node (node (lf 9961593105864873607174) (lf 3490139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 136354877866086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 87421443301523) (lf 10200743941) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 1008921229322190992) (lf 663601)) (node (node (lf 10805813397) (lf 11274616849) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 1794139) (lf 141304358772929)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 111063963566275) (lf 140202833862815) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p2172510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc19f8bb7178619dc5cc8713030e24ac48b8b7517c7219c3cf889f17a92e663ff88ff067e2f0c2b685750ae6245c4898b9912452f0e39c87130e2215b42ba8573125624dc48b8913124610cc2828bc30bb62f8656c853e97bf239c4364ad195a21d7a5eecb9b0c3d2e665ba88630f362e620c3c8f9003603840c382ff05360c025edcafb11312f665ea892a97af06dc09c47ff81ea1ffa5eacbaf124d2f4e3df88b5106d2f462e4875097970e643a54b738866198a3ffcbcb12660cac48d87ff179624cc48787050046007c38c89370e7e1cf4485891f0e4a0e0c46987510f3616dc4318b72979f0e0c5bec5b30e9d2d4e1c48b3f8b6e1d423ffc7ff179624cc19888898042007c16d8b528997132426547ff979624cc4838b3f0656246c00f801d0e361c6449589370fb2046c0db8bcb12660cac487872511a223643d2879f11ca1ffc4448021003a0e7c18983a512160df41f283e305920cd45be4b3f979624cc195891b01d6008c00f890f0efa1e1449b89230e3624ac36986810e522cfc46888d311b20c4c3d2879b0f3e2294472886310a61994334875f179e1c2421485cf122614842a68551122d2f3e011801d0d2e2cda5e6c37d05f9222636987608f8722243ccc07f0f321f0a5e5c0f517752f2627c8624978f14342e88586909f218c3cd884f166d2f1643188e311192f0e011801f0a462f062ce8748977f1c342904b99909e2e625dec81706b61e744164bbb8e2a246a5dcc6e30ebd2ede3c1890e976b0b6c17a4bb389f2173c312480187121d423d1c7a310011ff646b87fc9763177c3b24baf804600845964bad8da618f43314bab96ea245a5d4c63d0da619e43324ba78bb61d8a5d2c75f17472ce44454ba18582024a5cdc79d111d2b4656888e48fb31f643d08b9a973f177c31284cb89961d7a5cec83106f52e6e46d8724902b238c40a4b998046007433b8b36972f1a1c3934b9591c6226a5c9c3930ea52e4646d8b8f91261f6259eca950da62cf25c6c3f90a552e2e20f852a97131e7446a47db91be1f6a5c3c59d170b0dc43a64b8380fe05243dd8b8191c21f725bfc53f09a61d7a5bec23d12052dee1c4836896eb008c00f8b7496f323645bbcac70cc92dd6282852096e7148448b4b718f3e1ffa5b7c77b0e912db630084970b352dae1c1874a96d310742954b678efa1d2a5b2c6d90ebd2d8e2e48748960f008c00f8b0696c32ab44094b5f8f36229a5aec5d50ec52c16582824096b70e243a54b59964a207a5abcb5105e12d563c1874a903b1e8c40e4b4f969e218a5a9c2f516a320545a7c79b11a61c925a6c39500d92d2e39388d311c6205417a4b498f4221a25a3c89f117e219a5a2c2f5168721a4449881a9683238c4314b3f8da61ca459ec7611677234459cc8e711c92cde27c845c966b198c599cafb11a12cc638088d511ae22ea597c4310cc52cb631e86589657214c45f88d896531d84593c8e5164b1e94591c8d10e491fde46787f690531e944144b2185ba2c7e010801f05e92c1658287fe963b1b643b048558f42215258dc5c10e912c6621b853f09aa198a58bc871162b235c4754b138f7a2c464678848961f19143874b0d8a1a178c21b853e961710a43314b098b3a1612583c5070a412c163cf88d90e4d2c0e3938af195e22052580c39307d12bfe3be8afd87261d2a57dc8e71149061e296852f05fe061c249c4bf00d9123620786588913054c0ad8159091a0064135827100da1224049448d82a60564246849300da099c0494af9893209dc00c47f9914a239c3fc4af784ce0daa57ac51d085210041ff4aa195422b165628a6e95e7226c578c8e311a52bbe07d80f9153d2bb64e380cb13f12b1e45f88aa958b1afc5354ac3817a147a550caa1158e29ca550caa1158609d413b826f1342259c492873d158a297c24c849709220064049806d02b616f45754ac7958e1d445618aa104de268449284b900da05f45764ad78f5a2b5a576c74b0eda0da2575c36903661652574c15b0b292b9e1d9836895cb1e7c44f4ae381ea0c5a570c70515bf103c28e4add843e0c5256dc5410a3e2b66568886c95af1b2402c4aa1958609d413789a112ce24945508ad714e61cf452f815902a6024c03686b50b7613a42c94ad7958e2b3635a87690e952a865638acd0b36297c39e8a7315421d2a566cac7158609bc5668a5f0e7a29cc35a876f0e952b364d089250b322b342de806c95ab1e6c40a82f295a7031428f4ad18f4a2182567c7a510da14fa559c00503fe2aca566c5bb0b312b2e2dd806c9587259c4d08acd14e62b2c56186b695972b345398acb077a0dba566cacb0d760db4562c38d15892b2e56383670d6e06ac4d08967058a024c564c4e30d752b1e1c18a22958b2684492873d14be0e2c248806c95871bc4377809295831eec3d7c0590f231e443d74abf8d9e199255ec6bf14dd2aee3c680c515731e2c0024ab789321aea55ac005156701643c588df0f592ac618a8aaf91a22ab6473881e95570e2c3a84aa9892e181c2c94aa786fa0da2552c3a50ec12a8e2078a3495431df45114a9f8446089454ec00500fe1e3c47087ba95371eec03f4a999186239c4684a9787f61ad254ac6810e452a4e3458722952303842974a8f8d021c82546c32513dd2a2e5458a790cf229fa545c68b0d0229d2544c027016e05e40ae808100d9) (ReplayFast.packedGroup 6 0x74c04280810b6e17043074c158c7a3052639c3190e161992633c71918cd22e647288e7117131c637b86b498df0e7c1b883de98db028404f831f064a0cac4c2897d0aaa038409d4c6b8da61a04634cbb70ebd319e0e98085010216dc2e08612983f14a423b46cf8d9e191433148a5868226323d2c13d0b0d18a605e84010a5d17ee46887a5114a316a0e9c05f00b6074c31485fb0c0617323cdc0a301421d943af839f0e7e307a314c62903a626842ce879a98631cec618479b936a26542e78c5518ca26443cd8a8f18ce1e7622389a88f37319463487050e0614d449d809511a2234c46a87a50f361e7445288e510c6223c28e861f09e21c6c4d486d30d021d943328663055e0eb41f5843916272c4c03f4c6998c61c6c4d44c67814a027c39087250cee0cac23e855f12f9319634b8c5917361c82631c6d30ebe23943d288d1151e3152630c7831319317e06582f498bb18f462dc21f0cc9316627c861e8c53074c3148c558e2a26c25afc21f0e1e19945af88c495a32b4428f4c1b862a2d3e475882391ae208a454c8eb0f1b235c4544629936a18a44c2832505b6074c2f9899d132a16743c64b25864a1c92591c0cb15eb2d3c28f478d8a0e173c592873d10f2230c47285850e1e1d7c24086ad0d9a1ad44d6462983a617cc4ce862b136a1cf430b85cf0146028459187a511ca1d8c4c6839f07260f9230bc0a301420c7c580898c83a7021404081d30c5218520e9c995133214142e7859d010a020449f88fd0c52268430786170b1a163c388876b0eea26c42bc8c55183623444698af50f4a1e6c43688630a8230ac07580bd0f1a02ec0e980189837028c0508c1b18891e36175810f0a0a24ec47c88d111a623543d2879b0f3a21b4431888f0a8214fc28e8c2b01520fac002878b0f1a1f2c0678c5782d6188262ac10f136214142e7859d127e23f44c283250e4a23444698af50f4a1e6c43688630a8230ac07580bd017600640e98c5495eb141446888d30f4a1e6c436886315ea14fa62ac9850a0a24ec47c809511a2234c46a87a50f361e744368863111e150429f851d185602a407d83eb019a00143c5878d0fc606f43104c5390ea224c4124c5190de238c4624c4f843e260261fc5050866103c29f8ad90a3918a63148616987730bc4be4adb827225f230bc9951332185c4d88adb0a0a173c2ce898d187e25f419587251876234261fc505014a028404f813902660d0418f80bd130230ac43088630f4a1e6c43688d30a7e1c9c21486770d3a30fa5cdcb9b11a9185e04280810e2218542d9861697c32f846154c4d8cee10a4052809f0866264423b89a508022cb60fe8b2c98970ce44c64c498a0a30f256dc0eb132a266428285cf0b3a028404f8c4b130a2b6c4d88541189221b405e80cb0f4a25f44688c1b02752b6e4ca859d0b9e312c4c280eb13321414626897d01962b6a626c0a1013e020449f810d016a04ec1a2898c9897028404f8081127e312c62689b102160cfc09d4c4d81d6266428280a50142027c040893f0a8221b43d2886111a21474200810b02760c7c19d8727130219dc34e847f1321312e0758999017a31262828ada988f2f7c4684c4587ce2632621c505185d310616d82f2987f11f44c84c3d819630ac4308c3b81ea1e944368540986730cc1794c3986e20bc261bc5050a3930d62e8861e96c32d8418b4c3397be204a618c6d10ebd30be07a854097c71a445f1848c985b0dc43a84c2b8a0a147a54cc70f15321c9a614c05f00b6149c2e64c278146027c33b869304ba2602612c6dd0cc5308e07a897c966f103c59b4c218cf61c8260fc3e50706262260ec6770e41306e18f872498331b343324c178b3a1d4260ac21f0ccd304e284850b156930463bc8748981f16dc3a4478f91c21e3a560cac100fd303607a85428d630b6c18b44838d62129c2414c0b914a30263d288d10e41031e06382f2980f24ec47c809501da03c454f47ad8f5a01622aec55d0aea26644be8c058a0a300e065851e98030cc43924ab98f1a2ae25ffc4330a7d2ff639080cb17f7236c5a4851e97f3032c179485791be215a5fbc3fb096e10925b1c74b16c62d361cb8b4c97eb2fd42e28748839307242e3863497eb1d243a585c716992fce25f842493b32fcc4ec868f146d2fce34d868d13c52fc605080a5133226842ac863897df245434a892897db1d243a58395159716f45654beb87260bfa5f4c73f0ebd2f9639e876297c72bcc3904bdb91a61c825eac22904b12ede4758b890e41214e45f885297571e845ba4b998ba21882450c3a5174d213e5a088d28f4321a439187a111b51e7e3d088a0830f24cc3cf8bb7030d15865a08522830f0c7c5d586770e2a1c4c48d892b061a061c483832112061a8c5cc8926830f1c4c495871512361ffc47f85610cee008c00f8187122e14145f185208ac319dc011801d0ada15d42b98561122e244c491891b109e2dd25d5c31f0ffe23fc38a87130e221ce448d892b126e15b42ba85731756245c489892310c2141421985db159d2e66489863d08662ebc5ed86668f3f24cc5db879e913f0dc43a5479f9732241c3ff88ff0042007c38a891b17ca1c4c49582db05ea206440d879f0f42227c4348bab0e7219dc5ea4bab8ada2eaa5dbcbb712652f9e3d288e5174d2f961a2890e97872c5c29f4bbb91ae21c25cccbbb0ffe)) (q (ReplayFast.packedGroup 6 0x20c47e808500be16743cd89850e2226d437b85db0da6323c4388c811862109454b89ac8f3726944ca8c890cf218f428280a5013e176c3698c3f1322323c2148c8108fa1004351851d130221a43cf8c4c8abb323429f43398e22318438989a9136a1b4c08585b313421e742ed859d0b6e26544c683390f36261447588e511ae239c432888b0aba31544c848718a0a028404f88eb11ca235c473886510e2222c28f85410c42312c05e811101d604c44be4c81814a027c21484331901325e5778542992b09dc35d4c878b66042a63fc8d710c931564da85db18b114f629e845a913b235c44e479d93321e7462a47d791ae1f5a428c8d710a131ee1cf8c7a98c7191436e8c5a8f3b1e744cc48279076209a3cec10b0b6e1e74085893b0142027c04a808311f202142ce89950b66268438d85490e3226a437b89b50d022a3c36988d311b2235446888e3117e235c4738863115623ac40f8c63135a31fc3b287610bc2177c38187050cc6199428e851f07d602f454f80a90182307c4be831f026131fe085839f074a26244c6838318fd318e54788d511ae23ac46c88bf1156234c47188c50da61a0449d809511f2191439d8c310cca1d840cf85df061e1c3c284850b153d313e39d876097bb0d041ef4b15863e0cac56d479d8f3a042c0e9893b0142027c04a88f90b3a16cc2db89a1132a1c8446988d911aa238c45f88d710c622ac4758719136a2c542a684290e3626a436986630cd21c0c38486470ec2318c28f83ad0bbe02f454f8133018225f258ac0eb0e3226d42ce810b0b6e26543ce872111aa235c46888e7103e23ac46988e310c6028c050871b13521b4c5ee8c1f073e0e944c4898d190e0e0c4c283df162a0b6c1a08c4f0631321e05180a107120f7c19b8b14983f0c5c383876097bb028c050809f063e0cac192898d12fa26141c9813b07be02f41cf851f0e0a1d8258ac081127e041c3dec0b906d11e7634b879d1321042e0e980a50142016c02f810b0f7a2f742e647bd934a042c4ce80a50142027c2ce85c113422c544d8868b0f7a266428685d118ca1c84643899111a225f4473886d0a7e150421480eb183d1ef62ce899d134a17044d08b1513621ef438c89b498f331e417a47bd8d1617543de89a90da631a23dec65b0e36266428685d518ca1cf449d809518d21c8436d86d911a6235446888e311ae239c43d888f11d621b43108763032201fc3de88cf109214fc2c283f10875324e0fe82f498d31cf46344c918866323e29f8663191b2b1c4394c8b96761d7a58acb1519131c444da4b158b822684630899d0baa26944c68339130a1cf438a8713133226a416d850d0c7a1b4c387879b162a231a63ac679175a22a43b1479d814a027c33b86810f3a11f2639c5d518c9319e4768701187b22fc45e4c3b886630a627c845697bb18e4318c7851319155e390884f0a3911562198c5918ce14fa085c99d03a6167408586190c6211544cc8bf10a9e155c2ad89b1132a26444be850706562694348840f0f421472580c6d308661eee5e1875e88ab11544d8810b0aca15cc4be8995133a1434318859d0f7626d42f28c3d130a0ce44c647bb88aa1c444d843398146028419c8b0088ab042c31881d30b3a11543dd8995133a17944da85e70bc6143430b872511a6236446888e3117e239c43188ab103e21b4615851d17ba185c3408c29073e1ddc3668c3b0a7a31161898668987724ec04a88f90a8610cc21a89910ae225f40608a9f18e530a649d809511f230a42a1831b062e10d41738a9e985324ec04a88f90a7a03d44be85711322100c57786670e160c5259ac31715de0c523eec7bd00fd1eee2e0810a8d5b10cc6064525966a1c8222ac10b133a143449d80950b3a14944da873d08aa1c9446988d511a2238c46b88e710c621ec46288eb10da16142c3875f0ec614fc2a082b309a6066c1f880ad00fe1eec47087dd10b21ab42e089948d5b30ac28e8165094a051c24283550d5a1c3a22ac525136a042c318899d0b3a17044ca832b12fa15c44c8831f0e7a143405180a108aa235c4758c450ec51156432887111aa147429f84550e41149608585250c62185e192861713091496085899d0a1a1c9446888e710da14fc2928571132210cc5eec7171351149646888e710da30ea085c99d0142027c02d805f0b3a26842e68c290216149409885550ad615b418f8999132226c42e8869717ba3162292c9a10b3a25f429289b10ad2154c4c889990ba2143463a45258a4a26d44be89a1014602846448c01130a26343be832b07261ca41f48699066a2602644cc870e322662643c8d111ce21b437ec50d0ba230ba292c5251342167437e8551132217542ce8c648dfb26842ea871f12fa26642bd850d190e235c44788eb0df9321e052809f10e2235429f8429183a11e237ec73d174e17543af82b30a1a24ec04a86210c3e06e4265807f0f76238442c86fd11a6234447188e710f621b42c2853f09460fc461884848dfb187c3af832b0dfa1ca2642c07f0f7e22d43f481bc821716742a4810a97bb2e6c394410b9332174428680eb010224fc085856b0a822f744c84c45873e3112641c8db0c4e22464498890990311dc4c84c7f86d2164435a4c7d8efa263263dc0eb062d31e60fe898098ef1c142a04c75985e2f7627c8bdd10e1307e60f813298cf2f7c44541d398ce) (ReplayFast.packedGroup 6 0x1c92667c049027512262448cd10e26333a669c8d1167230c2668c489149219e4523481791ae205a667ca4d199b1a2c52348b191c622c2665c1ad06d1332613783668f371e6c03f4c8988663222663c4ed0c4912262448b6a998706dc313441788b611741f58416995f0acc1588314917b0eb4330c5e10ec5122640f8661145e22f41ea8caf091229043c28a4d198e2912244ccaf103e22f41ea8785149a29146618489148d22fe0b982f2917b207c5268661145e1df452783830f0a291427c872111b2235445f88d7117a223c664870105920f7c0db8c170c4d332640f8a4d0cc228bc1c18cc31482331e2ed8c1718c9331638d86a48f6b016444387b4995b179444dc50d0a7d21b61fe86b4903f1e0c5b546618cc22daa3c7c63d148d1d3e3c780048cc3291c3a7831f0686293419a89f30e462344473886d103e0b6c1a089c1069a226c07a8319062e32b410985350cc2293c38e86a1101d19864c989590eaa1c5c3308a4891371d3c1a183d514821c646628a4f1482226c5264cc58e32293c661c71b19831b4c5244cad8efa32b45274791859a01643c8880c9083233c420489b8f0a2914244caf91486256c4ca89190d7e292c1b3827504de226c56585930912165265fc2a505460c5265ec27506cd32ae1b880bd05e520fe470883e99431a8c2ba87388e9f1d3c5b5480f8d9a1d7465e47bd816e05e4074474f901e0f641ee874f0f06293429a87bd0e422344473881f19420bfc4f982db064a328c4e080f50632084c3be8a4f0e3a1a843c28a4d0e422344473886d148a32ac2ed86cd197b15142148674997707a41074ca3809204c2650c80f07b20d9c1b482d505a61d3c3c1853512b6265448c80b702f203a40368bcd040e09ec6518419091e0ffc220877d0e39203e407874f0f0629343de872111aa235c4478ca1148a1df452785db148a0e0c1ef81b71973305c310466197a619840cf85449947328c00c4cb7809215d409c4cb581ea2702659c21304a91ef63a7853512b632cc1ec87bd021a06a41b44cb392b61d3c29a838307be1ef40d1810c99630a4c1b34caf8efa293a656c7851957293452285db19533154390474f94821d3c653c71b1491313611186490cc92f4e36a86d700fe2f4c1d7474f96d61d3c3c18a4d0efa31345274ca58dba1d7a626c99512321b4c40782d507b21e146268a44901f26541c18785101d31a6137836a989b1d445658a4315f31754634489b92b626542e7889b18d2024c3028a42915709dc1b3489b8b9e18046348a42901f0da40e783de8e9f291c57c8a410abe012409c81c10e9e24642af8049026e04e40bf83db0e2a29341ee81c11326245c4ca877d149e203c549832513e62a9c06a836702be2f341498acb0ea1203e369863d08a208e446988d911c622fc36386c9113622f44558c4d175a084c112842904a607bc32c840107d6104c23b884109da233c380880f0599328e05b836895f3256c57c8ca707060f8c3de81a3020d1d3e024855f12b6265448c838307c20f8c16982d5038a024c036844309f611dc20c8bf30e9d2be66518ca51482329c5268a4f13820cac39188d511ae23ac3698785148a0e0c4ad899512321ef40838af9035206c40d1875f07be175416a8a431596165257cc73d1486256c083860503522be41b54ca7948204040818a47132a24641c1836706d21afc3a88a4b02fa09bc565815e95f3256c4ca89190e761cf45258a4304de2b2c57c8592994b1c645204ca38e2a29020e7c1a102ee073a650c049039615c409c4c9f8d7e292a644cc890cc532763c28a4499371c243324c99892a0ffa64bc50d14853226384854298ab2344473886d11aa235c4758c770ebd3146166807f0f36202a422c8df1089313631e86d30cc90f0617183a506b50efe1e0808d077d2d5e3838b5698972bc41784c3f8b96172403645c78b8a171c0364c0d8bb21894263853e981319ec3918b330ccd2e86462870e968f00ec5d048e5804e00ac29748719412281c50688638a0e2b7a424c40f10c91ee614c839c8f3f18f431f8a7c8f37237c3dc449d87f6127230bc70f18a214fa2bbc027005614c21f3c339136226941f3868b067226c408585b30f3a16dc4ca85050a6a029404f859d0e42155c2bb88d10802103c4be857911ce264423b886d085230322bbc9a90f3a042c2db89950a0a0ce42d989a113621674390855711a62354468840f0812238c46b88e710c6223c436851f0aee176c38b89b48aef043c49d80950a7e150430f8621098e063c0b5843b1092233c3f381bc87cf1e7408585b7132a141419c89b1134a24ec04a88f90b3a19ec31e83e71842155c46c88d1081222fc473879a87cf0ce44d889a50cf60f9c604886c87cf10a44c6810b0b6e0ce43ce85350b6616744d889a10f3e15dc2bc89a50cf6196c4ca8505014a028404f83e7136a176c61085570a82234c20080eb11c611e4431851f017a04c41a086a687cf26944d8867b0cb6029405180a1013e1df430b872711a6234447188e710c6207c28f851d017a100423c86a706820fa41f3813107260e7c07586b1130921a616e82f08c2f1df430b48658a3a2d1c32c479f934a265431e867b0a0a24ec04a88f91842155c46c88d10802102445f88e719021e6e455886d1632325c33343398e2626a44d286790c7a0ce43ce810b0b6e265428285b31342))) (q (q (ReplayFast.packedGroup 6 0x33b467b8a4d126629c44ba8a7914ce285c52d8a010b3e141c16e8ba111d623a44778c7f0fda21e44488d0f185534263f281bc99ef344c6768ceb19ee283c504894d130e275450889ed141a282c349859f0a0e1c8457c88d311a2236c5a0887917be2ce44488c2b0b0e16142a087630c3e03340628d0899ef344c6768ceb19ed344e6758a8714f629cc49b8979136627ac50c8a5d17ee293c5348a0303fa143439087450b3e0cbc16e88d30aae2d0440a887910f61044204851f05e2161c32180ab02ca34461b98ab49a1f190432185870c4202ac0b280cb1572050c686c7e30379342e283859f0c3e188426587b30fd206f40b1816b0b0e147c63f887c9a1306540a384c50566341e5c08a9a9a072514481897f0ec60ea41d38d031a0b1a2c3904d038b3e234c46d8b4110f221ec448851f0b0e161432086430c3e02ac2628a9c9a030cbc4f989f913f627dc349859f0a0e1c8457c88d311a2236c5a0887917be2ce444885870ec6050c1d389f313f225244c189f713ea167c283853f0a3e18842c3854109a605ac055811115361f340674cff90b2121267ec50d0a8133ee3108b9f0b522b0267cc9d7065e27ba67bc96719eb23ac679cb8919e31c94677c329064a274a676c73f0e7a2832675cceb19da297c2f28a5299db17542ed8a5099d729cc52e85d114d133a6171831499cf09a435c44e589b6139423e4ce5926629c44ba89af139e188430f81bb0372338e27b84f115813386071839105fd337e07a854499b30cac19489b6982b0ccc020824497ef29ec34989ea975b0afc16181ec9743285c4b38a8692f709dc35b497789c21ad24b9c4e5089d25be4b38a0492d706b40ae4967874a1d8a4b1ca7b13d63054540495f811a1852308c029004e0c02306c611011e18324adc1b10219255e347869914f1013e04f804e9287004c4a1495380d205724a7c63d043e252e43d86670a7714ec18c49478d321c8a4a1c0db127f0c0417f829b041924f624c83fe91fb1e145fa48f78cf22eb200cc91d0031239e48c88e691c7244447148e1924a238246bc93511ad233e49c88ce919b24c446648cb922a232a464c9091191231e48088c6918724b446148b5925222d244bc905112d2256486889491272484449409391fa024a443c8fd110d21fe47d887e806f009401b402d91ea00b241cc01b107123ce0148bf685af0adc16b404f804a013a025c02500950136012804c808b025c0224043812e010a023c097008d01160178044808700bc0214047805e011a049c8f7012500460088092801f003c049400d801a024a00cc95f0031239e4ad801891c7254c00c48e192ce006246bc9770031233e4bd8018919b25cc00c48cb92ae0062464c94b0031231e4a18018918725bc00c48b592d6006244bc947003122564a780189127258c00c4887927e006243fc93d003102260448018810f021c00c403d807a006201dc03b003100de01b8018805b00b400c483991e60062045c08b003100e601c801880b320e402c40059072001203fc88700fd1ece45a87b28f2f22d43cb4795916a1e5242ec8b510b91e4e46787928fab233c3ea47cf919e1f3a3d5c8cf0f55193e470864e90b3238442c480391c2200a3e6c8e10f991fb646b87ec90f7238c5d041e591c6079243cc8e310f520ae471882a8fd7239c3f542b591ce0ad23e0c8e70f811ede47387b69077239c43c47c590761f12059c83b016520be41d882e8f7f224c3df4875912621fa404c89310e91c3e466870e8fdf232c38747ed918e1c3a3f5c8c30e1d1f26464870e8c9f225432747c7912e193a15ac809056907963f681e48f8b1fbc0f247c18fd60792059c7c901651efe3e380b28f6f1f14059407f8f8201fa3d9c7bf00fd01663db80588f631ec402c47978f660162002c79700091e563ca80048f271e4c0024bd38da62f4a577c03115dd2a7e0198a9e99771c94538478b80421e2a604c63d1811228639f88a099430d1c6504cb7868e32da0e4c78503912226192888881fb00c407e41bd813206f20dfc099037d034600f80d0993b1cfc55242cd81360b32100c0210401080e0108202844f00cc1134439806a10e221dc0350875105601184148827008c2094045803a0112021c01d0085011e00e8046819f007c0674bf7852632ea16bc0a305ad2fce0158bf28a030294280444f807a113a225c03d0895113601e844c884700ac211404f806e013a281c0a50a0513fe05284fe81cb009c07240e7804e039a074c02701d10b6605182d8839b02840e6404b806e012a026c0370099041e01c8106821300e40844235807608d2118c03b0461043601c810c842300a410841d181420742119c03b046508de01d8236884b00ac212442180561082213c02b084d083e014820e841b00a410641cf8142073a3dec0270f79127625b849c91bf00ac5fb478b8c7a191c324800504061e2c46f87f085af0a4416b48d5809204e2244cb6b193a336424483b5149e1c6c520881f149a256c4ca83b10766024c1cf8a470d161afc3908a4b11aa1bac46b8cdd11d6290c39e8ba6961f13ec23b48c591c623145874cdd892e1ad266dc4970dd61ad266cccd9148d31462f08c5099b31e145228a4909120ed452786d30f06293433d83cb12b626541d883b30126246457c8a430d7e1d445258acb092e335e13786ba99ab0c8c5714cd19712) (ReplayFast.packedGroup 6 0x296c4ee891b132e257452889f514a60cbc0fe8507160d1b16282887110ba274c50089f70d261c8446988d111b62d045ef88910a7e1b142a0485d8a0a21745d5c91f12c2266c4ef8a67164b07f41978b078e4a33c4469485d85ba141442e89e9160e1fac4688b24960f167c31e8717160d21762cf850517562172583c50514fe2eac4f2487193c229c44fc832f05ba3482421c415000a210a229c3f5098e147c28e80c508a612a469c416399d6058c69a8cf71a261d8c47588e911de31fc5dd8b89112221c46808d231a4e143429f85410d8a276c65d8a4c8d8b21e4583859f0a3e161428e861f0c4205ac05483f1094a103c04e86c49a4f296c65d89dc9a4729e465d89e28d8b00d43624d1185ba21ea680c9df14ce32ee680872490e327845388d011975058e6758a0f14122864485894d142227b45068a0b0b3e33b43b181630a0e23ac5a08879177621c461b8c2b0b0e16142288409019a031468d4cf799d634d467b8a4f148e245c4ac8a43148227cc3b1850d05ba23ac4748bbb0fda21e432086430c7e1d242ce85870b0a05143c9885b094e14fa67bcd3519d633dc52a8a5d14a227d43b185071a4623a267bcd350a0a33dc5348a5f14c2247c4b0899b13be27dc3b181fd11d20c846784cf78a0a33dc493896914d627ec53d859f05ba1d8c47588e911de31fc5dd87ed10f2224428e8c2b0a7e0fd42c2861f094a114c0628d3a99ef141467b8a0313f2241c4a489830ec6167c47588e911de31fc5dd887911221474615853f0a821614310840f082210240b580a90d8933de38f8cf70ec629cc42e89ea99ef0b7428288eb11d231fc5dd87ed10f22c1c29f8d110b3e16142668d268bf717ec3888ceb19ee283c5048a19121625344c38a1113da2834505859f19da141c0b18b4110f221c428e8c2b0b0e16142288409019a031468d880917be23bc44587630ebe18840c884cf0566341e68381469a3714fc2a08d29032a21ec0a382df0f261f7a0b1ca09141e28342838ced0b3e261c4a6886f111a23a429f85410c3e18843b1875f098e063c15987990f66212c3f081630b0e21f463f86d31a35058e0c780ad02c6051a68dca09141a141c507859f10e214742288409087533de69a8ceb1a36280c4f989f913f6241c4a4898313ee27d42cf850719ee2d0443c851d0b0e161420784110812050c0a081450d8a14fc40488ef0ec61d7c1d38355099e2a6c43d86430e9d1b162668d2910f60ba43c9885b0f621b142424d298c7a190c6944d358e7e1d145344d1b85ba33ac68d8a4f148e2904521850d12b2264c48b8cf710f221ec32086430c7e1d242ce85870b0a050c0a2874f0f26216c253853f101223bc3b1875f074e133c54d44a7899a129c2424d1b85ba33ac68d892712d2268c5358a7b14aa29842cf850d19ee2d0443c887b0a3a30ac2c3858507de032c0628143094a34dc29f8d351a77133469cc415107a211455c8649087534de4048bdf11de222c3b183a71a1534d629f84530c3e222c699cb3912cd34963ea87dc9a370b746758d1b0a0e34944f58cf710f618f438989e49a63259c697c87b11d134962838ceb0e3e349442e8a7319ee344616e887b0c7a1c4c536485d8a0e167c42e886f111a14fc2a0861f0c42061c0c78321013a131c01a81fd0a0e34bc32086431a4e2184435883b103a161c2c28869028205142518d109a4f190c320863d006a1474615840f018a349a697c09d03fa141c16e87ed0fde1c3c43e8b49103a161c2c28c2b10d2050425180cb06e634b60de8d2b8f2e1fa242ec59f0a0e0b745a0887910f62c1c28e8c2b0b0e161431e86410c8618fc2078411019a032c06281431a5214fc5ef888b0c3e188426281bd090a21743f44d29806a1334693c43b000a212a692c50714ba33dc691c2dd10f618f43898a569a3733ac5348a5f13be2944190850503fa266c4b0891f19e233de474896699e30b745a0881510f60bd443486410c860334062837315721eb45d0c5a9129f104428e45fb97421ddc36685fb149a27a453c8a67142e28043a2850705ba1c5c53f863d0cfe2d7a2fdcba10eee1b3467885fb13aa28444f6832f0d261c9446c8717158e317450945fb8eee1b344a787030e8a29844ef85fb13ed253e4a78a4713b6290c52089f317b70cbc28682dd0e4a234c38b887b0c7a29224a7cbdb13a627ec4fa86930e42234c46c88d10e2e2b1c5568cef13fa0b8c4a74bdb85ba2f6c2838cf71a362784535832f1a431c9438b88d31a3229b268dc50705ba167c68d892713c625a419787250e2e234c46888db14ea2d0443c887b17be224432486450c8e30ac28e8585161a187c06284a91a3f121468ec79310b5346e16e8bab0e2e33bc39289e511a6346631e887a97570b74197869303fa1c945d5855711a6234446d841108122d0440a887b17be224461582f10c8614fc30f80cd018a0dcc01a809d156933de52a89dd0d261c84469871710f618f452b4bdb94c2277c67b869317b533c65d08d1519e2283c50685d1141533c668b87770d9a33c4381874514c2277c2fdc7170d260cbc39285fb14c5345e4fc8d0f93ee17444fa4cf185ba343c4698cf09a2b291452185d11481343e3bb8cf70a0e21ec6878a6b0ba22952687c63d0c7e343c2e88a6d0dd229ba687ca590dd2295a67bca6114a2141443d87170c7a298a5d0cceb1a26)) (q (ReplayFast.packedGroup 6 0x3f418b47db9afe1d7c47588171a8e1f6c1d4875f11d220ac475882305ba1d2c1b8835b032a0c5a3edc3a50afe35fc3af88eb11d220ac40b8d7905ba2c7c3a5837110d20bcc1ad80c5019605243f087db0fc606f46c183951af6361619c87489af735ec0fe89289b0723bc448898b0f2e16a4310464b8a12192c3f64d8184da1ada6bfcd7713ad35f628285409af72b2c3a44d7985ba0dd406682f29aef24144c08bec80770044006803a9aeb2e04401826506ba02ac0a44d73808211726b8c3950e95359e35f8a78960707f43498b0310d117ee2fd81629a3f1b6c54d4b838c4a12ac2d7c059110616ba2fdcc0f0bf520be1568b828bf724644ca8bed14391316270849c894720bc1ad41639a6a17ec0b18a0313e627e44fb89fb05c617544a4890712ce167c28388eb11d223bc63f87ed10f2224428e86410c8618fc2c385850c3e10440a284c51a3d058e2fd84a302c629c469a8a5f148a27844a7ca6b065e141c4cf892312ca0b740fe86930e46234c5a0881510f635b417a86410c8603340628ab90f5a23c62d2894e82c71c540b1482f905e23c25d5c6d314d9128e2fd81631a6a128c49b8979136627ac5278a690a0e1c54543832f0e4a234c53d8b2583fa33c2251c5fb02c634d459284a31ace17545218bab14c135be2d585a90f5d35b61978d4785ba351a6b5c4f70c4d2eae197872511a620545ca871f05ba07f43498bab1ad30bd428cc7090a3219626b3c4a7164930e62d087ae894734d42518c390baa1c545334d658da632726b1c1f103f2304a6b0c42911ed0d3e2cf850705ba0cb40658c0310c221ac41d881d0b0e0d3c1794d5f865a2d160658b451805128e477889111d221e44758c7f05ba1c54526893312ea299c283859f0baa1fb460185870b0a05040a2814314f20fdc31f86430e9e00143f2885f037a188c25184c509093576284850b15712b7e283859f15bd356e4758d03902e33de44f8868964b0b744ed89df0e2a27a467a89e30baa141c68145fb8bf62c9467b4d158a2a1e4a592c91b02c634545924d17902a0bd405e88790a5a18a42ce87090b0d345668b85d51a29345e69a8d310e36345a6acc9a712da2b026abc1fd0c532e5440a86590c520bd26aac8d11672354e3688c9c9aa32ce464e4d4f8a2621ea6a6c1bd0c4d352e10e8219153935262aa852a9917322c39144f38b4213cc30f4cd399a61c826a3c37303f20bc241ec8451079351661f87489a4713e451d48578fda16142c38d230c8e128c2628141090a215c3d6485d8a0a23ac4778c7f177621743f64acf959e23426a1c345145935063698ba518b134fe1d28ce89a7b14145804d3b962e1d7a69cc0cb1a6f167c28f4d3192ce0e94190821f169e33a2693c3a5062d348e32286dd1a4321ec68ec8e90ebd345e49689a916c6289a5edc0051572212c3e5843b18b2168c2d08bdb03f21eb261ccd3512cd129e19787251a6623420b1c60d069a058c2538a2510e324a44d28b62894f18341a68163094e345c67b8ceb1a6a21c461c8d149a370ea41d38ac098730b7428687eb11a230e45438be713d530e616e850d1a612f9e197872490e317ec6758d35123634544388b2496272f9c46848718e12145c0fe88711456243c197872511a6234446d881510f22f7c59c88910a7e1504589876290e32f041978725167621c25e0c93513622d8a438c763073e07f438482dd0a2e21c440a887917822d8c05080a313620f941978c3897831d8c00d8935065e1c944688d1b11b521c63b183a90c8218f4384886f111a14fc3628bc110e1346e5ef88910a7e2c4c2a044a799d6129c68bc91d13322d8c50f44a7894e3456490899d16c62882689c0d10f2a1f42253c4a719ed340647582e30fd933de4c2890916c627ba65dc14515692c96482898116c6275a253cd35164a2f0416e850d094e21ec4748cba894f1c7c2538cbb8ec6246a253c63f0c86190428688eb11d22eec43c853f0a82161c2c28035030e051468e84a69627066c3628035074e1d7c26987b30f361f443f48bdb0b0e18840a08b1297b70b742d185a10f5a0dcc17b886901520cb40684b25874a246a589c34f037a0cb4434491b927226d45b18a2c90e3316401a83a70ebe134c589843a8d8b027404c86248bf724944d08b631445058e2fd839f02c61b145078a09121625344c389d5142227b45068a0b0b3e07f428385d10e22285c19786930e4a155c5fe88d311b2234446d840f082210245a08b7117be224428f853f0c3e033406284c710e22d5c14787b10f562c443c9804508760864120487190f2161c68d85848d8b0e7c3628d151a2e0b745ed871110e21c0c3a28a5f123e25844cd89df14a2299c2ec81fd0bba0cbc349872516ae234c468837506e62e54556865908221eb418a821b0f3521c668b887114be29442828baa90e3141c43885d114b6277448d899712ba2c925edca6b14aa174453046c5873e1b1438187050e0e1d145218a61123e25844cd89df13ee29440fe871114ce0cbc349872516ae234c468837506e62e545568bdf144219642a083b9076e104458387ad01f60c5410d84c30f352c1e4ce8011001a003c44946c58e221b145238a79124e278c4b48a6b13f62954530832f05ba14142cf872511a6234446d8b4110f62f7c42ec8910a7e114c30f46c58d8a276c5218a4113e62f6c52646c58d8a) (q (ReplayFast.packedGroup 6 0x24cc4ba83a5064232746c5837506e61b6c3cd8ce30fc606f4313888f18fe208c5698d2484c70b745f388d1155a0e9411e803100660c7211ec32f17ce234c40a8b21047907e6196873f0ec60e9c1d4875f05ba032c3eb8aa5126625d436c8dc1170235d41b981f91a8e357c409850b19f620a4131835d00ae05226bac97512660cb406587d7021e33944478c7f102e35d46cdc1f105e92a9619680cb0fae1cfc6008dcd11b622446bf40c785ba0dd406346e18db61b8463f881715a6351c6bc82f503e217ea370c73f0b9e15fc19680cb0fae01d44998935136225d441685e10bbe2a6c6cd86cd05ba1b4c3688a830dc20dd46e583588dc32a0c4ba832d01961f5c54d8b81111e20b4499857f05ba338c31386e1154a373e6e5835e8dc3200c5c082dd03fa07c41328cfb1aea0d7c43081490fd6000c327407581960cb42ef85e10e7e0b746008dcd11a601d440a86e105e91f5e04e8099012e189c08d87d7111d366e16e828106e607e45658d5f0b2a33ec09e8d9a9b9b032c19682dd18022d4446988db168220545c78b2105ea07c46d28031005e045a6e5c25f0d6d372639f876307520cbc5a88dc317ce234c46d881511222c846954dc7837a1f9427b87ae9b8b027404c89af054f189c5cd8be6847b0cbc39f82a70479370e197872515e235e25a8c32f16a135366718d4c9b830ea41d38a9a9a57188430f81bd095a34aa693c2e31a4d2ac6344821f15621c8a6dfc985001a004400788c89b7b063c0de4d0d8d8a35fc310879b02d634320c0c181027536ee26783f7153906560ca80ad029136e631e867f0cb136de007889696c3003c46b4187830e2d8458f4db5815214442a047ff817a14b2277c7e5153606f42778624803b007c00e87ff022d36be1d383a91b5d36ce28880ad0a8136be39288d3102a351c3d78a9b0bbe36ba6d8c2dd1a8e0bcc3cb80ab0fc205226d7c8eb111e1f946d78a9a96a32d446b64daf899606f43124dad837a30326d1c0c505ed1abe357826495a7142c56947c9958e1f225bfc5ed16fd365e269853e978717b45e18bb89aff177c6bf45fb8f36368c54d416382c617ec6cb4dab8da627f26d4c6d113fd369e3cd8a9b1ade33ec57a851d082210243d680c30e9d365e6cb89ee9b4b1e6c54d8d6f1b4a33ec57a4da5819203046d1c7ad080e1d3a6d0c6430c821d3a6cbc98512122fb26c1c5db1af917ee0b185fb1b06288a6cacc2b095e14826c9c4d50e7e14142f787eb0c8619046c94d83934224945f64d778da229ba6bacd6f180633ee284850b0e9d2a960cc81bb0c3a05242858d5e8fb71cfc5d38b2511d10a9e39288d3102a351c6bc88db1122234459c873f03e21b846ba83a9074e1d7415345fb8bf6058c3ed873f145a1cfc67d47db8fb62a926b5c50514b933ee4da893917d92a964da893917da28b23edc7db154a33ec4f48d7719f133ee55287db065e36545154cf7881e1482552c7db154a35dc6cb8d950e4a234c40a8cf6854f360c0de8cfa847b0b7439288d3102a0bd406580c51a8e35e458f88db1122234459c88d916e220ac3b087630bc2177c11e879b15361f8c3d68d6f037a35aa11ec2a7055a0ac411e835f047e052434e87df1b3f1eac0224d9d812e026c1224d9b84c60d7234ac40f0d2a1474384848c9b330a9c158823e9b2f0b742bf802103fa07c40fc8d950e4a234c46888db1682205459c88911af236646cb8d750dc21d741d483a719f6360c0de80cb1a66132c5dc86df0c3e16a46b187b50f8f21ec29083ef0f8d34ce39288d3168234ca6cbc8f512762fb2370c72511a22ce43b185df0bc21d8446988151af220ac5a081f100420b746cb882b168207e40f881fd00420b742d48d6f1ac61ed454d887b0dc21b9415687c707de0d6417785209b3323ec04a8bec9b2f363c6c985090a3a0fbc43d4d938f2a1e4c3f087dd0292364a6cac93513622fb26c9c2ad06bd36463cd8a9b0f5a35bc20885229aeb1c9446988151af2234459c8b410ebe1d842f085df074e34ce3cd87dd15361eb46b784071b1e1e4a552c7db0afe275c6998d750bc2177c515898b12a22a943ae8d9099e320545ca82dd03fa1a4c6b48cf09b231c9446988151af220ac16e874b0e920dc42ce835b06b220bc6c7c50b018a2bd2203c509080e14726c5c2dd12ea26bc6c58813155a20a418b8d25015a0d6a6c5c2dd1af20bcc0628975135e34946c588209a4b0c5c6578d2501f9362e415835b105e0d626bacd3305ba1d8c1d483a71456262c4a8890f0e4a234c46d8815112235e46a38cfb1b0635d40de4d838fc61f943cd8d6f1aff132c30f4d75921e25444c580cb05ea07c46ba4d3391d62e243928a2a8fb735fc1908d7f1b161f6c69985db1b0534ce3a5837110d234cc40947db8fb60d343a587490b7a0e7414a86cd0da21adc5144d8d967225ba6c5c1fd1b121d2c3a48395067224a45654d8983fa28926c3c6d3144d35d63a5874906e2167406582f310362d244488c030a46188430f8d5d037612a43d64d5b8da229da3edc7db1ab632723edcc9d1afe1f6c2ed85df0bc235d46c1c74b0e920e5419c8acb1af71c5448e4d7591d6205c6bc88e9105607e40f8802105ba15fc6bd83a7131625443ee8a9b0e960dc417980c51aea192c3c94d7b91d6205c6bc88e91056208c16e857f0e960dc4179835b018a032c0a487df0faa) (ReplayFast.packedGroup 6 0x339430f821d1936215a420c685135e25d449988ed187a23ac5dd88e914b614342a0887b01de03cc3248647154a2ae416587ad09ee1c023fec9e914ce145c39f865b12ae1c6c3fe4417865a145c477889111d6214440b804109f213cc6b9861f0f6210042ce88410a62105c05e8c928ffb23ac40b832d1a8e031c4d78975126623bc4488bbb0ffa23a416e8a5b0a1a150443d853f01de03cc1fa8aa500fa0b2c5ed81f1042a08fa552c32d021e26bc4ba893311de2244475881719ca338c2d086250f5a04446cd8ab8932701d44758b89132601de03b807480f315fc28b807511d6208c39f82dd154a27a449989af00f20e941908d31062e29fc5578b838e36296a557c8eb102e0c846a388ef112203ec1a78aae965b14ac2008b2d14f12c8e6498a78964313e462c816f0c492abe2d78d2a869f23bc44888eb102e0b741ba834f18ae0bca03cc075154a145c2bf89e9065a28ac47588171a8e031c08785b70aee23bc44888e9105601e46a389af136224cc39f82dd155e1d441b88b4d06b612846d84079821e26bc499807903722e0c6724aaf935e24cc28b83a719ca16be25985ae954b23ac5c4807713271c843e3c68b13c501de475832f19a101d603a807713c21874538832f132633ac1d2871b0f8e29b24c9ca710b6e29ac417c32f105d25fe0a08586929f12142c549038d3635ca03bc73f00ee259a45fc1ad0b3112ae31284ab0c4120be3a883711605098e0bc80b701c901de03a873f0b9e17541318a67126a26c42db8593074a1d8451586d11506124403b482d8baa299c2ed8a5b139e0c842aa864f10262ab418a871b043e29fa414c70105120b32131c26306621c9446985d500ea1cfc1d28761105233ac36986e0905320ac2e7873f05ba16dc2ca813d04791f1e344821f0e462abc67446e18e36298a327c5b7054f14b405e8c2d05e5098e03a82a70b3a176c2ef85e10baa1cfc16e826319d625844cd89df138a15541978be70a5a234c46883a5193a02f440a8aad1a4a0c5c18a82f5195e000400180af043e07f454d887b0da2193a131c59d0b9e098a1a7c2dd10590a9e2ed85df0bc2175439f82dd054e0d3c4b08aa513bd0d3e2e785b704c7165409e8262854f027404c82a712fd098e39f8cef0e4a234c4158c2d078108f6616835a80ef2d343a840758e7e01d45388967148a278439f8077129e297a03bc9e1065e29144cf89650e7e15fc6e18be700ee234c2ce881510560e943b08b1d03f330b40f1c2dd05e60d6c1ac80c5033220ba03bc57f13c20cbc522899f1246259439f82dd1b862d445f38d8f11a620ac1d28761163a1b3436886db14de01dc0cc8dce80ef20ac5a085fb15361ecc5c08885029217c41af850503c621ea03ac73f05ba098c03a87630ebe0ea41d3807712fe25144ef89e913b6141c2cf8c310db2370442c86e106622c8a03bc73f0ec60e9c1d4875f047a0cb403b8917132625645268a4318022d4446988db102a224436c80c71b821ebc67185a10c3d01de39f8763069e07e453385ab0b5201da11ec73f0ec61d7c11e8917132625645268a43065e1a6436c87231b82234c46d8815112235b43e385a318711f1e4ac8993122e1cfc3b183a707521d7c36c87b30fd20b744148d0d06ea0bca11ec73f0ec608f42cf85ab0b52247c4b0899b14ce0cbc5f38b891b5d08f639f8763074e0ea43af82dd047a299c4ba89af18621b646e088590dc3141c685888f111a31fc3f688790a3a16141f784a5090908f65f38dc911b6224436240758baa17842ef891f12c2266c4ef8a4314ce01d45a88be71b8608f446d83a71b8222443d98d6f0fd23532131c6e104c6187236fc6cd1b9501de065832d0e7e1d8c1d383a90ebe0b746008b5111a6236c5a0881511222c8417a86c503fa07c46e687b500ee2ee436f8d630f8d20b61ba88be905306f467186248c3b1cfc4b342638b3a0b742e7826313d2276c2ca813d128a240c4bf85df0bc21cfc1d28761055a33cc41642ad86be0d6c14282ad1ade2a6a131c5df0b9e167439f82dd04c60cb430e8917132625645268b5117ce234c2ca8815105604f406388290ec20d7c36686d104be1adc52548299b8212cc3d7461d865a18740658829012e26bc08d8b9117cd20a619685df0bc2173c2ce857f0e7e0b7403a893312ea165409e83a50ec21b6c54d8d6f06e62ef46a342638bbe17842e7859d0e7e0b74131899312b229341978b5117ce234c468859510562ab409e83a5193a33a4657835f0da2085c54d880304c9098e2ed857f04c626bc4cb832f17ce0e944688aad19d2087c38d89a684c7176c2ef85e10e7e098c4998975074a0c8464e8d8b06e635bc68f46e18e7e259c16e85e10bbe176c370897f120625144f489db19de1c941d28c9d1b1e234c4688b41102a2ab46928ce9195e032c6018a9b05ea075467d46e18bbe17842bf873f05ba20a419686e1132625645268c0116a20e9464e88d311a220544158aad018e0c5c6748caf01da085c54d8b8110061b440a487d784ca0d7a370c32d0bbe17842bf82dd01961f5c03a893312ea0e943708c9c80eb177c2f08dcd074e01d2414c5db0bbe178439f82dd1052264c4ac8a4d154b0cbc1d28c9d0e4a234c4688815155a349418b8ce9195e000400180a9015e087c54d82f510f61b440fe864e905337142ed85df0bc215fc39f82dd04c6))))) (q (q (q (ReplayFast.packedGroup 6 0x20544158b39074a2c743b089bd0da6289c0df8cd083f31ecc54d88850be2141c3d7840b0b4a14720dfc95113160b7439f85e5144216cc0df8a1d1af207e20dfc5670c9d04664c98a2b0e7e0b7430c8699128e234c46c88d111b620544298b39171e351c58f80c7037e1d84369898b12a2286c513811919a106fe34c873f1316254450d8041037e338a265c9930e7e0d3451589471b1a23420dfc4cb09a2116a08cc0c70082351c39f85ef0bda338c3b086db0f662a6c3f488b3037e13d429e811899c7346c27a84b11ae5326e0b18c9b0f0a264c3ebc7d7103a23746714993865e28aa3ebc3a50e7e1f5c4c986d3144e334638d8a1e8faf0e9439f87d713271d844758b8919c51f5e2f285ed0bde264c1d284510e7e0b7436886db14421f5c6688ce3928e28aa668c2dd163e234c46c88d1168220ac5b88a2b0d32262c4a88a1d05df1f746cf82ee93270cb41d28cd113261c8c5154993865a1cfc16e88d311a2205459c8b1f163a1d8436d89930bd6262c4a88a2515361b1c4594993865a0b7451087d71325334634c8a2a8faf158c32742ef9536200c5c08d6d065e0b742828d7903c61fac3d78d9505ba0bbc0628241029207843eb4c9b8e7e0e943b188eb17121e145f38a2a992710cc5a8c6630e1214fa0b1c11502c62d443c189ee855b1b1c3d740a985c60c5c692850b015202b41568af498af0e9459e42198c9208643324bf98a562f6e1fd8b91896e10825a8c1151402274c4fd86930e4204544fc8a0311a22ce45a885db13ea1c6c6b289fc96a3187450146ff8b2a098c29842a7967e27da08ac07502c60454122c783145908561538456822b01d44f589b312f224dc53982dd150e0cbc08a8a4f17ce234c46c88d111b62d446e18b95102a2dc44488a7b17ee07f45818cf105ea0d4c38180cb018a123432c84b10812146c3d887970f561e4c3f480450f82091410a86ff1a9a20be30f81930c4d0b2e21587da822b01d44f58a87065e26cc4bc8a7305ba1a6439188d311b2236c61e8b711122045453d81fd160620bc1ba859d0b6e33ac5348bdb0ba6175c51f84f90c4e2fe464282cb1b321c0208ac075150e27ac19786990e46234c40a851712f224dc53982dd022a274453d81fd16060bd41ba8bd71a6a29a4417859d18ca28fc2b58b910c52051432086431a2530e607c8792822b01d44f58a87065e1a6439188d3102a35b446d889111b22dc44bc893714e60b740638a7b03fa0bd4417859d0c42187c0dc81150d360b2c1224c2d8d7e2a1260ac5510a552fe603a8a8713d60cbc34c872311b2214c5b888d3102a26cc4bc893714e60b7453d81fd17ae33ac53485d317b628fc27c8c151ae60b2c20688b315352f6e2a8871b0c5218f45404bd78b6e20ba5dec5550a59090e1528242972320540fe82f5017a2e0c68b8a68970716dc2964b2387462a6a03ac18d02c62c8c03a4b25902e0bca591c7831445213625b8598905b0cb45fc47db8a1e14fa34dc09d19c50a9e5ef884c831b01d40b1818d0f06275a0c6c07502c60a9c0c6434f8a0a14fa0c6c783105a2c9450e8b23074a0c844a8898b121e23bc44888ed187a23a441588eb102e1cfc16e8d471af21b2c1a78a1b09f21a6c62c86250e0216746b782cb09de1d440c6837106b50d3e47588171af2351c4a8898b121e1cfc16e84511a62289c38d8a1f0a0a1f6c1a74b2d99f621ea1fac3f508752c9630e8b238bb62abe38a8a1e905b0b74196882d11d6205c4c9ca1d0196362417a482d8e7e0e945d387610da61c4c38a8a56854f0a9c41649038c4a03ac5eb48bf8baa1872459c32d018e351c3d7482d80ea058c3c1873f1442175469885fa8b5f18f43f644d989b213fa153c3a500ea1cfc16e81630f0616dc416876111d623bc40b8891054e262c487857f0a2e0b7419680c71a8e22cc2a98569143e286c2ed85af18b122ce196864e854f26f42b68321054d20b60b180750f061b2e36985fb8e26289a03bc8bf0b2501d603a88eb171201dc4f08be714e101de03a8cf513d20c8403b40798b560334615407780ea01dc67a89e9149a23ac03c89af12ea24cc2ef85e1102e35e46a3882318fe0b741d28315042e086c54d8d6f15a617ea03cc9e90e7e1b2c4f48a4d05ba01e452689e911d6205c6bc8d47135e24cc477889110460b744168a3d18b213e46b786250fca06f41d48841831e0c5a416c65b0e7e23ac40b8d791a8e26bc4ba893311d20b74228871b14b61414592834f91d62eec47485050a7e217443d8d6f07ea1f944238841087501e6475881701962c8a03bc07511d6214440b82dd00f2173c2ea85db00ee27a45338a5b074a16dc4168595021e0cb4131864f0a6215442008a3d09f2240a03bc07511d62e2460080790bb6175440b82dd00ee33bc4db89df13ba1554327407980ea1cfc03c899313d20d3c365cd3114fd105e45986ca869f105c4f48b83069e299a4bfc5a312fd2a96541863f14f10d3e39f88e905ba143443d865b135e24cc4758bbb0a7e0fd4190834e90af1afc541434f91d62eec286853f0a8223bc44888171a8e0d3c3fe85a10f5e1f944238841087613e46de8624908323bc44888eb177601ec6d647fd8c42187c0c78dc6882f299c4f487fd14fe0b7439f88eb102e0cb40638d470da62104342810f135e24cc477889111d221e43c6889d082e28f42a88b2d0b3a) (ReplayFast.packedGroup 6 0x37661da8dd787060d9a6eac0270052374e1c983028c230c7c192861112113746449850d1239351604986ef12633514498466186fa0d9a1d4c73f075219826e7c00b0012001c2ce85b31126141c28f4bb18db22ec26e6c7850e95372e65f87009b930d044824dc7804e00940e58571026537163c28b7c9b8700642a888ca9b8305d40b88c2a9b7b141c5fe46398bda18e2462c8c5126136c63c2874c9b5f1a2c4944d9f982e2bd26cec73d12dd36561d58caf0ec1364e13a86b69b1b14342828d8b9126239c6c4c5b70a6135d633d89288ca32d0443d86510a3935b617a86570a45358e0dd86269abf06cc0d6836a8fe303ac0db8130840335743f882009a9b19043218ab88d9f10cc3674c338a0a032c6198c2e9a8f04ec09b81a303a11156282845497472e8c62c4d458d7e24a226cc47b09b211fa6a1c87b10de30ba698cad303fe07dc695c0cd1a3f10442048ab49a2f13842cc4d138b9a1d22686c00b0012001c07a8317104a20246178d7d0a1a239c60788929873087c3238c390631342e19f8d0381c20bfa646c543191a199a67bc435086e2a7267ac399073601b2249c74b0e920e641cd849299e70e2c6a24abb8a0e34e2398ca7b063e1c4c38a8a5d0e62100467a8aba99cb0fe42274ad58bb2337a55dca810c7a0b6c4d9897913d6087c0fe867f1b7222644518afb155a1e8c4b18665063209042198437195e03ec07a8aba8e63350c398482195aa2082398c73113a2339438a8a5d01ea0b6c3898a81063e33cc4098aad0632087c4f58cf5868628b2679c2db063e0bd45168a7b068607f44f54cf186d20a541b74ce5817a032c2978a4e99c706843194aa195421d145074bf59542283a5f8c9a1001e00344704ab383ee2aca5ebc64305be21ea5c2c0350f5e2bc25a1c2f31686147a581c3371799041e0d4810695e3134455fc19f1535276618b82af0631264e05f82e105e525563228abe92431a4c391489f883e3052438c00f002200e240dc1cb027520661978b028fff100429547c38a0e161a3ddc1fd0ffe0bd2347c0cb1802193e57882f28507075c14182648c731b6421787ba855b1a5c39041878a0a15046238724808b058c022818705590bbe5a487ee855b275c3c082ac830f01140b182ef030e1e046688aaf0bca28822f8c46107f21082253c4f515350cb62d8852c830f1e1c2e78619030e15641968bf1123a2fd219cc6bf14b10cb60c3856f0aca15cc3c385cf0bca18e419c832d120217c219cc339094e206c5a4864f12022fd2327cbf51232245428280cb19ed17c65f689c4830f0c843c3871f030e1e1c0e98d7b17e914f63e185f0830f074c16e85e5074a061c29e88eb102e129e19c84a703fa0dc4434453d874a17942f685ef0e7e0b744ce833903fa1a3c253837110d220644098b71155a36744c98317153614e407c84f59b421faa253cbf50e9a16cc490433992522fd2177c04502c60bbc3c0873f069a28940fe896f11d60c8468142ef808a058c17789d905de1e1c16e861d11d6205c253833917e9129e40b82dd122a24a40fe84a70ae615944808919065a317a253c1fd11f623d400d8817113a1f5c363848d064213d219cc33903a615cc2b2897d132a2e1441642ef8f0e15bc38981d317ea1cfc698892c837f1d7c61886d314f9011602289d7008a06fc0b142ad920a26045fa41f98d7e279a0dfc905130223f208cc0bd0a4101160b18045023201140df8163094e14f4177832f0d32251c46c8b71113e234459c88d30e7e193c4388c9d065e251c46988150c9e1a6446c8b711326227c4688b39133a35b416e8b1f16822e5430c84d512aa17ac0fc82ac932700bc019896903fa0902156c32f0d32251c46c8b71113e234c40a8d6d05ba2c7c523895916062a6c1ba82ac92ab193c197895519a2264c530495599a2290a438c2dd102a2c7c5ca8955146e28bc0fe86c705ea146427a887a8c9f0cbc2e0864f10e12e1e04e809b0e0107e66bc81f8933b1cfc1d388858db61d82177c2ef065e1a644a388d916e2227c2f288d3102a0b7458f88d1167220ac39f88f5125224840fe8b0317ae0bd41ba8919074a03146c9876085df173c2f2863905de2d8c442489f9b3a07f44d148858b9e179431c832f128e234c5a08b95110a227c4c9c1fd16062e1c34a489f97da2982177c5e5065e251c469881505ba25544c78a33146e303c0fe8a2f05ea032c1774639814202944ce85b30c6d074e0e986388faf009c01589190b8214ca0e9c0a1014a074c31d44f58c82190c27a44cb8b8214b2022c163008a264c3eb84ca808b06fc0b18045126a26c45fa4045865e251c46988151ada0b7458f88d916e22e5434c84510e7e058c44f8d7919c607f43638d9d05ea1ebc06585190f5221ec02286410c86090401984f499c724a44d28bf499a316cc3a446398142029431c41c98392001c49085b30b4a16540e1815c913f0cbc668889f160533464388a46993700d4018854285df0cbc4a388d116721cfc1d282ef0da21d82177c5e50bda17bc197894711a6205416e8b1f11a22ce446c8b7110562d0434c873f074a1d8436d82ee95771e6c459c7a7008922165f68a428c9f2e1458145a58b6617cc31a44a782c6129c29ec9b1126a23f227ac2dd1a8e35e417a8abb0f59129e39f84a6837f058c64d87850233264c265811914561cfc4a388d311a2)) (q (ReplayFast.packedGroup 6 0xe7c109836906ce094c0d482b7021a057c13d80930c02125c2c9859d038606dc091862709da13e4465844308ed070e01380250a9204ea0c6c0a90706009c01280070f0a072c0f883e30262156c1d9810c8153042448681c30392240449c800b0012001c46b8dd511920c940c680a9124a2d640e587850012001c0058dd511920c9439f83a505c623ec47a8027004a006c18b831501d604c46e38133068224542ad8897123a2fbc10b821b0a0a03ec07c872711a22ce45ef81db0ece14fc269842b1539076e0058009000e1794668889281531cfc1d288fb11ea006c39288d311a220ac59c8aad174e0ea43b08b1d01510636004800700163754464832512721cfc1d282e3004e009447381db124a06341a08b59062e03ac09b85550e4a2c4c48e41db800e002c00488e70ace1f5a0e4c00b0012001c46b81db11ce072449285c10aed076e6ea800b0012001c46b88c9127224a4065832b0e7e0e9417188fb11ea006c60088d311a2205459c8aad05ea259c3b08b1d062e0c540ea819d195e03b454d8da11659072649c873f0056009c0058009000e37544648c0111a22ce44b385d5075d070e00380090016243408489390f06375446481c3124a15cc0e48323062600640ed88e70aa623920edc3230baa1cfc1d282e311f623d400d859f0a0e300c5a2886116722ab441d87eb0ece0c5c2c281db195e03c40768dba8393042449c81c30ae615fc3c1806100ca24040e4856d1a2515ce003800900161e0c0848939038624944498c0f1232243439f83a505c635ec2828ba70e2623ac49485af1185156631e8616862724341d282e30bb634320e4c027004a001c1a28715027604dc0e0810c83870024003800b1baa23243c1890d0e7e0e9417181c3062607242fe85590ae617fc48e88c7112603d40658b7d062e0dc441045fd8012001c0058dd511920c4c0e187830bfa231c065860b0fde1fac5a4881305e60dc46e7874c8c1724a431e8713125917fe48683a505c6002c00480070ab215cc48e88c70bca34322fec34503e1072618987830016002400385050a0e006444985590be60722189c00b0012001c47385650fad07c601380251035070e0138025063e0c8c1928901126a15cc40d41098212184438889348213001c00580090e22235c00480070016070c38c891d0b9e042446381f11012236c3bf872683e303d40158027001600240038c2f1afa17fa084c009000e002c6ea88c905b6070c2e781090eaa00ac01387bf0e2e1c643bf88c312e624744ad872711a6234440a8bdf0bfa07c4049829f1b1a0c4a2ffc50d1b150ebe6c4889286272f7c16d88fb11ea006c2a0853f01f603e4189843719ee1ecc324883710f60ebc1ab87c103ee24a20f8c009000e002c6ea88c905b61df42e788fb11ea01840138025003601940c581c10bfe182430581330262150429f8bff068203e446588970ad617343a6837107060bc448681f10d5917f63be85cf00c200ac012800b0012019400384db0c0e17f4449850d17fe232c23b856b0b9a1d341c1890d12ee1d1446247bf8012001c0058dd511920b6c2e788fb11ea009400580090036001c01487170e321dfc461891d0e4e23445568bdf062a0c5c1098225043e088c07d80f919ee241429f834104a6182c28782d30126130c54f41c38212009c012800b0012001c01481c311920b6c3be8777073e0edc1dc87110e32235c38b891d021a18443bf88c3046e1c9c4688aad062a0c5c10f80f5120a24041a08253079e04c21e4c0fb0a81070e013802906020c0c0e183c90eed0426084890900160024003871111ae1c6448e80270016002400380290e2e1844180830311860cd419b837d112e231c4868725043e03d417188d1155a0c620e1c02700520c041ea83028213002c004800702121c6400c41098016002400389311a8a1c4446b81091b5e070a3bfc00b0012001c38b8d751185070e004800b000e1c4446b832505b60ee40c586cd11f623d4030801b00ca1c9c46988d911a22d045638aad17be070c48c877d0e9216742e68bfd15a6182448081c10e2e230c626877f1ba206d23bfcc4d0382062c47d88f5004e009400580090036001c0d48159026224341a08897043e19a467486ad874233da0e1c71103161b3447281c30e2e24b20e1c00b0012001c46b83250e4e23445ef88d9158e249447d801b189a070c480856b122a324c21985d90a86198c334864715dd070e46d8b8f11a22f7c55680090016001c46b8535124a0c9416d88fb11ea006c08780f5185e15ec4ec83190a861764228821f19ee1e6c05f87a7008e045a084c9311a8a002c00480070e22235c19283b90d9a1dfc2ff8717118635d439388d117be042447388e50ace158c46386ad12290426192872711b22b1c62688d117be2ab446d81c30a6a0b6c0c588fb11ea002c004801b000e376c6e488c7021203d406581b513b2150c09e87bf19ed372601380250ae2245421985430cd203ac10f8dc90261376e192872711a22f7c55688d316820b6c47d88f5004e009400d86350b3a2ff456989010266374607589d919ee150a6a2c6cd1262062c38488fb0016002400d80070e221c5c38c88d71186247430885110a1e1c9446c8ac7125219ec3318665086e2a7a305c00b0012001c304860b1ba12de63f588d0926335143788930928f087c1948b79128d) (ReplayFast.packedGroup 6 0x1b640708a9b1b7e17f43a748a5817a020c0408085114a14844ca80e11b7e07f44ad48a59276025447c87050e12143c3af86590db61b640f98a9c8fff0f9c15889a50a6a029404f805f08fa11fc21483f9084a076439288d311a220545ef853f0a8a1c3407587ff19be25f23ffc0a1013e020c0408085026604e405e80e11b7e0bd40fe88a513010ac605280a10b9e176c31989a083b3028404f808103a70c7c195897d01e704e409d80b5021903be1f380f31342176c4d280f3134230844688bdf11b22b1c4698815168214d43aa80850102185433d863d0142027c04a808311f203bc4be8ab50a5a02f40708dbf03b203ac09c831f0bfa074c21a843715de24d20ecc67b0da632a20e9cbdf167224ec04a88f90a7e151433389250e0a144428782b10dc62e9c3c9819b0fb903ce31881d281df269461088d117be234c5a087550a6a020404289a10c2a2ad429687ff021e30844698b950cf618f40418081010a19640778b0700ba017c3a8859515120e2413140ef984223445ef8b3911a619ec31e893b012a23e439e850d0856140c57c887b0a7e0acc07980ef03b233da55ac083010202144ca85050a7e320420088df0a3a167c2c98b069567038429649738456095a4adc6590e160bd249cc47d19ca11fa436c86d089d24d633d872311b22b1c5d4493187120d9a29dc70d0a7524b654b8b90870f0e141c3806c916f1e6445b49298bb61d7c29f84d308750a961528884924b2bec5ef8b5080970cf419f804a923b21d447749198a2634520bbc17702bd0ba643c873d0b0a1f0c3b184cf032e02ac0b282b30f661f7454d87e10f2636840a382e910f524563a485c712230e2c3a541698b1616140cb81691a0d243668b8594921325f40078011001a231a2acc2db0ab113de27b85a90c211f6e3a2887a89270fac3ed4007800e124a482c00719e524060038cf490e3001c43848fd800e2d8a01dc007007502260038088810f001c0434039800e00e2045c007011500f6003803c91f7001c61f45c7800e171a47ac00717d923960038b4c918b001c565406d800e01b20fac1f50f5d225e6988c2a906f1cf42f2875e904315ac09947d782f605723e0c68b11691efe0038afd0efa233c3c188d701121f0444a87bf1036208446686d10fad149e0c285cd0a52149c23b4821919e235c35b86cd0faf1f5c64e481b852609e23dfc3930f7e0bf23e0c7bf15fa1df4467878311ae1e144708393179a0bfc3e087d791d62e2468288b48f83001c05e8087110e1d440c287d7073e206c5d3876100321b4c3e0481b800e167444387050e7a224c56585b70416239c44b832915e91f5e0038b7b06ce057c1498aca8f7f2bf43c288e10efa233c3c188d707260c7c19a8337079a225c34c872911a22ce43eb88950ea2001c5bd8087110e1efc0be815f06ce2b2c14983028faf1cfc1d288a1167a00643e0c71b11851efe0038087030a039c2db889302be1cf42ea8b7b12ce22523bfc40f0aad1ab619282db18961c8a264c4c9157d19be00388fc8cab0d7c0eec1dd044d18462ed861e8c1710442048ab280170abc00541fb8c7a07ec2ff860a8a87150c26885408c17352c54d823f05121eba2ffc21d1b3219920fdc1fb03e62ad22fec1f705be0bd22d7c84f0a41161e3768d928aef179461845738866156e28685d10a7d154e66384768a07143428145498dba313a202c4050c821962281c5e50a8110ae39e85e50ec50ebe28685d10a810dbe2c9831389d21ad20c9c19103261d8a15bc1df03aa0bc215ac2e70a1621ea10dc3890605001e003891083e313e438041db818a02ca0ebc7790e9507262aa852e8387134433141a384ea0eec1b7419d8f023342084c0fb062d03c62f6842f0a7d02a63bd8cd080531b44627402783460432012c4090f25006e3b18b1d0a79002e3a78af080131e043a440078152001c40f8934800f02a40138029000e24241be8302800f02a40058009000e009444b8929069a07f4349832505b61c8c469881505ea0bc40b888fb00360a3c1bd88350d8e1ed2049c3ad062e06743b14065875a03c418b402b988e150a012c2390152042449c800b0012001c012802b118d01863f7870f10f62d2440e88d30a420bd432a87268057001c004800b07060c941a6802b004e36bc39188d311a2236c43c8b3911220184492806511ce024c0e18893031a167429841c38056009c6c4418d8baa1cf43b181238b0e0e7c09e8368812700ac013800b0012001c2bb852f0b3a16dc44985d50a1a31646e14065864a36bc39188db11222e3c46988151682234416d88fb0036032c34782f50516019404985ab0b52018a049cb390e0a22f41458d7f01261e9c418812303760dea091c627023613e40234093955a23ec47a801b1aba1e6c0ea81d7075632fc65782b480c31e140304065819623ec00d8bfd0a4205d4257806386f61e5c4194061801600240038b7d0e9a224c2ce85c11b7a2462012c325004a36bc3914025868206340548383064a0b6c013802511a2236c5568891024604c40db81c100c20f743a540618012001c49280a90706018c030802500ca00a4129825d04260c541cf836906ce057c15d827b012608dc24b86a10dd619bc48a8503176613aa091c8db112223445568341031a24940548383064a0b6c0318061005600940058009000e00a407583170632))) (q (q (ReplayFast.packedGroup 6 0x1eee381875e8d331a6432289468f3b0b8c18c46e7968230da32ac0bf05e9016e02d89a48c63176c61840e580260392277c0cb06460bca1f6c5df17710f9e070833b06010ac619a82fc850707a4106405b80b626d463e82b0822b2c2c23b40ef8ad614b204fc0bd0609025619d856b01c2333a042c79b086e2b52041c2db0631020643c858480bf22dc373405b80b6203c49a405b931a02140418081184636fc318875500b6045402f898880bb0e0c3a8405b901e26c404f873f00ba234c04280830102308c6df82dd07ce18f443d86311342234459c80ef00b625f440a8331018e0ea4556882b127602541d28967193a0c5c67485d5195e1b746038a9b07da2e044018abf032a0a0c1af43e78c62268440789b100ba234459c809f01de016c4be88d3102a02140418081184636fc19880c707520b7439f8239155a20ac49d8095074a259c64e831719d217546578a9b0fba2e043fb81950ca903be39f86311342177c4b3409f813e2622051c5df16c9027e4c6805f87062fba02dc98d00b626041a0809e80b702140418081184636fc40789b100b61cfc192870300be0b6c4ca805d11a6205404a88f903fa0bc417a8abf051e0334050c4b100c5016e4c68085010602046118dbf00be016c16d8995021e017446d889111a22ab459c88d3102a2e5440789b10c62268449d809511f20c9445e809f068226040fe82f5019a031428c887b1b421f4c3f280fd037a27645cf8a9a813f203c4d88085010602046118dbf064a263416d805d11a22ab446988150146028404f84ef03de07f44c0825304260c5418c839f01d60f7c655813080b7265402e88d117be2ce431889a10bb635f402d8ba7062203ba02dc9950c6226842ed805d11a22f7c6be80eb0eaa021404085350c2a308c4c680a1013e016c39f873b0f3a26244d6801304ee0f9c1c180e906ce04c41e6875281df141431889a10bb6017446888d301de21ea3cec0830102021439f873d0e76262458389ad07ce16542c9815b0932221a02fc085010602046118dbf101e26c4192805f00ba234455688d3102a02140418081184636fc40789b1131a028c050809f05b613bc0f781fd1302094c109831506320e7c07583df02620dc44c244ef85b6028c050809f0d5a0bd41b880bd07be31ec098405f8c62268402f85551332176c40789b100ba23445ef856b13220b2c28b810f11b6224455688d3102a02140418081184636fc4c6893b012a23e41a0898103fa0b6c35682f502e236d406887cb0f9a2ae410b831507560eb4277405f80ba234455688d3102a02140418081184636fc40789b1131a017c4cc879d18da0b6c5bf83410f7626025bfc0a30142027c09c813b01d62614637831680bb02140418081184636fc40789b1180225f43908c23101e26c44c6805d0cee1a4c4c0834116fe309a611c98d07262fbe1f3875097db0b6c66a4bbf802a03925d9c8a90ec92e46208855696ff2dfc1074b8d8c7a19925bfc0a3013e09740f3825a96fb097412d81e7041d11361fe844c930b02f417980e113092d8e3b18b51833615025a6c5050aad2d2609d8139016a03a25a2c4d51b2d2c565ef8b3916fd18c63188b14965b12642c940ef8a0a2f7c2a08b3912760254381875f0ec61b6c36c819b01dd2c56643874896272ce455687630e0e2b8a579c3310d1e032c5df4af18372188256dc3930ea11d363bd874c95971c8c46988150ea20dc46204abf8e422bcc32c4ab584322ae2544c15b06d9213e4278720935308dc12949358d1626c2452c5051921203e6308d8489eb056c2cc444b8f1a316a158c3e70e9108c62868d2f0855076616f8d9a83a70eac36d876482172f7c59c80f10db20296382875e80bf017c33b810b01d602944c880a1013e020c0408085134a0f9c158872111a623445a08815167207644ca880f0ec6074c386830b01ea25f44c6813902660cdc1a080bd18f236fa0e9c05f0cee269439088d116720f9c15880a511a626440858b4117be07644ca880f0ec61d7c159819b1276025407880ef953624ec47c80f9062213d202fc0a5132203bc4d4810b01d6074c39288d11672234c5a08535010a26941f382b103b22654407875f0d9a017c5c6844a80bf03ac050809f0106017c33a852b084203d400b897d131a08c41a08138901f020c040808500be1cf439f873b160e26244d6852b08420fec2cc86bb0fff0d8c3a841d981d6028404f8505081e148405e81331845074e050809f1629042e08589950a6a028404f808103b2074c39241d98a0a23445ef854107ce0ac2085c0a51322042c3ff80ef135214d415888a50a821514382893511a2315459c8aad0ec6076440782130a7524d629a81d90e49229605289911012236c156410b8b3a042c2d889a10bb631923ffc677014a017c1f382b10e42315446886cd17be35f44ca86d1135a14ac54b8420814b03bc4d4893b014a027c47c8451134a0f9c15887ff0cee1a84390898111a623445ca8bdf114a15142a08c5508521c24288850f0db211dc21d8401108e19640f9874e914b03bc4d487ff0cee1c844688bdf1672234c40a8b41172a1a844c080a1013e03ac452831f06662b6a452c0eb13521a844c0867707ce0ac44d2893b014a028404f80950106020447c808501ea25f409980bd01f603e44528401092611dc214853f0e0a14143af89950db6) (ReplayFast.packedGroup 6 0x38121dfcdd512a6386c1628e3d125a1244235852d1c4216547068e03077d2c9659288ea9c8f390c39188d311a2205459c87630e0e1cfc722c2f313d9390e50c8a8114062a5416e864e9c831c8c705c32b1391254e46f8e0b1c7a0dbc46f89530b3138fe0358c6c9c7b0b1435a4e1f95d2387c2c94e3b801a138427a4e39950e38c43914da99b52280a71bc6d3142523fe50b8a8712fe280200ec01d11fd1b3e46c8ac70d9d38d67008a0b185e26ea367ca29143e286c3678a269bc3058c50c4dd59baa378270fc49d07f6022a6f0cde11c361d446e387491c420f2c5c1846b17b6387c2c94e33936a27b2718c325140538be19d82fe9c4b087c4aa4de19bc23892716ca8d145538563a1839f0cee3852715c1631c532854713c6bf1421254e008800d12a61092712ce2511ea0f2c3a84e2591be164c70683be8faf1f5c3a8417b82f626c23a1c7430e7e1cec50a474394321d0c5424e159c2a35ea711c17b0ea1388605b8e069c3f1dcc1df4e1d88d212ec2134dd59baa371a70dc1b30356165270cc27103d9385e69487229c2b1d8c4758b890e42384e42b8a789c231d8c3b086d31be1383e50b8a090d1e26ea4cac2c5132938363b987489c1706cc0d585969c1302441e34e0782f20572702c46b0a5916be2d7872082ff04dc09c817f01d1380e47287509c03282c2828a089bff07f44f34dfd99de1c8a6fdc3371a0537e653b86dd14e937de55f8a7a9a270cf46894df5867a0bf2143c2db050d37ce10f8c7c9bc7378c52a4df194da176c52b4de191be37826f7c6bf14f91e7e3cf8a770c8a29d211ac23503d937b652d85db14e137ae16a829c9bd32edc3b14de78bea37963a8874907061e226f1c5db14d537866ea85989bbf0bf4181833b01cd377664f8a469bb7273435f89c89bab0d843a84c23984627fa6e8c3b5101d373e54f83149b9301b4614c4910d6921561c38c28817306a405c810c88af10cc282845710aa1fba599c67b16662e32591c3a116452e5e1988b969aff003c6bf4dc7921a12742cc4b47840e2d1a599cb330e4d370e25f83909b7b15545594dbb8aaa366c070852d097e23ec4808db784160c126d7c7a90085366e07081c89977050465d4d9991be11e2315c62d0c5614aa19cc33914a9365e5308d938d7e29926c6c8b50d7e23326c5c66f1459361647287529aff003400888ce9af72a1435f8a7a960b003401e433380220034007801880830ccc0208b04974b159c2e1852c8c472e943114c499892317c4be85ab0b5207fc0314d758cf63566192872680571414015872087230e441c7806c9a97141c2cf8af49a8b037c0364d318b2a164c0a9849100d933261c58cc88e9b17043a64d29865626f268bc7430e82283268ac74b0e9217244804d13840e0bf258dc781163534363c188fc84e709cc0074d078efa23f267bc32513e9228e32288a287030db40d5815e86ff0e041bf806c99eb1d44679c38d19cb0e2c0364cd58e960e2c47d4ccb91d220ac1e04cc7871609ac1b34cbf81ae03ba655ccab13c61a2453a4cab8cf61a4c4f2405b94e2167c533404b80b6012a48ac05b1229001e02d8006920b016c482490180b6240247ec05b11f9003e02d800e801b016c006401180b6004247dc05b11f5171e02d85c691eb016c47a466f80b619ba472c05b11c9231602d88c4809b016c026406d80b601b2649c50519232de43924c878a12142c54f4c858efa2daa5cec1ff051e0bc25b0c05b0b7216d403648a396f22a5244cc29b041d1e8e02d801116c10e1e02d83868bff016c0088db689a706cc66542878642087c33f863d03fa196444c88a315f62ab43d1881d171a199c18a83190bfe08fc17882f509a6066c14381710f362e72640c01500261094035820e8b87016c2df85c300d931f63b28c7b91522e325d9c6d317662ea263cc5b50b3131be533873d150d31b635d86b5057e09e2630c05b001e003400888949897016c2dd89010e95311e02d878311e931061a1871313fa1c544fa8c4113e21a8c3c1873898831c4450184330da61a0c620866300b61c4450180a50cde27e2052cac711da22b440486d30bb602945ff4c418c7a27ea09fc4df07fa126a061c017092a09ea059c7af0e9e030c09f80b2987f19ec619c6d315f126c60d489b09853054c1b64c2784de1ada612c50710f5308e35f89fa980f01242bc4bef8d7e27fa5cfc0f513710c761d282e306392dfe07f8086968f08ac12c4b0b90f623a43b34ad585c627b24daca1103fa27524d8c0b902b926b6346840f185121c602d800d10e1269608080e90275268626b84b509fd266628286170e1e10dc21a88271669265615e86b6842b141433c8433081e13e410a8bfe9323113c4c6c47b08fa12ec2124989809209724c2c2c30077016c01d44538e12114a022c23900891a3e198868e92ff1d544bf407585d601d24bec2db12f91bd602d817900d91bce37980910de91ff636287fc808b1d54022460b8042182a4a3c689128d260601a8cf692ff0bac02240758eaa01d24bec323186525de04c8c8492cf24ac6ac493b8e8a25fa1fbc3f71a5124d6274897691f3191461246cf8d061b3a264c09d09910f0639f83c0916f153c26547318e221cc2226c4df0899206e0f4881a820f02e4083488780b6003c00680111185203e02d800f001a004447147cb80b62d1a01dc00f0075)) (q (ReplayFast.packedGroup 6 0x296a663c72311a62d046ee8af31bb532c66638cb09b1b09f470f84c509ea3632658c5930b2a12dc0a9806c97e71cec645422f955601b2108c21104fa05f4336875119921ad41c684b700d9084613e817d0422371c0ac815b0e2e36345f986a11caa379411585f5001e08bc13882490cda0b1a5f9cdc702a61aa420f8cc700d9084613e83bf084a108c46f806b0d4213d403b859304221c5c6c68de7045f3864117800e848f091c16343bf84fa05f45f98e8f097e14a45b0838719620efa74ac37d1bf53a4e5128e918d7e28a25f9cbf31d1d04b6181812d05f93a3e400827c9c3338640074e8d8d6a0afc37b4e8b929a261c50889d5050e284a13ec3bb04fa1cae395874892bf02444af4e899cbe14b2743c8eb1046349a742cc5b13a53a0e0478e2098e30afc1b78c7090cb14144324e8186060bf419f80e69cff35945244b4d943a2d3450f4e7d9cea1c8273dc73f1cf3361c3af4e7781ea349a595c721165635ca73ac8d1167239b664e8a0485630e441584e65976e398630e8c311429397650a897f13fd396615d829c9c9f37b45434e4791a2391659c8bdf0c3a38d26b5cd6b149d38de736875e86df125c1b74ce384d20b4414e4313892e0c4a665ca0f0bb6282a630c61b0e012e7e192834a96f30b34380417b8b2a05ec2a64b258b2a1664303849c930b295c61789ca92d7296461789cc85130a24380435d86ba0d6c155826482a300340a88c7900d91b3e3678720921b2c7c48348198e4210cc49288d08eeb0b8c30b46c5819616ba327c6c5133d11a670789ec82e716bc0b9855688432de4390427d877609f40478077093a12445ed875111ca11ac234874908421e242fc8ce30b2910861dd827d00ee237c5ed846b17061d24047849d092218243b48e5c87f303e44c0434b8c9e1c8a13ec3bb0cee09f41a5877507f21d443a4892d0cde0dc431685cf0bea0cb405e8e5f030612445ed806d120211bc14c829b08421a9c4868e5b15aa206450b8a87140218747168b249033238c65f8d291032391c72183a51c6d2436366898504a60c7c51588199c861c8c64588d30e0e1cfc40a8e4488430eec1fc875104fa0d2c49687490c5a0cb472f8491120217d41b884211cc200340078c611b7e1e8c2ff881911690fe61a58775077619dc212842311be01a4235846f0b26166472f89b10b9e17cc3a4866f0c5e04cc51583f911a2385a1fccb3917be38d430e8a5d149e310c4e8434b84fa0eec0be867706961a9423583f90ea2107c5c18749125a0dc47018901017a38840c18789073a2434301876f05320a5472d8ad51456238c65f800d1a520b1c394821311a6234440a8aad1a520bcc18c8b9f13e902d605a803887f30eec46f896b0b250d2e13e83bb19b63994496871b0e2e185213ec3bb07f209f42fb85f50be612742cc8e5f19960d2c38e4ccb9cb218b43a4434b884a108c034806b08d611bc350815d1362004c3a487510f0a18bc1ce8133069624fa13ec3bb07f205f433b8ccb0d4a11ac72c842511be01a4035859902ba004c13e8e710e3a1bcc3a1813d0f3e173c3008e4f0e921d443c4837107b20b1c6bd821306ca1d7c47588e90f1a20ac33283c1142539ce4be89ce9ce31dac3a44ccb87760fe42e787170ea2371c1b8813d1af638a4665861c857f1ad415f86ba9cc31bb472d86b704d239842964e6f993a28423bac7750bee39542c9859508d611a446f8633034224b2736c6d31cd718745094e69840a094a4b5cbf3084a237c034806b0b3225ac0098c6c99cf1bc46734821904204dc1a081d09ccf023437b4c798de209a435b415782ae021a210c6a119b639945ed84211caa1ad463c80690dda06b47274e6599b62fcc21288df00d61aec03b827318d9398e10582fc9cb709cc35b414d829a055c72d806c9cc301b413c80d90111397e2c989430b3139762ca892d0dea02dc72dcd81010d2b5616d8ad49cb3371c5c18943835a388209dccd90e45009e09d8943004e04da1fcc59307f2237a72acbdb084212fc2c94e4f801a05723bac5b117e50fe62c9892d011e12721b2c6d30da229f21b0cc59143505f60be836506c20f0e462838b0e561d2a1ddc4bf0b6e10921b2c17d1c9e0d941b085b707750d961fd86bb132a2a5c1b2859b03660f0a1ddc3611c3a393c1fc83fb02fa167420086770eea23141c58e5907761bcc3b98e550762004430084ea9cab23141c587718b6639521ddc3bb0022181c27587710e95396633b8e578e361dce6ee83390ee62d3442b4e558f121d2a729c32513f524d6527893514b939461e2877583661dd2083c1070a99393e1b085b717e60d82726c99504de1adc35d84970ded392e04586f6922324444624e498b1a1ad427486f695630ca45584e1b85ba1a3a70aca0b01ea26ea706c8ff02c638265048e010aad38165048a4f12fe27ca6eac77d11e924d63d08c36878713a4008417d82fa0d841e1858d1c7a06cc2db8bf3126a00421e1c3610b6e0f0a4a9c39105fd21362a689b10b351dd604781ab093a166a0bec3610b6e0d8446f8bf3002a05f42d9859b03661dd442687151c121852426c7750b9e38523b9ca47169a29e21e5cdef14e90f0e5f988df002a166c0bec17d035605721dfc38706050d861df875107160e341b0884d00d90efe6ea89531c360efc3a88749125a0f2c3b983c2925b164c2ca8bdb1c42) (q (ReplayFast.packedGroup 6 0x3a9664e8a0a9d23176c6c18c2b0c4205ac3fe48e191c2294c4fc8a890a0a16945074e098d4a1dc470488e50b76124400a84c11ceb13ec7464e098ea21a9c352877105b20d040248dc30cee16ec46282d50e4223645638ba9022a084c4d084ff04a6137447986b889b7236456388f7022a10a44d084ff09b6166c426815b011534462db8e088b4b1cfc68842d9868201242d98785039615c416c85a50bf203ca3ebc56b0a551dc67488a2b0fae1e243b887488faf1a943eb87710cee005474f8cf3144e1c843698e74822b19dc31e86d3000e04523ebc7510ee31a943538677118a1f5c3b8838b05323a9418f872311a22ce46c38e6c9d4b01241298a270426302c5d442cf85ae0b3c35b86bb09c61bda3ebc5b30f121f5a751c7890e91370e3538dc31d430e4c7504e599cb208da750c751066a0e4c73188c49b87370c74886a50b6600547508750838f15c419d80dd038e333a750c5b312023a7e27e8c449b871e246cdcc4b0e912de603f869b10222de2441cd9b1d32370c6fd405980b2220c2d64e9d91e6094a358c3250d613a6e19589d09d3315ac5594855841a07a442a4e97857a0da2747c2dd0fd52fc60088bf09ad32e5440a8d6910f539ce00980e68ac315844694e57866a082c1294ca58e76329271dc96f1c571cfc5024e1f9462176c51a4e19993a2822706c84b07e53826003852a812f027404b89970866116a703c43319bd32261bf8c889bcf08945c64c138a4614740668c129bb709bc544820511ad0e161c28e62813f07bc04f4205840a09b414e4dd9808611726e3c34103960fa242ac85509221aea42ac85500d9369e37184370cc5112e22588ea9a632d846984d8d89320f0a678c61d141d33962ca8b2d152e14c40a68e068bff00342ff4cc792021d4265ec38719130da41b3815319112fd639f8bf4996308743728b8c991309bc03648e39cb6238a333c0350066199a631c8c51a61311624884c0849f158c127428385260a0a61cc5e11b4d0fce268853707e610e2589cc5b13c52bde2488e02952f036c2984a91918a1d4249ac32b137121963a8849112011f5e3a5829b11891e8e2b58a908ee7191c331476f8866311464446f3864a27c2354c32513e5109607184248cdb1f743248c388487087412146378652275231ac3650ec117c610f831a89cf24443a4442789320ffc35a84e71d190b0e64a827703da125c35b82c30ded10965b08530878710fc1ff43638b3a363a16cc63708e218d213fc00d0f4509f64ca8cbc849f16c4295424785362d820e8cc63119901de1b4836d057a09ea00ac077097e001c00a85b703a105f66f18a7a802b001c03b85b7002a09f438d859d080219dc3b9866d152d005603b85b7118a001c2ce84010cee237c66b8e56800f05f4388817d188e001c1b18077097e109c21287150d46237c2cd85b30b7a231400b80150b3a100433b824702ba023c0468e8d05b209fc127424780ee0f0c0bec36300ee12fc21288c50b3a100433b817d0e321dcc55b82950e961df4354417d86c6237c03b84bf084a001c2cd85bd002a109c23585f10b3a100433b817d109a05740478e8d0ee505f61b188df00ee12fc21280070b36231470e85f102fa0e2c66b81590d4e1bcc2758011059e091a395c3a514591aa65a68a2a8d3f0e1c740462f8c7a2dca1e5c03d007215320e8c69f084d001e00380770b1a173c33b81d10c06180431786a30d3e3a346238a2d06ca28941e5846f11d61e345c686bf043e279a317c36300ee0eee25f842685230dfc1b541d1800e1c4400380770b1e12fc2ce817d080219dc46285b30b6e07444af8017084e1a8c34f8e4919e209fc62382d9049f38ac480829d03de1e7c5128a1d10ca287a0e8c0770b1e05f4678827c800f001c148860302fa01dc2c788c5049e074409986771c26173c39088d1167239846bd429180ee0d8c003859d080219dc3b9413387162bda003c24f002e01dc2c684bf02fa19dc54b8ab706260afc366813303a2004430481a706c60eec636829505223a3421386a10b9e16742008e0d000e1e241ef831f066e1aa43178a4d14b6285c4e785050a3a0e9458988608d5324d4543462f9c121cfc64543bb84de23121b1c5b700ed093e1dd80778e5601da117c56d156507463008605002104ce2fa85f9002101de0e883fb0b2607441fd80150266166403b87d6826707441fd859902a601dc0be81330c0e004438b86a50d4e1064036838b059e1d4c3b78246826737940be81d107f60dbc117859902a610643a8838306c60dc42008b251002005407480770bea17cc00886770b9e1a94354822d10021d24316862f0cda0b1c127813298cf27cc0fe89da964b1d4420e8ce4845f07441fd859902a608ba237cc311451099e2828bfe848f099c123829c877f0ca44eb436f80ee0dbc15f801084e3319c3af41d18e56074413e875104e212dc67942718b320d8c35d42298c12056c0d18e3a84231b7451441d18ea209f40be83bf042236340e88cb1098a16640a986a500ee0e2c036841f07060d8c1b8846f08d61bcc35384011bca004c07485cf0cee17d42f9800f045202e4163824d02fe073409941d184fa2c940a981591b1a004c10883bf02fa100433b86a508d611bc38c8cb10b9e181c2fb800f04e20d9c1b8838b1bb201b40e8841f01d204ce05c8c231c5a04cc6638a4d1ce6) (ReplayFast.packedGroup 6 0x5474f8d8480170b6451240078016215c0238015020a001c08dc5b70a62379470184911cbd001e00385530209001e003800b139e293400a8a7f0da6370c50086a70b3a0414213811b142d093e282817a82370b740658323193a23ac63f88171ad904160058a2a808f002c3378a2a8017001c6e186a50cee0054023879f079637bc228800b17de04142988de504c61d0c2ca87210b9e234459c81be820b308435f88d9158e2ea43338365187a2e1c4698b95175e234459c8815168227345378a4b06621b1c08280cb0b5617f408d824f0e0e1a3c5ce8062849f0d945c381bf0c6a028c30d85e1055e0a246d2400b849e2fbc3a8837100160e0c35f89cd1496386c50a400b89b60d9446988d911a22e545a08815187a2b1c59c8baf170e199c47b8ba9137a0cc415b8993143a1a3c5798707081206fc005863489b71c8c19889bc8797011c3cf80071b861a9422886a70cee16742db8def06ca136c1e58105193d0f2e39088d116720f2a26dcbef09b61224082c72111a623644688b95102a2b1c59c8baf0cce23dc08286bf1399136e61088d3172a2ebc40a88d911a22b1c59c866711ee26f450e81058662032c5fe85fd0e0a33ec0df884707e5011e00a80071b861a9422886a7047219dc08289fd13960cc439188d311b62d0440a8b8f008e1ae47018a2682370cc439f82dd0752267406380a30d1e317c1458d32808f272c198892b12da269c2ce85b7118a16cc524828114da032c5fe85fd0a4633ec6ae84110f521eb402381bb0235041600a86a5020a136c35cc4911cea311226dc6a51b86001c00a81051c06136c74f8ea289b73a8c127875106e233cc4de89ef09b60b6c70744db85ba136a2a9ce03092231c2239c78519a1041631e80071b861a9c33b859d0b6e16ec46285b30502041439088d311b223445ca8b41102a30f45638b39175e199c23988e50da623dc5c388e10496154c3af87050e7e27b460189ba8aa720545a084d10796154c52989c3141617840658331133a35e46c84553980a176c4e3424b84de2adc12544738b661c844688b3911a616dc2ce8789122226f436984730795136e3478a1c88e728745a08c05143d119e4d084ff0577137435a4105918a0a042d985bb0b6e167400a80071b861a9435386770a6a363415d88e505aa0414239872111a623445a0881516721b4c12584670ebe1c1439f89ed1376300c50444678e4223645638ba9042630f43698b8711ee18f433388d3172a2ebc4688b39168213441e5846703de07dc129831f1c321b4c64e8a0f044a30e2233c72111b22b1c47b84d1187a1b4c5c38ba90c7a199c4698b95175e234459c8b4108a22afc36383eb0872211c425883f0f5e104c0668ad30a3e1d3c38282210ec2067c3cc43cb993a27b2125c2d5040a09bc2448469053a231c46481ef06622ff43868c5e820b0414300858d1d1904162dd82bb11ca1a9c46282d5040a1a9400a8d8d0b6616f41e584691842136c233824b0a9a21346718105092e21c2235c9ed066226ea234c26f15110aee33b8dc30b6e16cc3c489110da6001c3a58e1715aa0dc44688d5108d100666948b32800f001c00c8856822b0aec0f582368033001c53f863d1b8628043b8801914b61a9c35282d91bda29fc36980490cee005408a856b149a14140bd8a171bca109e1c188c505aa109c6ed411594b637b453f86d3022a14ac52685051bca285c0bdc73f0b4a347208aca5b1bda1b4c538859d0b6e16ec4628a4d0a0a323c214847709da268427f861109ba223435c85a504de285a00cc6a50abe001c53f86a70ee20b641a080491b86005400c817b0d4e1a946e1877105b2001c53f80150ea200666c6855f0da60d0402485b70b76231447282d5040a376c46b8a17020204dc3de8b6d09fe11dc2148c9d115223da003c6a70d4a1dc46e1801913fa37bc16c8a6d021e19dc003847108d6157c3908a5711a6234446d8b4117be22444618c451c05001e16c8a6d068201240878677022a37c452b872111a6234446d8b4117be224446180070a5629246be850501d614fc09c8429036e154a461c92b0b3a16dc4628a4905023a4208ac341009219dc00a8d8d022a1d440bdc38311ca0e5c24885991cbe26c409b4115868216742db85bb118a292447282d50e42081446988c31682040409b8139017a02dc0e0851f16da1c14384870d110e338c0f783251ad1006600c86d30c7a1a9c352877105b219dc0bd81150ad61c8446988d911a22e5461e8ac716722f7c5d78b87175223dc47086bf14de29646c18da7120710d457741158d4e1a943b8801902f6005416c8341009219dc55e852b193e1c8446c88d111b62b1c5ef88910d7e04545378a5909da176c4818d82957b006435386a50ee20b640248be9157905ee16c80490cee157c55e8be90ea20e0c3a1872111b223445638b3911ee06fc21485cf02f52fa6369863d047219dc2ce85bb118a0a0439088d911b630f45638891170e199c5d4811509da13fc380861f09860a8c62840198d4e1a943b882d90092370c70484710ad611ac2af801911ca16ec62240198da619dc39088d1167223645638ba90426234c5ca8baf11b622445ef863d00321d42470ca4509122fa452040198682043c2ce88c505020b54102825311e62adc00c88e1148a12245f4ca090bb62fa2470cb411d22238200cc0191512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c4475850517762612517ca1d143e1b4c64e88eb177628bc4de4b49957a1c446238b35966a2892127ca23143e176c1274b3595aa281439f872b143a384450f88eb0a0a1fb431e8a26957b1c4416bcc4714590b3e1a385750092328462384df0b7623143a382cf040a119c16b847f11be1aea26fc5750b26268426f4a2f81ea360c511498f81ea360a4a5c06b198d24f64758c7f0e65231e6238e9290db32d4520481b857e206c35d44df91be11d41fe84df089d1fe619189bc81cf02dc0bc80e68e671c3456182fe83ab18f420787f0808f011c0ea8c0f0b6e1ccc43641d5808e1c440ea4241944a275c31e821f03fa09043fc8c5a8aa71de46258c1083ab011c0ce80470e2a011c33b85530d4608040ea8c47132628b22a9c553008e231c623893c918f058c50947f185de14722a9c0470cee06742a986a3067a231c44b8a1314922a0453a8a6d1472295c39f8df1074a103c27c8505174e23ac4778c7f10a22eec448852108ba26146c18625017a00fc3f848978472025a2a9c047129608066238a26812f0bac6cd8c470f02025c0eaca11146e29ec6f18a4714aa1cfc69e4097945a1b4c04b8a0b140e263c50740978da618f439f8c9d11d622744288bbb0f1a025c33385530cc619945d781d51c3e28c444b8d7c83ab2274246828d03aa0b8c10087ec93531e046cd49a78bb608524c9c6d31436287c511898f814a18ba4a9ca4b14b2360c537494b808e231c6cd8c470f0224f65028a230cee24b65168a25143e275c6c383a50bb637ca3e4c7c916e52446160823692071b4c53d42d791e609a416b89a891f3023c73348f5967223867378a7a91af16c42b2852a9193103c51f48c78e2a011a30dc00d0c35009e070833f0ada009a461c8090fdd22a621985db19bd21b600a852a90cb0e9450447a18f4230aa417c3211401011e0238dd5000d011e0238a2a82af2cb40ab8594879703341e543518b6e0dba023c0071baa3a4c35380070152001c6ea8007008e0d443b4874886a3001c02383510ed2366a1a8c5b70b3a001c33b871915aa2a345028865151a1c844698815121a1c844688bdf155a236456388d316820d444f74047800e375402342519852331a0a8c9fb0c7a27f2023c007105e1a940238007183a05444178ad5151a1c64128886c90cb28745128a2710ca287a436ca111426282450588658c7a324a128ca25144e28744f78a1f0c7a0b746494151800e20bc3528151008f1c644328d9b000e23142dd85bd0e8e082c00a8d811152023c27f886d127a021c18182fd01aa094402348a9841631e466e800d1bbd0546003882f0cee281438c86b5092e124424c88a90b2a05340a8880e91532a342ce89ef0e0e234c40a890d11a22f7c55688d9158e2d041a8c7050e06289451389511316287450f8b4d16320d42432c8650b2520be2db882e91471bc440741519cb605440444897886e240a0d2c1a5035e04e242bc0fb0d61213619a895286a310241718897064a2d5c1a88b34905f164c2488595165a05343b847bd85aa0f7a3b8c92d06dd1ae64688aad11b22b1c4698329043e0b8c4a54097934e025c4c74635918a200230dc00f002222d22a9ca49148218bc51744278a221d3a212c97b01110dbe2ca8e210a610d4e35689ec849712641b7417f80ce109208dc1010071011e2bc8476800f001c0238d7a820b01241a0855f02fd011e0828047002a046c0038427140604140238a7b150e25e449b89b30d4e19dc527872111a62d0440a835313a2032c198824b1bca286472182dd018e0dcc234c6c708d21eb2125ca0313a20cc452780cb0bfa25e449b89b30b3a16ec4628bfd0a462394140824b1aba104450c80c70f590d4e2138105000e2a1c35286a711ea0d4c1a08049002a380c3a88069188a0f6c2388b4888d317f417a8d5d0cae14821a9ca810b762314472828105aa08142348a190cee167471883528a6f1ff46be44db8dae1be44178a9a86a7280c527872111a62d04569881514f625e449b89b31af21b1c3d6835303ee195c609435394060b74527872111a6205453d863d12f224dc6fb88691ad210241a98ab904460792234c26f08d22adc4674427820a3a8435343cb818a182a16cc6c71825011e0038a7b0d4a04140238c2c820b001c516400b95b61e22003c6a508a21a9c33b8007134625a453a8a79001629ac082879f14ee1cec39088d311b223445638b3911f22554652854901461784157879910960fcc15bc30f10f5041633b86a7000e29e453a86d30d4a002c53581050e42234c5a0881511b230f44688b39056e27ec51282d913920cc44b489a3124e08e400a8de514221cfc16e899d0752031c64580a316f2378c1b98c150d1e291a16cc9c913f60cc44b489a3124e16742db85bb118a291c47282810196300c12585230e0a284425880a30ec235e468d42b79b363a843c441058d4e1a940038a7914ea1b4c0058a6b144a041433b8bb7144a29d436982b70ebe1cfc6f28a10856f173c57b8592820b043c49386770b3a16dc2dd88c5148e239414082d5040a1c8400a88d311a2236c5a08b3917be22447488a551b1a22d42348e6e801729d43698969134619dc2bf8619020a29dc39d800b13920adc4fd83310e46322c46c88d1158e2ce447c89550a9213440cf82af0a7a14dc16d88a2856f28941c98dc4820b2894023c7850b66) (ReplayFast.packedGroup 6 0x18f433389ef0bfa287c4de8cdf086e2fb46178435084e2c8a3b5c76b09cd2ebe2db8cc691ab08dc12a47d78682235237fc7d70dfd06e60dc869a895f2b9474944a9895e12a430f4b798d1627ea042c0f5065627640424351975e0d423b4c4f9051207c431e8b330d8e198c15187ad08621e6a367ca530c5e29aa1a8cb790d9e16dc6078595165a164c1a88491029b1da40a64baf96f21b3c5c3cd31155716dc55543518b6e0d445968e548c2f191c30b4b798b6e39c2367c71915ca233c38b86ce860b038418246cf95161b3a572c77d181d1b3e3678e12956b34a43924a898d2e28da346c68d14f128be67c834a93271dec607497d8652278a49fc1c117b924b63778cdc919f1de46074877867a0e12435c6ed0d79219e52e8a0317da274242aca4f180a297241acd5b14f51f165188a350c6228ea3b9c2db13f51cbe6bb8a72855716ec67988c504de0aaa04bc71300ef01dc10085f30e5e025a100c07704021cbc03b4201840224b2277c2db09dd1cbe3c084e68d3f07f46b44553925e25c44d58ac089ff249c4b489a3158110961918c5e85ef08dc12d42ef9d2e0db211dc679170e2ebc363863d09f207c462c848d05120a8c2d5823b0f210b9e23e847b097613fa172c2db13dd01de38a807685570aac66b42c398361d820ebc2ef180501de623807681ef0b6c2828c2f10de20545f4407780ee287a012cc7f0fda147417382e5004901de38f817b01ee01dc1c481d680ef01dc38f817b01ee0e2440080130b7a23141048e8080ef1c7c0bd80f707120b0c17b815b151201dc14984250e950bde38f817b01ee0e2416182f7143a154c0ac81531d0207bc1418931073e0f14400874b011216742c88a230e5e24fc05e869f1856176c4308a81150a27ac57d86848d3f30ac1b5886110ce10a459c8ae507fe100431a8a8114f636e44f5463586ca1d922a9c07706da01ac03382830d3d0bde38f817b07120bdc6fa44f581f635f21b5c50517c10b0e07b85530e3e05ec1b582c30e3e05ec07b836b040e082442a436b8e3e05ec07b83891b360dac212c72f05f90dae17b820d1c9a332217bc20b0c690b7e27a88ce855716441b541f18d0607c210ec2df1085069e249843a832f10d43b940f793de289450e8a2f0e3e05ec1a68a27143e28b4511890f12a2262c6c386790a0a176c0d389d703fa03dc44788eb09ee1d7c3b287070d92065c06685ab18721884435816d05ed065e0fe85db0c7a14146478435086e1ebc3da87ad106a0dec0cb8a9b16f2087415588a7115e1f1440a8da31571065e0cd81971b0621cc43b8ac703b62ad207bc6790bb618f42828c8f086a10dc63f8bbb0f1a1b243638c291872360c5bc82190f622a6c07b8792834f287c5138679143a288c5178a2d1b0e176c31e8505191e10d421b89931316243c38f817b069a109444788eb09ee18c451481a7137a311436487b5106a0dec4be4c458b5606ec31042f7903a0bda212c98b121e2eec3c684251b0530b621989ac859f2d0461441a78d46069c1674a2f8e3e05ec3bc84e6884b2bbc5d441a3884a056c0d144258de209d421284990d7926a63af86cd12f5257e1e582f0925b311c4d489ee82f705ec53f8c4502f624b45438a171c9e296c526850508e71cfc239492d9baa05ec5154251925a094215cc25d04b20ae411b492d8b1a339c462489781f603e43648b3482f7311c5138a051446225c0bd895f144a19e4496489782f6025c4af89ef145e225c3418a1a945f069c5178a2c92bf1de46cd89ee8bef10cc50d44739a021872189c2e31a8505ee2398201149a29fc50b8313188a296c53f85f7150e14142e7817a8627080453f8473185a19145418c491baa257c1898e8d1c922bda616c201142e293452d850514fe30b4624c20114550d0e1a186a30e711cc661a8a2684030674100424f8e621ce2100c24f0402311c61ac63d1449093e1008c47049d301660289d0957b30bc4e8424f849e28121fcc22504460fe2127ca1d0e22093a0d3c57500921a8c27286150362069c65b424f945a1b4c12748cb801a004400788ca8c2f143c21a861688e72af4239809714fe30d4622c63d14f130d604b8a4d142e30d455e4c39819a16ac28f4c3594b6141453f8c2d9baa2a1c727817b8da605ea614cba10d921ebc6b7876f819a147a174c50705d11a1e343876e9043012441042318e7a08c2020c69d008101d630c80748c5f19f431746858d0a3892610c33b1b75076e17081da97972f2c2e38748983b0c5c07d80f91b9d07ee33f81fa88d31b2423442e9803e0ba20f1c4d503c52fa61918c48816733ec05946b98d121ae2410c56b1041114e01a8452821717b40854bc3886e2f0a022c2eb00890886324822096f319fc6584b5d8e7a2d725b6c59f1869076e28581da884b1bc42124ae985aa395a114c22915d12d3633d872683b30cbc0ec4b498b6e14aa061c091018505de0d08176966b1ebc3d68a9b04422ae24c4c34113112af604b8a2a84431b5c1108664934f1b5454d44df8ebe19746494097833a1c546238a27188e1c4455e84df166a311c4d386d3193a23ac3c68a1b0d06025c62e8a24934f28245078a0b140e269c50849938cf2264a26fc8c70e22011c5a48d9b169a0cfc26f88c50e8e0bfc17e80d50526082455b86b70112392a5a6cabd0e22311c502873f0e5628bc7088a4914ae)) (q (ReplayFast.packedGroup 6 0x1a8411684bb10e211142a980d50e36043225dc6a1068201245a3812101fe06bc0e08087199e110406e847d08f612ec2eec3910f7a01b2116c22d05a6096a2ecc44509f713ec23c41578ba2055a090c12109cd0bde17b808d81220234169825b0f960f7a2a9c3410092333c23e847b038a12ec2a1c3911b6e01b2273c34117d5134e19882e10ca9115630c8a5d19d61152223c39316a90f263c08bca86a3171448042418c161482114c5b70b8228342ea8a0e823f047c2a641cf9b820bca0bfcd6b025e2972099c191108104667098e930266046454585cf002605fc1148a7a82ff0d44545879f0026001c2e7824106ca1afc525892f12e226ac53781f514fa2a3c1c1894702fe234c46c88d113ce29645a08c3d158e2ce4302860102122e340df86350152084c382839f075a0b4c1e489ff066a2dec1ef825b17d604940e743c98d8e1b2461c87910a850d4654585cf048208a412083650b6e2a2c2e786bf15b616dc00989ff064a322c6f2874282ff2a3c0bf8ca911b210dc21a8aef16ed04ce74985b30f0a2e4c2e78241026629dc7298b27186104ce3c2868b0e42234459c8bcf1cc1046674983510b9e004c099867704a20f94345869714f629dc61888eb11de2e2444887251ca60cac1c989c90092046430084470abe0b9a08cc31f177631fc5238a6b14f629dc39d892712d2173c52a8d7d0a0a13dc07c83070fda192c326884302320bfa099c5cf048204cc114ccd314ed04ce009865b0452180430285cf0d7e07d40548383076204cc3a842298b9e1c8446988d111b62d0459c8bdf1122193c6bd8e6118620e0c5258a6f14ee29644a981d30a0a30bc07d896b079227fc19b84d317d6185405e84c30b5e147c20785ab04510f2628284f7125e01e436487af0aa61f946d643518b6e173c009835104a21a2c53d8a77186223ac5c487250656394c74c89c886a3173c749824106a20cac1928bb71cc230c44e68e9513fd0d462db80130e46234459c8de51cc10ac61d688568483004c6bd41f5950a399454141a3949e232453d417b879229320a6c9bb09de27b2054c011001a003c46640138152004a059c505064a35d446988d1168220545ef8b9d00f22e84254812f1581004e388871909ce004c059871702f504ae5a0881512be1472084c6d71bcd02ce1a8892d03ea37541a881090dd22a2c27381a308da1b3439088d316822dd428288d117be236456388dd144604bc50282e31316289c51284a9189a065c5c6822515de2e8454d86c90165042600984e706a205346ea87170d6a1264023844f143a2a2c236872111a623644688aad17be289c42988df1342288c2548a25140a30b41718a1b08f204ac158803f151a04244f78caf0481139e1a8814d09ce318c3b68cc88af30c942bc44af8f621eb43c984af01f227622c7c29304f512a621b84a88af30b6c64945438d361c02257c79b157203e42a144ab817a367a254c5d9069d11b601a803100562572213c40f0b5d0f964ab87c713d10f8635f8a3a84a309443468a3c879328f42078a7886df29145518a6a86af167428f42b191be26840f28c0708e90a7e5048a0f142226b450342518d162a220facdd5143d04be2ee83c882130b8c4c58b4116ea14144f78a8d059e2a6c59181088257004c35a89a111be1264248844f1202079423a8579025604bc17f41a38026068a0f2c9a11b31068e6ea8a1c82af1414547868118ca234c46c88d111b6155c5a08ac717be224424984a9185635f41a78c2f1b6a188407d843702d625dc0ab82211085055e21b8a8f11b22b1c4698b410d02141431e8156829b053430486071baa203a0a6c14d00261c5c03b414d9baa1c5c545814d0e2e004c2e783510346180c0bd872111b6224432788d117be2ab446986f1053e281415880351446287c4878a270a0a35f41718c2f01f203ec21b843513022bbc32487eb04a2192454d82e3121e2d0454689ef183a01e41ab897703ca12ac0fa42b18026173c3018351034605ec158872086a3375474942b191a22f7c1a78a1e846b0c4c4e742298a0a1c844688bdf0a8203e407d8c2f19360d3c54d87dd0f9a2c44067843b092616ba0bfc92511a22a3a0abcba1086a225a0a6c013143904ce462858f0265049e5228c2b14a500661f2812707c1004e4c983510032004c20f8bae802708d40a6801306a2006420084af119e16dc2ca8ae502ae08a465f8771016e1c5c5c1846d02fd08d62578607029a182400681a3002600641a888cf0b6e341c65f871714562b5454585b708022a3470b88d3102a1d4400a837102fe27bc23682f3017a2e0a0bfca8b069228ac546875106e2226415c89ef046a3a2a0aec25704b20b541a4414d86a200640bf841f083612bc2db8c0f0b2a05340ae42358e42234c40a8869144a07f44eb415d82fe16dc2ca801906a2107c711806d155605720bfc351095e006430486071a0e228c20d88e2803316dc21384af06a2233c5548b2d0b26165424886ff1d3205fc54b806d126a2f741b780870e2e0824136823503da0ac41098ce50d9a28945158019144d2f7625781591ba232f249ac08d0346057237fc4270dfe0d423b5c3251269109e30184af06a2233c2db8b491b1215ac3b58e5f09221c5c66380bd1a0e173c5458a2b144e1c8446d88910c9e23445ef8aad11b22b1c469881515aa2a344868a25140a) (ReplayFast.packedGroup 6 0x9fc008800f001a21fc41c802d00320714410810511ce0ccc2cf8156893f23445ef8013160e19bc5f88573090f1c64199447b98d6221a227c0a5089e09fa238c5c70ea51196008800f001a00dc01d825b04ae0c7c19a834103de36fc48482db18bd0296052880e88c7157433444618a06179469d40a5814a19bc5f8432d8e2e221a052c7111afe1c4c44386d30e2a18640238d7f001a003c00880a511961c4c23188870666176c01e803708c21d7c33b88eb05ce2eec2ba84650659118638a83331afe176c05288cb0c32011c32d84630ebe23ac232878d08c1119638a8333001e0044006803d006e141428688e7112615a468882e688c70044007800d0e7a1cec39f8893015222545c3807688c31c5419981970bb6003c006801110fe20e43af8bc311d62eec2a0846115de1992230c63d0c350cb66178908814b1c541998713110e1a0c2308d7f0bb61b4c0528b730e060cb2230c713110e13e438a833300262c1c2e885731776223c30f859d1821113e008800f001a1f02138c73d0bca1b4c138443d8eaa0044007800d0e7e1cf444a8893184e1c7c4628de488671c7c3aa8bf1001a0044007803d00760ccc38e80470cea104c39e8c631125104e192872511a22ab41588bdf11a620545ca86770bb60b6c006800f002221fc41c802d191632bc21984510d4217fc36c81fd15360bd441f8db51b4221ec6b486590a1e1b1c2094433864a1c944688aad05b619dc2ed8c8b195e0ac446d889117be00340078011005a232c36c84f91642318c3128b070dfa25da218c6b704de37241cf80691912203a20cc6d30e36221a1e1c433014a23da064c0c90a3d0ba639e82e90ebd0e1605e80e10a3e293a1a1c7870ade0d0a16fc3350709092e12582de8773266c00989b2876f175439e875e865b1c2458042f78aca0cb2162c50705890b4e373886e858b29141b7851c8583294c2828a44857b176c5d38b17069d09e66b5801303c909261cf8367041d07960f2847b1481083e3958a0483eb33a470a831a83cb11ec64b41b18baa3162094ce3b11d61e34096873f025104b650888f7142504a63958a2718ea2892090c73b0e7a2992086ce6300d904065078c59140d03a63638ad6817310b42188a9c8017002c3a440678f02245202dc83511c100e60248341045a016c2b5855f0ae200e202dc47d034a1104582403980b601241a0822d0032019c01d81c100720b544c4829b07d100e600c8049068208b4033803b076609e40d781c1026202f40d581b30772084c02d8ca1073e19cc33881e50d7a166c6758ad51af639844758c7f10462e2401c8315011f1c84046c32516f1019e12d825905aa083a02dc049068208b400c83d107a6096c4c4803b034a06bc2b58131041e019c0748c810ce611e201cca4d00b611ec28f4019807202340368019068201243508b470aa6139c06a87bf0882106423c408d80321a8405c4019807200642af856b0ae215d41a08049011a11c4232808f0a8601b406a812915d2043448885dc811f0d045f580b50cee0e4c1a08129011e0b4c1ef82c5057a0ec41db8ceb0d6e04b2047c0d5021a1efc09480b507260d0408082fd016a0484675808f0dee19dc12483df076604b424786b4825b07d46b387210d7e234453a890311e9040606a810d0f7e04a41c983410022121c096824907be0e7c06a87bf002202f433b8393068209241f4877d0c1a33ac1e384eb09121b3423d87510b3a147c4308b411672234c3b28608811b0e4c01c80190abe15ac2ba83410092023416a82d300da139c06a8129021a1efc080871d02431df41dc83e2811b0d045f58989040e0d04024825b07260064094808d046d040620c8011087a13ea01cc039068203740e28ca28173082c16a8988808f183c009861480330064023409584160ae200cc0390fae0e4c00c83d30e95006601c87d700920d0409b80d501c206c408687bf038210f400882d3087e11041c980190efa1e0c38e404780920d0401c813701aa03840d8810d0f7e0e4c023806d04162ba416a89890d423962023c41905ee11da01cc3410092048425d80950d4602d40238883020206c41c9810d007210fc5f582fd023a082c124806d07be106416080b908ed0b060238103020212ec04a86a3016a04840d8815f0682012438c844f05a60b041298ae9040e01b401c8419091e0f0a227c871078e110c1be836d04de09dc036803908322c3a0d8c34101ba03fe0e28cce817338741ff84b509ae127a023c121008e03842978e99097e2132023c1210682012402380f3023a2faa05ac013000d011e04a86a3017212ec09080eb0682012404780ff035e07040d88ccf017a03742ee806b016a1184231844f07fa180c2e380170c0e2dec2ce8677008e11ec1c9851f07c621845a0877d1672234c6758c6d1cc218263908a868c0f29045268a4909122914547804711a2290c5ef83ae8c0706bc26085dc816b06bc2ee810d016a106423b8553897a2b6a23dc5070a0a2942086c2070726377a04ac4bb02420124086808f0206070404a847b002e264223dc121068204340e08ccf01ba040c25d8049011e24e415c820b05f601b417bc4bd0ea104361a08beb097604841a0804901c2035406e811d0aa602d417b847b087e04322a9c017040e2f54007810d0886263217bc0b508320e4403682d505ed12ee09083410092))) (q (q (ReplayFast.packedGroup 6 0xaae2158b170a050a3e5b08e9884ff1cfc3a2827b945a004c51042538d221c82121c0310066020a10cc75f05661d8a0bbc40f137d02a63698764802300445ad40978b6e025a03ac389015100463bc87830f020e245118a2d00220cfc68182ff012e287405e8a210b3e1754283873d0e26361c56840118f06004403a8a20820b167440040a9870224c2008c3890f061e045118779145a2d4c00840758f061e045118779145a26f42ea873d015201d455740a98f061de451686cb0ebd01d64758bbb0df9012e27282e68023289404b8a1d1442167c2ea85070022286c03a861f09da012c43080a5967220ec0c6404b8a3a147c20080bd05fe012c39a873708fd01d6283859f111a222c43c8b39031900462cf800f98b22f14431400d87c228da003c0071afe01d41964007800e17fc052827f0022003c006880f0f7e36fc5f388d1167204140548c9d112902a60068011001e203c3df8dbf000e17fc45a81fd014a09fc3498075110e05dc054810517ce234459c88d3102a0cbc3aa887f10720d3405087610ebe0e7c2e7871b0cde33246318cea83a30bd41788171051e018a050c7030e0e2d5c55f82f502e20a3c0504177820a001c2ff80a504fe0034008800f101e1efc6df8be711a22ce403a88870e761d7c3378bf10bb61c6c199410584a61b3400380a504fe0034008800f101e1efc6df875500ea221c38d866f02c6225461384330c3501d640781051afe001c2ff80a504fe1a24008800f001a1efc6df832f0e4e23644688ac7155a01d4381870718b61d6456e4075801e004400680a504fe001c2ff87bf1b7e0cbc0828d7f167a05dc0078011001a01d444a81051afe001c2ff80a504fe1a2432d866f17e21bdc369843115f22c1a0bbc011001a003c052827f000e17fc34487bf1b7e0cbc39388d9158e04140e88d7e80eb029413f80070bfe1a240068011001e1efc6df832f0e4e234c0828d7f0e7e01d416e8bf10f0a23f447388b50c7a1a7a0afcbb90dc61344334415d8e1a1c243448c5b0eba2ac2082c0070bfe029413f868902ba1c9c08288d282bb001c2ff80a5065209fa082c8150022003c00688b5014a09fc00385ff020a36fc19782db03fa0bc41b8874b0efa203a082c011001e003408241578ef62dbc1a8874a820b1efc407403d8ef6245201dc32911a22ab410f8ce907420e8c1718bdf161a19b435c403791a22ab410f832911b22b1c34486650e160c6418a819b0c8e19a410c8bdf16e21a1c07a80f913022ae44598242805b14342f281690a7e0fc42424007901e0034008800f0f7e029413f8dbf064a36fc3378bf1020a35fc008800f001a055c0bb802d112a0e0c008800d001e19bc5f881051afe36fc0ab80a504fe1c940bb802d112a224c01e80370152001c38d833301ea176c62a4007814a09fc0828d7f0e4a234459c88d3102a0044007800d000e05743b285cf18c60b54555803a82bb0e7c0af403b88ca239a01bcdbf02ee00f4008800d001e19bc5f881051afe055c052827f0e4a234459c802d112a224c087803700761aac39d8c4f0ebe0e7c2ed83330e360d9c003827b0526057201ec1051afe00f4129c6d1015100f63378bf1020a35fc16d8011001a003c0ab802d112a094c3ac86cd020a35fc3378bf1014a09fc0078011001a00f401d86d3110e19d438d86b70666011c13784131169094e052827f0e4a23445568ae3078d00b6052827f0e4a234455682db00ca2ce4469882b102a0044007800d10fe00b439f8c9d1a4e0e9406388a119d232bc58e833315361c6c5c08803110e06542a4822306be0f04142826482ef36fc052827f0e4a0b6c006800f0022234c40a803710e200ec484817706820dc417882f303de02f412983d7026105de0078011001a24241a08dbf02ae224c052827f020a35fc39288d1167200dc01d82ab0562327444a836702ee2a42158c66f17e204146bf80a504fe1c94468800f001a004415582b102ae224c1e786d1074a02a40af889485632ab459c80a504fe17841d682b10eca0f1e20c833285570b6c3378bf1014a09fc0828d7f0e4a236c44888d1155a0aac2f0813319710aae08283c7073e0b6c006800f0022055c449866f17e2029413f8d7f0e4a234459c82ab0e7602a41e787650b9e176c1998c630e361bdc61343cf820a35fc3378bf105b60aac39d80a9014a09fc366843c8557029413f872511a22ab418a83171672234c008800f001a21fc0168761174e2c741998d250e3602bc443865f10f505de16a829304a5057e155875082af19bc5f880a504fe04146bf872511a22ce4008800f001a00dc438857f0baa2d741cf861d112a055c484834107060da40bb815f02f204c20abc0a504fe1c94468873d0baa2f7c37e83330e3611ea082c44f014a09fc390832d020a127c46588d117be004c583866f17e20f3c0ab8908879f21c40098b070cde2fc4052827f0022003c006803700321f5c1a081311b7e157c2b580bd064a0ccc473859f0f41041624f88cb11a22f7c46c8ac711a6205401d8013160e19bc5f88239014a09fc008800f001a21fc01b8839005a121c4848019068236fc16d8325020a02f417a82f30e3207bc1458333008e094c2ad83af161a0f3c1ee843501f22bbc3bb878b1831041624f81051195121e4688bdf00262c1c5f881578dfa121a082c87100262c1c3378bf1014a) (ReplayFast.packedGroup 6 0x176c01385f70f462d844de80f519be30bc071833d0d46082c43b82fd140a0a64659831c81c7275c34f821f0a75005603b85b70029009e03b8a271436381c4de8247004d00565138013145a01dc11780150bb6067451140159776038c3c68823002628b44de80f51c0e286c20f8569083601b4296808704220824502833f1cee0c7417e869f04260a6400a825481c7004c51680e30b7214b417b856d0ad2288c4de88a9143508460098a2d04220e1c12481530cb20da2108c4b70eda32541084249870e01b46858d1304d626f44eb869f049203d42f8476d883e286c3178a248bef14c429580e10ad226f42fb8cde867f0c7c19f8e7713791b5e36b89a6890f0e542434769917220da3acc80310190c0619d83008e87143454c47378c0a18040034735969e2282374c5ef16c51b8e4688bdf11a621e4286802d1b66000c4a741c397721b8c0e144b3881e1a443848abf03fa07fc0fb8d5d0f4e1eb425984ad0a46117406580428c6f27b40128a1715aa2e7a2f6c8f30d6d11ee19282db01250d1e5028025142e0c94195863713da00644dd4241985614745698d2a804b1c4c01241db8bda2d920ebcadd0e16316a012c0251a1a2812058c5d50b3e141c33c847b11d631fc058851c804b01dc5068711143233b41a38a11141226ec01283c91426141c31e8987129a27b456a81d701961fb43f5870f0b4e23ac4308813084a090471b80ed0b02076a0ebc1d713d9009650785d5142618f4485894d004a38da0ebcad503ad00962ea859f0a0e23ac47488ef004a21e415a88910fbe1f0c62286ef028d0d1e03b87111412284c5028a0d0a0e284450c8ced0dd2281c1a3871514151ba650c8a110c7a19e4369878315fa328456a8b5f13a90d1e2f2863d0cfa1b4c452404f8ada013c1a38b3f0b6e2d245c18e8905f60e7400a829904ba01245ed4247848e01da27dc1f70d962f5a235c6e909f5073e38284b3172104c638380cd039d002e39f800b141e00fe3378a04801733b42db873f0eaa1d0c38f8619007e002c6c480ef9cbe12442db8734801716dc38f800b0ea21d2400a875913da11ac1b8878916ae23941ec81ef083e013412e8e32807f186467685b70eaa1d0c382871f0e6e14c4077852d0802281c2aa8697055a13e450588d911a2236c2ed885317be22445e4845d0a8206dc01f80eb02621d663a8874907aa1e2239bc5b71cbe124439ace031d451cae5ef8b39025e1c1445e46ff891e029a378c5e103261882377c5e115e11ba600987428dcf0b8406282f48d971c14384870d1ad119b633d87688ccf199c59a41298eaa04a20f1cd7903c5137e26f866c8497004c12542eb85d628ba220c01318e10e4638f839082131cfc22040db8cf20422043c0db010d053e0a7808682ab055404340d381a6021a06bc0d7010d035606a808682b7056c04340b7816e021a053c0a7010d179e221855f0a9900ee3a2803a89eb179c27a46038c06292235ec50714391a7e4de832713ad1a362ea8a628d0f1b4c62d467581d61f5a338c917109e2dd2336c505159e1c9232fc5051629196600982ef089e394203ac18511f616dc06d829300e919561d58caf0ec919361a78c370c42187c24981bd098e1f8c422843a82eb16746f2416d82da05d4310404f81be16e42964027809e1c54013464b99ae2d82119c2db0c7a0c8433f8d5683cf079c119464991d21d8a180c0e11a8d091e19e856d01c22acc7178247060118ee7138e5c85f7060c14d82fb073918d64ff873b1405186e3a08a288c2b207c510460f99aa1d22090c121150a1d04534460d8db60a220bbc51f0a3a032c0bb89c88c131bbc3788006848b091452746078ff227ba301c9cb14c629b469c89fc8bff058c4ea45c58b8a23922eec9df0a0e276a2b8ca5d0a1a29a22b7c865149d15766078076817702ec043414d829a28222a9ca1905ba280a27dcd17142a1d1453244eb8e260b6c4fe41798712086c1b680b702f201d2273c2ad17362f22272c1cb0ae218ea0bbc177138106e631081b90c3d135e2e38800897727d468785db0026280a25ac0f5064e30bc6298d26830303740c0449f8baa3502243c5c716dd11562ea8c3087af0e4c6d843cf81ce0bfa189c4e9008d0be660088d3102a2d0406583310d161b2417c85af15e61c341eb42f981960cc42fe865709a60be40ba8d1e85af2b2435b424f80ee1154122c59f14d1077e1898a0303be293c3518569048a093a0efc2d70a2e1c5435183131406077c5398a6919d6167c516878319420f3a189c6a3067a004438a8a1914ba09143898ca10e722a044e885690ade09e403b8ceb1a6a29ec31e831283bf1e042b7824e816318f4204841100461e34283873d17521b4c47b87ed0cce1d7c0ef88e910f21f0c2c280b1099a1e4c42d86bf0909003e51c800f14e90f1635f8a6083570db41b381ab078911ee369883688d3175451140d981b2021a232c52b0a5a107c131837f06d1109616d8424889f09dc1b644418dca0e9c3b0443d8c8e353a219c441083611d2218c68b14c1106653d8a6b0baa2982209c6eb0dda001a1f0c3b3000d0e461288720811334147058724810f021c044410d91d62282045c33519c20e4408640898116022400343d782ea11a21e7c27914ba215456c8abc878f005c71f4381964e18721a8c2e314150cce593896e865b0384158c5670995)) (q (ReplayFast.packedGroup 6 0xd40ca872511a22ce44698b41066e049c122c0bd17d5049e57a81270c6229020cac2790e4a234c5a08393066e305c1c28bea807700d4019801908a200c419b810f03ca1c9446988d1168221e459c839300762fac05e81950ea21674093824395ea0634521419594e609141c2403b80a200bc39288db112223445ef88d310f22d040f28ceb032a24dc4f58a7314d209145278a5d143224ec097803b0c990656017805111b622444688b3919da0e043b1875f043233c45068a0b14120eb436c86d10f3213dc42f86e2822f0d641af8167032900ce1948032806b0e4c6e6403380620cdc1c9803517d60bf405e8209022e1c844698b4115220064019411780321f1a04ec503061610aa01ac393066e0bfc06a80bd0032278c1c98031066e0bf41418035156e07e201ac9e300662d044698d04806717744ed80330a3e27842ce83d68067276c4ef85dd1a6d00c619b80e117d500be4a8802f12ca10541a1402f84d625d4017827104d625d4019894106220d0c4a8803107262bfc6108e95167e25e44ae894d12c20e94155403384d60cac4ba402f805e25241218825101202744b680350e362572017c26b12ea00bc01883b312820ee401980bd0fb2045a019c951006600c418c831b05c60e7c5f58dd3129a375c19a8282877309ac5ac8974876725441c98dfb068725641358975013a25b438d846d0d1625a2188c325129100d601880350a8a0ebc2ed84a512f109ae04e871312d9027604e895d0e2a09ac4ba427186522512135c26b12f2027438c895c813b09c404e871112f109c6138868112e9027601a809d12c2143401885e50a8e2eec47585350da60d0a138c09d12c214340198031006a25a431e8c8c813b02744ba801312f209ae01980350d021b4c6058668813b196c04e814b8f02157204ec01312f225942ed809d10e62eec56388eb006600d436987bb0cd50276009897912ca176c01880350a89026e0288bdf1afa03e459c865f0ec6086418884a681330ef41b3836900e22b32039c4bb13f101c613b826f02aa052c247806c80df2b4c07c826a80ab07045bf87d680a70f6412d825d04562262028c099135e15b404c89af0aca01bc038805300e6014402a83b312ce026c33c89a281370ee44cb806f00e2014c039805100aa0ecc4b3809b013a09c21dcc0990e2a26ba1d9c447013301cc038806f00aa014402980990766259c2a489b30772261c3a28719132e143417184ff0d021c8c469887b0c7a268a2a4c06f00e2014c039805100aa15241d9c98b0132261c38b89b30e36265c2e188eb114219bc4cf409981320e7c4c583b513660ec41d980070e3e16c44cb871d0b8623ac215899b0052336c4d545b180e601c4037805500a2014c38d85498b62259a04cc0990bee15222d8c4ff013602742f8454980de01c4029807300a201544b385b1132e1c644d9898b0b86223c4758549135619bc664899f0c9e2d742e78c63133516c638f85350b861c7444787550772262c33785b08cfb03ac35845f781321c5c38d89b3132e170c475842b0052262c4cd89ab1912124415f8cdb000e0e0c2fb45c39712170a2f8c6d30d022cc454a40998132236c2e1414f829e01b204cc891013226cc1dc8719132e00f42d8c99f0ba2193a04cc89100e601c403780550132014404e80530b62267c31285f10eba265c38d8967134613fc04d809d169a19ec59845f18ba2176c1dc45c38e4a13fe4c585b1133e01cc038806f00aa0264028809d00a60c944c183930ea213fc2ce8c831a0916c6337898a87cf03841f3820b174915c616a8e688adb266c623898a8acb1c444d944e38baa06fa24dc41b0a55115e390859f0a0e2fea223c713135d0d0e4b0883712b90c7615282cc849f082c1028ce311a9092e2f8824b0922125c1bf85f7000d092e64a849a845f01b42e18b8a83bf054c11740778ada077c03b8343145901de12581a314f6293c51f81df0e2a1c4c52e8279150201dc33e863d00ce0f2450c85531a6a115c37c87c88497092c0ef8d7b063a159451f87150e2629742b88a810d0629ec31e844714060b6c3e486cd0d6a2f6c2e0852a8497077c46b85b10aca231c5ed8e89192a092a0efc4e30e261c542b68a73049e077c51f46f78c7a2952351c97512662a72266c3231d0e1872252c01312c110563c288fc87df0fbc2c2834f094a0fdc2668415107a10ea34fc72111a62d0456985571872347a32cc41b177e14ba325c15b06d9158648082fd06060c7c05e85610e4917de0ac8ae686eb13c42e9861e86bb0dd41ae45f187620afc2488c888b730fdc2c242d996820b62031c6c900c5005e00b833c843b23bc44888eb177631fc61b8b7509ee124c569821d10b915b66c584471bc2207c5164447888e28b2271cd0d14591386296852b01be2c9224dc64b0495093e527824f15010e1e11988a6867f09f437b433d8d6e1aec271849a863b1c4469a803f0f02183a17bcbad0ded0b4e3b4870085330b4c1a7427b9442143450f426b90c22f7c281424984921c4c1b242498e222a1435f8834825b23644688ac71672258c64e812c848f29cc3978c9c845f08bc17785950b321384003422f82b22baa108c5d10bb609ea0cec50d0841038e39e86d90bd2322a013c6831031005601388eb002a2aba013c013145a004471d4015802628b403b8a2710462eec00a88d71446) (q (ReplayFast.packedGroup 6 0xff61fe84491d19105e4728dea87932c4413842e585ca12120dfc1bf082d0d6e6af8612868b038447d8747067636da043c0870a590a763a8829d11f50c5e2e0875085cb2164147428586be0a141ad42678ad614ca124c24904cd0b0649b892b0dba24ba13dca83064a27fa133c6d11505087609387ea802b29c452d8e4f0ba2004c53340118b16162422385a30315003e677882f13d100263888715002a002467580770e26003c383870b0e1a0b6c1718025002213ac4fa89f91b5627dc3af88eb17761e345ff86fd13e226e42ba821d0f060d1462087390cee3a1210ec00f05c6009400882e4801f00543888077001e1cf430a8cec801f003c3888715002a002467580770e2639e4475827b0e621fb2007c715002a1e0c00788fd03c9003e40f80090e221c5400a8ceb00ee009423980150012099c10e8d0d0e221c5467580770e261b4c5248125001e099e3c1871100ee0e945b58024843b1c4438a8015001233ac03b8b0b0ece003c3898d0d00cf1e3c524400f8f061c4438a8015001233ac03b87130e9216741608afd0a2e23ac63f815100ce08745368a630c063284007421d91d62eec31e8267043a29aa160c6f714ad019e03389e113ca278c05889de80cf23a443c88eb1046205c1908b1f15ba0c5c5368a6314ea03e45d185b9057900260338787001235c42e341d795f62ab40eb4067802a288438882c100ce083a160c71100ee1cf42fd8715002a2c6c0f28713143e17941e48d8713de0b6c61a8b0a84fb0b0409441ab9aa6296204dc27d035500be017809a80a3014435144ff805e014434f44df80a234b216cc051005e0b62031c05100c512ce017805109650876017821c803700bc028801a84830144017824089b700bc02886d685f300bc02882f881d3014407441b9805e06e205cc02f00a202e201bc02f00a200da174c02f00a20ba2050c0510141017e028802f00bd00b6028802f0059135601780511a3d074602881d0810b0144017808489930144017866c859f014416744af805e0144257412b80a200bc09540b3805e014405940f780a203da25dc051185112e60288666895701443c843cb80a200bc1e544a7805e014426d405980a20162252c051005e14f2249c051005e304a247c02f00a232ea241c02f1a9911d6028802f13310a1e028802f050d11b60288c8682d300bc0288168888f00bc48c4443805e014430541fb80a200bc0fd4441805e13221fcc05113010f5e0288b84877b00bc67d43b9805e35721d9c0511add0e3e0178da083c7014401781e2870b00bc0288d32868700bc4bb431b805e1a6a189c02f00a23492002c02f00090c46017879485a300bc3a742c7805e1e4a160c02f15710a3e0178051153509c601780510fb909ae028802f0f35084601780510f31080601780510f6501fe017805100fd077e0288796837f01443da418b80a21ec20a5c0510f5d04a602887ac812f00bc0288bd2809f0144577404780a22a7a00ac71302961c4c38a8c47008e079c00a404780a2311c38a87130402077c2b48211118e1c4403b81bf0b6e2e0c04b802515aa083c72f804f0e7e384424b860704c623ac2ca88171046173c0238317062a289c50f8129031624341fc41bf988e1c54389820103be15a4108871100ee025c012820f0e7e38444f787110e2623a45138a25046617fa04bc7150e26080404b81be842316d45c541e79446084450f41df8e2a1c4c10088c70b6e303c3968b4917b6110204bc38d012e077a0dfcaab00d904b60d68312824f0b8c50b41259cd62a0208cca87142e29fc53c863d08e5037639f8e36815f2a2c53f8a7913d22a1c369821f074a31f2056c0ad193a283a056caf9193a2832019c0350065012e0e08103026900ee028802f10560b8c64e861d074a349c6ca809309aa349403f80af015a201c43d83c106be0a1435740338076157c0198019066e1c7c1c980dd002604640e08beb024a047438d80b50096179c2a682fd000e10a457e81e707a60f741418cab06ce049a025c55f0a96012a08cc33717d600ec1c980330e3e04643a88393066e157c17e80190506004c462829704120f7c06a839f087e2adc38d854d195603ac39188d116722ab46bd8365183d04661c9833702321cdc56d88c50b1a0b4471e83de824f0b1c39186cd0259037600c803b11062bfc1c983370e3e1d445f580dd0b9a12f425f84b9024e1c6c74681bf13c229b4537872f0d3106fe01d803300321c7c5458e8d0e46048446c88d1158e2ce4135842912c606fc2ea8d9684d7157c3538474824f157c22184750e361a9a01dcaff0076049c147838f1bf506560b5864c824f00cc01a803b032a043c22883930e4a234c46888db168220ac59c8bdf1122049c56d859d118a0a0413582710582290452288a114110b06028802f155a2ce41c9857f066e1ccc0498d9505820e9464e8d27163a1b343d986b70fc2097c08b42c180a200bc5ef8b391c02282c5078b150a3a176c3cc84930a7e137c425843a84e31c1439f8bf51216282c50485db15ea18840b5853684d72c0c1378209156e192a093c03307260cdc0938a59149614142558bea824f00cc01d80350e4a23445568b3911a622c41c9819504d6305c093426b80a200bc39d857f0e121c3416080931b2a18c405186d10052354c5208799073e3804284885f06ce097c24141278066) (ReplayFast.packedGroup 6 0x7ea0a3c34f16ea114c5b640ab815605940a3413f896a03da09dc63d16bd04d64378bbb168223ac61b851f08120ba208fc15506d1046e24180e881df1cd469340bf8c7a0e1c62d40b5964202b61a1862480830314066827c806f1a2401b8726802f009c03a83930236341c20a8d0d167e1d4400b805511f602d41498269046e02fc0268ae9008202b471b88eb171204ec05740ad827e02b2020ca8714e628fc4e88a7b13d6010427c8657165502fe19b8304815f02bc50b4041950e28fc54089d113d6087c02040b5804e105468383930ea217240458b3f00ea046c68686b70d9a02b45438a8114f627ac31e8946815b02b408e8a70815b167402a811d023d01d61c98d07082a23f46868b3f1bca23ec1378cc902f20f3403a8bea804f341c6868415017e02b41c18b3f004e31bc5388a3d14fe299c2ea81751a81009e0568383017e046c20a872111a22ce40b088fb04de009c5d58bf50ec20e7c1b340279a1a1054683811b004e02fc0568383167e1c8446d889102c2167446c8c3d016a2b1c0778a3314c6271448f81350da60cc437784c914c103be63980ee82c310540568d071a1a379205ac9f91b562be415340ad882a23f46838d0d023602fc01380b5032605840d9816319da013435281130ea2167405641b3941e30cc509419399da01345388a3d14fe299c2ea84f90da635043af859d11da30f438082c90ea20e541ea86a516fa23fa05ac027009a046c2db80b50ea105866768a5f1466298c53389f7138a283427c86d3172e0cc40228c8b11b2234459e85e10bbe30f459c83a704d60a24380880b063902d647e83711a0e343420a80b50226058c47f8e3306a504d61c18de5167e167452f8a33138a13e46b14113872a0f641ea8b7c81df28d46198a38817f009c0268d07140627440778a69017e34346838a87150228fc5cb88db112223645638853187a0cc420a8a7309f224dc08d8de50b3a23ec2e48c6506ea189c140826f0bae06ec08989eb1ae629ec20684c90296129a089c281150e2a045cb88d9158e234c40a8b95126e105c0f784d314f618f420286c7097103be6868d0711fa105405a8b3f04960e541ec83d516fa3782013c11b1a0e1054686804b004e2a1c5398a3f1502297439088d911a2214c5ef8c3b0ae610045348d890b6e092c07740278096043c0898a75146e04d4686802714f104d620a8de2804f1b4c635802700161cf41c18b3f14a1044e686811b082a044c4958a6d14fe28e46f88a5709f21c8463284e711a205bc59c8bdf021604d436d8343031e31dc0c941358e42236461e8ca905121b1c29e41138236105468686d30c7a044c51e8e1f1462244c3908c6b195223644688705158e2f7c58c8ba9032e013a089c6d3082a343408986cf181629c2089c6d31a0e343420a83c314b61c8457c88d114a22ce42db8de51d4902fe68380550236343420a8a8714e628fc5348a190aa6280c54082ad11a6234440a843d17be15cc52e804b13a20cc406380bf0b3a16845408937150e29ec31e8b9d0842062c3a88515058e0dc40fb82f0817f341c02a80ad817e04d408d81130159046e68682508227341c20a876b0de6012c6758c6b18ca29b205fcd071a1a2a1c51f8e310d2e02b656a8d07082a34340568a8714e628fc5348a19140638e463288d119d6012c4e88113017e03b40a285150f6d044e5398a3f09f22a1c71c88db1122189c0dd88d1155a236442988d3102a29a463285d3150210f42eb8a03126e046c023811102260c5417a82f308ba116c1d0828b07ae103420c40ad882a04d439188d1167238dc056813f97561b4c34641359a1a1054538811f947a299c24f8a7e823b1c8459d80ac82372a1c5398937147e29a471c8a8118ca234c468843d0bae2ab4023831880ab34d46768a18809723f468384151a1a155402a811d11f617242db87470236012c6f0859d02c623fc5038a0f0452319208dc26f19ae309c19e84950e360cfa02ac8fd0aaa341c20a8d0d00aa37941c188fb0b9216dc00b826f023e035c08d836707a60f3409a411f8aaa106c21f81610392119c1ad811f08ed01562aa82e71a0e105468680550456285c5068a19141e1cf42ea871b068e284c3698c8a823b341c20a8d0d0ea214b46f28371017a015402581630c6d012e1a088fd1a1a012c3a8852b0a5a0f64472841d096e035c35d881b03d6331412a404b868208ac683841511fa34342e588fb0b92005c3a382d5009614a406b81610366001c3098995057e1ef409f811d0a9906ce081893f0366153419dc71b07f905862248c9880970b541a081c90096058419d83fb0d76206c38d86a5022a095219dc11b01750b9e1a6822b082a0b9c1a08049067610ce3a8889f11c90cee2e4801708ce0cec0e481370836046a19dc0d7087e149a173cd07082a058a15dc0df01fd08ae2db8af71d1105f6727868b02f9015668683e504a20d0400c856b009219dc20a88fd1a1a2a2c1168053057611fc219847d083e11140038055038208ac2b88d45199d0aee15d845f17a2136215dc9a105760b9a197c04912e5005e2e488fb0b6e09b400b4297865e0a5a180c50d154221ea07fc34101fd0606024833b03020c0214bc69303fa2d2a0d0c1a1035204e212cc259052e096a2a2c0090e42299a29ec18f09bd14de36c828e8a6709ac07444eb98f61d82242c3ab1109))))) (q (q (q (ReplayFast.packedGroup 6 0xcf60048a7e866300243524321801229e218cc00915150c565098c0914210c4e348877e8623067450f430d8c82190c25742e5801228aa170c0091a5228aa11ac00914b608d450b42d991a22f7c67e42bf8d920f5a146c73d0b1509f62ea84510b3e31644478c7f10c605dc4fd42698c2e167c31e81c310f61fbc23a87f101f60c3445388750822036c4aa82e50b09004624780108027004c0134011802216842c441e983d2163a125ca1f0dfa26f2121ca1d0b3e288a115c0f9071d080e307874718d223ea0eec4e909ba18ca0e1c50d11861502012c025142d01de03b8a8681b323ec06c414f829e14b20cdc6910e0a1c0c2078be315c20a3436281fd07661ea427c8dd8832f07f414b82f1018705c4074403b87f20b840614001963a0b8c01d8001062505b638486530b5d04860708e2e823b0ee407440a98ea2013e1b3826f11f5009e0138a20808307f40504027823a27dc0048a67064a009c531804f0e2e29a40208a510622297c1c08a0d0706247c5308c17064a0b6c39288d116722ab432a88db11221cac46988150c221884278826b01d205b40b582f2812f0c6c26f862480e3077408b404f804e298c188871719d6010637080278012299c08e89f70622297c48f802707060104521804f0a6a01c41cf83b505ce29a426182db064a1c9446988d116822ce455686b1062a089404b85e108da09c43ea87510b3a0afc5698bfd01f9025e1cf80a880e3013c0048a670082290c01383830cb604744fb871906d20d9c53486d3151e234459c8097194a1d943af81d314ca0eb438288ab00e204842618e8c82430c4452f800914ce2a3c4698b41123e048204bc00914ce1a0453486d30622297c54788d9158e31344688aad1672234c5a0891f0bc2177c04b8665044a11b4090c28f0976298204bc00914ce0c9416d891f0e06191c6ca828f0ea20d8c168404f862200245338a8f11a22ce4013804f190a29a467580a8809f009c1c1831914a20104521831114be00245338a8f11b22b1c34088d117be066c013834d012e065c254891f0eaa360c0e18703009e1992020c00914ce1a0460581210e06009c6428a690da6002453386810622247c3328663085201045288ceb086a369c0278ca880830484020865b002e009c6428a690012299c340811d13ee012c2a8824311a22ce4556820301520e7c66488fb08c9080e0048a670b9e1d6c33e854c8243196c020801708a2009c6428a690da600245338681023a27dc1888a5f04d2090c59e8c8b11b2067c2ef8ac705b60eac1388b110496198c1f9842080ab19943348647087101060048a67023a27dc0138c85024229943228a690da61a041a6831114be247c16d8325128e2a5435f8bf3167a234c46c85e10bbe0eac40a8ac700fe31343f986c10d86080c0e840278cb60474530805508a2010452180271b2501060048a6714c219ec3908a6100aa103c1888a5f0012299c31e867b141a04744fb891f11a62e5424681ff03ee01043d387a907720ecc2ab40418cf618f44698b95091a07f446c8853102a2d04207804100860cc436280c70965010633d863d11a62e5424681f703fe23644298b41081e117422c84ad085a124c02085ab09661482084c40f0c7a19ec15684f917c6234c46c81fd03fe07dc42982d908ba0be41d98dae80ab29840048a67023a27dc50682dd0622297c48f827d1486015452880b3951e236456380db016501560048a670622297c530863d0cf6283408e89f70a8a234c46c88d1158e2ce438c8a6900aa1694635810907520fb411588f684fb00245338a0d1a0e29a402a826918ad070e53483110012070c5334269823a09a2121c00914ce04746ac89f684570f241f941e585120b320e1cceb18d506561be830305fe0cd4106411d95fe29a41e28a650622297c0048a67023a196c15f81c315b616745308d0511a22ce40f28a5119d622846328a0d146601d413e819483cb1c6c08e41c387261d440048a67078a299408e82bf0622297c4ef83290e52234459c8aff14d216740e18075141a228438d8a50838700245338aff023a0afc4ef83290cb61c6c0caca430012299c39488db112223445ef88d3168229a41888a5f14a2079467587a10e5630bc63281950c41047657f8a690012299c53186d3023a277c194821f1666298208eca61064202f419a83c514ca2bfc5348a630da608ac1888a5f07260024533891f1a0a18f408e88d311b2234446d8075179a21e45638b391122290c0f78ba917c628cc400803304fa16744e282430dde1c140e1846c86430cd45f5431996ce29a2115c22b14c50c463378a20860b082c26b419b8336067c6be427580860b443d440d98936036210dc0e70435053e27080d68187144443d407184ea09bc03880070916030c0a742e996762a4a173c3b107c10afe004843114cd0a9e2df852b096e1aea043cb69010d09f60048a670656288400c89c4830300642b581811d3109a60048a67064a27da12ac0f907f1092e31e8a60846f0c443f4422b80121a0453340cf8a4205cc06740d98a5614b420f80d900d907ae62c888b16722f920e4c2db13b106ce03f88108327236c44888d116721bc20bcc1fd084905d618887d082cb1eac0c54161869e2b4c1fb814682ab0c8416d86170c7a15640fe887b0e1e1fac3f884370ff621bc453881d10c2104409786e71872) (ReplayFast.packedGroup 6 0xc942638a0301a636ac1db8395011a034c02a800f064a131c501832307ca0f7420e8da90db61b6405a43dd898e280c4fc8049057615ac38d89f50e42234459c88a113da1b346d486b70d6a09bc4d0806d096e11fa1dbc3e5082a01521cac0d300aa0c9400784c714060c8c1f28da91b561b6c36c86a1083a105405ac10f13f20ab427c88d111b6224402589f500e61cac05a40d3811a034a0e5c38302cb126c3a840d3819e1c844688b3900aa0c942638a0307ca27e464e89ed07061d441db849a80ab023c19284c7140601546d5808d0e36072a02ac08d072a0c941f288d11672131c5018c9d13da0e0c20880cf13f2015446c8ac711a62d0419181cb15f20f740b28153094e12a406985cf186200220b2c16500d90f7626383dc82cb10641f28325001e131c5018c9d13da0e0c191831f05aa1ef40b2839f083a1d843a8859d15c10e560468325019e234459c84c7140632744f6805511b6224446c8ac7072a072a1eec49907890e561f2831f001e0c8c19289f907061d2c1ee81b7098e059420e84f90c4e07962ce83c482cb012438d825b13fa054426440cf8cde0f9202ac32508220f9433b81cb0a6a033c02a866f13f101560078325098e280c4688b39090a19dc46c8ac710a630f4191810f0472028c45e827100fe1eac5888811008605944fe8dab0ec20794184805482cb19dc00786a108322cdc20e40cf864a131c50183e50e061c1439f873d13da0e0c18e89f902ca36ac192816513fa19dc4688b3911b22b1c61e88d31682003c2638a030646043c11c839517621d942f083f30cc60894138807f0f9e2c4440881e50872000c1f580ce83cb13e40f281f082cb19dc46c885311a62d040078325120e0c8c08782390d42106420e840f174213e422e81730d9205940214395864a241c00784c714060c8c087823907ca0c7c18483f313fa1a8420c816f0839072e4688bdf16720c942638a0308220f944fa81cb0e7e1cf44f68383063a27e40398d83034f069c1858764863b1e1424687528397234459c8323001e0f9418f847103961e1418e839505aa0fa2238c32513ea131c50189f900e6069c3af431d91a22ce4469882b064a131c50183e50f0a171c3a9838315aa27b41d28d53193a0d6436f800884e7001c139886a80a303ec07c8050854b18f43698d208313071425380d382a6113c0c480d308ca009a0dac55f0fad02b61b1812f015906ce24586b483231e146e382d508e105be1cf82ad11b622444688b3911b230f427c8691034a31945e481b702de06441ef82c90e021b2436386db012d06962f085df0eb61d743808289054a06cc18e41a187aa12b2081c103038206940d08497036913de3698681151e14942108c6b11b21424282850b09a2178456384d287730ee42d744e78ad619d223bc51f0a46141c200801308ee358420641a78ed6043c208872111b6224422488d117be234c5a085050da62d1436d812f069e35f42828271064a03e43e78b11034e033a224c4f70bb60ab434b84f91642139c46c88d1089230f45ef810b1afa063c26f860d0685150635f8de28a7b126c1e243238ed60d1c191833e8a531234256415b82b612a2293c48d100114862e784a889e30e9401244e9874e1d22270c4a709c107a607381e889c3126403641e986da0bbc0f44475892e11d400344dd8e961d2424c88e4819316ac06444d9895a250c013449d898a127474184a8886b15ac5c54299886a102414c445b8182116a26bc3a109ab1afc19044d388720886423884b05a2088410844c793de0d1c263843f0e41131e26984c7190a27b2269cc8515a9132610983f2898f004c3a288d30efa004c47e871713e6054461243ef9b6a0fba213c691084d130e13f8e8e87cf287c50e850508410c36384830c828f17440a341358bca04d209fc505027d09f628b827c83030f9c0c044af8afe1732013c599004d12b62c9802689531654013415b82b6009a253c5bd004d127e2c8802682a7054c013415982b2009a24dc5b7004d12662dd8026892f181401344958bf2009a249c5f5004d12462f98026891b16cc013448b892e009a23ac601004d119624c802687ab1244013430d8e160c32016c73d0059051e2cf8146826b143409a413f8bb604fa13ec50704f902fe33f80be825704ac5a14037865200da029c3d500a505de28b817680731a8401c4315862a009212ac0fb04a903761a680dc880b10144b1422f8ac608ba20bc06b082d118634e8b2a88bf1cf4230445b8046135215dc56b05750f1e25b83c688b30cd42a144538b92227a224c671076111166668352887f2de41a3443199ee0d8a20ec6f3070d1066729832088231aa41a9440d9c6201da202cbf700ed0ff644483b087f7165c01343f98b36009a1f9c6810cc908ee1908077067a1b4c1d88353023208ec28483bd101a211c21c84c7105109ee19589ca8013002413d43e5801238b2007c009001d05f6004817c802b002400a421d80120872057c009015d049e004812680a300240284119801204621f0c009154905ee004817a84a3002412843d980120f921ebc0091c710f2600488fe878b00246f243c380122f021dac00913d10ece0048a708763002449943a780121e221d0c00915050d260048348870f002451e4367801215ea1b1c00914b50d6e004857c86a7002452643478012280219fc009139d)) (q (ReplayFast.packedGroup 6 0xf940078323013a00e420c805300aa0c7c04881c1001218f41f086b708260cf2004c05507ca003c191809d019e0ecc01c8d07081a126c2ea873d0b3a0d1c16d806906c6143411887ed001211cc1cf887d004a1e94101409191f615ac47280490f7a1f5c0d780f300d3012c26b403980a60f940348039081901a64728b668073104420c83e500a6239402a800f0646027406783b300920d1c16d83b1063e01a4253806d05aa00e438d8145067a059c0db86d30c7a02442f085df0e960f4c6eb8025193a1cfc475878d0fda11b45d44091801e014c253806d07ca0c7c191809d00920b5401c871b02ce105c0f7841900aa0cf436983190abe040c2ce80cf07660244382875f0c4623ac276889d18fe1e3428c847681230f943aa80550012046404882d7000d00e61f2800f00a6129c03682d50eaa2394191809d019e012402a831f06c600542828009040a00e408c8167025b0b5c0df4091894e01b404881be80730124350822d011a119c0038039127d01a62ce83b30e7a175428384af054a07140c2833d19461c6c0758363026a0eba029c323013a0504007806907ca1a84096804900a61d42004c055068e0b6c00483e118621cec697406982820f94096877d081a01540078323013a033c1d980690b9e175425683d509ad01a602a814107ca04b4191800f013a0c7c3be80cf00d20d8c0c883c502310646282843506a501a60348453028a0f6c3a84167822a3a720a2c55f009226940da414187ca04b43be840d00aa003c191809d019e0ecc1a382db0b3a172424c84bd097e1044283873d0baa050419e82a50641050602a83b30baa1044191800f00921a8438d847906c610642148135069d04b602a83e5001e0c8c04e80cf0766012418f87490b3a172425e84bf082204b4350871b045a11e42ec8363002a10a4003836b038202f465181af07c61c5c1c1840d004a0e9439f82bc825b1d242e484110932141c02a83e5001e0c8c04e80cf07660d1c16d83b1067a04b4012874502821c6420c831906c6005431e81c30ab20c2c21b8268828301541f2800f0646027406783b3081a175408c412d96d60f92067c7850322171427284fd11c9027602a809d019e0eca08fc08d07aa31b401384ad035a09ca04ec05506460f9430c811f06a602740a0875111ca13541d0804b07aa1ad4013812d095905060d3840d00aa186408f8353013a0f14012832307ca135c078c5d50c3a23bc44888e9105623ac5dd873f074a0e1c27c834705b60ec4087804b0ea20d8c1b88b210a1a04bc078862509e60d64056826109bd027602a811f06a60e1c27c81a7081a0c8c1f2859d0936106435f83a100960d8c308888f11162eec59c809c823f069c206805502820e1c0a1811f028a0f9402a8387068e050c253849900da167428b82db011a06fc01283a50e7e075412f816702f607c20b3c05507ca0e1c0a18499094e01b404681bf004a059c64e41f191d623a463f882b0a460bb41ac41d58e7e015428b834705b6003c1f284170d6e07bc366841904a205ec64e88eb11d2227463f86510a32148a0dfc26f19ae0b9c24f829082cf01541c381430932129c03686190d9a309c012861d0e3600520a1c73d0baa141c2cf8c59111e22344458c7f10f22ce428e858518621d7c047840b0806133c67f411f8282069c1f28143023d051626a80088287145c30c83c5011a14043a888e507aa13041e384228283069c2068055070e0f9419e81410f0a0ecc0b3802503aa10441e284f90da61a0c02a834707620c8c087800f04720f942ce84d5074205140a1888f11d631640d285d50ec2129c24c87030e0a01b41378417083207bc42441438da61a0c27c8145051207c463f88510f1a050c5698c4d019a06fc258840704ea11720a2c4f90da61a0c45d88c118fe1e340a1889115a6033462c86270bc205143f381bc83ab01541f2801709ad06ce2d585a906f6077c41941438f1a31fc369868315a6147c38287091a8217840a1416780aa0e1c27c833d0da61a0c1a382db0762003c11c83e5074a1cfc6b288eb11d223b426b8c7f0f1a20ac61e86ab002e31340f88289036610441af835902ce0bb40df85a90962148a0dfc4ab01b606fa0a0c055067a069c206838707ca1d2c1b888e5070600940a085c50e9106ce380828909ae0a8416686ab0eb209920a0c4a10da61a0c1d883b309f2359447588e911da1e344158c3d07820a240a084dc834f01541f28717067a32140098055004a1d141f28d070822069c1d9859f070e141c1a382db03aa0c820d3c3e50646003c2438190828b31340a18647058d050e62686650cc6089405c41418d06050c0a081450296062c26d8c4d058e191c2168662823f015426b40d38b0e25ec35a848b08ca0f54173800706fe047a05ac6db0a6d023e24288bd0a6e1d7a046c6eb0365015e05a86b480ab01541b8800f064a131c501832307ca06444fc808f11a22ce40468057193a22846d4804b0861015e50189f913da015c1e2883309361cf424288bd01460802046c00f064a131c50183e5064601541b8819113f2023c4688bdf1672034c208871b13ea01cc6be808d034d015e1bb805706f1034e02a8325098e280c1f289fd1b5610646828371064a23644688ac716722ea447b80db1aca0c2436483770ec21d94418873d09a209ac18e85e113f102d61ea806c80ab) (q (ReplayFast.packedGroup 6 0x12a409e8e21016e1bd40d4826d0ea2153456a820f0d6e0dc417d84290d9a07b410983150e7e128c64e414181ae38ac043802707ca1c9406b88d1167205020b4c76300770e7c054400385661d745ef8b3910f21cf42868cad030a2c541388b11000624a432d865d1bf20b045eb803a8007000c1f88168813328b4172809901ae021c01383e508d21cf4199416797b6136204cc2e5010e002404c849b0176173c06b8167070228420b3ca1b010e035c04c849b0176173c1078691001637a20a7c3d519e902ee0a784a9095a155405d40df8b9e25ba04cc027010e28b41d380df093623ec04c874b052a0b9439e83e5164e089436686b68133026426b40df804e13a204cc3e50131035e01383a70c1d009e2e08b6f004d00b63a2803e804f0b940168027010e00242e0816701c22b542b385c1010e0ac421a852b017a037c036841b0ea20a6c06b83710f720d2c33b8319065e0f620b3c08713dd038621a8cf4805b0b9401385c1010e00b45de8d4901be3a4c3a880e1073a0a545ed86ba805b28b4128808700121c8c4688aad1672234c01680270ace043c2e080e1041e002c4b787610b9e053c21585eb0002282a0a7cbf9095903862e0875119e6159c0a78277054d026659381d4805b021c00482510e46234459c8d7b004e159c2e081d50a562f6c25685cf08dd009e172802d0ac6021c2e08027116e02640b388eb01c228b20b3cb891c2e039638d831881c339b406cc71b1b0d009e5168087156a23440138b39005a158c2e0816701a714b404cc75103060e2c07280d8804f2ce4069802d0ac6170404384cb04c6009c254848b0b9e12540038099145a002c4b7409981320bba069c02d0ac6021c0698ab511a22ce40ea8a0314f62a1452e868b0c7e1d0416d819c81a7170429584cb04c6080a016c2e50b8200b445b80bd009a021c1a482510ea20dc40c180e511321c6c19882b913de0b6c175402d810e03840698317145a0944004872511a22f7c59c88d310f200b40b3c20f03d500b667981eb03be287c250834d0e7a1aac28688370bca1ba436682b3016a26a442c802d0dfe1ad2070c0d3010e00242e0825101c222dc05e8acb184503861288e1711a22ce400481d5140629ec5428a5d0c7e1d0416d874281a7021c004872511a22ce42e08317013228b4005896f0b9e12a425680bb84c6034a04cc5c119e6059c482408785ca060404c89010b92021c0d780bb04a236f40ab872911b622444688bdf155a236461e88d310f2004c08784a10712243c5028a1f1436288c0f3850d0ab613e449d8bc905c604cc217834309be32bc14440bb813224042e482e5010e36f40d78389030228945168a0504fe286c348872911a22ce40a082e50302026448085c9010e36f450f81af14362894348872911a22ce41c48a0504fe28b407080bb0bca25ba124c355051906d62e48121036a14b20efc72911a22f7c0718a3f14ba10bc2f1889a810f026448082e50302021c00981df0492114c117ca23045e1c92124c1df010e004c172818104a21ca44688bdf14461c64125422f91a22f7c12541df82ae021e68a83a701320e6c1cc822f01323a4c0ef89010b920e6c1c482e50302094412488b705f6021a124c20f0e52234459c8a2d03d710ac50f41df920217241c483d509b202ea0a0c1e712dd04860f8852c817717240a08d1481330b940c081df1d260924070856b060604840f781eb0e9a1d442ce88fb041214bc200841b0e320f64009872911a6234443c8bdf0132288c50f83af01d602ec09e8bc70e061d1455f8a1084a726ec37e8a0a84931d442e0849b05ca07ac38c8248813302643048c26849309245ef824b144509264688ab484632c9c112c8370ebe17545294203804e131425441238a1a1cf40e685e5024507c626c849d0a55077e0f5871903bd07ae3a885c1074e34520efc2e503021d4412885c10e52236c448859d1446079c1b04047808e30220eec5d10baa29720eaca290aee287a0e6cb5d0856294a0d7c0e1035d06d61ea84d8810f153c295808717b61ad438d82f711f207340ee41158662045412b41af883e099a0d6c04d066209720c0c2e505c206b41968c2103ce0c7c0da818103be07545168a1f035e0b6400941df83be0b840d68c21065a079c18f81b50302043c5128a2d121e287c5118a1b035e2814348801301f603e418388d311b609fc188850d10f222441c7893b1a122f220efc2e1035a3084196831f036a060417281d58eaa083c0f38a251436281434881c58e7e37a20dac3891a0506be1728a2504a6286a0d6c3bf05c9069e56d8008832318f436a8b2e830b067c5a841678282098c01384a9096e18aa0a0c52d0a6218b425b84ac823f1cf42ea8c8a81e3172407884d7020701ac3a88383023d03c608185c909aa0e841e187511a0e012c1ed838300ee0d8c1e48025001203bc27380f08207172456d40f380121c9204ecb5d0936027408188e50706002c3b18761174e173c25683d506ca1c6c079410396ba0592079c02914b1034e5ed8530819f077c440409d89361d5427440918b3a126c2ea81ea80d30df418182ff066a0a0c1b6405586fa02342c382e7000e05641b440538d9a092436980d3067900e61d586e5044a13aa007c507054900261f2805311ca1d44191800f013a01241f2831f007223ec16a80090526059c35089888013) (ReplayFast.packedGroup 6 0xc7c082872111b622441ba88d117be23645638507045e079c50f8157021e18840978a2702d6036c1a141578e2e00820a7c157004102062408080807f173c01f41418c7a19ec39288d11672234c1f684fb08420ef414740ab8a0e2d0405541238b3a129c24c851d0a3e01b4140845a815721e428f80ab0f8503de16d8c9081370ef443d407988da0ada010c02105c900fe24c81a08043008401f83a7145a009c18c890f143a288c5128d87144e1c8461f88d311b223440948b41102a30f45638b3907ca27bc5d486c90046322c73d87650e0a02841578c39059e07f440682cd0e020eb418d402382121c8446986c911b22b1c5d488d1167230f440a8b410c7a177c2f080230e0a1cfc0508c3903ee14cc27f82a318c1008e3b0830f09ed00860a0803f004e2874512868b0e42234459c8e93074e28b40108af9193a04a450283e513de01e401186ed0dd6001c23a8159029e0fe424c86b319e6026a03cc68b0e421b1c46d889111a22ce446988151682243c0f38a1f0ebe074c07b872b00f202840ff809680431c6c0104023984e056a010c03f145a1b6c36c8141004e2874512868b0e42234459c88d310f22d0448783a703ce287c30e872b140a09ac09189ef00f203a200fc023003e00844ad890682b7015c253838d0ea5054e1fe890682471d2409483890b3a048a0a0c03f144504c639e84e282531d2c3a484991201042e4ff845513f1037e1478385077a30e206cc43f0c6a36a40398c8a81af141c2d3876e80b30d94594403f85ca3a4c01f8059145a28941f28027143a0c7c1df871b144e361c06b80d90c7a1cf42838a051a0239b206cc389025101665128a2d004e2874749803f01ca1c8c4688b3911b22b1c4698059193a28140a0873d0a0e1d8438d8a270c7a0adc5d44059945a036401fca2d05ca016401f8a250d1639f201fc03f1449033e0f08226807f1b3402c803f1d26033c2288027143a287c50285050da61b6436d868b0e42234459c8bdf0dd202d4108884b0262123408583e5077e0b840e380de82631c844688bdf1672234c43c8a1f143a14142f2842b195a0fd421d83e707e20922085c72111a22ab450f890f05c6349c11583e681bf252c02b405985ca0d347498619004e243c50e8a25143e1a2c282872111a623445a088151672042c41b80df0a4e289c1f289ef0c7a1b242bc80a10262073c0fb80590481042e0138a1d0d161c844688bdf167214144878d8701be1cf42f286e9021504a618282fc819f033c17240df891a06040c584950926309c02b8007071a054c17740cf819e28b206bc48d01ae0f5466340cf9d26286c51280df041e289406f8619004e2874067840f055a234459c88d9158e1a5c48783ab075a04a43af85cf02b605cc283818e82e7173c30c84a503020644513415b906e18bc0c08a2682530eb41d58027143a243c36686d90eba09ac613810b143e060c0ad410b8a0a00ba06fc619004e287406782ad11a22ce4469882b16821a5c08587610db6037c5028763163a009c50e840f121e0b8c0cc81870a0e17ac189817304d61604142812883330b8c3b18619091a006c0cc823c81bf009c50e82ad11a22ce430c80cf0ec6173c3b086db1b0e2c742078697121e060428385eb01bd033e15688d316821a5c39e80ce8217009c50e840f055a23445ef8b3911a62d0434b890f0c321414085842b02e6033c3b086e90db614ca0adc5c70922056c06b418b8dda1bac0c5814e831f05cc2f485328317125400340cf839e1c14381840f15c22f8c0b985ad0d9200840674181891a053c6138180829f1bb4375800702b2053c1fd403f8e7e00fa0c3c50711e106160c28a0b06a21cfc04941858bde03ec0c341838a0e05cc0744181891a14a40adc3d508ca33cc036815b02a6113a0a0c48d029e035a070c38f0841037e0b9853281af124429440b7804e287204ccbe30019009e17280271449021e16e8447091e20141ae818a804f060404380270132004c56a8a05144e09fc33d863d0e320c42013c0990e320b9450f8a25030a02640c08319010e009c1f2872511a620540c18707121a1c0c4688bdf0026143406f853f098e02dc06b83af11b6224446c8ac7069a038405081f701b60952070c60f0a1a14fc21483af01d626142b580e11aae18a42ce88fb0e8e05044f241858132060c30d80128307289404c81810632009c04383e50e4a234c5ca8bd9098e02dc06f80d7002623445ef83af0a1a14fc009850d10f211440c1887b0c7a261407c83f7161203820c1c2db098d060638b8098828307bc5cc861f04de01240db84ed053a04e4126847c81af1c94469801314d6294c38b80d6808f1a2c39288d9158e234c16d843d08421454269804681af29b431e82db060102de1728027013209441a68087098e004c1f2872311a6234446d881517be224406b87071542243406f8a25143e286c05083af05962f2459081f7016d037e01381e681af021c01383e50132094439188db112223445ef88d3098e004c5128a1f1436288c0f3850d075e0b2c5e48b2117ae02de0c78a1f121e08bc08780f9046e06f204cca2d05ca035c043802707ca050404c8469144a36744758b89016e1c8a04cc0d7001602640a0808707ca035c06f88eb17121c8c51280b78cf61c6c51340998132050424d8c150836154429680d70242114c04383e50e36)))) (q (q (ReplayFast.packedGroup 6 0x2b144688b39001a013673085db06721c6c1b28c9d1c5100360108147017603cc02a839111a6308c0a98009158a234459c8b4106b6013424480950e3600342ce84a7093205dc036870505aa01641cf8dd711e60452006cc23020e173c006409587222b1446d889111a22f7c59c87c50672176c6218448801b00346188c6514ee0be44e64055828e02ec1c888d117be2ce4053805502020254082c109193a1b3402bc021066a0e4c56d84a71cc6015a04ac1010042029c19a83930176013438d83310ea2129c24c845900da39cc04a410180aa00840538393028e02ec1c88c1711a62d0408088d1167222fc1628a448203283c5088a0915be281a02ac021014e0cd40a380bb0722234459c804d020a2fac0738afd154e0e7c1e881010e36073402a41018662244412d40a7828e02ec1c888db112223445ef8b39004200240a980f303422b5405381010b3a042439f8c9d133a006c05181930df209ac308862714aa270c0dd80e88213332c71a4101809a06a419880dd80421d2408987508173040c01040a78e3600840a380bb01e6042424c84a700da239416a82050776167402681a102a600241c888db1122234459c825101ba040405380b917ea1cfc3ab8a1113da28240118a1281730cc456a815300120e444688aad1672236442988d30036178405c8c9d1a7e1b3410985ed04ad02e60048251142227b414f8a09140e284c27d84850171006e535801b141d0406232833b07fd037606e8100821300840a380bb01e606840d481530722234459c835b020e173c67880dd024a28444f68a090212281a083c4ad0952113408341a98042051c05d80f30205068602e812d8042129c24c806d04de04b202ec05d0041059e01083c5094e03de24c806d011a06fa079c39111a22ce40798a45091215bc5ae40f38722234c5a0825101ee03cc4e3827d137d03de4fc827d13e103ce2838abb06de1b12069ca0f1756327205dc0210176034c07b849b02ce04842a8819f11d62e2456d80f2833f051c7308191033e332a0b3c0f70936034c00580bb028e0664004815315aa1c944688b3902ce06846f18ccb033e006a0d0c49b0332002439288d11672002c010819d9c6e040e0818e0282cf002c2a8871b0a5a38dc131852081ef03dc0b3419995b60082045c02108a6022a0b3c0d30016051c004872511a22ce40c581671cc217540c8418b8e4a23445ef8b390341059e010814701a6002439288d11672054c00580bb08a214d42a8845311ca036447d85cb05aa196410280a70e360c6471b80e30bd608a42ea899d14d627e4536828f071e011a06cc4330041034e0a38021031602ec0a380d30a7a051c004872511a22ce4469834d08a21cf40b38225039a036439780030671059e0a380090e4a234459c871b063204c40ce8a6e81a700841c18165028e002439288d1167200841c180bb01a60662054c021070602a2069c73d00420e0c0a3855101a623ec0b4871b0baa3324536839f167902ee01080bb002e03dc38d8166833f0e9404e4167828e002439288d117be2ce41b3819f001606a424d8166835300240d0c225039a1d74678838104a5059e29581670a59067e0a380210706063c0ccc03b0399063e0e5802081ef00841c9833515b6398c47d40bb8176063c00481470e4a234459c88db11221f140cc83670a5a0f1407b81f08333051c2ce849b0e7a08c40e6872f0eba316205dc147031e002439288d11672066473081910b9e175424d80ba8333051c39288db112209440cc859d0936067453781b114750676368811f158906660a383c4831f09440c78d051c81063e1288239028e23644688c3d1672063c730805b032202740d286bf1a4506461238a0e831f00840c5c2df11f60f12067c9cb1392033c4dc418393ce316c53e4181948e0ba40144151801227fc4f68d550e4901e600489fd02a236ac1f98b3d18d6067c03c40cf85b63462022c045019e34fa0adc15b084d05ce06286e705e60a2c1bd4029949615bc0144035806a00820b0c067149233042d28947141212244ed415b818a046a0abc72711a22f7c27a88d31682035c0c38aad05b6055c43d401b8e4a234459c899d0d162ab404983a507023274693801b016a03e429c80e082b303e428140f781ee02244688b391aa639842f28a58828f19bc01040fd92fe18ea07bca19142a282c70a86d108bd02de1688026805b175c0998620804f1f4c14780fd0391008617280b7005a008401383e5098e004c0a980f7144a1c944698b41143a141c40a88d1030e288c1218a271a96147416d863d0796130c0e840f780261af41f2872511a620545a08153098e004c50e80d701ee1d14550859f1b1e147451284430d16028207bc3e502a61c6c07b405f995e017a07bc72511b622444688bdf11a621e45a080f7028e288c12181e7143e2b7c0b08584828f236c44888d117be234c5a08a6b028e29520abc6c9061900f60a38a6a805b0b940ab80b700420f940098755004e00f456a802d0e320c64393827911a61cc443d414f80ce1f6c50441058712113c103821a816f0b9451280b7029e00840098027020a2874283831314462814345874505c61c842ab84570842234c468863d10f22f7c513871b121e141c0f383ef143d04160a780210026009c12140b7944a008438c8389016e053c511802100261a2c22b80bd05fe) (ReplayFast.packedGroup 6 0x1cc2f085df00b220d453b89c913f6278c62780cb0d860eac0ec80de80b3308c46988150d7e279c0bc89cc805f00341ec8dfd11a62e5401488d11672205466c8147158a0f64017883515f214f2017c147158a0274010838307b2007c0b283ad0756175408580e318620b6c135819713cd00a60068cd9028e00a4017805900821cf42ea85e514a601841cf807e80c300841c188ab011101660148147001a00bc1ec872111a6205405d85d519b2236c5c7801d11b22b1c5a0834d00b201843b989c913f6278c082882d18be29d4145815d0225018602c8029028e003401783d90e42234c40a80bb0baa336446d8b8f003a0d3403089b9136e07f408280a10d96033a030c0590052051c006802f07b21c8446988150176175466c88db171e00745a0834d00c21c0c3828707020a048a030c0590052051c006802f07b21c844698815017617542ef8cd911b62e3c00e88d116722364563848500c205e4082807880c300a40a3800d005e0f6439088d3102a02ec2f085d519b2236c5c7801d13a60b6c0a0810513c901660148147001a00bc1ec872111a6205405d85d513b604146608a4900ce251a017c029001a33641ec8147004201d40c78dfd0e7a17542f585e911a62344535892313f2278440a8b39090a0162014c02900c200bc020c021070604a402e84a7093201b41378cc906da0f341e7402f828e00a40068cd907b21c8446d8b8f003a23445ef88d3102a0d3405d80e701e605dc4e189c9137226dc0208505167222f40174177988627744fa817914a903ce0a3800d00520f6439088d3102a02ec0308cd911b62e3c00e88d9158e2d041a680e701e61c0c3828707020a05b409189b9008226da0b6ca750da62c4a091c12302f205366d5894713f9048e4e98b9d09de044e0d98c02820b051c0b340f399b20f6439088db171e00744688b3911b22b1c469881518d6028c38d807913ca29d40fe84251395039e39088d11672074c46d8b8f003a2ab44698815148e27cc4ed8c6705b6028404980a300a902ee5358a45138e27e40bc89e080c300341ec814700521c844688b39069a1cf44d48763073e0184044c021154e3324073819480c30f6466c80e30e42234459c873d04321d8c46d8b8f003a234c40a8061148e27cc4ed83ad00b30b6c02ac26b032d00a60108383001a0f6403a8dfd11a22ce40c7873d02d100360068055028e02ec04488d1167239840c885db00b62f7c46c8ac711a600a4079868b1cc2177c2f08b41172a0d9464e8114801b016402a800d028e02ec04488d116722f7c0898105028e015402c80bb0112234459c8113155a236456388d310562d045ca82390e360c6406985e10bbe048c0a481151aca09ea0a4ce7f1411048e06985df0bc20c640808115133a09c410087f70fc201c639f8d651a7e349c17183a500e104565ec8a111376284c36980db171a11b40648532822717542f28a0f14a6359438d8a6c80b3051c05d800d00aa044c04488d100b22f7c59c810480b301540a380bb0112234459c8cf111b6224446c8ac711a62d0400680210726044c02c80a70e0a1cfc50889bb0d16311438d81250da6313409187508227022439e88d11672029c7224059888a15bc0e28a0880ab00840068335028e02ec244805917d602f40738aa7073e068439e850700aa17542f289c714a60cac03fc71b167a29b202ac0210ec623ac63f835715b500360a380bb0012054c39288d116722f7c02a800d1cc2064402d81510bb6060403f80f38e3606ac084407f8d16398400483650d7e01fa006c0550176051c004872511b622444688aad1672234c40a8021069a122456280730bb600342a08a58801b051c05d80090e4a234c40a88d116722ab446d889100aa0d340108489158a01cc0a9800d0e7618d43ab8a770e361a2c03f400d80aa308c0a380bb00121c94469881511a22ce455688db112201541a6802109122b14039800d08a2054c38d831906ca1e7c03f86bf0ee6025627b8a7480ff29dc0118a7c80e7054c0048c31139a27fc16d86550d1e317c622828b036606e202ac0bb028e002439288d117be2ab459c88d302a608e404a8ad500aa006c03f8109133a1cfc64e83a901461b4c13887f701e601cc6f1817d0bb61d7452081f509f6089a079c0091c8e1c9203fc147017600240a9809515aa015400d86ab0e4a234459c88d9158e234c40a8b4101e6173c2f085df02021c6c083873f133a01e403f82011af204f43f084a902921674569407f828e00240a98ad50036041c39f83190bbe178439288d11672236456388d3133a01e403f8807193a1cfc41588150eba1b4c0f1835f14ea0dcc27d8264820f0c6450889ed14261b4c01141018e4a234459c8a091aca329a00dcbf5003503ce04a80bb028e002439288d11672234c40a8b4102a633c405387050e7e28444f68a091376053434580a118060a2c0d9405580121c944688b390e7a01542ea80a703150156004872511a62054522850700a9029e38d8e36812b02ec0a38021069a12240d0806180121c944688b3911a6205439e850700aa167c2ea819301561d7c5c080b480ab002453589c713f22bb434582db18be05b4030400d828e02ec010839111a22ce402a8ac5001a0cd402c8e610baa176c19c8199094e126403682d504161c6c0d6405980420e4c5e681e917d500360a3839100aa)) (q (ReplayFast.packedGroup 6 0x41c0c28655012d008e3458a9311a62e5440a801f11a22ab459c882b01461214049826b051e09c44188b810fee01c44f68089141100764688b390baa2d7430e802f0add006e5fa8a0f0036024c1d28c9d0a6a0002005c68b0012051c54988d3172a205400f88d11672000c56a800d0042012c00d814700122a4c4688b39013a0e9401081470016012c0048a9311a22ce404e801d0936332c0ce401d80122a4c4688b390d16234c5ca8815003e2f7c56a85d50d16023c1d28a0b0a1a0564070401b99e2294c2f2801a800700841c1800d028e0074001883514ee29ac0118033066e09441c88a3711b2234446d84f9187a2ce44488701189e0b24400839f07be16746614023803a000c53b8147106a00243b9802307b2278c6fe8bf311b2378c56386850e3629d2011ca770e76051c5358835004208e4011818f09121c9446c88d1187a2ce46278c311bc600a434b84f9034900a653b873b124e1c6c3cf8094804729ac08f80e50461000e00e800d028e0084001802300660cdc5818e9517d607bc05e86bf1476292c01b8be280471a2c1a680091bfa234c5ca8815158a00a46ee8023003e1cec31a8dff014100a634580091bfa234c5ca8815003e234459c8021070607e40b280090d161cf408580e30051000e00e800d00420d04001803316063a545f581ef091202f435f8a3b013200de3848426800700740068009028e0d3454988d3172a2b14010868b102a007c1c18003031e122401187050c6a02840fb81ff03ca13fa011c68b1526234c5ca8815003e234459c80a3090a22f4135828f106202245f740039526234c5ca88d116722b143458815003e0d0411c810f021604c42ea811f16ba30c40b7871b0006296200ec00d00b2015400e805913c60ca41ec814714d6249c1a6800d021e37f43b989fb11a623644688b41102a2b1c59c8aad0046063c04d80a5148e29d40b686d303ae313410f87030e12191c01b83ab075a057c61c80b704d620c40b94023828e29ac1a68023005e291a02cc01d00ce002402c4067828e068400e8a6b069a0034010803300ea0e44017848880b3051c0d08a6b069a00840118489005e1c92011c14714d61c944688b3900b10076006801d004601540044023803a0034011805580422c0c141866105ae0b9a011c147001a007402a8a9311b62244469881516822e54345834d021e008400f807f031e026c05280670e061c1403c81cf014e028461c802303fe01ec03e85df012d029e0a689d280471c1454988d11672236456388d3102a2d0434580a1187207f44f286d30046036c29983ad0ec901e60b089f280cf2a4c46988150d162e5400f88d11672236456380a3090a22f4033826b051e01e44188088814b008407b83c4813700841c18188811320545a082db09f60ef461c842102e60e3a033ca9311a620543458b95003e019a03fca9311a620543458b95003e234459c834d0e7a038c017805900cf276c01489f280b31cf42ea8021070605a202aca9311a620541a6892313c201544fc82db03fa1b1c0e8405593c22d045ca802100662b6c03a8b03146a167452281ef0d2900a654988d116721214556868b05b611ec0fe829704d6030c356401d80420e0c006814703420074004803300ea0e44244875111a2141c039859d062628d200eca9311a206841a68021003a00bc0148488805f234459c88d30baa0192014cb3900420e0c0c7873d0baa05a200ec021070600340a3801d006601d40d08a3509121d44283859d062500760a38a9311a22ce45fa8485155a00344fc82db08f6007452981db051e00a409683c48053248c4688bdf11a605641c78300803b051c4fc80210096051c5fa8a93004212244688b39124600743af81a1152623445568b3908f612144698b410bd2035c299401d8e362eaa006c029001a33641ec8147003a2844394873f074a234459e8b3914ea016430e401d801a33640a38a9311b62e3c4688bdf155a2ce44698029005e007402a80670212327439f8d3f1a4e0b8c1d288a10752000405a886d01da27741c782170135019e66c8a9311a2015446d8b8f003a2ab459c88d9158e234c5a08b9507b214d403385e10bbe1c6c08081150e7e26746b28d3f1a4e0b8c1d28c9d00020a3c4f2821701da0ef4070406799b22a4c4688b3911b22b1c1ec838113aa1c6c71b81250e061a1a032c73d0b3e22f40478b81015500be0068cd9028e2a4c4688bdf155a2ce41ec8029005e002c2428055013a028c45e83a5051e242c4ea89bb00ca332c5058cdf185e14ec287851100cd0196010839300ca08a43a840658016029a02acaad1672271c50780d31cee1c6c529402f99b237f456a816311a623445078a11121627b44ea89bb136a205459c8aad00ca0284051848500a900a6014800d19b20f640a3802f14ee278c39488d911a22b1c59c8685186229d402cc71b1bc500be014800d19b2051c54988d911a22b1c5ef802f0d7e292c53789cd00b21c6c4c78a5880e7141c2cf80a4805f003466c81471526234459c802f005200840fc8ac5013a0e7c553866100e6175424d87fe80e723445ef8aad167223645638cd9186224bc4e680590e3629644b58cdf0e0a143c288853b011e019e10b82d080b30f641b2879f030500be006814707b237f44698029158a236c44888d1155a2ce440a8b41069a33640178ddd02a6) (q (ReplayFast.packedGroup 6 0x251c3a886fb0b3a126411f81ef0cae1582015c0011af600040108007006200cc4e8800d028e00bc5278a7b005227ac194892111a22f7c55688d316821a2c539893702ce1c6c50c8a5d04f20b8c62180f515c62e84064802b13b20afa018c00d028e00040178a4f14f600a44f583291242236c44888d1155a234c5a0800714e624dc01081a3147e35ec36484f902ce118450c82e315b6167429186270d8e04cc0b584de801b051c000802f149e29ec01489eb0652248446d889111b22b1c5b888d316822344345800714e624dc0108adf0a0e167c22b8187147e155c1ba80330812274406480c1001a2a0406d81fb0d92175c0dc400d97be00344e8402f8042001c1c98165000229ec01489eb065224844688aad11b22b1c469868b000e24dc010802f1502101431e8685043e251c54286d5002e01d42288033143227443a282e30d7233a43ce843d08720e8c0768220805f00040108007072600bc6fd89d0805f000453d802913d60ca40a3892111a22f7c0068a7280530084003839300521d4401083350726398c2704029800e008419a800114f61a2c0a38a730052293c12284568053000453d8007028e29cc010802f13a23a6c0148a9311a21afc5ef8a850dfa005c0458a5c805f008c003402994f6274474d8a9311a22f7c006c6fd0e362972003c0011af6000453d868b1406051c1eb88d3102a0b6c0048937001a00bc527800713d6058c0fe82970d8e0bc40668062800f051c0008a7b001a00bc5278029021e1a2c50183d711b622444688bdf155a2364563885311a620545a082db001229cc49b80210682068450c8d79006228fc024803714ba09e40bf80b317422a04350822d0d9203a404684df0086001c60680bd038209ac65180eb13b100de0248a191af20d0416d8a7b0d1629cc49b855f0e362a045ce80db0d8e03a40a58043017a333c09b8037036e03ac2ce86b10c4211043134043976a17f432b83b8806f01241a0810f026e03fc07589b10d6212a41d185cf012d00c6345819b0966056c210402f8052008424d801d086a380a014c0010d16280c0a383d711a620545a082db001224dc01489eb02c607f414b82f102e200bc527818700c500be0a3800114060b6c01489eb052e002434583d711a620540fe82f102e2058c08788d117be29cc49b80210a2e012c52e81dd014214346da842117ae03443208174805300043458a03028e0f5c46d889111a22ab4469881516820b6c0048a73126e00a452780d70a0e115c2cf80c50aae00b41ba8443005e29740ab8745014100be08789370a6a0b3c013402980420d0408786ab0002280c0a383d711b622444688bdf155a236461e82db001229cc48d804b14ba07741d780eb005215ac0248139036e0f6c65c402994ba143409781dd126e28fc0ef84f90ae62c845e484f300be0a2426f400d8002274453d868b14060f5c469881516820b6c0048937001a293c06582f91ad900360008a0314f61a2c0a383d711a6205400489d1001a068450c80c714e623445ef8aad05b624dc24d801d01b2297443383a301722a0404280e8803b126c0108103002d003600089d114f61a2c501814707ae236c44888d117be2ab446988151682002453986fd15762974527800d13d6006c2a8871b04662a02006c00114ba051c53982db14f624dc01086c70036114438d84531502239431e800d0ea228642ce8745005a0dd4023401b80421c6c00b400d80420d341c181d10ea207bc47d826f082d000e0c7800280170a0c06a820d00d61aec25784648007126c0da8e028003000c00681470042002c508800100b623ac5c4801b00660e4200dc0090036039439140018016000c50883a50e7e051c535800d021e0084014803304a2008c1c8801d1bd2234c46885db0bc22ce455688e10d9a000402b897c8053002c0018a11074a1cfc0a38009167a29d438d801b9bc60e02005c003001a051c010800b0066006c1c888d116720134562401b8036000c0058021072600340198337004600c41c888d11672028c46c8853005e1a2c087801d065222f4242826b0f4e010c0148d6511423274366803700ae1c6c4ee403782922cdc51c402f80360034005800300462a4c4688b3900420e4c01983370062028c55688d316822e54087801d117a1214017828f15b6167401b83a51142000464e4037921628245038695062607cc1de40318e061c1439f8a09140e2f8c04f8426805f2a4c4688aad1672236442988d310561a2c05188bd090a0a3c135827117021e9c3fb8071008600a65048b37140d008e018802080370084006800b0066000c0878147141e28d400d832913c2007c1c88a4511a22ce464e8adb0d9a167402b85070625007e01088fd068a2b6a00dca0f05c6248c54988d311a22ce4556801a80171a2c001800d021e051c0048ad51526234c4688b95102a2ce4556801f0036002c2358e610baa00a40a880fd0472008a014c19f09361554090400b8016051c006810f0006002456a8a9311a6234459c8aad0d162e5440a801f00362d0401481631c6638144f686ad0d962e8461c80628053051c0018009152600340878ad511a6234459c8aad0d162e5440a801f0036002c00e88db112223644298b41004208e41a080230e0a1cfc4f68a09033602840e78c39140e07dc0ff804909fe16743a4875101ba0e5c1ed86a1028a) (ReplayFast.packedGroup 6 0x210cde001c0058005001200041d9807700460cfc00185d5007e126c6634003800e002c00280210012000403b8075004a18744758823000602bc1d283b5024e0c9c571871b06c5002e000835300060ed4010800707260c841ec8b6700ee002c09380250e7e0034008833d0e36005400740118da604ea007c00700020d4c010839316ce002c012800300ee0034057861d11d631fc0078adb066e1674122851e801f0ed419f871b096a0d8a006c02107262d9c03b800307b20ed4384850506c61c6c19e86d308963592005c009000e000c010800d00ba010427084a7066e2c0c104800b17d500360038001004200241c98b6700ee0d4c1d9859f0a0e01cc4308ac300420e4c5b380770baa1cf41a9859f00d22fac09e83370f86018443c839f0c91002600084d6800f00840068d07000e01dc0068003001200441e48363002a063c286818f0e7a00841c1875102d2167447d88e90102335a006c00706a60d1c1d98003076a0ec40108321001a004c2cf85070e2e1c64642833d06c60054012874502a90036003832106a60d1c1d98003076a0ec40108077001200441ec8363002a0f24282813f067e003404d80a500a60cf410f8bb31752118c1d583ad114e10dc167828e801b141416d859f028604d4037801b1135002600384d68007000400184d6800b2bfc010400380020c84004833d0c7a0c64002836307620084006800300ee004c0a38d07190a14341d9801506a6009409386c70b3e1d143ba8299046a087443d81c3086e006443088a701f603e41a386c901ae12e2001c00500020c84004800d067a0d8c01086d3001e105400a8017003215ac1a382db0006143439e82a4802f00140108415002a0d8c19f80f508be126c0c78199004a13341a3400f8eaa0004004833d064200141b183530a0a051c1d980150162068408c400d80020cf41b18021070e005c1a981470766005410a40098002135c00686a10002051c1d980210e2e01dc004800f06820124078856b057601b423382590ce611f2007c3b3000a0d8c010833f01ea003c24d818f034e03bc012400f800a0d8c155839f074a02a40124009828e1c5c0008077001a114400280150766196c1908363076200841a98505001e360c621853f01f20cfc00c834700120b6c00d81a1004a1cfc45083a508e623ac47486430c820e3c411882b058e1fd469f87df008a0aa408b401b80020ec4010873d0b3e006c3f6847310fa23ac01283830319006e39e83f7071e161448e808e801f00140008353002a0ecc1b1886f177623ac450802500ca0682006c00109ae00040a383b300421c5c03b800d021e003c078801f11ca00240b28001021e003c00f834705b60ecc1c384f9000a094400a83630a1a1cf431c801d003621ec437888d164202b200dc001000a0d8c12883b3070e13e4087800f003e0d1c16d801d0a1a1cf431c83210c86190400d802500a200ec155401d8e7a0eac36d82d305460b0a00dc8a101de23ac4768051104630f436d8dca801f00041d9838709f20014128801506420d8c1d8823906a605ec0078505028603e40d08025114211cc475848310a21e9c6ec400d828e1c5c0008077070e0ecc0028363067e03d4007800d0002008456d807509e20242006c02100020e1c03b800506c60cfc07a800f002a0ecc19083470012007426683af05560094437839f0706013c006400f80020ecc002836306a6050c6c181a11776043401240058002135c00d8021000a1c6c0458016800b0004190802100360e4c5b38027076601dc19a853504720d4c38d833d063200a4228800f034201dc012873f06420cf431e86d306a60ec40938c9d007223ac47488ed11de22743c687ed056a30f444888f71752313428480051c1a08ea007c6d30e7a1754007859f127a1d7a014c00100420e4c5b38077070e0cc401083930ea20cd40a184e105aa093a013c0350037051c38c800109ae0046000834700220ed419081fd07b201dc1d983b10012058c16d801b06a61c6c19e821f0c7a0a1c5d488a7115a22bc40a8d691122209c364817905ea2b7404180cd0a361d6c3fe401b80020c841da83470036154438d833d0da602fa008c00100220d4c1a380090e36000403b833d0da60b6c1d983b1064218f400781a1004a1cfc1d28d65058623ac1118817004e1fb2007c73d0baa003a013cd7902390046355800100ee0ecc1a383b100420c8400482db0e360cf400b83190da618f42a880d9093623ec39e85d505021d7c15288eb11d2144c3c6882b0c5231340f786c7082e021c1378024801b21e440a800100ee0ecc2ea873d09f20b6c1d8800d0a261b1c1e280250c3a133447788910c4a187c088858305e60bd42fe828b0021003600080770766175439e82db076221e443d83c5004a133449d80ed02350006010800115fe001e0038029028e0004006800906321c8c46988d9158e23445568bdf11b622445ca8bd91682002401084c700261d5438c8279190a2b540a7802714aa284401e87da804f2d042cf81870256167c1ba8d8f157630e4016802b173212ec013402b8686137c06d8373142500360048001098e004c52285070e320032014c717000100365358923148a2a84529868b02ad001e0008d07004100060008a7b0d1600840038393005227ac194892111b22dc40178a4f001a00ac540863d043e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172510 : (runProg 6 (evenMask 217) (s2172510,get4 s2172510 0) p2172510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h114 h120 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172510 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z4060,Z866,Z866⟩,Z1693,Z2419⟩,⟨⟨(R u71 Z301 71),Z3746,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4157,Z1057,Z1057⟩,Z1852,(R u56 Z2652 56)⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R (R Z1319 u89 89) u122 122),(R Z2062 u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,Z2280,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,(R Z4093 u32 32),Z911,Z911⟩,(R Z1742 u114 114),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3782,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),Z1905,Z2683⟩,⟨⟨Z557,Z3922,Z557,Z557⟩,(R u27 Z1377 27),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4000,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1545 27),Z2331,Z3337⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨Z975,Z4113,Z975,Z975⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨Z425,Z3831,Z425,Z425⟩,(R u71 Z1153 71),(R Z1952 u118 118),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,Z1418,(R (R Z2193 u44 44) u59 59),(R u57 Z3122 57)⟩,⟨⟨Z771,Z4021,Z771,Z771⟩,(R Z1583 u91 91),(R u126 Z2367 126),Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3707,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,(R Z4133 u114 114),Z1006,Z1006⟩,Z1828,Z2613⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,(R u57 Z1226 57),(R u71 Z1999 71),Z2821⟩,⟨⟨(R Z630 u69 69),Z3961,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1457,Z2259,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4040,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1635,Z2392,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z4079,Z876,Z876⟩,Z1701,Z2424⟩,⟨⟨(R u71 Z309 71),Z3757,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u54 (R u6 Z1073 6) 54),Z1880,Z2656⟩,⟨⟨(R Z524 u91 91),Z3908,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u27 Z1327 27),(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨Z682,Z3988,Z682,Z682⟩,(R u126 Z1514 126),Z2300,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3589,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,(R Z4097 u32 32),Z925,Z925⟩,Z1746,Z2462⟩,⟨⟨(R u1 Z370 1),Z3787,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u6 Z1918 6),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z566,(R Z3926 u114 114),Z566,Z566⟩,(R u27 Z1384 27),Z2161,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,Z2340,Z3352⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨Z990,Z4117,Z990,Z990⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z434,Z3839,Z434,Z434⟩,Z1163,(R u7 Z1967 7),(R u56 (R u54 Z2766 54) 56)⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1424 u91 91),(R u123 Z2206 123),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z781,(R Z4025 u114 114),Z781,Z781⟩,Z1614,(R u126 Z2372 126),Z3410⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4139,Z1034,Z1034⟩,Z1837,(R Z2619 u59 59)⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,(R u57 Z1234 57),(R u71 Z2004 71),Z2843⟩,⟨⟨(R u6 Z642 6),(R Z3965 u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1477 u89 89) u125 125),Z2263,(R u123 Z3242 123)⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1639,Z2396,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u114 114),(R Z4083 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1710,Z2431⟩,⟨⟨(R u71 Z313 71),Z3762,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1886,Z2661⟩,⟨⟨Z528,(R Z3914 u32 32),Z528,Z528⟩,(R u27 Z1334 27),(R u57 Z2080 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z694 7),Z3992,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1519,Z2311,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3598,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u91 91),Z4103,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1752,Z2473⟩,⟨⟨(R u1 Z385 1),Z3803,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u54 (R u6 Z1924 6) 54),Z2726⟩,⟨⟨Z574,Z3930,Z574,Z574⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R u123 Z3088 123)⟩,⟨⟨(R u71 Z730 71),Z4010,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1562,Z2356,Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3654,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z997,Z4123,Z997,Z997⟩,Z1799,(R u54 Z2547 54)⟩,⟨⟨Z443,Z3858,Z443,Z443⟩,Z1191,(R u7 Z1976 7),(R u56 Z2808 56)⟩,⟨⟨Z613,(R Z3953 u32 32),Z613,Z613⟩,Z1432,Z2251,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z789,Z4031,Z789,Z789⟩,Z1622,Z2383,Z3417⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3719,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,Z1842,(R u123 Z2638 123)⟩,⟨⟨(R u27 Z480 27),Z3886,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1291 u58 58),(R u56 Z2019 56),Z2847⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,Z2267,Z3246⟩,⟨⟨Z847,Z4051,Z847,Z847⟩,(R u1 Z1653 1),Z2404,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4089,Z902,Z902⟩,Z1720,Z2435⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3775,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),Z1895,(R u56 Z2665 56)⟩,⟨⟨(R Z552 u44 44),Z3918,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u27 Z1346 27) u59 59),Z2126,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z701 7),Z3996,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u126 Z1525 126),(R (R Z2327 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z4107,Z951,Z951⟩,Z1768,Z2486⟩,⟨⟨(R u65 Z405 65),Z3826,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z578,Z3938,Z578,Z578⟩,Z1414,Z2183,(R Z3104 u122 122)⟩,⟨⟨Z746,Z4016,Z746,Z746⟩,Z1570,Z2362,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3663,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z4127,Z1001,Z1001⟩,(R Z1823 u44 44),(R Z2565 u58 58)⟩,⟨⟨Z454,Z3862,Z454,Z454⟩,(R Z1214 u120 120),(R u71 Z1991 71),(R u56 Z2814 56)⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,Z1450,Z2255,Z3226⟩,⟨⟨(R u1 Z800 1),Z4036,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1628,Z2387,Z3437⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3733,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),(R Z4150 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,(R u56 Z2648 56)⟩,⟨⟨(R u27 Z490 27),Z3900,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1295 u58 58),(R u56 Z2028 56),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u70 Z664 70),Z3977,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1504 u32 32) u62 62),Z2272,(R u126 Z3291 126)⟩,⟨⟨Z856,Z4055,Z856,Z856⟩,(R u65 Z1670 65),Z2412,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z4062,Z868,Z868⟩,Z1695,Z2420⟩,⟨⟨(R u71 Z302 71),Z3749,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1874 u5 5),(R u56 Z2653 56)⟩,⟨⟨Z507,Z3905,Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),(R Z2063 u120 120),(R u57 Z2923 57)⟩,⟨⟨(R u70 Z676 70),Z3983,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1511 126),Z2281,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z913 27),(R Z4094 u32 32),(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1743 u114 114),(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3783,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1909 6),Z2693⟩,⟨⟨Z560,Z3923,Z560,Z560⟩,(R u27 Z1378 27),(R (R Z2143 u44 44) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4001 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1546 27),Z2333,Z3339⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨Z976,Z4114,Z976,Z976⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z428,Z3833,Z428,Z428⟩,(R u71 Z1155 71),Z1958,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1419,(R (R Z2194 u44 44) u59 59),(R u57 Z3123 57)⟩,⟨⟨Z775,Z4022,Z775,Z775⟩,Z1584,Z2368,Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3708,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1009,Z4134,Z1009,Z1009⟩,Z1831,(R Z2615 u59 59)⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2000 71),Z2823⟩,⟨⟨(R u6 Z635 6),Z3962,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2260,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z4041 u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1636,Z2393,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4080,Z882,Z882⟩,Z1704,Z2427⟩,⟨⟨(R u71 Z310 71),Z3758,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),Z1881,(R u56 Z2658 56)⟩,⟨⟨(R Z525 u91 91),Z3911,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u27 Z1328 27),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z686,(R Z3989 u32 32),Z686,Z686⟩,(R u126 Z1516 126),Z2302,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3591,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,(R Z4099 u32 32),Z928,Z928⟩,Z1748,Z2464⟩,⟨⟨(R u1 Z373 1),Z3789,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u6 Z1920 6),Z2700⟩,⟨⟨Z568,Z3927,Z568,Z568⟩,(R u27 Z1385 27),(R (R Z2164 u105 105) u122 122),(R u123 Z3083 123)⟩,⟨⟨(R u71 Z726 71),Z4005,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1552 27),Z2342,Z3353⟩⟩,⟨⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z993,Z4118,Z993,Z993⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z437,Z3840,Z437,Z437⟩,(R u56 Z1170 56),(R u7 Z1968 7),(R (R u54 Z2778 54) u62 62)⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,(R Z1426 u91 91),(R u123 Z2213 123),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z784,Z4026,Z784,Z784⟩,Z1617,(R u126 Z2374 126),Z3412⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,(R Z4140 u114 114),Z1035,Z1035⟩,Z1839,(R Z2620 u59 59)⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,Z1269,Z2005,Z2844⟩,⟨⟨(R u6 Z644 6),(R Z3966 u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),Z2264,(R u123 Z3243 123)⟩,⟨⟨(R u65 Z830 65),Z4047,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2398,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4084,Z898,Z898⟩,Z1715,Z2432⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3763,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),Z1889,Z2662⟩,⟨⟨Z532,Z3915,Z532,Z532⟩,(R u27 Z1339 27),(R u57 Z2081 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z695 7),Z3993,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1520 126),(R (R Z2323 u105 105) u125 125),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u91 91),Z4104,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1754,Z2483⟩,⟨⟨Z391,Z3816,Z391,Z391⟩,(R u7 Z1130 7),(R u54 (R u6 Z1925 6) 54),Z2742⟩,⟨⟨Z575,Z3933,Z575,Z575⟩,Z1395,(R Z2169 u122 122),Z3095⟩,⟨⟨(R u71 Z732 71),Z4013,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1563,(R u126 Z2358 126),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3656,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4124,Z998,Z998⟩,Z1800,Z2551⟩,⟨⟨Z448,Z3859,Z448,Z448⟩,Z1194,(R u7 Z1977 7),(R u56 Z2811 56)⟩,⟨⟨Z616,(R Z3954 u32 32),Z616,Z616⟩,Z1437,Z2252,(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1623,Z2384,Z3424⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3721,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4146,Z1043,Z1043⟩,Z1845,(R u123 Z2640 123)⟩,⟨⟨Z481,Z3896,Z481,Z481⟩,(R Z1292 u58 58),Z2022,(R Z2853 u120 120)⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,Z2268,Z3247⟩,⟨⟨Z849,Z4052,Z849,Z849⟩,(R u1 Z1655 1),Z2409,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u27 Z903 27),(R Z4090 u32 32),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1721,Z2437⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3776,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R u56 Z2666 56)⟩,⟨⟨(R Z553 u44 44),Z3919,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u27 Z1347 27) u59 59),Z2135,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z703 7),Z3997,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1526 126),(R (R Z2328 u105 105) u125 125),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4108,Z952,Z952⟩,Z1769,Z2487⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3828,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,Z1415,Z2185,(R u57 Z3116 57)⟩,⟨⟨Z752,Z4018,Z752,Z752⟩,Z1575,(R u126 Z2363 126),Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3665,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z4129,Z1002,Z1002⟩,(R Z1824 u44 44),Z2594⟩,⟨⟨Z457,Z3863,Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1993 71),(R u56 Z2815 56)⟩,⟨⟨Z625,Z3958,Z625,Z625⟩,Z1451,Z2256,Z3227⟩,⟨⟨(R u1 Z802 1),Z4037,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1629,Z2388,Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3735,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),(R Z4152 u114 114),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,Z2649⟩,⟨⟨(R u27 Z493 27),Z3901,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1312,Z2038,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u70 Z667 70),Z3978,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1505 u32 32) u62 62),Z2274,(R u126 Z3293 126)⟩,⟨⟨Z858,(R Z4056 u114 114),Z858,Z858⟩,(R u65 Z1673 65),Z2414,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,(R Z4077 u32 32),Z872,Z872⟩,Z1696,Z2421⟩,⟨⟨(R u71 Z303 71),Z3754,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4161,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1875 u5 5),(R u56 Z2654 56)⟩,⟨⟨Z513,Z3906,Z513,Z513⟩,(R Z1321 u122 122),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u70 Z677 70),Z3984,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,Z2297,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3578,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z916 27),(R (R Z4095 u32 32) u114 114),(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1744 u114 114),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3784,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1912 6),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z564,Z3924,Z564,Z564⟩,(R u27 Z1379 27),Z2154,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),(R Z4002 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1547 27),Z2334,Z3341⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z977,Z4115,Z977,Z977⟩,Z1778,(R u57 Z2499 57)⟩,⟨⟨Z431,Z3835,Z431,Z431⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R u54 Z2760 54)⟩,⟨⟨Z599,Z3945,Z599,Z599⟩,Z1420,(R (R Z2195 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z777,Z4023,Z777,Z777⟩,(R Z1585 u91 91),(R u126 Z2369 126),Z3401⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3710,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1833,(R Z2616 u59 59)⟩,⟨⟨Z468,Z3880,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2002 71),Z2824⟩,⟨⟨(R u6 Z638 6),Z3963,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2261,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,Z1637,Z2394,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z894 u114 114),Z4081,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1705,Z2429⟩,⟨⟨(R u71 Z311 71),Z3759,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u54 (R u6 Z1076 6) 54),Z1883,(R u56 Z2659 56)⟩,⟨⟨(R Z526 u91 91),Z3912,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1330 27),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z688 7),(R Z3990 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u126 Z1517 126),Z2304,Z3318⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z931,(R Z4101 u32 32),Z931,Z931⟩,Z1749,Z2467⟩,⟨⟨(R u1 Z379 1),Z3791,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u54 (R u6 Z1921 6) 54),Z2712⟩,⟨⟨Z569,Z3928,Z569,Z569⟩,Z1389,(R (R Z2166 u105 105) u122 122),(R u123 Z3084 123)⟩,⟨⟨(R u71 Z727 71),Z4006,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1553 27),(R Z2353 u62 62),Z3372⟩⟩,⟨⟨⟨Z189,Z3652,Z189,Z189⟩,⟨Z995,Z4120,Z995,Z995⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨Z440,Z3841,Z440,Z440⟩,(R Z1184 u32 32),(R u7 Z1971 7),Z2806⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,Z1428,(R Z2218 u105 105),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z786,Z4027,Z786,Z786⟩,Z1620,Z2377,Z3413⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3716,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4141,Z1037,Z1037⟩,Z1840,(R u123 Z2625 123)⟩,⟨⟨(R u27 Z477 27),Z3884,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1281,Z2011,Z2845⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1479 u89 89) u125 125),Z2265,(R u123 Z3244 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4049,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1649 1),Z2399,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z4085,Z899,Z899⟩,Z1716,Z2433⟩,⟨⟨Z315,Z3767,Z315,Z315⟩,(R u70 Z1091 70),Z1890,Z2663⟩,⟨⟨Z538,Z3916,Z538,Z538⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2083 57),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u7 Z697 7),Z3994,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1522 126),(R (R Z2325 u105 105) u125 125),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3603,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u91 91),Z4105,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1760,Z2484⟩,⟨⟨(R u65 Z396 65),Z3823,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1132,(R u70 Z1935 70),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z576,Z3934,Z576,Z576⟩,Z1412,Z2170,Z3096⟩,⟨⟨Z735,Z4014,Z735,Z735⟩,Z1564,Z2360,Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3658,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,(R Z4125 u114 114),Z999,Z999⟩,Z1802,Z2557⟩,⟨⟨Z450,Z3860,Z450,Z450⟩,Z1200,(R u7 Z1978 7),(R u56 Z2812 56)⟩,⟨⟨Z618,Z3955,Z618,Z618⟩,Z1440,Z2253,Z3211⟩,⟨⟨(R u1 Z795 1),Z4034,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1626,Z2385,Z3425⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3722,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1045,(R Z4147 u114 114),Z1045,Z1045⟩,Z1846,(R Z2643 u113 113)⟩,⟨⟨(R u27 Z484 27),Z3897,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1293 u58 58),(R u56 Z2023 56),(R Z2854 u120 120)⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,Z2269,(R u123 Z3256 123)⟩,⟨⟨Z850,Z4053,Z850,Z850⟩,(R u1 Z1656 1),Z2410,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,(R Z4091 u32 32),Z905,Z905⟩,Z1724,Z2439⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1105 u118 118),(R Z1901 u69 69),Z2667⟩,⟨⟨Z554,Z3920,Z554,Z554⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2138 u44 44) u58 58),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u7 Z704 7),Z3998,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1528,Z2329,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z4110,Z972,Z972⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z421,Z3829,Z421,Z421⟩,(R u71 Z1150 71),(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,Z1416,Z2188,(R u57 Z3117 57)⟩,⟨⟨(R Z760 u32 32),(R Z4019 u32 32),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1576,(R u126 Z2365 126),Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3666,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z4131,Z1003,Z1003⟩,(R Z1825 u44 44),Z2606⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,(R u57 Z1223 57),(R u71 Z1994 71),Z2817⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1453,Z2257,Z3231⟩,⟨⟨(R u1 Z804 1),Z4038,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1633,Z2389,Z3443⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3737,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1055 u69 69),Z4153,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1850,Z2650⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,(R (R Z1317 u89 89) u122 122),Z2048,(R u56 Z2865 56)⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,Z2275,(R u126 Z3294 126)⟩,⟨⟨Z860,Z4057,Z860,Z860⟩,(R u65 Z1679 65),Z2416,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z4078,Z873,Z873⟩,Z1698,Z2422⟩,⟨⟨(R u71 Z308 71),Z3756,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1879,Z2655⟩,⟨⟨(R Z521 u91 91),Z3907,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u27 Z1325 27),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R u70 Z679 70),Z3987,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,Z2299,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3579,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,(R Z4096 u32 32),Z921,Z921⟩,(R Z1745 u114 114),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z368,Z3786,Z368,Z368⟩,(R u7 Z1120 7),(R u54 (R u6 Z1915 6) 54),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z565,(R Z3925 u114 114),Z565,Z565⟩,(R u27 Z1383 27),Z2156,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z4003,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,Z2336,Z3351⟩⟩,⟨⟨⟨Z164,Z3644,Z164,Z164⟩,⟨Z981,(R Z4116 u114 114),Z981,Z981⟩,Z1780,(R u57 Z2502 57)⟩,⟨⟨Z433,Z3837,Z433,Z433⟩,Z1158,(R u7 Z1965 7),(R u56 (R u54 Z2765 54) 56)⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,(R Z2196 u59 59),(R u126 Z3200 126)⟩,⟨⟨Z778,Z4024,Z778,Z778⟩,(R Z1586 u91 91),(R u126 Z2371 126),Z3408⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4137,Z1032,Z1032⟩,Z1835,(R Z2618 u59 59)⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2003 71),Z2832⟩,⟨⟨(R u6 Z641 6),Z3964,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1476 u89 89) u125 125),Z2262,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1638,Z2395,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u114 114),Z4082,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1707,Z2430⟩,⟨⟨(R u71 Z312 71),Z3760,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1884,(R u56 Z2660 56)⟩,⟨⟨Z527,(R Z3913 u32 32),Z527,Z527⟩,(R u27 Z1333 27),(R u57 Z2078 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3991,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1518,Z2306,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4102,Z937,Z937⟩,Z1751,Z2471⟩,⟨⟨(R u1 Z383 1),Z3792,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u6 Z1923 6),Z2713⟩,⟨⟨Z573,Z3929,Z573,Z573⟩,Z1390,(R (R Z2167 u105 105) u122 122),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z729 71),Z4009,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1558 u32 32),(R Z2354 u62 62),Z3373⟩⟩,⟨⟨⟨Z190,Z3653,Z190,Z190⟩,⟨Z996,Z4122,Z996,Z996⟩,Z1798,Z2511⟩,⟨⟨Z442,Z3854,Z442,Z442⟩,Z1190,(R u7 Z1974 7),(R u56 Z2807 56)⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,Z1431,Z2250,(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨⟨Z787,Z4029,Z787,Z787⟩,Z1621,Z2382,Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3718,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,Z1841,Z2630⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,Z1286,Z2016,Z2846⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1480 u89 89) u125 125),Z2266,Z3245⟩,⟨⟨Z845,(R Z4050 u32 32),Z845,Z845⟩,(R u1 Z1650 1),Z2401,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z4087,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1718,Z2434⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3773,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),Z1892,(R u56 Z2664 56)⟩,⟨⟨(R Z551 u44 44),Z3917,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u27 Z1345 27) u59 59),Z2117,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z700 7),Z3995,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u126 Z1523 126),(R Z2326 u125 125),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u91 91),(R Z4106 u114 114),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1763,Z2485⟩,⟨⟨(R u65 Z399 65),Z3825,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z577,Z3937,Z577,Z577⟩,Z1413,Z2181,Z3097⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,Z1569,(R u126 Z2361 126),Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4126,Z1000,Z1000⟩,(R Z1820 u44 44),(R u54 Z2560 54)⟩,⟨⟨Z451,Z3861,Z451,Z451⟩,(R Z1213 u120 120),(R u71 Z1988 71),(R u56 Z2813 56)⟩,⟨⟨Z619,Z3956,Z619,Z619⟩,Z1443,Z2254,Z3225⟩,⟨⟨(R u1 Z798 1),(R Z4035 u32 32),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1627,Z2386,Z3434⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3724,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1048,(R Z4148 u114 114),Z1048,Z1048⟩,Z1847,Z2647⟩,⟨⟨Z487,Z3898,Z487,Z487⟩,(R Z1294 u58 58),(R u56 Z2025 56),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z661 70),Z3974,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1503 u32 32) u62 62),Z2270,(R Z3261 u125 125)⟩,⟨⟨Z854,Z4054,Z854,Z854⟩,(R u1 Z1659 1),Z2411,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z907 27),(R Z4092 u32 32),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1730,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3780,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R Z1902 u69 69),Z2681⟩,⟨⟨Z555,Z3921,Z555,Z555⟩,Z1375,(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨(R u7 Z706 7),Z3999,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2330,Z3335⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z973,Z4112,Z973,Z973⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨Z424,Z3830,Z424,Z424⟩,(R u71 Z1152 71),(R u70 Z1949 70),(R u56 (R u54 Z2754 54) 56)⟩,⟨⟨Z586,Z3942,Z586,Z586⟩,Z1417,(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R Z763 u32 32),Z4020,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1582 u91 91),Z2366,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4132,Z1004,Z1004⟩,Z1826,Z2607⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R u57 Z1225 57),(R u71 Z1997 71),Z2820⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1454,Z2258,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4039,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1634,Z2390,Z3445⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3739,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4155,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1851,Z2651⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),(R Z2061 u120 120),(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u70 Z670 70),Z3981,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2276,Z3300⟩,⟨⟨Z863,Z4058,Z863,Z863⟩,(R (R Z1687 u105 105) u113 113),Z2418,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172510 ok2172510)
