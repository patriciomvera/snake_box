import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419363561) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 3309933) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 122610245066907)) (node (node (lf 647175) (lf 141304358887647) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 15436128358) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 3227925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 16912621692) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 15570862244)) (node (node (lf 4093911069) (lf 3309887) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 138553498501216) (lf 12416524441) (lf 12416524441)) (lf 6107586627) (lf 131407411962059))) (node (node (node (lf 1597587) (lf 1666398938913718322) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3539315) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325167) (lf 68725718605901)) (node (node (lf 139273) (lf 141304358904033) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 10201653272) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 1144037465621381278)) (node (node (lf 31337759301653) (lf 3440927) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466515) (lf 102265856147496) (lf 1466515) (lf 1466515)) (lf 14832738501) (lf 13208364209366475784230)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (lf 119311307530437) (lf 1639378441600843820))) (node (node (node (lf 581639) (lf 140754200232120) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 3506557) (lf 15503515811) (lf 15503515811)) (lf 17248542897) (lf 123709890977949)) (node (node (lf 3422773267) (lf 3195139) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 15704580202) (lf 3288719399) (lf 3288719399)) (lf 14564237449) (lf 123709890961569)) (node (node (lf 6789122479188201341064) (lf 3326247) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995749) (lf 131953475846196) (lf 103915996995749) (lf 103915996995749)) (lf 14966989007) (lf 1621357445551800360)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 188022797254678) (lf 69826438291535))) (node (node (node (lf 368669) (lf 8389369917) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 1187973) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 12483436602) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 1892579)) (node (node (lf 102814874558611) (lf 3424565) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167016493206) (lf 128657088397396) (lf 101167016493206) (lf 101167016493206)) (lf 15101206735) (lf 16712016041)) (node (node (lf 15100813465) (lf 3162467) (lf 15100813465) (lf 15100813465)) (lf 68723570810909) (lf 52233044189259) (lf 140203773485231)))) (node (node (node (node (lf 286727) (lf 1153054011731804368) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 999920078253867162)) (node (node (lf 9961593105864873607174) (lf 140754603065566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 16107217008) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 105785658228184424664121374)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (lf 630859) (lf 57731273482279)) (node (node (lf 10805813403) (lf 3195205) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (lf 14295916691) (lf 130857656139978))) (node (node (node (lf 73733) (lf 15168323762) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3424633) (lf 56628003282983) (lf 56628003282983)) (lf 17114325179) (lf 53332555767837)) (node (node (lf 1187977) (lf 141304224751841) (lf 1187977) (lf 1187977)) (node (lf 401453) (lf 12080701492) (lf 401453) (lf 401453)) (lf 13893165251) (lf 53332690051105)) (node (node (lf 10330428900450345598996) (lf 3293473) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538930286643) (lf 126455112319016) (lf 33538930286643) (lf 33538930286643)) (lf 5436465223) (lf 131407143526567)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (lf 34638576115755) (lf 121510599237829) (lf 62129856929895))) (node (node (node (lf 1630343) (lf 8389615723) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 3408255) (lf 57727649128487) (lf 57727649128487)) (lf 17248526521) (lf 139103053766861)) (node (node (lf 12013707411) (lf 3260675) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 16644104312) (lf 4228243499) (lf 4228243499)) (lf 1044953874766020804) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3457321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 116560715481146) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 1908967)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 15101272277) (lf 140203907735787))) (node (node (node (lf 1286289) (lf 17181941948) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 11275378728) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 6510338139)) (node (node (lf 83418980732527781374738436) (lf 3244301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 15772475619)) (node (node (lf 120407194820755) (lf 3211577) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (lf 16174948557) (lf 16175145129)) (node (node (lf 2885984291) (lf 3309923) (lf 2885984291) (lf 2885984291)) (lf 12685107357) (lf 104576584825608357357961290) (lf 9372026984762366017710)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342749859) (lf 3457393) (lf 11342749859) (lf 11342749859)) (lf 1432213954964602910) (lf 1810525)) (node (node (lf 1302663) (lf 140203706269886) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 16912523388) (lf 102816082649251) (lf 102816082649251)) (lf 1614019) (lf 140202833862863)) (node (node (lf 87421443301523) (lf 3408153) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840803) (lf 123155503644696) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 61029808365639)) (node (node (lf 10805813397) (lf 3162439) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 136355146301546) (lf 136901614280857) (lf 136901614280857)) (lf 1744981) (lf 1071985919098699946))) (node (node (node (lf 1122437) (lf 25233924152) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 3539321) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 1204243) (lf 17249050849) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 14228185172) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 12986944728738600452128)) (node (node (lf 88520954929301) (lf 3178789) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 138549740404776) (lf 33538930286613) (lf 33538930286613)) (lf 6375989323) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3424597) (lf 6375858207) (lf 6375858207)) (lf 67623924883483) (lf 990910679573217428) (lf 62129856897071))) (node (node (node (lf 11342651529) (lf 8523833435) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 3539327) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 17248493729) (lf 123709890928797)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 17046757502) (lf 7449600047) (lf 7449600047)) (lf 1044953874766020744) (lf 9445746396616225063072)) (node (node (lf 50029859659795) (lf 3244331) (lf 50029859659795) (lf 50029859659795)) (node (lf 828761849185206420) (lf 128655343566906) (lf 828761849185206420) (lf 828761849185206420)) (lf 8781650092566125297862) (lf 132506789404841)) (node (node (lf 10625473221738958618640) (lf 3342685) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855786745484361882) (lf 14564368537) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 140754468700348) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 12483338298) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644392003) (lf 6510338127)) (node (node (lf 99516339626131) (lf 3162383) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 15436226662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 981871590655615122) (lf 3391803) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1405189058262794264) (lf 131956025983066) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1728595) (lf 7449960523)) (node (node (lf 6644129827) (lf 3178857) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 104576584825607806998102042) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204359) (lf 1007667) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3359091) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 53332555816989)) (node (node (lf 1695903) (lf 17249067261) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 1187847) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295867589) (lf 1144037465621479630)) (node (node (lf 711652314142883974) (lf 3162395) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 136349643374616) (lf 12148170915) (lf 12148170915)) (lf 13758980293) (lf 13208364209916567371846)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 138554572243056) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545771540) (lf 8389484621))) (node (node (node (lf 1105927) (lf 141303956054201) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 3391869) (lf 127005338443943) (lf 127005338443943)) (lf 17248542909) (lf 105181121517887267174711324)) (node (node (lf 5570207763) (lf 17248952545) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 15033491552) (lf 12685025453) (lf 12685025453)) (lf 14564335813) (lf 141302345490653)) (node (node (lf 119309428007063) (lf 3162407) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 62129454243881)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (lf 94905178124557991190806554) (lf 6376022087) (lf 61030076833871))) (node (node (node (lf 630801) (lf 8255135803) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 1106053) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1153025970829459616) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 11275477032) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 6913024035)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819161239) (lf 139650460008506) (lf 12819161239) (lf 12819161239)) (lf 12396644407632502292496) (lf 16712081641)) (node (node (lf 123705863954585) (lf 3408225) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 136904298930329) (lf 140203773485287))) (node (node (node (lf 385041) (lf 1720444884832075838) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 14630821978) (lf 32438613270563) (lf 32438613270563)) (lf 15235326147) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3293455) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 16107315312) (lf 11879702697) (lf 11879702697)) (lf 129207314768067) (lf 15571108036)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (lf 5704933395) (lf 7181262891)) (node (node (lf 12013838499) (lf 3391851) (lf 12013838499) (lf 12013838499)) (lf 12685058205) (lf 121510733439179) (lf 7584210993))))) (node (node (node (node (node (lf 286725) (lf 141303419363505) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 3342701) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 122610245001371)) (node (node (lf 385055) (lf 141304358887615) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 15704342533) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 69825364451359)) (node (node (lf 7822230218758660702340) (lf 3277077) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 17046683665) (lf 16174686381) (lf 16174686381)) (lf 5436448843) (lf 1892455)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (node (lf 16711622825) (lf 139653010145376) (lf 16711622825) (lf 16711622825)) (lf 6107586579) (lf 131407411962027))) (node (node (node (lf 1597603) (lf 1859795) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 68725718605853)) (node (node (lf 270353) (lf 17249067249) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 11274616839) (lf 3020251173) (lf 3020251173)) (lf 6912794691) (lf 1144036915530023070)) (node (node (lf 18143619768329) (lf 3178785) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 116559507521576) (lf 12550824099) (lf 12550824099)) (lf 990906280989769924) (lf 128108608643239)) (node (node (lf 2214846487) (lf 3359055) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 121510330785989) (lf 1639371844128178220))) (node (node (node (lf 1122439) (lf 136904768684216) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 3539325) (lf 15503581351) (lf 15503581351)) (lf 17248542881) (lf 121510733455565)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 16107044871) (lf 4228259887) (lf 4228259887)) (lf 15637979273) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 3375401) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 136351522422836) (lf 99517816152213) (lf 99517816152213)) (lf 16040730831) (lf 1621361844068098088)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 188021991850006) (lf 69826438291503))) (node (node (node (lf 630813) (lf 1711436586065559612) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 10200743941) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 46732801155093) (lf 3326217) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 1925347)) (node (node (lf 120407060603027) (lf 3473717) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954029718) (lf 131955623329876) (lf 104465954029718) (lf 104465954029718)) (lf 16174948559) (lf 1908905)) (node (node (lf 8264866511433774596240) (lf 3195235) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11658617006051033448476) (lf 52233044189211) (lf 140203773452495)))) (node (node (node (node (lf 286739) (lf 1153054011731804336) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3342703) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 1302673) (lf 140754603065534) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 16643981317) (lf 102815948431523) (lf 102815948431523)) (lf 1459208065340948484) (lf 123710025195727)) (node (node (lf 1677910035) (lf 3277079) (lf 1677910035) (lf 1677910035)) (node (lf 3959857203) (lf 102264782405656) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 61029942616135)) (node (node (lf 10537361557) (lf 3227973) (lf 10537361557) (lf 10537361557)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (lf 14698569923) (lf 130857656139946))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 3449251) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 1319057) (lf 17249050873) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 12482723847) (lf 4094009381) (lf 4094009381)) (lf 15503777987) (lf 1585320401457348688)) (node (node (lf 10330428896601853558792) (lf 3326241) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638579221) (lf 128654135607336) (lf 31339638579221) (lf 31339638579221)) (lf 6376005711) (lf 1071984270166999238)) (node (node (lf 4228112411) (lf 3342673) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 121510599237781) (lf 69826572574827))) (node (node (node (lf 1122313) (lf 8389615707) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 3441023) (lf 31339370061861) (lf 31339370061861)) (lf 12685025441) (lf 139103053766813)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 16912449543) (lf 7449468971) (lf 7449468971)) (lf 972891882010476680) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3522857) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 119859250413626) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 15638257833)) (node (node (lf 53328528793629) (lf 3539291) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844221082) (lf 136904298930389) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 140754468700348) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 12080021509) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 53332690034767)) (node (node (lf 86321931657363) (lf 3260685) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 15033171985) (lf 62125695688745) (lf 62125695688745)) (lf 129206509478091) (lf 15504007363)) (node (node (lf 120409073901723) (lf 3227961) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 123159932829786) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353741) (lf 16712016041)) (node (node (lf 6644080675) (lf 3359079) (lf 6644080675) (lf 6644080675)) (lf 16980091067) (lf 104576584825608357357961242) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204357) (lf 1153054011328954544) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3482023) (lf 99517413499043) (lf 99517413499043)) (lf 1564859) (lf 53332555817045)) (node (node (lf 1433735) (lf 141304359002361) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 17046683653) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 10268893331) (lf 3424537) (lf 10268893331) (lf 10268893331)) (node (lf 3959840787) (lf 126454038577176) (lf 3959840787) (lf 3959840787)) (lf 630853) (lf 61029808365607)) (node (node (lf 12684894365) (lf 3211591) (lf 12684894365) (lf 12684894365)) (node (lf 12416524441) (lf 138554169589866) (lf 12416524441) (lf 12416524441)) (lf 51132995625029) (lf 8389533803))) (node (node (node (lf 1220741) (lf 206716307046456) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 3187075) (lf 96218610196643) (lf 96218610196643)) (lf 12819341497) (lf 105180088500219139439820828)) (node (node (lf 1543675923) (lf 141303956250849) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 14027382981) (lf 1585320401457250336)) (node (node (lf 119307280507029) (lf 3195173) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 139649252048936) (lf 33538661720085) (lf 33538661720085)) (lf 7449731147) (lf 1071983720075411622)) (node (node (lf 86441664369572614550798358) (lf 3473749) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665770) (lf 972894631594852500) (lf 69826572574799))) (node (node (node (lf 6198790635083801870468) (lf 8523833403) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 57349) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17248428193) (lf 139103322218701)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 1044953874766004360) (lf 1859683)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 131953878499386) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712209) (lf 16712016103)) (node (node (lf 10625756950164884652048) (lf 3318163) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1548349) (lf 136903762026649) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 14227767301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 8523620447)) (node (node (lf 117108525670547) (lf 3211535) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914660876304) (lf 15704342545) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410416439491) (lf 15638225093)) (node (node (lf 981886983818403986) (lf 3440955) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515701) (lf 136354072559706) (lf 1515701) (lf 1515701)) (lf 696403) (lf 7449960491)) (node (node (lf 87650737709102135901454371) (lf 3228009) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 122610379350227) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 11611218085) (lf 3391859) (lf 11611218085) (lf 11611218085)) (lf 1564847) (lf 51133398294605)) (node (node (lf 1695919) (lf 141304358969585) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 1105937) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1679557) (lf 1008928926708908190)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 138548666662936) (lf 12148170899) (lf 12148170899)) (lf 14832738507) (lf 13208364209916567371814)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 1531270608053633044) (lf 8389484589))) (node (node (node (lf 73735) (lf 136904835801273) (lf 73735) (lf 73735)) (node (lf 15503532199) (lf 3416479) (lf 15503532199) (lf 15503532199)) (lf 12819308721) (lf 123709890978005)) (node (node (lf 1812127763) (lf 9482770506747171700960) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 15435874311) (lf 12684992677) (lf 12684992677)) (lf 15638077637) (lf 123710025179297)) (node (node (lf 101715094446217) (lf 3211559) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 123157382692916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100949364644900102929465414) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 6376022039) (lf 61030076833839))) (node (node (node (lf 237573) (lf 2072701) (lf 237573) (lf 237573)) (node (lf 97318121824421) (lf 139269) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970829394080) (lf 9298167940976811344076)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 12080021521) (lf 11745452199) (lf 11745452199)) (lf 50033081278531) (lf 7181459523)) (node (node (lf 87421711769747) (lf 3309873) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096216887446) (lf 119860995244116) (lf 855785096216887446) (lf 855785096216887446)) (lf 12396716465226540220432) (lf 1974505)) (node (node (lf 15100813471) (lf 3440993) (lf 15100813471) (lf 15100813471)) (lf 68723570860077) (lf 16711884953) (lf 131407411994831))) (node (node (node (lf 647185) (lf 1720444884831944766) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 15033171973) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 6376087631)) (node (node (lf 117110136316053) (lf 3326223) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 16643981329) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 15571108004)) (node (node (lf 4093878299) (lf 3162431) (lf 4093878299) (lf 4093878299)) (node (lf 1515689) (lf 128657893703776) (lf 1515689) (lf 1515689)) (lf 745555) (lf 61030076801099)) (node (node (lf 15235063971) (lf 3457387) (lf 15235063971) (lf 15235063971)) (lf 16980091061) (lf 121510733439131) (lf 62129856913489))))) (node (node (node (node (node (lf 548869) (lf 132507191877809) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 3162479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298010295745849426076) (lf 120410684874907)) (node (node (lf 647199) (lf 141304358756543) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 15704563818) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 8523604047)) (node (node (lf 7822230220957683957892) (lf 3162391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686377) (lf 17046839422) (lf 16174686377) (lf 16174686377)) (lf 5167996997) (lf 61029942616163)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 16711622809) (lf 128658296356966) (lf 16711622809) (lf 16711622809)) (lf 14698586323) (lf 131407411765419))) (node (node (node (lf 873787397950718084) (lf 1859763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 25841275035683) (lf 3375481) (lf 25841275035683) (lf 25841275035683)) (lf 12819325103) (lf 53332555767885)) (node (node (lf 401425) (lf 17249067233) (lf 401425) (lf 401425)) (node (lf 368683) (lf 11275395112) (lf 368683) (lf 368683)) (lf 6912860231) (lf 1843297)) (node (node (lf 31338296188951) (lf 3211553) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824083) (lf 119858042454056) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 131407277777063)) (node (node (lf 4228128799) (lf 3457359) (lf 4228128799) (lf 4228128799)) (lf 33539064422427) (lf 121510330785941) (lf 1639378441197944876))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 3359103) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685090993) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 16107233392) (lf 7449485359) (lf 7449485359)) (lf 15638143185) (lf 123709890896033)) (node (node (lf 7969822190145161576596) (lf 3408169) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 16175145191)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 188022797156374) (lf 110620845065368920025317422))) (node (node (node (lf 630829) (lf 141304224522429) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 10201636888) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 46732801187861) (lf 3178765) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 12175328519691929477186) (lf 1859779)) (node (node (lf 120409073885339) (lf 3506485) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465551376534) (lf 136353669906516) (lf 104465551376534) (lf 104465551376534)) (lf 132506252353743) (lf 16712081641)) (node (node (lf 1335331) (lf 3228003) (lf 1335331) (lf 1335331)) (lf 12685107381) (lf 51133398278171) (lf 140203773452463)))) (node (node (node (node (lf 548883) (lf 1085498367650955440) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 3375473) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1432179320012783646) (lf 990912328639266970)) (node (node (lf 1433745) (lf 140754602934462) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 16644087928) (lf 129204227498147) (lf 129204227498147)) (lf 13758931139) (lf 140202833862875)) (node (node (lf 2080579607) (lf 3293463) (lf 2080579607) (lf 2080579607)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 61029942616103)) (node (node (lf 12684861595) (lf 3260741) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 139653412798566) (lf 101716973658265) (lf 101716973658265)) (lf 14698569875) (lf 130857655943338))) (node (node (node (lf 303109) (lf 25233924200) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 3473785) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 1450129) (lf 141304224686305) (lf 1450129) (lf 1450129)) (node (lf 368677) (lf 12483354682) (lf 368677) (lf 368677)) (lf 15503843527) (lf 12986944728738600452128)) (node (node (lf 10330428900450345598984) (lf 3391779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661834789) (lf 131952670539816) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 1071984270166999206)) (node (node (lf 6375596059) (lf 3375445) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 121510330671253) (lf 69826572574823))) (node (node (node (lf 9739988966106397196292) (lf 8389615675) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57728185999397) (lf 3473791) (lf 57728185999397) (lf 57728185999397)) (lf 17248526513) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 16912539772) (lf 4228243495) (lf 4228243495)) (lf 1044949476048404616) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 123157785346106) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714439) (lf 136905372803303)) (node (node (lf 53328528793625) (lf 3178845) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 123709622493337) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 140754468700348) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 12080685108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 69825498701915)) (node (node (lf 99516071190675) (lf 3293453) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 15033573472) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 15504007331)) (node (node (lf 120409073868947) (lf 3277113) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119897) (lf 126458467762266) (lf 66524279119897) (lf 66524279119897)) (lf 16175079633) (lf 1925227)) (node (node (lf 2886000675) (lf 3424615) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 104576584825608357357895706) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335429) (lf 1007715) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 3506545) (lf 11611185315) (lf 11611185315)) (lf 12819325103) (lf 53332555817037)) (node (node (lf 1695879) (lf 141304359002353) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 17046741118) (lf 129205167055019) (lf 129205167055019)) (lf 13758931139) (lf 140202699612367)) (node (node (lf 10671562903) (lf 3473689) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 128653061865496) (lf 1482931) (lf 1482931)) (lf 761933) (lf 56631493189671)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (node (lf 16711622825) (lf 139653681234026) (lf 16711622825) (lf 16711622825)) (lf 51132995624981) (lf 7584178253))) (node (node (node (lf 1351813) (lf 206716307046456) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 3219847) (lf 11342766243) (lf 11342766243)) (lf 12819341489) (lf 105181121531399715726983196)) (node (node (lf 1812111379) (lf 17249018097) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 15637995717) (lf 1585320401323032608)) (node (node (lf 88520954929289) (lf 3227941) (lf 88520954929289) (lf 88520954929289)) (node (lf 93089501971846011145191444) (lf 102266661453876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6375989319) (lf 1908841)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665754) (lf 990909030104334484) (lf 69826572574767))) (node (node (node (lf 237585) (lf 8255266907) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 1105925) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 855787295642878112) (lf 139103322218653)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 7181492323)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 136351925076026) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192783) (lf 136904835915945)) (node (node (lf 10805829789) (lf 3342687) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 16711950553) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 6510338079)) (node (node (lf 117110136283283) (lf 3244303) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 15704662122) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 15638225061)) (node (node (lf 1286173) (lf 3506491) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 138553095848026) (lf 12416622761) (lf 12416622761)) (lf 6107603027) (lf 7181459531)) (node (node (lf 11208532131) (lf 3260777) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 122610379350219) (lf 7584211049)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 3424627) (lf 12148088997) (lf 12148088997)) (lf 1564831) (lf 68725718605909)) (node (node (lf 927837191354318982) (lf 141304358969569) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 1187975) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1745093) (lf 1144037465621479582)) (node (node (lf 18143619768341) (lf 3244315) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532083) (lf 139648178307096) (lf 1532083) (lf 1532083)) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 8117414157133615939732) (lf 3244363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399027) (lf 138555109113976) (lf 34638710399027) (lf 34638710399027)) (lf 12544200348022960848916) (lf 8389533773))) (node (node (node (lf 188423) (lf 140754200363224) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 3441021) (lf 11745419427) (lf 11745419427)) (lf 17248542905) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 846773498580123812) (lf 15436144742) (lf 846773498580123812) (lf 846773498580123812)) (lf 14027366537) (lf 123710025113761)) (node (node (lf 119307280490633) (lf 3227943) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 66528037642281)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 6375923735) (lf 69826438324303))) (node (node (node (lf 368645) (lf 8389615709) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 1187845) (lf 101716168335525) (lf 101716168335525)) (lf 1153025970560958624) (lf 8265136760400524181660)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 12080783412) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954128038) (lf 123159530176596) (lf 104465954128038) (lf 104465954128038)) (lf 14027448525) (lf 16175145129)) (node (node (lf 10805813401) (lf 3490145) (lf 10805813401) (lf 10805813401)) (lf 68723570860061) (lf 1117015867454554264) (lf 131407411994799))) (node (node (node (lf 253959) (lf 1720444884026638398) (lf 253959) (lf 253959)) (node (lf 58827026554915) (lf 15033475168) (lf 58827026554915) (lf 58827026554915)) (lf 14161600707) (lf 8523604059)) (node (node (lf 117110136348821) (lf 3178773) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 16644186232) (lf 16174686383) (lf 16174686383)) (lf 1053955576194228418) (lf 127558517031076)) (node (node (lf 6241361947) (lf 3211583) (lf 6241361947) (lf 6241361947)) (node (lf 1515673) (lf 131956428636256) (lf 1515673) (lf 1515673)) (lf 680003) (lf 61030076801067)) (node (node (lf 11476983971) (lf 3178861) (lf 11476983971) (lf 11476983971)) (lf 16980091053) (lf 121510733373595) (lf 7584161873))))) (node (node (node (node (node (lf 155655) (lf 141303419314353) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 647215) (lf 140203773386943) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 16107044869) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 8523603999)) (node (node (lf 7822230220957885309060) (lf 3211543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855234388183685070992) (lf 92369177608216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241755211) (lf 57731273482311)) (node (node (lf 6241624093) (lf 3178821) (lf 6241624093) (lf 6241624093)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (lf 14295916739) (lf 129207851638955))) (node (node (node (lf 1089541) (lf 1728691) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 68725987057749)) (node (node (lf 663569) (lf 141304224751857) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 12080021511) (lf 3288703013) (lf 3288703013)) (lf 12027736546106338197510) (lf 53332690051153)) (node (node (lf 18143619751945) (lf 3277089) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 128108608413863)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (lf 67624059232283) (lf 117112149942421) (lf 1957999))) (node (node (node (lf 1368199) (lf 8523849851) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 12685090977) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 16643981319) (lf 3154468903) (lf 3154468903)) (lf 15638143113) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3424553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 16712016103)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102816351084699) (lf 1540282755110715414) (lf 132507192090855))) (node (node (node (lf 9887797121271134814212) (lf 17181941980) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 11274616837) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3195149) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 1859747)) (node (node (lf 102815008776339) (lf 3522869) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 15101206733) (lf 136905372803241)) (node (node (lf 2617548835) (lf 3260771) (lf 2617548835) (lf 2617548835)) (lf 12685107373) (lf 50033349713947) (lf 9372026984762366017742)))) (node (node (node (node (lf 548899) (lf 1153054011731607728) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3441009) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719070832476190) (lf 999919527894007962)) (node (node (lf 1695889) (lf 1153061708313116862) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 16912449541) (lf 129205167038635) (lf 129205167038635)) (lf 14295802051) (lf 123710025195679)) (node (node (lf 10256524826167014998022) (lf 3375385) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187603) (lf 119856968712216) (lf 3557187603) (lf 3557187603)) (lf 663629) (lf 57731273252903)) (node (node (lf 14832345243) (lf 3342661) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 131957099724906) (lf 136901614280873) (lf 136901614280873)) (lf 981901281160872082) (lf 129207784521898))) (node (node (node (lf 565253) (lf 206716307046456) (lf 565253) (lf 565253)) (node (lf 10847144904496058220550) (lf 3506553) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 1712273) (lf 17249050865) (lf 1712273) (lf 1712273)) (node (lf 499757) (lf 14227767303) (lf 499757) (lf 499757)) (lf 127007486173379) (lf 1585320401457348640)) (node (node (lf 10330428900450345582600) (lf 3457315) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661834773) (lf 136350717116456) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 3391829) (lf 4228112407) (lf 4228112407)) (lf 32439015923739) (lf 990910679573217476) (lf 62129856897103))) (node (node (node (lf 9740061023700435124228) (lf 8523833451) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89462576903014139050622984) (lf 3506559) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248526497) (lf 139103322218709)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 17046683655) (lf 7449468967) (lf 7449468967)) (lf 1044953874094915720) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 126456320278586) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040845519) (lf 16175145191)) (node (node (lf 53328528777241) (lf 3277149) (lf 53328528777241) (lf 53328528777241)) (lf 846779546229620890) (lf 16711885013) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 16980345020) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 12482723845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 53332690034719)) (node (node (lf 117108257235091) (lf 3326221) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215841098488869093392) (lf 15435874321) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 837756402579759250) (lf 3359035) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 128657491050586) (lf 66524279021593) (lf 66524279021593)) (lf 8855446076609906966672) (lf 7449960547)) (node (node (lf 6644097059) (lf 3457383) (lf 6644097059) (lf 6644097059)) (lf 103916399665309) (lf 104576584816600607743361050) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597573) (lf 1007699) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 3539313) (lf 12148056227) (lf 12148056227)) (lf 12819325087) (lf 68725987057755)) (node (node (lf 1433759) (lf 141304359002337) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 139271) (lf 129205167022243) (lf 129205167022243)) (lf 14295802051) (lf 140202699612319)) (node (node (lf 10671546515) (lf 3490073) (lf 10671546515) (lf 10671546515)) (node (lf 12550840499) (lf 131951596797976) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (lf 1531274456545771588) (lf 7584178221))) (node (node (node (lf 1613957) (lf 141303956185305) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 3375485) (lf 11745435815) (lf 11745435815)) (lf 12819341473) (lf 105181121531399715726917660)) (node (node (lf 3422724115) (lf 17249018081) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 15033171975) (lf 11879686309) (lf 11879686309)) (lf 14564335815) (lf 123710025212121)) (node (node (lf 119307817394327) (lf 3309861) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782372) (lf 116560312827956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 66528037642343)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (lf 94905178115550791936065562) (lf 990910679573102740) (lf 69826438324327))) (node (node (node (lf 368657) (lf 8255266875) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 1089543) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1153025970829459632) (lf 139103053717709)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 11274616849) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 6913024067)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819259559) (lf 138550948364346) (lf 12819259559) (lf 12819259559)) (lf 62128917192781) (lf 15638257833)) (node (node (lf 10805829785) (lf 3375457) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 15101272217) (lf 140203907735727))) (node (node (node (lf 253969) (lf 1720444884832075870) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 14630469637) (lf 32438747504683) (lf 32438747504683)) (lf 14161584323) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3260687) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 16107044881) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 15637979301)) (node (node (lf 2214830107) (lf 3522875) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 139652607492186) (lf 12416622745) (lf 12416622745)) (lf 5704933443) (lf 7181459499)) (node (node (lf 11476967587) (lf 3309929) (lf 11476967587) (lf 11476967587)) (lf 12685058221) (lf 122610379350171) (lf 7584211025)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 3506547) (lf 12148121765) (lf 12148121765)) (lf 2089151) (lf 51133398294557)) (node (node (lf 1187857) (lf 17249067257) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 10200743943) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14295867589) (lf 9371954918371161129118)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 1302559) (lf 3260747) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 139654620758136) (lf 34638710399019) (lf 34638710399019)) (lf 1531274456545656852) (lf 8389533741))) (node (node (node (lf 319495) (lf 140754200363192) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 3473789) (lf 127005338427555) (lf 127005338427555)) (lf 12819243169) (lf 139103322218715)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 15704342535) (lf 1433647) (lf 1433647)) (lf 15638143173) (lf 141302345474265)) (node (node (lf 119309428007061) (lf 3309863) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 128654940913716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 1621361844068098150)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 188022797254726) (lf 69826438324271))) (node (node (node (lf 630789) (lf 8389615677) (lf 630789) (lf 630789)) (node (lf 92919941079177) (lf 1089553) (lf 92919941079177) (lf 92919941079177)) (lf 1153024871049330848) (lf 9298167940976811344028)) (node (node (lf 29139004497941) (lf 3178761) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 12482723857) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 13060772241828601151522)) (node (node (lf 120407194837147) (lf 3391797) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954128022) (lf 126458065109076) (lf 104465954128022) (lf 104465954128022)) (lf 123709085573325) (lf 2040041)) (node (node (lf 15100813469) (lf 3514795) (lf 15100813469) (lf 15100813469)) (lf 68723570810925) (lf 1794139) (lf 140203773485263))) (node (node (node (lf 385031) (lf 14093884496544365527102) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 15435874309) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 6376087583)) (node (node (lf 6641530511650192507012) (lf 3195157) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 16912449553) (lf 11879686313) (lf 11879686313)) (lf 1053962173398221003) (lf 15168209060)) (node (node (lf 2214830101) (lf 3277119) (lf 2214830101) (lf 2214830101)) (node (lf 2039993) (lf 136354475212896) (lf 2039993) (lf 2039993)) (lf 679955) (lf 109412288176132714901618730)) (node (node (lf 12013854883) (lf 3244397) (lf 12013854883) (lf 12013854883)) (lf 16980091037) (lf 122610245066955) (lf 13577312605488242360368))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a625285bf0a721c6262bc24903520b1c14183b1074a0ebc1d68223024a042402d8a5b005a00ac001800114a629fc118893b127a230c463891b11ea0564044867b0af6312439a8c671516311c535833512ba23744dc8a1918ad319e39a873d150e1b84396872f0f4e1f3c2508a930b7e21fc632c9bd1456292a624c02d005600a412c89451292234c46b895f145a3122631c38b18ab22d441f499591ea254e5118994849306a4163828307620e941d783ad04460494084805d00b6296c001800114a609244a981590af6315462e88dd1372286462f808911e6230c4a7828518c31b544104c5f8af619ec25285be98bb00b4015895d144a312619a8c4914d5316e1b98c3e98ab15ec163822314b600b4015800314a629fc118893d118e23d404485250cf631545458c4714d60cd44ae88dd137228643a98c5698b31b845d54c578b7e128439786d31041315652e8a55189a29ac41a8315144a0d9446e8a4510f62a4c218842f0139314e2ba859a98a3235c5168832989f23745128832989b00b40158335189720cc60dcc1b12bd30fe1fd845e92a709241638223024a042402e8a5b0006294c48d891f1186232c479893b12a602241428c3f14d61ee44f588dd144a312662388351515311e18a837906c131163a688b31079310e44c8c4187f621a261fc125005a00ac19a895d11ba27ac3dcc00314a608c425286d50f721c62141c05d00b6000c00081570506247c61eca0712a530ee18583d9066d30e652389ea986f148403a4c358f3a1e7c0334c3387ee01d2618c51b10cd30be232850509c2122c4cc8a33130d309e2a68c26985b1f942a6809c98570a5c3c84c2985ca1f4404e4c2785ca02725efc29107a10f165ef8b7b10922e044278b83078a309644c886698471ea45bc4c21850e0f321e2c31d0789307e2438596878b2f7c5bd8849170221545b5864915da29f4325807507e62ae41e283c907960a2c2fd816d182a00925f4c5970942121c24243c597d22f7c5bd8849170221545b5864915da29f4325807507e6213c5c18ab9085630041e283cf0bf605b455c8a7d182a009460ec6e71051306e51d8a2698332c440718b3a982f284c4f74c158dca20a21e2c28b078a30365f0860e97d32f7c5bd8849170221545b5864915da29f4325807507e6213c5c185fd18252f8e06b859897bf2f8c5c18aed15722f7c14a8c15013a10b46068b8117d21e1444c888a982b30345c08be317062f7c5f48297051e2bb455c8a7d09d613d403a802507ea05841928c1388520f2a608c58910512f8e6068b8117d22f7c14a8297051e2bb455c8a7d10a22f8c5b584f909ee13c45f08025013a01d40b683250c96303a606cbe917be0a5414b828f15da2ae453e884710962e0c5b584f909ee13c45f08025013a01d4606816d064a10b40cd83ca981f0f2c0e28608981b2fa45ef8295052e2bb455c8a7d108e212c5c18b6b09f230040128c0b82da1822604c5c10b322fb65fc89b897d329f455c8bdf052e2fa45f08b6b10962e044288b8317da301644c886897d32f7c5f483c7180a1e0c4144c058dc61e225f4cc0517d2183c5b588511706301e2148890980b2ae45768bed17d2183c5b5885117062f742168c03863a0f2a5f4cbed17be0a5414b828f17d22dac428884b17062e046018789110221a2601c82510d222141e54be995da2ae453e860d18022e0c4238b8117d2192c03a4bed97be0a5414b8aed157229f41e08bed17060fac5c0884b16d62f843078c018d2e1a5404e4bff8dd220a25fec8c301ba23040084bfb81ba16625fcc8dd13592fde37f86f90ec208825fac7350df12fce46e89b90b7d2fc641184770dfd2fb65ef83c1052e0a3c5768ab914fa211c4288b8116d60fd403a8be98c9218345f0c58d0b1600925efcaed14fa2f845f48823104a0f3c5f68bdf1706211c4288b8116d60fd41f9860d17df192403a4bdf97da2f845f4882507a22bb455c842d17bd2fb65f08be9104a0f3c1e88aed157229f45f18b83085a10ac04e84eb09ee2fb25f4cab915da2fa45c18bef17ba1e2a5f7cbe917062f8455c8a7d085a0f341e88323064a00943c78aed14fa13e42778bed96d6212c5c083f507e601d25f4cbe1157229f44288b6b0f1e13e45f183cf17cf0c8c192802497c7211c5c083f517c52f865768ab914fa2fa40c68be702d605b45e7878b17ba2e0c5f18be097cf2f9c5f4cbe902da0c945b583c910a210a45c14be9957229f45e78bed17a200941918be897db2fb40b8818f16d6212c4378b8097db2dac4288b83085a2fae18e83c897d30f243c581bd15da2ae4172809d0a922f825f3cb6b10960fac5c04be58dc61e2a5f1caed14fa211c4288b8116d60fcc278807497c32bb455c8a7d0f1e1e3437786f1004a05b40b38b6b10a22f745c14bdf8f1a2f763f087df01392f6e4798bd980ce2f5e46188e697ab1ea438d4bd3917a00425e8c6ef09f21e3a5e7c6ef0de200925e6c0e51797004403388bd146623925e4ca3311792f1e1f9886e978b13dc34a860697870c5c1f283ca978320945d94bbf89522ef627984849777004404488c1146a23ca5dcc8f301112ede46a8a3c88f311e423a8788976b1cdc4174bb384761cba5d8c337175f081c37f4bad892e1bfa5d5c49d0df12ea639b882c974f129433885550a752e9659e873716812e8e5af873716c5) (ReplayFast.packedGroup 6 0x210441e83830e6a333e12a8a66999b00bc0158cc099970f4c4344cc986f217544204cc7843a1d8c37d4cc5915a219a661c49f00e933062b9859a997f0c541bc835e997b235c4a44cbb89ee183a65cc3eb180532de1f588688927124c2d74cb58c4e167a659c75519630e5441f4caf92ba32b646e8a4510ed32ae3e7888a9953195c4334ca7906632964318ca3944e328651d8a38993f234c51c8862993b22dc41e4c53805e00ac6294c9b871620fa64cc4191785325e336887a99230c541b9835e9903299c626c73b118f00b401483a504a9092612489488f73296c5298831144a2374522887b10f214e464b422f843a0d3202fc3f110d1001610e86fa800704940d481090446001411787350006017c46387b91515231e40c8a6704463132441c5851935000e533822300b6000c0008a53080e0b34116893b1186246c0ab83ab07420d8c1c18a8b005a31f453582c799160cda02fc10903520494002822f0e6a299c111802d0056017c5458383188e0d8c1b08a6b0612209418e883f14de231c19f82c712ba29fc46e872d148a1e9c44188791525017e08481a9024a00145338c810612088c02d8a5b0002294c63e836514d60c2c537815700be10a448d85251526230c4798831011228941678c90990304940028a6704460424626c02d005631f4647422f94ce088c0a68a5d14aa08bc5458383188e0d841b18a6b0612209c18e88cb080e29bc4638c4d14fe0b1c429885710b22a4c5418a77085e300463fc4f90c1d31364658755127b12ac5e048c787a60f64547835b915621a2163c05b14b600b401580030002294c19f895d11ba25bc4dc83b3058e08b449d893d1186231c48d88f502b2317c044422f94ce088c016802b06b608bc40c8c7e86b7299c111805b000600045298407059a08b449d88c31236055c1d583a1189a29ac18a837506b508be533822300b6000c0008a5319023264117893b118631f448d8a6b0616055a64ccc81103e20cc51288dd148a27ac4dc881d18d2326264dc63b0c113266184805b14b600045298c7d06ca29ac1858a6f02ae10a448d8a93118621e44798c978f86022263fcc7d18fe29aa4b3c8db12cd32066408c7d14d532563ae86fa99270c141384c89991226ba648c8dd148a21e2647ca6b191b0cec645c95f1913234c643ca27106132161fe8074990715b445c8812990300b40158c7f9066289c51d895f067531f618a837506c131ee46c89b49893227c4558c4898f30cec63bc9b518eb277c4b24c73947626ba638c49d0e0131be10e826c98cf21e462eca2518af291c5224c5194aa009c10e834d104a0c6c18c86fd09220092627c71909cb30e451243af8c2e218a124ca131459001611181250352042412480050e6a139454587b9075d31265498847151d1ee61bf8361107e0c744558a6f109a2a3a1d7c223075e29bc18e837f06c10ebe1d7895d11ba25bc6238a6b06160dfc1b18407107e0ecc45583d9151d139639a82230e7a1cec5438a7f0dc21cb43d387c70f9e2a0c549884f09ca1ee41668ba790f2268e52288dd144a20c2465ca55004e0c8418f80248f73296c0018a53011208c447a870f944624f2272c73b14fe1cf4543873504461b8439687cf15261f1c541884f0e5e12b452e8a550fa602740e4814d00b6296c001800114a6021c3428231127224ec45f88c31246246c0ac85df0af6319c20381c703a61a9434c43b1915601761bf883e800b092411181250352042402d8a5b005a00ac014800114a600145458c4714d6017412c8943128a23744698a4512be0ebc5378157063a017c48d83650a4a230c203842911e62a4c04482cf10f2206419d43af988e1c34535405d8446016c52d800114a60b041d7805d011223cc461891b02ae21640ac43af84460ec41608c4714d6016c52d800114a6017404488f31186246c0ab830b075e31741d6c3b3074f23744b7405d8a4a017202fc31d00be0d9202eca5d14aa0dfc1b1841d08360272002c125005a00a41d681250352016c52d80030002294c160805d02ae246c46188f3127620d40448231144a2374002405f94ba29542138425013901761608223024a06a40848a5d14aa016c52d800114a6017440c8853074e21645498c4d02b229ac48d831511860d944798431085e0224292809c80bb0b0409281a90212016c52d80030002294c02e808911e223cc47a88bf1186231c491891b127a20d40ac8231144a23744dc8a19148a15ec111805b14b6074c33485bf0e2e1c5443b8a93083e0d94184882080bb06a43878c4f000b0b040d4805f00ba016c52d80050002268c4dc89eb18be056448c891b123e22fc46188cb1246255c49d899f03a60bc43dc87af09ca2e9a387c2c100b6000c0008a53046224e449d88bf1186248c48d883502b228942bd867b11ba26e44e18a450b7e14dc29788770bd22a4c308805b14b6074c30b8c25151d1c361858709805a00ac19d45bb86fe21021d8c40706fe0d8a1d7c2e903920f4c1ec8a8f06fe22ac22f43ad84b20e966288948866b1d6c141c49d09a50926111812503520424016802b058e0a0c1d683af074a0ec41248c5718921cd4384870d0e761c3c5458c4714d60cd44ae88dd137228645228c6f0b762082637c5bf10fe15cc5498a73113e173c41e4c4983520a0c1d283af024a04246244c6d883e2a4a635c64f10cd)) (q (ReplayFast.packedGroup 6 0xdfc6704839997e0de466a841f185100060848001024a20e46934cdf880e3472668c3d9076920e61b3883919a229ac45b88ab19aa29ec5478a6f07b234c466f4cd1907232fc20388b71156227c53d8a8f152619cc68e8a4511ba275c357862719bd25be10e827290730d9c4218d2306ce210c52a8cbf188e0c54170876108720d340fa8753048900060848001107225bc535837f19aa29bc185802d00560cec4b288d9136a33824b7c109000220e42dd837f107e046c6488c47062a106c6948d24928715ec33485ea907320e445b8a7a9073351441c88ab113e22d466a8a8f15262a1c537867312de29ac6488c47080e088c68e8a4511ba250c4ae89ad19a13516455889f116a0dfc5478a93150e33543398a6f12de29ac6a2884292df00b418583d91876257446e896f148a0ed41db8877080e09d43d387ab06be2a0c6a3c8250f15351639a889f15260dfc01680291922311c18a84070872088c43d834d148a098446e8a67128609526a1c3191839348e6918a6a9a8326bc51d89d89a7f207c2cd4d3d8826116269dc7c110ed34e63af8d3786fe210a69ac3791085346624e85ae9a2f0fc44374c0d82da0f424a5c3fb10d5251e39a881291b7236c4a548cb9456251a000c109029a3004000810911962a2c60684071a32345a699c0751a1f127c37f4c0d829a343c68b836706de0db45338a6b14ba29546488c7d0836107c20e823504762a4c04e8a7f18a22954013882d144a2374522887910f61edc333867d150629dc27b8c0c98a31cd439b8c51150e10d4696c5631025343e68b836706de0db45338a6b121f243c5498cc9883e3242487cc9118fa10e411d8a7f18a220b451288dd148a21e443d87ad0ce62a1c45c8a7a919700040a68109121e101c65f8a6b06fe33541af8a6f0612209c4658cc9074220fc6878d2386d234ca664c02d005622dc4558a7b151e0f6419e8cc9176f2edc4b0490f8002042448783671a462a4c44f841f197e34b2699c76114cd34c63138d09199934be5db89b09a470424000890f1a46349e1b3811b1a4e34b65358d2b86d2299c694c76b107d349e18a8c47197e33fc20d883f0ed63496692875314fd349652a80270e06091400f81f5069a0d441fc85cf0201348e4878367116e22ac53d8a8f0ce621ec52288dd13ae1abc3138a731a3f173c667c75f108524566668a7292230f4c117490f805200ac097891511ae252448788dd148a347c6678a6b1a1e2444469895f005a0dfc66a8a6f07460cea66ac41319a9348611d872c999f311c1bc8223199e20fa609c31d1825347e45b889f14f62a4c68ec67310f5346e3f188889a330d9c1b6835f062a29aa628c73518a1345e015802919f1345611d8c7c9a2721dc688cc5713ad343e016802b005204bc19f8cfd12213436170809c9a1723544ed4d09936a218c46c8a4097f32fe45224d078c2e1aba682c6771a071acc680c52d10ed333e01680290e6a1dac6674cff8716210267eca3b12bd33ee2b68769102533e64188cf7825e33d65178cf393be245a678cbb50f5a319a677c7b70e4133b624c85ae99d7235451449199466246229cc87b0a7221e2672c31707953236044815911e6000e51a891a800306a40a68109024a000c0008c019802107c2098c299526214c5374c0194ba29546148a8f109621344238a7714de2a4c18e83d1118622341b282db180130a652e8a55197229bc429885710b22a4c5418a771132222c44687e1180100060e48c2914f60004203841f0836104c5498a6f0ce62514545837f191a2a3c43d8a4511ba250c4ae89ad19a23386666884119bf173c5394cd186fe104c5378439005a00a461d8ccd14d629cc18a834d043a299c12a87350b9e210a646c02d00563234535830b067633844ae4c8d86fe22ac41f8a5d07f60c54623834d08be098415b8759060d25163398ce884c71b942c3849709ce1212000ca7b029a00b4015802900022a2c1bf8cbf06be0d8c5358309104e0c7418f88cb14de323454783d90676257c4b088d311aa251451e8cc908ba20fc174826319ad332645a8863150e184430b879314ee2a0c27c860c991b297452a88ab08b2117441f83fd05aa098c183874d04890006016802b005220c45138a2d11a6235c4af894900023244535833f07a6116422d837b05d2335a000ca7b000205346728a6f11870c741af8449079500060a6800119ba29ac1ce8309061629bc1f583ca873b00b40158c8c8003016c52d802d005600045298899115e20c45498a87144a289c33988dd11a629144af887b10ee0b443d9808911e632444618a6b12360cec19f839d02ad30a60e4805b14b6000435281d3124622fc48c815702b2337c20f8a930cfa33ac54588b718522a3c0168cd1199230ec5354c29916e00b40158c2914d60c2c668833a99d7107c549840719d320c462e887a985322c452e8a550836107404e83fb062a0dcc22f834d06c20adc0fa825b060e09142b287451852202266fc02d0056337c545837f116e32fc22c8a6b07a6334419f4cdf99be33966728a8e99cf16fc29b887699cb00b46488a6b191630ea671c7b310ed338646e8a4510f5337e016802b11623374535830b191933761fd837308b1336e182845c99b31a2c27b860a99af093c5334cd5863a0d7a669c34b0dfd3346016802912be259446988d9128a26d46668a730b96) (ReplayFast.packedGroup 6 0xd9c06b8dfd135a26bc46e88d31372289c2df883309421cd42684e17811e022c03680690d721a8444c86649a17342c5144e15811e022c03680690b761ae435088930cc9384e1e9886291b323644da8dfc8f731ee46fe4da9870a2b52604cae50cce1844047808b00da01a460486a10cca36a457e88930b7536a60848573015e02ac0548e150b82035c4dc8da911ba2b744d68a2501c6165c56a84871c3e052a604c10915ca15cc3338611015602a435c8e1315ba302457e85c11c2a26e406b80e311ba2b545128de30295302657286110cce1ae47098add021215cc70b8ad501c6302270bc0ab015201a45308113070a04140a54e139c2e36a467f8afc9b5304242b985c1137223744d68a250b2e121c709802102262b5405780a9011e2a7426984cb0e6a12c46d488329c3f0d9c419873509a5384e05580a901162a7470981189c2f042406b8e158ae63022706c08f011601b403485f30cc61a8c32e88971c1a21a2707c3f1144938362f98e1700da01a432e86b70cc6022c04786a3112e3834413882315ca199c308841f1c1e2b54708835f1c2a26e446e89ad1c3e36b456e4e1f8ae60d144dc88dd135a38762cb8e1b890e1bfa70ac88b07a6023454e8e1515ba0d141b28375048a386639286fa9c2b15cc0718dfd18ee385270bc08b00d2034c0b84e15815e02a40468a9d00d60d9c19c830b0b7e2b84250836507a20a6c3ec824504ca1342708c08b153a033c08c4e0f90462b9405580a9153a01ac5308e0f1c22050c0a580cf004a0e0423b82210dfd383e05580a91c1e384e1bb814a9c1f15cc05580a901ae37f41a389ad029223740848e0e9c2301a453080cb0209383e4dc85c09c1b008c00f85f30b1d366e6cd87889c17042465f4e098ae6165a703c6690d5538163d588769c0716340b74e0187a621ba6ffc38f107d37f62b985989bf707343594df9815a02a41b38d8e9bef09043994df584821cba6f9c4fd0c1d37c644a88689bdf22544334ded8f6e1c626f5c67310ed37a639a882c9bcf1edc38d4de586e6117a6f1c367106137863d3871a9bbf15f445f4ddd81f635426edc8ad10e13766308886e9baf15dc2bc8bca9bab0c6418d80249ba72a6452e809f01b603845e54dd18c8a219a6e7c7a7101937362038364918328d44604bdb97b60222270c77f0a1213826e5c38f04e527ae4f58dc991ba28944164dc7815a02ac6cf4dc581be0ce2660c0e31981370e111871a9b8323940334dbf8cce1b326dec0af015a204a6d2c6670cda36926ddc0ad01560d9c6dcc41308a936de39b880d15f136d665188309b671e4c57c4db18832116a6d7c5db15aa36b62b98dab81c616626d4c75706de2b626d3c36d106136963038ae897a7121c26648bf917e2f4a6d1c82d01c636865178c7b0b31367e20f845c9b3b038c19c4a0981121f1447c89d31411366e41484811b0617e44334d99946626626cbc5850c1136564578ca990d232a46424d938ad6204a6c8c37b1b1f08ec1384c8587fe32126c6c51d0df1362e3e9823f0e5936261bd835c9b0b36146c3c65310cd361643388690caa32126c1cc3109f536063e988109aff2a046bec6e10df935ee433886907fa2fba6bcc66d16e52fbe3258bee9aef1f542b188109aeb107c4464d73872607840a44d718bae1b3a6b7c3fb069d35b6256872a9ad7208c2d94d69862a0d826b3c84f10ed35963a7872c9ac70c1422b4d6190a634726afc40706bd35761088d5b8dce1bea6acc8230df5355e5258d5599d620b26a9cc671059354618a83509a9f28b44164d4d992a33326a5c6690d5d352610b86fa9a4712742db4cd798e6289a64ac9b5105e23645174c8f857601d263ec385108131b662b8a3698a30e142ed884098032a2c600800114c631362ed8cce980300041c28a6292ff31942df490f945626f23dccbed0b7d0fc652389b880b72fe443b40018212009c08d80011516016c1b3836f06da299c535831519922a4c3dc8c0110a6211c4288a6f151e29dc1f8816502da0d3c68081008f730d9c6488c6d14ba295463e8c91046e08ec203841d013a29fc4878c5080b70004545810900b620c44bf87b9152525fe40c802d0056214c423885114de2a3c53b8c8f07e220c451388d3135e33346808a729293022420688d791ee281c4bf48c7843a325202dc00115160434084805b152620c43dcc41f192229ac016802b0052289c5168a2f11a6235c46c895f1292245c19d833f025e0c241e981c906be0d941bd822314ce093c12a82e90e7a348c22d405b805a00ac0148831144e28bc46988d912be26bc48b8ccd025e29cc02d8a6b06761c341848a6f19aa104c1bd836514ce088c4638c4d0e6a316453f405b906228b446b8949144a2374522805b14b600b40148a53062a32441b9840706c221ec43c8d1d04461a140e98923117e23c43dc808914fe0b1411d8cd69a8b1614698c6e1105134ae2c288289a4f1b8c4144d258c7e21b2691c8a3150d3406322886e98a331444168a2511ba291443c87ad0f6e2a1c541821d0eba338637186fa9903241451989228a5714ac68047b9862a1ee4203836506be088c1ba8c80996b0e1c66d4c498c9e21c2614c2f908a923ee017802b1969234618b83e5069920e604488d111f500060848001189220e45358c2906ce34aa614c83914d6312440c802d00560cec4b288d9136a))) (q (q (ReplayFast.packedGroup 6 0x392e0478c3f011a1c0c74387ee9c5339bc2df4c4f863620a261fc7a7117a2ba435b80af015601a40368c3f0f921b8c5828c7515fa38a45768c4f0cb9391e3ad8baa9c5322b43674c75815e02b47254c4f8cda214443b8a4b145628a44168735175530fe05780ad187e1d147234c3f815e02b4046808f0fe222547484c35936a31d419c4a39944e20ca45ec8bd15fa175474649af815a02ac1c58c3e8b1f007c011858e917b2ba435b806900da22f433e8b05135e3a14331405f80be2b8247ac8f5011126be2e48e8c9237313c41648e5994620b245ece8d15d215ec35f8a99013e297430888bd160a21444728831144e28a45128a3b1456291c4d78a39138a286c52589b90bd217ac43b887b0b7e17041688537035e11ac05d808911e628d448d88e7133638a4572864f160239a44318af902f630d2714cdfd0b2e05e4282815709c60eac3bd882097d31b844ccc7450df1239645e8b051d1a1afc47289990bae2b524ccc36d17d22b72472c3671d1a1afc3088e5f160122f674686bf1c423a34574857b0d7e1adc05580a90c2220c45138a251476291c4d789b90b82042445e864f15ca37f406b88e502822234219886891cb2b947148ad4917b2ba42bd8a25148e26e42e085bf144e28ec50d89c514722a6404f8a5d0c222c0442588630bd217ac28483d302f60abc297846b029a02ec03388e5182628cc57088bd13320e8c00884e30dba2082746cae900d201b432e86610ba23a3274ac08911ee281c485810e9d1b3a342e78afc907720ec22e4e4197ce3902749c747107d251e05780ad128d3a367468e8716093a463ad88129d1b16a43088aed0cda2b542bd8e911456276c5258e8c9d2302bc05489bd145216fc2508de909993a364288d1d0cda21dc168857b1532027c35786ab039a14ac04488f311e228d4519899b134e3a345138a251476291c4e289b90bd216fc281846b0ab638142714e8f811223dc503892703a13a3605680ab1a3a369c2038add07f63a2e1b984549d130c544144e878d6e3a126fcc36f1bf22b62742c8991ae927764ef89dc9cb31b8c72c4e83804205b46f94e818f92224273fc4fb0f1139f65138bb4878f209c27c860f078e2f4273cc6e30dc21faa73ac4a11ce704242e24e6d904a1e22735c5711051371e40b85c08d6f39ac35b8c9f8d722bf24afc74711ab1b8437d46b9913e02b4055841f06fe117235bcc9f15f239b45808e6b0c22022c54e86b90d6e2b5446e8a2911aa28f46648119019a02b4055841f06e62f0c22a8ae107a6389a46ec0ad015220c4416836f0e6a1cdc469ce7315b11ade35c86b7015602a407d83890ba2052a35ccadd11ba39ac3088e6d160239d451388d3147239ec57084190d6e02b4055863b0d722ba422d884b1c25237673586111cda2b7473a8a2711a628e46e38a2911aa276c4af8a2511ba26e4333808f01162bb434d86af0bee2c0456e8e7b15c239e41be8ad518260f4c43188171032170408e83389cf721341ec88629cf3107c58080ad015601ac034845d1cf211526e3cadd1cea289c4698a39144a23744dc8e6d160239ac3338611015a02ac047808b00d601a41b38dc70d72221434d84550bee39e61e9840510c6230c40b8e778212170273acc9f15f202b4054883106d62b6441687350e6e39ce6c88af0993f39ac4518e6d1cd6184464f4e718852222a737c3f113ad327e58080ad0156107c22e845b06ce0dfc1e98afd11161f244188af5144e212464f4e6d8d6e023c04586450c9e1a6a5e4c0111792248a735c6b7011e022c350863b0d4539a642380af015a36f439a882f144a237452288770f4e203a733ca45148e2832732c7ef0f11398e63688629cc331b443b4e5f908e02b40558e5f146e2374522887b080e117272fc0ad0156218c1e9845e9cbb1eb439b8e5b9aae21da72cc79315e9395e35788631cab32844ec4e538f521b5438c4e5181ea0d4a727c0af015a203a726c48709951e0e3c183d0980721dc43e8853080e300c5704e4b914e1d644094e49815e02b4723c8af102539161e58ae09c871e9c43b4e05909e3812720c31f053138fe18e8d26932b26540444e3d9a1620b271dc0e3067536a60718da89c73292c71bca2b13d938d60718e3399121662717c37d0291387e42889c3143229142f4882110ee1354369877b0f4e1e2457a4c5b8dd21e225f4c0ad0156316a35bc08f01162fa435b86a097d301b40348be90cca1a343314e0d82fe1aba5f4c08b011e1adc34d85f515ca383470f8e2f063e2bf441286670c222a745308321004a2fa44188e3186ce385a5f4c573144a289c46e88d3137226bc5f485be9c5f0dfc4498e2d8ebe20fa715c4a117e538960358a6103f2088270fce0d1052022c04786b70d3617dc71280ad01562a7453088990dca1b9c0128e1f0bba367c09f813901a9387e1bf8e179132371a70ac41f11152fb64dd8a3b143525be2df8bed0b2d1ade35b896e98130c54698496f9c2e2b9470a8afd1812199c3088e1f15aa38a405680a9105a20c439a836706da0dbc56e896f15b138a605680ab144e234c4d78a391bfa038c56e837308ba117c20983d307f62b845808e27909a218a712ce1715ca385457e8c090cce1844047808b0d42387c56a8e211062289c46989af1c4737f40718cc915b9388605680ab06ce367a70fc573015e02ac05481490286) (ReplayFast.packedGroup 6 0x15b44084917945e277c48b8a25148e26e45148a2b13b619cc2e284a11e16072409686b30096154c2684f0b95ca29d422a83e907ce01d42b4880c9e131da418e837b19aa0d7411b82351e113c1624884cc9dff0f945e183c9019a06ec1478bcf013a3c143c44c8386f60c741ae823b16be08d411b8cd502122ac45728a751dfe1cd45d18305045e2cdc6418dc71b4e2c34784c11300a23b7c012809d095212442b184cc990719cc6418b5c9e0f15b44094dc7944a291c4dc8a291456292c6e38876845f0dec18e83e5045d3bfe18e835d04462ac453a882d1dfe28b433e8a1316b627bc38d86d31b513c1627584f500ea00941f4816107953c0e03a8f0189361be277fc82d145a28a45128a131456291c4f78a4b137221dc40a88170e36170477ec2231df704241b14ef987ca115277bc6e90f153bd616d878a932328cc4c84ef3916a22ac45b889f16c62d9c5ae8b69108e3b5468e87ad080e2d7c778c23b06b93bbe12083649ddb20c470785c49d8f28f44ed862d1d8e218a6fac6ed1be93bae16f829a858f20641634ee98cb2195c03a4ee78ca6195403a4ee58ce21acc29485be9dc7112421c835c9dc30d441a6819702013b7e20e811506bd3b7650d88209a1b011c6864ecf885239026eac7d70856222a6e4c7590e0136be218888c9b372b2404e4c758c12182c24084fc91e328cc4784c0388ea13f25f6c5cf16e529164108bed0b7d281601980370b6927b65198a04936b37244dc49b186160cda41bc42906c9017e02f89b5015e02a454e808f1d9d017e35c86110d6e26d44f683ab0c7e2bb43228ae518ea3b742b9808d011e2c143f7867300be219441b8c03149629146ea8a2b148e121c4d889bd13ae167c2ed85c10d5e047456a4c03936a2bc463a8af90f5a0eac4f6863f15da19cc5308a9d10ee300c42985fd15c21e240b68bce80bf26d457889ed0756191457286110c7e2bb463a8b050ce62be43d6805f15ba36bc43b8d9b10a62b826d7ca4b145626c46d74d9b936a27b41d5864515ca184435b863f15da31d476e808f011a1fbc18e86e31b35017e4da8af113da0eac3228ae5160a31d431f8aed0ce62be43d686111dbe21dc429805e9dbf15cc05580a9149629145158a47136226f44eb85990b821abc1c580d7023a04240a08ad49dbb2be42b98af1011a023c57a87eb0f523b64582884f0ce621dc5258a451456291c4d889bd13ae170435785db15aa3b6e08e8dfc9db3224c4444c7598ea27b276bc89b10793b564238dea93db3a644f64ed3815e02a425084ca86930d2437e4ed1862a0d3a4f6c6b7015e02ac034806d13da199246cc0e311b22902767c75f09a6134424884b09c830c741b24dd5815e02a45258a2b137a16fc25084cc97cf0a5c3c74be194c22a746ea49b5936a1d1c7678aed0dd20eac046806b14c22a743088ed11602191457286f90df615cc2438597135a291c4dc8a4517c21e9c3ec8b050ce616fc43b84910942214c3978ae103ea2f9c6d44be18dd21cb45f08e409da33b3c034806d10b6199474cc5cf1d313b3e35b80af015627b62ea89ec9d3728ac4d84dbd89f21e225f0c1f517c126d637087471b7a22d44da8b011b662bd26dec9b515ea36f457c8793160126d63a389b5114e36f24dac3ab0c8a2b943a385730c7e2bb457a808d011e2be44da8893160a1fb433987ab109e3a6c39549b58e8e20fc1bc89b49b532f8441449b58e8e20fc56e886906ce0eac3228ae50ae618441e986f90df6121c1038597136a277c4b28da9067d244e51589129d9b227c4204ecb903e1662764c8b915f13b1e0c086ae9d8b1b8c37c4e4190521e243c584f91c813b0e37187f09d8300840668df29d7f228c4444ebd883e224275dc6e3043a1bfa75cc84f10f11e1e3c383d09d6f1eb43d58af10dd22bd275ac08b00d23ace190816e9d630c744144eaf8726115260ec31f18393ab674e8af09d5703341e54e5b90a2396a754cc17137d3a9e05780a9153a023c26884d3091e12c2752cc5d10ed3a8e57887b715e938e671c88769d43050c56a4e9f99d620d274ec7ad0e3127b645b86ce917b101c1ae43ab8d6e02bc45e80ab00d201b44f686610d9e0eac722c8a516090eae57488bd00d201b44f686630c2239141d54e9b90ee12844bf4e998ebe0a0a722c3d30cfa2c044258863146e291c5228e4510ed3a5e45b8afc9c9f1b843954e4585061d243ad8af10f5a2be21d5c6b7015e22f4055806900da27b433086cf0cc62ba430888b715fa39141d5882c9c8b1cd414149ed9c9e27b44578af893db393c45889ec9c3f31744174c3f890e39ba1d5c67d0af6289c5148a25147628ac52389c514960eaa4f6ce1f160a30fc45e8ae900d201b43088aed0cba0a0c39a874913da2bc270fc8991c9d0eae4288e1f0bd621ec184814d080e0eac7224e4f987e22f457486b7015e02ac034806d0c221b3c32e8e4f15f23a5c141c0af01520a0a74bc7351d2e1d245784e97815e02ac3678aed11122c144f6c7ad13d93a3625085be93db02bc05488510cda21dc5258a49145628ec4f689c5093a132c25087190da6206c36a85e915ea3a1e26a87889cbf29343ff8a1194262842725c317105130fe61f8e5f1c9539e60a58ad49cbf02340478e789c9722f435b80af015601a40368e4b15e2397c32e88b10d9d39be4168e6999ae165a72fc7491755)) (q (ReplayFast.packedGroup 6 0x7dc5234a9d8e7a20ba54dc6e30f161bec1018a4694c3173c52cc7531085295627c8484948f0acc1104a3b88f21b8c24f8e7e946b22c46c2402595120092515ca751455288e5488a22944329f45104a1f951a287a50eca95143928665428a18942729b45094a0794ca281a4faca8113e927ce53489f293d329c44f449e794f2279a519c41319710276530809c93cb29844f249d394be274a021c031008500e652b80389307009c4c140538062014a026c0a10099013e050804e809b00ec026404f8076013a04eca590139007600e809c8037006c04e401980320272012cac5004928ae558802494472b340124a219572009250fcac900492876568802494332b040124a1395520092503caa1004927d655e802493e72a9401249e9955a00924f3cab50049279654e802493a72a6c012409381260092048c091004901260248024808f011c01240438086009201cc0390049260e52a8024812b02540124045808a0092033c98300cd00464c180109257260c495494193062502471c98311c502264e98088919b274c466492993a624a2486c9d312192486503892091d7281c47548cf940e233a464ca071191278e50389f4933f281c4cf498d940e263247cca2311f1231651188c493bf288c4f9496b944625aa49aca231269242651189089203288c48048e19446238236fca350dbd266e51a899a929f28d44a74933946a24ca47fca3511fd24b6519892c92f728cc4bd494d9466253249cca33127124165198904934b28ac4d249c594763b72477ca3b11dd270e51d89c492e328ec4b8492f948e24ba4c2ca47138525de4c289769393277c4e449c193be270229dca130a7507ce50981f29043288441049e1943e20824d2ca1d104124be50c88208dbf278c36f492d93c21b7a490c9e70dbd23e64f286de91ef27a436f453b934a14ea0f9c92f03e523be49681f2836724840d9408991f20222475c8f70111019e477806691d323a403348cf91d6019a008c8cf0021233646680109193232400848c5918a00427bcc7370e6a1cec5968f77843a31c2615c6f11855103e3d6840e9eeb20c45bf4ec18b1a3b02741c58d1d053dce4578d7a9e9f1b8c7a748c38852230a677c6d519dd3c9e1cc8f269ee31d846584eef863e3bba789c3991e253b7e1be8ede928f22544a34d8b8dda362a616c04918590bc605282f085e7029417941d1814607420e9c0a303a503a601580e885df0294177420d805a0832087c03d021d08b601f822c846300fc11844a78082129a245c02f091530be0178c2e8ab3029c2ac404d805201322adc0a70ab5013e014804e81cf00ac0734f6f908e21e27b6c8ab196d3dae1c588d0935f22ac4d744b1809212c22b7c0af0add03fe01980fe820700cc081410180660402082c03302090c1e056830680a7010c02941e38156078a613c049184d04660228118820f00cc0834245808e0912110c035044136a60558da89e4700cc7914c038a32300a7b4c31d1de13d9e4578cb69ecb01440a44e6789ee181a630ce6710f1286e51d8a1b18c13d8e27b87889023153c2a088109ec313dc37487db0f11245e20989169ebf13dc2a84d119a221aca4fdca1313f53d766bb8b629eb733ac4184f5980a2052a7abc9a31da9258651589609eab19f45ad4f5384361bea4fcca3b13f123ce0c4845891cf211c7a287bd011223cc51a88e70f361e640334f51892212127a7c7891e9b146437c4f4b837e0f2a7a4c28f07913d1e0c2886291e323c40444f458c5a3d0e1f088629e8319e443d4f3f81be0f8419c4f3d830a0ce279dc1f7079123b603389d311d93ce633e8f378af616fa79ac61716b53cce0dc845c9e631e4c5b34f2f860a1da440548c1918200425ebc06717ae25626a3cd470791262e511898a9e5b0a541e44f2b840e1c02794c9a9131328d44c449bd945626f42e04f278ed6176c4224f2589421712791c0c703160412790c05102813c7e0e484549e3b0fac45d4f1b9bb21aba78cc1ff03fa0f2278bc8250dc61b9c14d83c89e2b1e9c250872a9e2701442ed81489e231b9477f48d79b8e20b2207c7af0f62022446b840e9e1f15a44094f0d8f6e21da72dc66d1cb53c2e14b83c89dff124437c4eab864a3aaa6d4c1b50312078a4dccf0b0e31245e1bd891716ca34a41bd831d06ba2b945588cd5046e245c5b289b916d208d453a88b5115636a45b18b67004a033c77f4ef38ece20fa6d4c37b19aa042418e8ab114ea22dc7798b5d149619cc51589bd0dca17046d48c829e130c144054eff9a4e35de3c98b609373227c4dc4bdd8ed6210a5e7c4f50f1127be2b1880c9373222c446854f0386027248bc91716d20dec18e835d047608dc66a8ab115ca26e439a8ba311460c1422e8d77036e02724dcc91716d20dec18e835d04762d7c11a8237044633540848ab115ca29d44168a2d144a284c52389ef13722f740dd811718260f4401283e907ce01d414d848d179e1d8c37c4bdd95622b9404e8eff11221e9c5ee871b0daa2d8277fc6670d2a1704641c57b16b5245e1bd831d06ba08ec5af8235046e33545588ae514ea320c3d387ad0f6e2d8c5b08eff166e3c2448b8da716193c2e40d85c2922f29d45728ab1063a0dec66a835d046e08d464187a704762d7c3d68b630f6e2d841828eff166e20ac08487691e122c345148b5d0bba0db448b4a299172) (ReplayFast.packedGroup 6 0x3fa6114822717753f5e752882e9fab121c37c4f1587aa082c19b4e4f84b2095c0f38230932326444c34d839b063ba44334d838dc621a415d82b50dfe1e2c3c784970a92360a715c9a50bd217ac80886d70a06149c0a784e31b323702600cfc51f4a393c6008b6716ea2e045a28acb15fe2a3c5988ba10ae6184c1858c8110f6102c2049019173a0dac4188a27145e31cc4ee859901c63eba640c5731496293c74d890f1faa2692600cfa51f8a40646008b9f17062a4c5678b3316d22ddc7eb8b46980340647d28fc51802408c7158b37163e2cec5a18b39167e15cc3098f1514962924527890f19d6270c4ee85c1106217ac357836f19013c5643b8e050f4e1edc5a08b3d10161b848164e2b9f8a3e9480c8c0120460c2c7f4857b1c562c9c5bf8b7b06d640447ba8f1516f13fa61858b5b164a2dcc5b7857306d640444188b6d1e2b289437083f118ae16fc78a88769c570c2c7e2857b1fa621ec715840b08121c0c808902516562afc5798b911fd2184c39d902a9fa715ec5258a4f1d36243c67589a513ba16fc020902910620dac5918a671fa540a60208b6515163f4a7f4cb2b1ff22e42715c57b06163f1443b87a71fd2381481486e12066184c8178e2b10121be42a984870d5635042cb4e2b90ee1e9c596836b1c552fce5f98a24a05f1b848178b96a0671b845b1902f901640b639686fb060609041105029971240945948b8706d6184c40488310aa628bc4ee86aa9fd321dc3d38b2b17222e141b586e11c5720c43958e2b1449300639a8c0116762d0c59c8fe91cb62cfc3d3902898031cd4185902d0af630045bf882d144e28944e283f118ae16fc43b87a70e2240a45bc8b7b0e8a38145be502d8e6a2d6c5b98573105a289c51289c507e2315c2df88770f4e1c448148b6d16de1d147028b7098030c2c39a857b180221ec43b902f081610243d38703202240a48128abf15e640b45c84c018af6292c5278e9b121e33ac4d289dd0b7e1704416804118022d947e9c6131fa540be185873510f621dc20584090f4e40a43a4902ea0632d847028b62a05f15ec5c4902515de2aec816c82d0c2640ae5178da313ba3eba814c6e30f12219c4348c312041409e3ba85e8a04b2d6c5af8b610af64042811c6e310ce21a437c85212043066c32e501f98ca21da80ec0e32037184c2cc4e4f9c9e40663af805ca02f25844d89015840e1bea809c7591079404636a87b7138a403e5248876a01b1274805c75f0df140263a3805ca00f2be45448ca8a00b1b843a3872a9c9f16447d28fc51c9e2dd45c08b45173a2cc45d0857b06160dac4188a27144a33f44e189c518ae23e2727ce4f15ba29b465450038e7a1eac72d4fe98e6a396c3d587b716821d1459e4e4f9c9e3fa27f2c6d50e922e32727ce4f14d22b646544e4f9f4a393c7f28a4b19d6400a7fbc7490df13f9e2c3849709093f967e29005138633f47fb90070b2223e453e8aed195123e61b5870d10f610242058877103620c45128a2f07e227742df85c11fbe010423787110a6e3f9c47a82091fca23e2727c30b1f8a40245978b250af629144e284a1144e292441688770e6a1c2c3d38e4f165140261858fc5200a27142bd900794f22ba46545005944e400e7fc8ff6a0030bac3ff4fe5918a1dec7f24fff88163ff62048bda9ff720941af4ff986d620c27fbca8d15fa32a27fac11d0d5d2f5e5eb82f09fe71d3441f4ff182120d7a7f7c15517953fb62e98c7c9fd724044744fe7835e3f7c020840910ee14dc47588f11206249c7f585eb0d5e053c7f34feb8616186430a8dc107aa0cf44d880b306d203a27f4ca95160a32a27f3c3a103a20da44d84fe5817617c27f1c5cf1fc31d4c41e49958082102443b8537132a129a7efc0a701461aca7eeca8115e232a27edcc8510d13f66574801d0032006c4f34fd786d60c2c2b986131062289c5128a2f18e627141f88fd593ba16fc7e9cfc30d553f4664085ea9f9f122c7e6c011131d3f2e482810e9f8711bc29485990b2e03742858fc29f930c2c4e24fc7834602ec0bb81569f8b214c42c8b769f87122c4c38991117e3f0636c84a69f7f102474a4fbd863e0912640c1a3029e05540e88c81021d3eee0e88fb9919e249a4cfc1d109c6267c4934fb7894e00444cb4fb58c22219a7d9c66916713ec649181d09f5f15d430986ab0d5e14ac475892703a205dc0bf8fad8bd6166474d89c69f5715ec2e04fa98d5e34143128bda9f4f214c4288b4a9f4b3e94339867d16d53e965c1866916ed3e8e5bf861716e53e862a0854b09a13e7e5458b7f158e2bec5cb8b190d5e1aac0e781cd1f3b155c2aa8bda9f3703f47ccc3f9069d3e5e5c1861716ed3e560dc81e29f270b7c17182049f2308fc3994f8f852e1e2a7c6c5470f113e2e3a7872a9f1321344248b509f0f152c2a384849f0b024404a869a9f071e4c58b4f818a9612c27bfc84b10922dba6f3c6d51bcd3df65bd861716dd3dee2a787ef1dbb025c3504e7f806a00cc1a8469d8de20c6441446998d3a026434c4cb9909a211c5ac4c2383860462608c49909952b46375872a959b308c5bd4ac9951a2bf403a4ac58dc636f2560c6e30f12151c51d4abd806e125c5544ab98636304255ac84b109a2d2a558c30705621e2a556c9e70c2e2882554c045008e0d8a552c049008e1cca51dc6e314762a863c586ff148f)))) (q (q (q (ReplayFast.packedGroup 6 0x23ec85a836b158e2bec5dc800317f60564860c0e5067a166485dc20921252fee2bc8bfaa16b189c73d8a3d1d3623ec52089dd146e315c675896106160f6441889b120e63c5419c8ac715f6082406e90a6a0170e6c0138cb9216a42ec593900b06d242fe6288b10a0170c2c1ec8c511622038c19c895d12ca31ec2b9892f0b361b4c243900a99cf1a1467350bd91e21e7c6e0497f8d0a25fc69d50bb8c4e39ec51e8e9b11f628dc52089dd147a243c74d830b0ce615cc2e086ab0b7e24bc01e8fc2a16b1024205840710b60e6c85a8b2715ae2a8c59786271cf628f451b8a4119d6315c4ee88311b4e0d9c85950b58812102c2ef90b5156e29ec5758b7f06d620c485cc36b06160f645138a25194233f44b88e7b207a26c483983390a2a082406e85951b8223a4462892f1232253436d8159216f0a141db50b58812102c203885b0736189c73d8a371482315c4ee90a906ce0dac1b48ac715f642ce339852d8d5e21dc35581c90a5a116422e88f10572248c202817503a142a63138e7b1482277451b8c57147a33ac4b08e9b0812102c18583d9136241cc78a87090672082406e8831158e2bec853cc0120ff19dc83f4c0191e242a45dc40279802009c85350b19f3a1aaa857cb41215b1eb459e50ab967e1eac5a050a7a14e2d1206dc8f1177240fc06d90931c65036e07080db2153370424488c0a14f2b745368d7aa0a719cc83b40279802009c8298b80a14b1bec851c6e10dc62de4850c7b716f5427e6fe908b8a22166a829caed14fa35ea7d4cb7d0f562dea013cc0120a6009c5988ba121163ea458d509da07e36ac849c5770af223027d4cfa92125421e174845c9f53038c1b48853151e2bfc565830b0bbe0e6c6d38a27144a28bc67e8c5713ba41cc78a833906760f4c10488c9210e101c20584090f4e21d48428fa91a761ef43d981c917162e4c5cc845b0dc20c0c17e87450f161cb484dc1fd05313efe2058fbea1172cc4845836b2125422e2ef8b312116424e80c8b9ca11720c45138cfd02362a3c57f8acb20ae26c45478aff1062289c67e8f1510a62b2c08d9057058a10242058a2518ae28bc4ee9073059e19dc47888df210a0df42038a2d197a0c2c1e98573138a115c0f782e9009a093a82bc831144e33f478a9073145e27745128c5710a6082446490870816102443a82ce804f414c6009057004d30fe3088c3ea0af214c82b4027804e415a840cc351bf9415e5828a951af5332e18f83211439009e82b8ccb004e0dac8454ccb804e415c849908b1062289c67e8cca859f42040e88fa8858b0c2c4188a2719fa0cec07180dd1e2a41cc3848a2f13ba289462b8a2d197a25c443c887b0cf219dc162908511e22ee446f892312ae3704001903f03a2056435a83b90aae07b402682f1049d0b1616282cb059e093c1dc8159123a4266470804ca12f02840528258a12b0b2c5ed50938616177c01682090416422c4188a27144a28bc6398cfd18ae2774839908f2122421c4648875081610247d4908103a2038c842852b1a761ef435586251bae23b447bc9c50b3611a447b50859062289c6399084a123295c54c8d7a919320c45128c5710f619dc33c8879144e33f4839897118e60824016830b119225c4639820b041200b41858625207e375c4768bb9138a1efc3e182cb11ee11a41d983330b35423e52f809f1af5232684188c90aee165c846c4691389232646488c5123e23d40ac9088a1172a3457e8d7aa1130b2c1dc50879062289c67e9073144a315c639887710f219e433b8409210b23c447a8bb91b8240fc24488c5210715e406e8e32891315dc2448596a103248c49288f1207e41fe29586aa804f41fc185802710d2219c1fe9080804f21a443383fd0c22017c5f7802714ae19cc6408876a1032fbc02e87470eb22a243d68a80a0ff017c433507d934a1b4c37f507b8aee1b6c4d250798de20a343c550778ae6170283ac573134941ce18583d701ca0ce2830c9350419415e5348ad91af5414e600905310a6415c5d05053980240648299061174141c600e8019008d41863399060a0df0ce40bc83b4a0db14243bf506196ce2cc45ce90610e6a1cec62c8b8aa0c32cc41b58831144a315c43d8409081621dc5138cfd207a28b465e906720c141ae001894f050a0edc05a8158a0cf1e9c598820720ce2e4c3719069948e1e2a833c7a715fe2b2c70287b70f7a2e645c588f10e8a1b844ab872d05e2088c128506190ee41845c986e30dfe419624e8b66a0c71b8c37f50619c0a1edc5cc8b8b20bf1b843a286faa0bb0744358505b97321eb45c55059951e2bfc35786b30a1a18e603389d10c71415e6e88b68a0a73744829505585963232829ca7515ca35ea828c5471805412e82583b4a09f1a0c340902b0dba23048278bb89ffb15d44188a27144a31cc4e18c570b2e17ac2f4887b10ee054c28285331ff9413e20487bf10f141363e3872aa09725dc528504980ba21dc823c7470eb241165bc87ad16f9410e243859aa083121c5d7503f8c5218945ec503d86d63c561858f14a07718545ec503988d2122a6ebc2090416375a81bc6130aea0c2c1b480e31b5626b44db898512ce17ac1d0833898f30da40718c791b5540d63a38d7ca06715dc2bc88be97932f240e84ccb999626c2817c583118940b65778abb17b540ae36d90298b022712812c1d10d69) (ReplayFast.packedGroup 6 0x3c5438488cb10561024205873f146e29041d38c5713ba437c43b812721b637041db894d220e23c2093c8770812102c18583d90c5641fc35786ab01122ee40938f9d127e256c4fb910120d5437e204840b06160f6433b91028e7f0f6418589610672036479f8f1513621c24204840b1cf618ac86d8dc111da43b44788a010cee1cfc1db897714a221dc86bc8e721bd1cfe4b087091e7e18ac6e0894d04121c4c2be89a4800f25841ec830b067220ac2ef8007148227748749105000e29044ee8a3718ae0e9c4b08f1506161c24204840b0e7e340e33b907f0a5618ac7dd86b28e7f0f644b089b104120c2c19c8f150e12232c475808911ea2ee44818927127e256c4fb88e117b241ac07481d10c5602e435a89a51f3a1b54178804d0e7d001e1ec89611362082418583391e2a1c24204840b1cf63d1431590db1b822f64467894d124a240c0e880e9000e02e447889a50cee1c4c1db897512ee27745288d028e271ddc14246a98bbe25cc4ed8a3d149639ec87e896312ba259465e83f119e6435c3898041007a00ec09686a90b891c4e88586730e25442e0158029000204aa389c87707e239ec3158f450812102c2ef88e70e2614ac29b87b30d66442410582a90b8a048c12c873500b94426476884594021e8a25bcb6106fe12da389c409081623ac5dc891f0e2512de3d38d3b0f662d7c5b186e90e9a1cac40484b71089435e86b90e9955e3fb454f50d78bbe43f44b18cbd12ba28f473d862b07b23d1452589730812102c86b8673082221dc87487131fda298a389ce7b0c560f647a2840908160c2c5ec88e704160a9415483b702b2030c005800d125e1b7c382871304a143a62ef8a7321d143f651e8e7b0c560f647a28a4b12e61024205830b0e1226c478a90db041237041db894d050a1dcc76a439d873a28f467590fd10622bea87ec39d147a258452089dd146e315c1d38ceb21f9441e3de8284a1fb0f64185833921fa4416316817f0ce61aba87ec83107b226c4104830b06723c5438485df220a184487e5105958e1024205830b07b241fc881cbb917b21e6483551018f6e0bc439fc73f0462095a1cece7b0c2243dc1ce896119d643f287fcb650b0a16c287ec30b07b20ce406b883116ca161487050fb81d243e605c80b30b8143de18583d915f62b8c2c290f59062289c67e90f3867243c606b90e1893a16d21cec30b073a4384015802900021c244b28cf3025543861ce8a4b12e639ec31583d91e8a102420585df0616438401e800900762b1c4188a27145e33f46798f1521b604b447683b70d52255443b8773050943862ef90ef12ce28c452589731cf618ac3088f450812102c1cd883116ca2a342c290f110ee1e9c4738b9121c20a843718ac510521e2c18f832101260a62870ca4b10ee102420590e0a1e31024205830b07b2199c33b8bb917b20a941db814d1b2d43be52589731cf618ac7a2840908160c2c1ec89b11e2a436c1048bd911da0edc5dc89550cee0a144738876a1cb102420590e4873b0c2c3398eed21de0e745454eed808200f47768ac6a1df39ec31583d91e8a177c87450ed93623c54875c209179543a633989730812102c18590d708222f6478a82a512ba0edc1f8815921cf15fc05d85c0a1cb20c45138cfd1e2a2f645dc86770821438e24b85aea1c32f644768bb91402437e3d987a2a1bb08c412850db86163c5419c88cf016a247c0ac44119496276c492841117714366645903ca1af292c4ed891f123223ac4918677082314ac0e886b284ef177c185802707b20e6c65c827717062a4c5678b031666189c73d8a3d146e290474d890f074e277486783690ae638246fe8bfb134a11a40728411076a0ecc0f888c5123a056433a81a10d5d104620889298362069435744119bfa03945fd85730616104416483b702b2247448c89091246043c0e885c31f861ad2208c411130224a404490d383a23b92867c6271cf628f467589611d360c2c1ec839b197220c44d88b9f040e15cc805ce09134a121c369875f0df909de185802707b20e6c65c900b219e29ec5758277010615cc34390d910f509de8518b2715da2bac53d85df06160f6486b82bf21a60d9c1b48b110ae6436c43c8a4b1492269465089710da639ec1da83b30c5e18c43bb827504ee233c5bd8bd1123e1e2c0ac878f01621524510831f1dbe006a86dc7b50f862df47f98b78a1a72bac53d830b07b2405c8698878a02f0c2c1ec87b50f7e1f0c1658b7d16f62de41d986e90e9a405c4b950d7a1462bac53d830b07b215cc86b90d9949629244d28ca112e239ec1d9862f0c621ddc0f882a511da255414250d790f2411c02e477d861628f451b8961134a0e9c1da83b303e21df414280610416056406e833ca1ab0c2c1ec90d10a72434e5258a4912c232844b890731e2a39ec1da862f218a24646e050d186160f6447588f1123e434473d862f0c6237041d6cf15054a0eb44ae50d1861628f451b8961074e43141da50a3964e0c2c1ec8b7f06d63dd45138a2512e2315c1d988790ee609d43d390a30f162dea867c6271cf6433651b8c571a39432e072833c926319dc33c86271cf628f44b08e9b0bbe0c2c1ec90b515ae2a8c4788bb91262000c5fd815900c20394864c33d218f07a410650b58bbe42d2862c30b20e60ce4861c0dd02b142d63138e7b147a258474d830b07b2)) (q (ReplayFast.packedGroup 6 0x8244188ac715f644f48a0d11901b244fe336907f0d562ee45ec88c10a0616042f4513d95f62b1c3368b1921df0df42964c8b96e636d45738ab314ee322c7ad90eea2771cd437d50a786160f64853913914ee2acc5738b5b0c4e39ec51b83a718ae0ecc43c887b0a720b2c33c90d0a273185c33691379cf631b443d4d798c4e39ec51e8a3719d6315c4188d7910f5429e89990a716b6185c3368e7b146e315c43b805d0e8e1d6489acb5f0f5a2d8a853c30b07b2189c73d8a3d146e29044b0898518ae277438489b120e63c5419c820901ba429c336857510ee17a44d285330ef611c489a801189c626840338a97002144d628186aaa14f03743138e7b1482277451b8c57147a3a6c204840b15662b9c8535133a1522d6c5b2912b8c2e44ba13bc53308e22eea003c277000e2ccc5b4912b22630dac1b49131173d02ee0d480bb02b144c67f68b1ca25f36d473d512b84ee001c5b485850616009c1ec90f3173e44ac51e89610672035c5b485cf225b12742d9512b96d216148798b9f1cf62da42e786111a3144960d590daa1e736d473d861119160f645b4830b21e5405e05a80b9076e27141648712800f09dc2ef839b004e32e40038b2716ba44948958c8d95d629ec55b830b07b244b45bf83ad147a28dc4b083a718ae0ce41da887910f614e40bc80b5202e06b464643ad86160f6473d8515075a18cc0be8185076a0ce44b08972a25b2bac53d830b07b227348968a37074e315c1da81ad10f544b618583d91cf614541d68f5b0c6625cc0be83b4a24b2d74892912b86d60da45bf8fed162144962058b5d139a441c5bf46338c66233c4e749cd9b6a0f645758a7b061639ec7ad897308da0614490cc8b067111b628a830b07b218cc4e689d1139e24640338f15054a1e6c4ae8967076e28c40ac882f00160034061873b124224ba003c2770616009c1ec839b1972001c2368b2315ae299c89283670ce621ec5258a4912c232844b88e7b1e8a0ed41d9862b054a23a448089352192444c59750c986da4322894c01b13e54326152912701d24322893c00b016a083419e512594ce2b5c18583d920de19cc43d8a4b149225846508971136239ec1d982a303d218ac88fd06111d1446e0418284a12b0c2c5138a2519fa25c462b89b1076621e4156909488db0c2c1ec839b1972446c88f836b06d219cc43d8a4b1492293c4b0890f12e227741da83b31942177c18583d9073632e473d8f450c560a9489290e90b76174c7ef8a6308d944962ef8a8b158e2bec2365123867a02d407451218036287a88fc5df219a0686837830b07b239ec31583ad0ce621ec5258a49149e25844b889dd0e1226c41da83b304123f7c5ec88ed034141be18583d920dd068686d89a912aa068287bd0cd0bbe0c2c1ec8e7b0c2218ac1d690f70ce621ec5258a49149e25844b889dd0e1226c41da83b317b2370410490db135225340d0c083010a06841428793223b156c359511ba0324452236cdc1119e23a448c890321ce03a40ac833d035208242e285c108da2312837cf45147a28dc4b083a720dd44667a28bb71e7d445e33b867906160f6488b8a3d146e25841d38c5706720ed41d9887901b2415288bc6770cf20c2c1ec8e7b0c560eb45ec88ed1772280488b8879149629244b0897121b60ed288bc7bf0f6a1e8a1d6c30b075944565718a730bbe2d941b58831221f0c2c1ec8a27144a328467e897118ae39ec7a283b510f618ac33c90da800f09dc1cd80271972001c591910f220e2cba889c5cf1081444652089dd0d5d443e77e836706da19cc5518ad70812102c203885b073612dc51e8a371482243c6758c5713ba20b443b852d0c5618b4772cee51f97341429b81d10b8a16fc491857f1f953b96204840b11d620e449389ab03a21acc3fd855a896f19cc5518a6715ae0c2c1ec8e7b1e8a18ac88788771496293c4b0890f13ba3b9447f8bd9055a12da772c907124a2ee40e88ee4a21f3d143398aa314ce2b5c3d388e7165610445ec879f165a4436371878b148e1d6c37d4411920e10445dc890f21af14dc05fc5c50b7e02fc0874efd9546299c56b840908160f644188a27144a328467e8c571cf63d144d8862b055a19cc5ec88ed10ee2ee450090d6800f09dc1cd802719723bf400391078b9e16ea25bd0fb0679001e003836906ce19cc5718a7321d21024205840706160f6442d839b096e28f451b8a4112c2243c62b89dd10ee14b4315862d220a082c19e90f901d223f448288f1021e14dc2e2510597b2340c5dc44b78ce62b8c53990e90812102c73d8f450c5644145ec8907124a10445dc81d1121e12dc52789dd1dcb1acc77285290afe043c2e244b795c629cc43b88e7096d44163cf8b6322071d6402e51018606204a87fc7b717113bf6013839b197209dc003836b06d219cc57d8ac706ce1024205840710b6437c51b8a4118ae277477e852ca1bf39ec77ec61113ef0da41b58b1916ca17444fb4ac584160cf24fbc36b16ca24fe2c28d188e7f2d942c28afd151a43fc3718ac501f203bc2d7878b143e127c1468074800f001c1ce46a986fe347a003c407000e028c05080a515c60dfc41f8fed0e6a2b4c3398fdf13b6244c465812d1dfa095a003c4070bbe1aa448988cb000e049c01e803b007e04b41bf81c908ba20fc174873504ad049e1ec830b12c20ce479f89b10412) (ReplayFast.packedGroup 6 0x2b6c5538b3b21de2c223bdcb3b167219b443d840908162d0c30b8adb154e29ac43182af07ba3c0c3bd836f105e342c296477b96862b6c5538a6b0ef62cea208c007004e0e6c65c8b4709122cdc8838410a2270f6c15283b2a0031ed4800510d881610245dc50e98d5e1aac0e8850f1f7110460038027073632e45a38489166e10445258ceb21d144161b78830a1d32d0c58f90cf9e0620b2208c0071686009c1cd8cb9168e122459b8adb154e29ac59d8b1f08220dbc4188a27144a28bc6758ca107e22774339887b10ee3b1c20584090f4e14b4308862b219e2ee45ec879b0f3e2cfc8868b40a19f2d1c65c88770f4e21ec2038b3b10b614946828d3b0a6e1ef43d981c9167a2cfc5a086e9219e1e2c15a8405031a365c350809703863bbc14c50cf8dd2116c17e83030b8a042477782990f1514b643d84090816218c355907f07b6143c5ed441189122cdc2c28adb154e2cec42d839b1612104452089dd0ce621ec203840b08120df429686111e6b174468c441189122cdc56d8aa714d62cec79a862b0c5a19cc43d8877081610243d3841117b21e6c59f86e30f16291c859c49d0dfd3cd65a18489166e2b6c5538a6b16762c7c43183db07ba19cc43d840b08123c0c3bdce3d0ef53c0e39a873b18b22cf2244d0cf09120d9c59d862715b629ac58f836f1e0642cc5258a49149e3a6c4878ca113ba218c1ed83dd0ce615cc79a50b39a3a2cea781c62715b62a9c42d839b080e102c2048f03146e290462b89dd21653c0e204840b080e2c243138adb154e29ac43183d307b60f7422c845703ba3c0c4ed8a4b0ef53c0e56e8a6d19d620b439a873b0e7a2cf45a086e106063c0a244cb1f0912433e80c8b42a04b2b7400c801d0036284a54dca9b10513cd670485c10d5e144c467892703460742636c5371f7d122659d86271062289c5168a25145e31cc6508c1718ae2774431907f07a60f6c1ee84891a391dee83f88f1220a248c28790248913189c56d8aa714d60e6c203840b08122ee45ec84890f3a1e64287851316822cfc35586b50b2e1b8c43a81c9103615e4849845b03ca0c0c17e82990f161f1c59e873b024f3fa438d4007804e001c093877a933f135c2f4477b96661dec5b491311f2e39ec51e8ceb106240645cf477b9f2e39ec52089dd146e261451e8e9b16ee2b3c5498b8306160e6c65c90cf0aea0da44d28fa50bd217ac0a781550a4f054c23886af0d5607442938923133e1b7445f4127800e0e6c0138cb910b6049c3bd8b2715ae2a8c59286170cda44e473d84070816102451e8a3714823a6c4878c5713ba31b45918f35165e3fb458390a58d5e04947d54f35964e2c943368aa315ae0d9c1b6852c98db19b41b385751b5614b23bdc127000e0e6c0138cb906d60da43bd8f3516d62dfc5888fed1f4a2d7443d861d18d941266508e7a9e6b0e6c65c913916e642947d28503226d31b66368e7a8ef7049c1b4836b000e0e6c0138cb90ef62dac5bf8b111fda3e945ae861d1cf628dc62b90488ef7049c1b48367000e009c3bd91071e6942967f68b0e9e6b049c1b3836b06d2009c00386730812102c203839b1972216c7d18ac715f639ec51b8a4118ae2774296477b8812102c203839b1972216c2818e7b147a28dc520898518ae277479a866d10ee1dec5718aaf0a591dee3368e9b08160c2c2ba89a50bd217ac299877b08e2053c4cfc5970d5e1aac285899e9e6b2acc5738fa50a59140e3138f3484ef1024205830b16ca2dcc7d18ac715f615d43368e7b147a28dc52089a5130a315c4ee85e90bd621dc299877b08e2053c41c88eb1342249c27181d10a061ac2093c0070616009c1ec839b1972049c5938ad714ce2a8c59286170cda44e473d840b081228f451b8a4112c2243c675898518ae27744d8833910ee20c4597827716463fb458386af023a3eaa13bc57501ba26942f481eb04ed049e003830b004e0f641cd8cb9024e2dac85290e912ba259c1d38c5714860ed443d85e31cf543a685290bf07b20e6c65c89b11e2a081c10490e916d62bac53d8ab706160f641cd8cb91cf6145431188e91f4a21ec2bd8a4b149226944b886d3076a1bec0aa8747118a1b5c5bc50bf96d60e6c65c8b7f217e43a651b90cd98ae3e9443d50bf87b20c2c73d8831214f289c512897118ae0ed42f1887aa14b2dac1cd8cb903420dfc852911316b9429618583d90c3a39ec51e89610672038c85f41a196d62dfc0d090a512ce28c441787350e7631645bc50a587b22dfc5b581a11362081c8528a3d19d620bc39a873b16f235f624e8d7ca14b0f644d88209040e0c2c19c8f1516fe2dac204840b15d629ec55b8e7b0a2a188c5ec88ed177225545008681214a2fb4876902b0f461cf43d98fd6a14b289c524882f10ee1cd48524bed92e2405a0d0cb5d0c3a39ec51e8ceb1ee9049e003839b004e32e409390cd22720682093d0a7227a20ac0938967148639ec30b837f17da2102093d0a7227a1024205830b07b21c244d88f150672082409386170cda39ec51e8a371482243c4c28c5713ba43a488c80d90cda3f7c357913f023a43f602085c4a1d339ec52089dd146e315c2c890e91f633f7c83f86af11e205fc7d8412795662b9c87e8fed024e2c3a89ec4090816101c18583d910b60e6c64586171cf628f451b8a4112c233ac4c28c5713ba1c244d88f150672))) (q (q (ReplayFast.packedGroup 6 0x2bac55b88f5121215cc2df85c1138a11bc087800b0dbd0bb6593836b16ba0c2c17680e309123fe45138cfd06720cec1e9877b9bb23fe45138c7306d62bac53d8ab71c66167c2898dd685db2d745938aeb14f62adc429830b000e0bb45b586810d0612242088ff90ef6289c30d85e312e22f648868bb9211221e23bdc575164e0dac5758a7b156e214c1858ff92106289c6398cfd138627142cb86d3209e121c5bd86ff040e291c4d8878f0f1613543d385ef074221e2176cb2706d62d745758ab710a6177c24484111ff20bb4513861119fa25c43bd88790a723804464c30b06720ed41d980dd035a41523bdcaeb14f62adc342914285db177c593836b16ba2bac53d8ab710a60c2c24484111ff2420c5138a2512e20fc44578b7d05da21e429c8cf10f4e1eac3da8b7916f61ba43bd81ad11911dee4b88c7318022ee40018159077215cc0f889c485db2bac53d8ab70d0a0b3e204840b18e6214c7df8c0111ea003c4a985730b863f044e2408190a60c2c00382cf00fe21ec43b840b081202045988ad715462c945978b230aea184c4578b2d1c0a1ecc886899b0ef60db471a408190a621ec204840b10ee0bb41b4808116ce29cc5718aaf16ca2d6c6d388af0822289c5178b6319fa27743d98dc5221a2f647ce86150d550206429887b206e31e45b986290c4a0202176c85310f621dc1768b6714e62b8c5578b6516b60dac4578b630e7a1ecc417910d144e28bc67e89dd207a258c30c903a92c72abc5718a730ff7214c43d8409081621dc3d988eb124e0c2c8a48fb107ae0ce2176c85310f60bb430986290c4a29dc5598ae716e60dac7fc8ceb21c90bb6429887b0812102c43b830b05da2e745b98ac715f622bc5cb8e050f6644344cd877b8aea3ebc4ed89d91d3626944e185970bd211a428284e285db3fe482b82c5945e27747ef407f8cda19e433b8a7715662b9c5928b7516b62dcc03f84111ff212241628a2f081244344ee88eb207e249c45781d116e23e7435a42cf90a60c2c00385df0ef619cc43d8877081610241678b3115ae299c5518b2f164618a44578b2d0f662ee4001903f0ff60db46d38c1b05d91fee7028b2b10a621dc3d68b290dd22b5c43d840908162a8c3d988eb124e1e9c0e8857311ee20b439a87fb0e561acc2508e2891ef214c43b87ad10f6102c5138a25138a0fc48a242ed87aa0c2c41889b1218a289c1518971076d0b3e429887b0812102c43b82cf06d20bb45b38a7315c62abc5b28da7082222bc5138b6319fa1ecc6e2913d17710bb61b4885310f6102420588770bbe0c2c314862501022e745458ac715f622bc5cb8e050f661eb45c88bb911ea2e24001903f0e1e1ba41ea820b05da3c544b1895d197a0e9c06d83b702b21fd400590dc81b71e9c867408181c60da4429887b0812102c43b830b1b4e10445138a2f18e633f44ee870d06763f7c10480db11da020469d87bd1bae23da167c85310f61024205887706160b3c5b38a7315c62abc5b2836b115e2d8c39e87b3105e23ac5138a2f124e33f44ee903d22923cf61eb8f3ca29307447ce86b2859f214c43b87a710f6102420585df061618a41678b9d15162b1c57d88af172e38143d987ad17222ee45c486e9000640fc1ea820b0ae6451c19e80dd02b23efc2e089bb12e243628a3c85310ee1eb443d840b12ba0fc449791458b7e11bc4ca42cf90a621ec204840b06d610447fc8a27145e33f44ee870d1fbe3bb41675143a21a44f628a8bd8a1df253c142509d850a0ee203fc6770cf2036c204807e858b0dac7fc8a2719fa1c34162477b8bbe214c18580070ef619cc43d840b081242745988ad714ce2a8c5978b2306da369c07188af144e28bc5968cfd13ba41cc19c86ab07aa3e7284ec85310f61024205836918f22d9c5398ae3155e2d946d38411115e289c5178b6319fa27746e290b098f30da4429887b0812102c43b830b01c6244c8778b9d15162b1c4578b970f664434001909d07aa082c78a8c7912ba15e484983a704f20edc0308158a13b2b1c545836901c6244c08d8f9f13b63a6c4b0909d226f082419d50ef86d2038c48988531b4e036c51789dd20fd371618583d71b89232686783b880ff038c1b486770cf2214c1858da701b6289c03f8cfd11920cea489c0a70146028435a812f1226276a06dc0e306d20c2c6d38411144e28bc6398cfd19e61c3419d820901b600f401d812a8ef7214c003877b16622b5c5518b230ce621ec43b840b08121e9c4578b2d1c0a1ecc3d68b2b11e244dc5945031915e2cb23bdc853000e19cc43d8877081610243d3877b16ce2b8c5578b6506d622bc5b190310e7a1ecc3d6882f11e22d7c67589230dd243ba3bdd13d15f61dec7ef513d90a621dc3d3887b0812102c82b8b9d158e22bc5cb8e050f661eb45c888f1171244de49186e921de3a6c4878bfb22633efc83b50ef861625cc4ed86af03a20f5c0bb90d9876e433e13a878aa0af214c43d840908160dac20884891ff2289c5178cfd13ba1c3416786af0d562b2c0e888af124a2b0c2ab8bd88ef7342c7fc42c586d6214c82b82c489130dac4188c1b20e510461b590d8804f2c6c4578b16800f0e6c0138cb9000e2d1c2448b370822441c2448b37163e2d0c3bd8a4b19d6433a3bdcb4316762ce4336861710b60e6c43d840b08121dec51e8a4119d62774882887b080e) (ReplayFast.packedGroup 6 0x29244e18a4b10a6271429d85eb1c561b6436b815502a62f243584905800e22bc1128b2f172e38345b9453b8c32241226dcbd91b822ee445f87b309b614ea706c85314920c2c2bd89c50da61c0c58c8afb15fa2a345458a4b121e17042df810908de38341b38f3d1f6e17447144fb7949e277452489c30c2224147cf4f3d904e16242c38f3d06c13e7e3088ee905422b02706ca4b121e15ec2df85c1149e27744b08f151c1a2b0430a8bd9132724944c984a7149e2774525890f010a434a560c6af0d56068c0e885571f7108965b98b2f000e22bc1128b890616214c525896106d2371478a8b970f5a2e5c39c8afb158e2a2c5268a111496243c524857b0b822714085810d0db21b5c7cf88bf05d637042ab87fe844b2cbc5b988530e062b045cb8a4b12c20da478a8dc5158e2a2c48788cb14920c2c2bd85c1138a16fc085810d08de3e7c04382eb1f6e082411282509f3f2e5c1b4811b15f62b1c5458a4f13ba292c4b08f9f1f3a18543598dc1023a44dc45f4953804e292c67589531f973fe45984953804e292c675800712a640c47d78ba916513ebe560882c92a71fec0134639804e292c675863916623fe45ce4639804e254c31c864516323d6e2c28f349c1b293c4ee8a4b12c20c2c1eb82ed1c1a0ce231cc007004e254c2c885df165e0da44578a4b12c23c546e2811b0b0a19145028a4f13ba29244b886391e2a2bec57e8a8b10a60c2c7ad886f07a632141da850121b518e65cb811b15f62a2c04181cd1f3e1acc2ab86389eb72bec545859108123e7c28a863895831cd462c49538c8a16145258ceb0ff6369c79a8b068ff7292c040c36b1eb5009e040802717022dfc3fd89531f4a2c9c5c08b1106d60c2c7d78ff892a7199c4a98fa494770c7c3788828939722bc5be49538236161432290370c111fee5bf8b2706d62bac55b8853000e21ec43b840b08121e9c4578b7d0e7a38143d987ad105e2dec47a8a27144a254c1f887fa920b053c2f548f78bd6141c2f847fb96f229f418587fb11ee2dac2bd85bf138a11bc25340278102164442980070ce621dc3d38027165e2e745458a8d158e2bec4578b971c0a1eb45c88b890dd2241451d8b730af6272c5604f3d8482287a714c8290b5e0c8418f848f143d36f61858cfd13860cf4074800d02aa138c2f84ac190a621ec43b87b30af644344cd88ff1c0a0c2c560914700ca0f54105833d01d200340aa90f909c626ec4e185f093970c2c30c83d7029e17ac3c589cb04ea25dc1db4ac18af6102c20488eb124e4434429914917b2276c4ec8615121e270c2f585c102aa3efa51dc6e90b0a191447b882906420c7c7148aa4920b214c43b8007115e2e5c3d68b891c0a2e445468b2f0f4e1fec47b8b7306d22e5c57d830b0af628ec48291471e2928ee18591471b8924162bd811b10a621ec5638afb10ee2e5c3d9910d0f5a2a2c204840b17b218547cf89db121e45144d248f78dd2161432288290c0e0c8418f84f915491fee47b8ac0804f19cc0408591004e2b2c57f8a8f16621fec7e5836b15fe2b2c429887b0812102c43b88310822289c5128a2f19fa0fc44ee8f3d20b20744491890521ae23c23fdc0271662001c45d8673010216443fd904f16e91fee598836b1b4e289c67e8dc50b2228bc4ee84110bbe416451283f1145a32f4429887b0812102c43b87fb06d633f45478a9115fe2b2c3d38853061623dc5c987bd221a1d14370872b0942171408e913711f123de2c286e910520c8418f8dbd15491fee5c5873b0f6e2e4c371906520ce1bfa013c8530ce621dc3d380810616001c0138ad7115e2cb470287ad16562ca437490550ff62c9447b882d0e6a1cac2568a3aa0ab1a6437485850c8a20a4190831f13e638a67c684f90d42258e0df860c91ef15ec47b47fb8b0a19143038d97105213e4068831f13e5009e0408673004e258c3fd8e28a0773e7482e4e29800e0204339802712c638a27e5c36b10a621ec204840b1ff2289c5178ceb19fa277479e90e50c2a1abc83f8e8e9c53214c43d8e2906d610242058ff9144e28945178ceb19fa0fc44ee870d1e7a3f7c8728fcb11d6249c0e886b30a1a1aba7e5cfcb10ed258e4b186989ddb090c39949638c8a16141b58da7144e33f4185849d12c616d247cc10b118215f44e2846f0b7d009e1b588530ce602042c8830b000e009c81d87fb20aa20c42bd8a27138a33f44e188f88ff70dac776873d105e289c5178cfd13ba1c3481e8fdf0ff540ee003903b20aa16448275055915e2dc2827cda7144e270c67e8853061615ec47c89c4a0770dac6d38a2719fa37143868a2f13ba10444298877209e21ea013c5850c8a365c81d8026a09f1ecc7768fdf0812102c7ce910d227a1aaa81dc11b206f43847e0c18b018e03fa013c36b004e0b161628830804f0dac77680270e7a20bc5138a2f19fa2774386903d0ff7214c43b87b310f6102420587fa804f0dac185802710623ebe5138cfd0ba231e279ec85310f61024205830b07ae0bb47d883388ff71fec47582ed124e4522714c8af158531e62c286450b62258e06b877b9c020ce2176c30b1e790206429830b000e020455b8b8114f62bac53e8aed164e2dfc5ae836b05da21ec43b840b081222bc5be873d1c0a20bc3d987ad144e28948868cfd07e240f48398bd90a0232144b180e30ef60cea4b1c8530616)) (q (ReplayFast.packedGroup 6 0xc2c1b4911920b228f451b8a4112c20e9c4c28c5713ba3f4c61d83391e2a21dc10480e301b22b8c5578b631c0a1ecc8868fff20d6188489f505990a60c2c1b4911908120f6473d862b0c4e185c5398ae3155e2d8c3c9879f1ffe23b43d9895510ee292c524896112e22a6e61d91251535415e2c28fa4a0ab15f42df504f8dd21be281bc79d12a540c612587fe9fa700ac016833c9f971e747ff4fb98f3e3ffa7dbc90f0b8d3cf605380a30d613bf6429887b081626547df85c69def39ec72a86aa9dcb09d43d387b5050a25544768af31dee2bba715c0a71f39273654f8ac30f5a273455d417780c20c2c0bf8177067a2a6e1db820905092a463a38a9a8b27009c003859311562cc22c9c027000e09dc4558b67116a2e6454886730b2638a64b18b1a9c3b042483b4d798dd21d4c645c72b17931284562c5730b7d164e52789dd1496258474d8a8f15fe2b2c429830b06d2038c6e2833b040e2f24243859320f92a4633988b51732214c43d88771c0a101c1bf87a70f5a2e4c5c586e916022a443a9872b0e5a12ac25682410486288c4fbd0710642045c1af49cd8bb629624e5c3851085258e1c28c4c92bf081c4af495386d2371478a8bd8926714fc2b74931872e347a25bc31f144509e618583d5158909de3548026844b173c68c41a18dd220a43c48321063e13e4554407f92c6181a013c853004e01fc5978b7f03420da41128b6504f22dcc13b913884f32dfc3138e7b1482277451b8c57074e28f44b08e9b07b2214c185827910f621e41da83b30a7219e416590b484f32bec5638a8b16fe214c185840b081219cc7d8907f067a166485d910c844b01fc5978027000e216c0d0836916fe22ec1ec8673044a3e8c73d8a3d146e29044b083a718ae09e2112c07f004e2cbc0d08225149232842c890de844b01fc5978027000e216c0d08b7f06d219cc45d83d9044a39ec51e8a37148225841d3827993ba214c43d8409081621dc57d8ac706163ec483f86af067a443447882070412082c4a7892303a205dc1db82850f6e417c5c4422580fe009c59781a10c2216444fb41a196fe2cbc1ec88530616068413c8b651af2189c73d8a37074e315c1da83b310f224c443d41a195f62b1c5458b7f165e0f64429830b044a2dcc7d1866d227239ec2058409147a28dc5208961130a315c4ee8c3b06723c5410491411f6101fe013885300fe2adc53d8aeb164e0dac0d085df096e2d747ba90a30816102485c41a190a6068485f44b78b220dac42985df191a102c4e6407f804e0f6403f836b06da2b5c55184b71646189c73d8a3d146e29044b083a718ae2774339893292630b2c49844b780fe009c2c8836b14ce2b5c1b683d910a60c2c4a98a4b1492258465089711cf63d1431584b722260ed41d988e9120224d486444b78b22214c2058409096d254e1b5867306da2a8c56b83d912a639ec51e8a37148225841d389dd1267214c43d840908160c2c83f86af1f624434478833d1266248c0e8806102ee431c1db495390a621ec204840b10ee16445518ad70c5618b425b8a3d1482243c67589dd1dca20b203fc9a3004e01fc5518a6715ae214c77e887b0a7219e4418885320de0f645138ca11cf618ac84a407f804e149c429807f04f244e488a8b5a8a4f189c897439d994639ea13cc853226642a41ce407f804e214c03f866d044a322c4188a7715ce443a112c59110a60e74837859110a60e7487b407f8b22214c43d839d2256322a013c007004e292c675807f17022c9c5bf836b105e1cf44e5407f804e001c1128953165e2e7403f8369115e19cc5cb8b6504f22b1c5458a4f13ba29244e18a4b1d36214c1858e1d16e615d430989c50a7617a42f58bfb0a4d38765c48ac715fa2a345458a490ae6271480886d317223204308886f190a126c2788e1b8dfe291c3c7427996ca29244e18853061609e45b985750c2627142f486d309aa1dd45c8878f0e92376652386fa84f31c0c2ef8b6514963a6c13c89938c5203946fe427996ca2bec5638a8b165e293c4ee8a4912e2292c4878961061615cc2df9077138a11bc4c98003017637641ea820b076e0cf413c8bfc9bb340fc560407f844a001c013895316ca29244e18a4b1d36214c1858dd900fe2dcc2ba8613138a17a436984d50eea2e443c78a471c3937660038027044a254c5ce86731bb1383637f86d30e3537665978b650bbe22bc5cb8e0d17120c2c4298a4b12c241cc6ec8f1515f62b1c5458a4f13ba29244b8890f0ae616fc83b84a515821844312903f10de370488683d3123202ec1da4dd995f62b1c5458a4f13ba292c4b08e9b01c60ce419d83d31792164c6ec8daa8b27375c2c985570d5538365978b6514962584839830b1c1a2d94597870310a6292c4b090731e2a2bec5638a8b0616292c4878a490ae616fc64089c5207e11bc4c94e0d95f62b1c5458a4b12c23a6c071833b040e1b8470d8bc98b3e166c3128dd692a7292c6758fcb149633ac487885306163fe4591882d0e6a22bc5968ba91652254c03f8fd31649254e37086730ae616fc2508df50df212444f989058b1a18e61908828844b19cc0138a4b12c20c2c31c8953165e2e745468afd16e6089458c890517122f2415083d504163ba419e80d70ba2348a5e4cafb158e2a2c52489c310a615ec808853b179218543d2c8ed14021e925e4ca4f13ba) (ReplayFast.packedGroup 6 0x35ae5998dbd173e2e0c6b58b690c4e39ec51e8c3b040e0e6c65c85731d360c2c8054d6b9ad62cca7d8c6db0f453e7e8888e7a9ad736f45cf8c3b040e0f64185833901ae173c3af849d1ad61bf26dec36b225e2e0c1b5852716d23e5c2c290f28ef7009c0038ba111561dea432c8e111d11e9635581a70d691dee0138ba1000e22bc013886517062ccc5cf8ff9144a289c67e8c7316d212242088b0315260c2c3bd86111b7a205c42b87a49b7b36f42b98fb09b7b2c0c54985730f4b165c28987a49a030cec820859e8ef72ccc244841117422c145818a93152a1dec42b886f190a14043d2477b96662e6c244841106d62c0c5678a93061634045ca877b01ba36f47cf8fb1925e165c36986d5090e3fdc5c64f9f96662c0c5678a930aee21bc1e9879521d934061b58b05152a0c2c6804dbd8b2a36f436e892e9b7b18942ca88e9125e1b6c4624d018dc621bc1e98c85066e081c24d86fe991b122c2cd4865804e2e8400388af004e2e844328027173e2ccc5cd8c8d1f4921960138b9f174221940138b3306d62e6c39e882f144e28bc4ee8a2507e22e0c6468fc516ee340454a8b0513862c0c549857b0a763e7c2e04d01804e2ccc5cd8c8d06d61cf44178a2719fa40f451789dd138628940138b771f8a2ccc5c183f117362c0c5678a93061615ec29d892f0b8216fc2378ac10c2a21bc1e9833921f243b2646c36b0e7a20bc5138cfd160a2a54185864510de19142c283d3190a0ce424f80d70b6921960138b9f16660dac5cd873d105e289c67e8ba10616001c24e8c8d07a6219419b8339040e035c37f88230b6932360138b8316662e6c5cf873d06d620bc582811b00a6289c67e903d174232345498b03145e27745138cfd1b8a1274185886f0c221aac2aa855700ce268451789dd0d56154c42c8a2507e2289c4e1857b0b7e24bc2f484a108de13347f284e2991b2e846808b76922716cc41186fe84ef0b0c12b41778b0a191468c4027800e009c45a8177000e009c4558b81164e214c5be82771226323443c87ab16f61eb45bc86e90f4e1e2c8238dd8991b2d741ec8aeb14f60c2c5258a4912c232844b88e7b076a0ecc889861d0c5e18c43c988cf11da2dec48f89550dc63674103833d01ba16540ac89a501061c4e0f887129227214c6de866720ae32341b383691622174c4218fa5122628dc62b904710f1244e1cd8e7b0c22244c2d8841d01de03e40b78d96991b36f42c88853191a177c7d24dbd8b220f645758a7b156e214c185887b149629244b08ca112e239ec88983b507661e743c9817d0c6623a4476806716f637040aa85e5120225544d086e3134a07c414288bf010e1b5c5bc87470df6081c61d83691b7909de003802702ee22ac5be8b81164e0dfc13b8b5d1f723ec41ec8aeb14f62adc1858d0312ce290c81cce7b0c5e18c43cf86851ffd3ee60bb8027000e22ac7dc8b809f970c2c1ec8d030c5e18c47ff827901ba44c27dcc30b07b22c9c5ae8ab714f62bac79e8d031f6331345884a9b91da25541ec830b15353cf6429895d12ce315c52188771cf61ecc6bcc62f0c623ee255ec6851f95256e204840b10a644347ff879520d5244e3c9857916f5164e28a86328af31b8c2c285b10b5e20a4077831f157906865dc87ab21dd05de01380070b2605dc0d08b230c4e39ec51e8a37121e315c42988b5165a19cc43b8e050f4e1eb45958d79165106860bb8593004e001c0d08579116a2cb22bcc85322723474592858514ce2b5c1ec830b149629244b08ca112e239ec7a283b50766444c308862b0f26053413a88e9119e2cac49a891f0dc61e2c6cb860d0a9215e43bed12702b115e60cf86a0834305dc0138007116a164c3398b2d06fe214c0d08e7b146e315c43b87ad14c22ca20d0cb2d0812102c2038aa314ce2b5c429862b0c5a185c592858503422934508879f0f263ffc71588ed16561ecc4ad86e305de20a43ff8321063e2af45fa41a18b0a2cb453488771c0a1e9c3d68b2b03422ca20bbc593004e001c13b8177116a244c3398f3c85970c2c51b83a707660b2c1da8a3d12c23f4c04488eb1772255448f877d0af2424c0ac820921953cf61ec8853061621ec5258a49149e2584650897113ba3f4c73d8f45076a444c79e862b0c4e23a45b189010f262d843718d9d040e448a6cec75f0df5244e429913907b20c2c6ce887b1226189c6818bb7976e39ea489c3691226214c1859119227229cc55791169b3b0da4489830b22320f645258a4912c232844b88fd31a0630ec78a8e7b076a0ecc5b182090c561e4c47690db12aa446a681c3691b3905de45a867302ed27365db833892272b8c31380e3122505de82c837f10a6417451b8c5710ee273482e8a4113ba3cf44298a3718ae21dc51e890f12c21024205817700c209e47d8862716c61ecc88688ff21f505de82e8a4113ba3cf44298a3718ae21dc18583d9147a25847e983a720ca05dc681806301ca0cf4104903920fe443281cce9b1312424c4d290390b39340e429830b07b225847e984090816340c74786ae82ef214c43b830b1fa610242058b631c0a1ecc88688eb129e249c81d81770fee1ac2832c62d20c93cf657186271e79419631586271ffe1ecc5b1505d8812102c4298e7b1e8a18ac3138a7315c62abc5b1879f1ffe233c3d9892710ee293c4ee9148a0b3102420583d910a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a0f7c67d0d0a1a1c1b58a9d144e33f481e830b0e12289462b83f1145a32f44b88c730e7a214c16788790f6a07ba31bc57301c636b42cd84690a22122c31b898d139d1fee1b58a9d144e33f418587fb15ca29d46bd8b5a8ff7274453c8ae91469048e5cc8a8915f228d2026c63510a6001c3fd894115962bfc5ce8edb06d61cf45138a2d144a32f41f88c5710f621dc7028407081610243d387ad0f662e4c47a8bb91716238438786e902462c6c02681e106fa421c7274941800e250457e8a8d14692f2e2f885e902aa053c30d8bca932b0c2c1eb90ca9283214c185836b0e7a2a745138a2d144a32f41f88c5710ee38143d387ad0f663c7c781885310f610242058573138a16fc23784a7132a265c05080a51282393a78fcc591fb9397e3708ff68ff7214c5cb8b991cbe1fec43d4e5f95122be42038e5f162e07842eb837d08b20ff46428ee70ace1b4272fcf1f19fa397a78fca271ff1397e4298c731cbe1fec43b4e5f86d6371478a8af7150e2b0c1858e5f221a3ffc8038b6301c60cec1049093211638ca72fc7a70f821ef45c38fe5171d18d600386351cbd07be47a909903dd3c0e5b08c799fca2d7a4e8c5c918f118d642988b1173a2e6476d873d144e28b45128c7319fa25c465e83f118ae0cce78f853910f21eac3da86351636175c5478aff1596214c343867d11ea2dd4470804d1e0607be5dc894f000640f41b5830b0ae641cc464892f17b2427c185833301ba09540ac81ef213918d61b58dc5151e2bfc56586a50d0e19f441c8bb913a2254c7fa8511198218d278fcf1f1636175c67e903d06d62a3c57f8acb0cfa2dd478182cf8d0a33f4639830b20e6450c5fd82ce9e3f33f481e8c7306d62a3c57f8acb1b8a3c7a7fac67d16ea36b45b38f5b8b9224fa78fc68522863ffc33e8b751e3e17246d68b669e3f144c7048f0396ce24fe31d893e9cbf214c72f8f0310f5397e72f8f03949633ac4588edb973a2e641b58a9c9cbf214c43b87a70812102c203830b11622b2c57f8b9d17320dac39e8e050f5a1ecc4178b931716443447a8a27145a289437488e10e1e33f465e83f102462c6c02681e10bae0df472782e908aa0f4c19c80d70e920514396872b022609042558a2282472a3c56587490e5a1cac11184a119fa0dac18585bf0b8a206c47c820911de0e7c19b4007800e018445a81228ef71c6440d85be82471dec5a38b3b0ce6048a6b5c7b505d6397a4fbc79f11be24263ce8dc091bf18b41ee8862824735ac3bd8b4100c22d1c59d812310a621ec5258a4f13ba0dfc68f8c4d166e2c24401c6270e9f1abc153c90f1d363b6c83b412390a62b6c5538a6b080e102c204837f024621dc5248a4f194227743cf82a70c4e347c59b42a790c60f74858412395ba29b43d387ab0f5a2cfc59e86e90ea61cb43958241048612ac25689f7008d01965258a4f1d36243c4ee8dfd1fea41da030cd6b10b61dec5a38b3b000e22ec339806110a621ec5258a49149e33ac65089dd00ca2d0c56d8a6b16762c7c39d8b3d02461f4c3e88f03204a2cdc0cf86271062218c1b783db07ba43a2091cb1f16861cec59e86e10e6a29b4418836f16121cb47c58241048612ac25680471e3e4092030cb3b0ce6214c58f880300ca289462b806110ed01964168b4280c32d0c4298adb154e29ac59d806106de2c244168a27145e33ac65089dd1d8e14b430886270c2e2cdc7ad8b3880c3102420587f316862b6c5538b3b105e28b45128cbd07e2048c03087c111e223d446f895712120134032825704aa0a9c17840658e2e02fa030cb090812102c3f98adb154e29ac59e874f11e223d446f89570e1e013472782f100c20194820474f8e9e1e9c56e8a6d0a4a1ef459f86e90e5a3e2c120824309562a948388f1f86423b7a091c82f145e27745138ca119d6214c56d8aa714d63b1c2968627166e048c3db8b3f1a0b1d6c5ebc6e31755048e4298a6b15b620bc51789dd154e33ac7638a27194214b43158a2507e228b465e87a708121fcc59e874f208234143de85371e3e2cfc374872d044617140918255054e2f5a820c409081620e47ff8a0b0f361f1278fc7a71a0a1ef429b8b3f0dd21cb411185c50246095a401c4071686214c59d8b1f20821e9c40188771e06292c5248a4f166e33ac65089dd0c4e20c443186af06ce0f4c78f5041963e2d0c39d8b3d0dc21cd4203885315b62a9c5358a6d16761cb47c58241048612ac2568aa5204a0c8408b835f06ce20c45138a25145e33ac6508c5713ba3b1c296862717562cda6b5c77b000e2d144558d6a9cbf397c43c500b821e17026b5c77b16862cec5a28d6b166e2c7c5a3800720160dbc4578b410e7a20b451283f118ae19cc4298adb154e21ec43b840b08121eb43d988f5121241dc05f810f001a2652805c77b16862cec5a38007168a22bc5a08673201540ee36c82270e35402e4188a2518ae214c43b8e050f4e1eb459f8b3d1fcb1ba43a48dd99bb21e2a6b5c77b16862c7c5a380071ad60dbc4578b0916821cf45a18b3b0ba205dc59c8c59215a396a6dec6091f8216d26b5c77b168e001c5a18b3b1062289462b88530ce621dc4578b410f5a2cf462cc74918b11dee013877b166636f45cf8d6b06d22c741b38c4c9cab39543584fb9999620a26b5cb331b7a2e7c6b58967148639ec3088b830c4e2da47cb85850449) (ReplayFast.packedGroup 6 0x25c473d879f07660ed43ce879302fa2f646e089071232136c1b48b190b9a2d940a980bb817641da238c23108e216861b484d78bae2c62238c99f0b92135a1cecafb158e443413ccafb15161734238423187b2214c185836b153a10444cf8a27144a3f4c61d8ca118ae081c73d887b10ee38144e8861105da1e7420587ad0f6609e48168af304621ba41ce86ff0b4243d239fc853172e2b0c5438af706d63fe42088a27144a328467e8c571cf621ec43b82ed0a2a3ffc47687bd1089136e0be830b07b23f4c4298c3b153a081c1048afb17222f646e086e31352253437d82850e6a021c2ac8d6a88e340dc58c42798f661eb478a830b0e12102439e8a9d144e28b46508cbd1cf60bb43ce87f911d23ffc387803b1c9d092e003804d18da0f64429830b0d4a136c1b5836915162b1c57d8b1903c2092c43d8a4b1492243c65089711cf61e7c1d983b50f3a1e4c13a817d17b237045c889071232253437181530c6602ec3c585730b8e1e3c2a489a508de07c449682850e060afc3f74153921e15ec0a98155134a043c0f885c708de22fa125c4db06d60da458c8afb158e2a2c429824b12ba259c79e8c57148621dc7028e7b0f3e1e9c3d98b910c2225d439f8b728497102420584db06d60da457d8ac715160f64429830b08e22d942b9827914962924526890f194225c45088e7b0f3e1b7c318862f0f261ecc46788ed123e242c4aa8a310c3a092c19e4a318ae60374805424b86160934104824b050a1ffc1db85290176171a13cc57310a60c2c43b8e050f5a1ecc13c80dd1f7e1b7c51e890f134a171c2378efc8dbf35e473d4279a21a0f64429830b04f20cf4104893b1cf628f474d89a50b3a11a436f493b8c6218bc7ff4471880e136c1b5836916322bec5638a8b06ce0f64429830b0b2224ec5b9857b08e2292c52489a5194225c43698e7b0f3e18843118dc1119e25344818a31067a03a400590169463081c85944718af6214c43b8e050f5a1ecc23880d7028a04242e089bb194239ec3cf897488e344341ec8853061609e419e820912ea39ec51e8a37134a261436f84710bd125d631086231ffd24ee1b5836916320d9c31d87930af22e4226dc3d910a60c2c4cf870906723c544ba84d710f6292c524890f19d632844b88a9d1cf60ed457d8b650c6218bc2ca861d1b82170448c80ba89af24ec518857b073a135c5258a4919d6328454e8e7b0c3a2d921cecafb15c62a7430e839c89af214c43b87b31876082478a830b07b20ce4384910d09b62a745b2907301ba18747ff88c11cf6135c51b89850bd1136e42988770f6644344a787ad1c0a1024205830b07b20ce43848a27145a32844e28e7b0dbe11bc17686210fee2fb426d4a3188123c54185870910a628c45258a4919d632844b88a9d1cf62bec5b286310c5e1e4c54d4a318812102c49d885310ee381469187ad046124ee0208ac7155e2a742b98bf2846330ec1048f1515f6419454e8231144e28c449d4d2390a621dc3d98e050812102c61d82091e2a0c2c1ec83390e12443451889bb144e2a745b290731f9641ac73d8977148528c618583d9067232844b88e7b05da41aa4cfc3d910a60c2c4ae8967074e315c5218a3110f621dc7028e7b0f3e2a743d387b317221e745458ac715f61b8c7ff817d21b125d61ec885306161c2419c80d71fea25d443d8a4b149233ac6508971153a39ec1d983b5158e2bec5b9861105da18843c9827502aa17942d885b7172243b44d288230b0e127c36b878f0f162e243ed84fa92eb0c2c1ec833901ae25d45248ca11cf618446914975881230ec1048f1506160f6419c859110a621dc70287ad0f66267c82c857b12ea24ec1189065221a010401e8ac70b8e383c54e50658142029457d873d153a092412b497591fe253c142905d076e25cc4ba89a513921b7c23885f0a0bb05540a780e8a0b330ec1048f1506160f6419c8b7320b22a74176839c933f214c43b87b31c0a10242058c3b04123c5418583d906721c2479f80d920b215ec82e8a3d146e33ac4c28a9d158e2bec47a8fff118a18844cf505d86163cfc3d987ad1cf6188478a840908160c2c3848c5920594166204840b10a62dcc5598ae7153a4434513897120d531b65cb836b15ee2b0c1ec8853061641645b185731ff2289c5128cfd07e2315c19c8d0320ee43e42df887b18da21da82cd05906d6259c518882f0e7631645c3505986d60f641858c3b0672081c06b849d0b6e16cc30888231cf61bf451e87351d3d411e63d89e0a08315cc59150078dae27127fbc853177244346b54ff58b0a18ec2d8404d809a29a40034fdd8dba231278fc8b70b753c0e45b900894d322dc2ea85ba809b0134598800714d22b6451a4edb890e035c2cd4ae9814e02943ff49d190a610244e7c7b510f11fee586863583c20df422c433383de2dbc5428d7a83df28d4371894082471fec05580af0d6e1b42026c635000e013409181ef151a2bf46c28b9c83df214c003836b0e7a2a745138a2d144a31cc67e8971197a0fc462b833303de001a4c6c63f10cd250601a80370dfd1fee05580af0d9d18de5728a75146907be352867d03de1fea167c041007a170a0f7c85306d62a74513830b0ae6271467e90730cfa31cc31b88e103de424455941ef86d62a745138cfd207a0c2c3848a2518ae0fc442982cf03de1eac43c48e1a11e)) (q (ReplayFast.packedGroup 6 0xed44e888790a7206b43d58bb90006253c151833d132a037433e815889b72a8c5338ad707b2214c1858e7b0f3e178c3178631119e23b45ec891f126e11c44b086870d0a2ee44e88a4912e21df41da447190a625cc52583b513a214e40d68bb888df038c6d381f198360ce205dc15514ce2b5c1ec8853061621ec5258a49121e32844b88e7b0f3e0ed430e862f0c62233c48f80ba82ab2a8c5338ad707b2214c18586a5164611c45978155073a29244e888790a721e9c3d587ad16562ca40f88a3d146e25841d383b3076a06b40448955054630ec1b388b710810a8e0f482a3050907c63748aa314ce2b5c2f18b250b0a2a420aacaa314ce2b5c1ec8853061621ec5258a4912c2243c65089711cf61e7c1d983b502fa1e7431988cf11da23a42f28155120624dc4d281f1041a231461d833d08de417409085c488e32c8c5338ad707b2214c18586a5075a21ec3338471146e0e9c1da814d0cfa220c59244719546299c56b85e308e10eb61ec830b149629244b08ca112e239ec3cf83b3076a1e740be88cf11da18cc48189370bca26940f8820d066e0cf41b6905c849729a45968b2f075a092c42286df09b62c8a36fcaa314ce2b5c18585cd160e1a141b68da7144e328467e8e7b0f3e3cfc8a1424b8812102c5968aa314ce2b5c429830b04960db4342867d10722c944cb893f164615cc36f8a3d1d36243c67589a5105a1cdc6bc8bfb1c123efc23484a70b85242e19e90c3076d092e12584db9b6a2a8c5338ad72071092e1ec830b1646136c5918aa314ce2b5c3528e7b0f3e1e74125862308e324fc59243ad965e2cb45518a6715ae11c41d6884586da15e62eb8b06875b214c4188a27144a328462b8e7b0f3e0eb443b4471965e2cb4429847106da15e44228a3d146e243c62b88771c0a1e9c3d68b2b16521ba43a48c8a908b2a8c56b8a671e7a102c1ec8853061639ec3cf86df0c5e18c43d98bd911da21dc48389371496243c2b98a31134a0cf43b9c1eb041915e65978b2d10a62c8c2bc8a3d146e33ac62b88770f5a3ebc594457996462cbc596847106da2c1c1b384071cf61e7c3c98b2b0ee615e442988771496243c5518a6715ae25d462f8c59165115e659186110af11dce30884071546299c56b87b312ea15e62bc8b2488e32a8c5338ad707b20c2c2388b231e7a0ce406b80e3160e0df40f0814502121cfe2b985a18b82383c418447187b20c2c23884db947a25846758337105e2ed410387351afa2ca2238caa314ce2b5c1ec8853061639ec3cf879316561b8c1d68877149625846758337105e081c89d43ad8f3a1ecc3fa8fff105e306c1764153800e29a40a9439d87b2214c1858ca112e239ec3cf85e3076a1e740be863285971eb46308ae884f3038c095424b8c661a047ff41a185720c1a0a9c04d000e054c1258471034219f42d0847105962bec5638a8b07b2214c185839d147a28dc4b083a718ae1dcc1da89d10a722d940d6827917710e7623883ad059719f42d08afb158e2a2c1ec830b059628f451b8961074e30ec19c8f1504120e745b290730d0a256a1cec68507390b2e57d8ac7151640e4126c5c916c9068626d81a10cfa092c2388afb158e199c1ec885306162dcc3438685049a28dc1d38c57076a21e40a682cb11062d92126cb7306d22c640f08afb158e2a2c1ec8853061639ec3cf86110f3a1b242a9873f0c62233c5ec891f17723fdc4e8824d149629244b08971067a430c1da41a189b6092c2388afb158e2a2c1ec88530616211434086830bc628f451b8961074e315c61d8f150766274443c82090341178e341868107b2214c1858e7b0f3e178c3108623076a2f644bb8bb914a22742422c24b08e22bec5638a8b07b20c2c5b98845147a28dc4b0877306722d9406b8ff4908b092c23883ad95f62b1c54588530d4a39ec1d6879d0c621dcc4ae868707b2214c18590d521b6412c4e8477387b2214c18583a718ae0ed44e88539035a434226dc24b08e2136c3b98a3d12c219f4125847106d22c643b98a37074e28fc5088a3d03c221d457d8ac71516199c1ec885306162dcc34288450e7e15cc497890b0f3a1e7c7ff8995049a40c2485c573158e2bec8868b731d3610242058a8b10a60c2c2a986c90c8218f456482a1125a142c485859d20f61b745fe492da21a0c2c8608ffe9217000c18580630a16167406e906b02b207c41db484595f62b1c5458d790e7d1fe63c98b908ee72bec5638a8b0ee5136e125847115f62b1c54584db12ce290c3b9ce7b0f3e1dcc5b9868112e91dce57d8ac715161cfc342893a8e7f24fc5b244db88e20f6461d820909b628dc33e83a706160ce406b8f150812102c57d8ac71516214c5b98ff516ca41cc06e86850ae64434497906b0db6230226dcf1515f62b1c5458e7b05da2af2238c3d910a60c2c1b5873d153a289c5168a25194233f44b88a1118ae39ec3cf8fd3066e2744176879d0f26082423883b310f21eb4772447185da0c2c1ec8fd310a621d45748dc1153625342f190b684970f64429830b0d4a2e5c5618a8715ee0dac7fc8411144e28946508cfd12e2315c73d82ed0a2a23b450087a304620ecc3b988788463289c6508e7b10a6145467e836b05da25c420584091ffe1a0485c846c82a701341ec88530616001c352824b0e7e08c45458ac715f611c443d8a4b149225844878ceb1942) (ReplayFast.packedGroup 6 0x2666200840300e9265643488670802100c61b498d90d2219c37d819b191d256e2ba901c929f15cc0718c350b3524fe2b684d0925b11cc258492787960ad41e848ff903a0cda47cc42907910f161e28b4c91ef2bb400d8019144123ae374904c91070de41ae484587b2187419c8c770b311fee1c488d08dbf1bac3768a188bc73d1440c8f3e89af03641878338882322d488143358b6216cc0cd8cc284633e6c61940bb8daa2f52040c6f70a4500c6040804d000e00c445c80bb0462135a126c01b003a0112118c3d906161fec12640bb8812102c4298ff90176220c2eb85c9161902ee42983d91ff2289c1858cfd1fa6289462b841106d61a94237856d0b921d6c4048ae3155e1e9c118887680630134003839b0102216c01888b9080e0cd405d85e3163102ee19a80ba88db1d6c6384335809a001c04088b902460f64185811b06d2014c19a846f151a11b231ac6811a750cd6040804d000e22e4091811b00a60cd453a846d809a1b7c003403181020134003803108da211420386350812102c4298ff91107175c5138ca11cf6187418583d919fa3f4c54f8ad3217121161ec830b06d211bc3fdc0e31a0625744b2896718f6290c73d862f18ae22e457d8ac710a615b43ad88090ae61e9c2cd892f10ee11a4245868513124432236c407009a001c23680bb0c6b22e431a40bb86d602046da8007009a22e4091856d1cf6184436881e114ca02ea236c03101020f64026830b000e046c1b4846f151a2bf405dc0530dbd00c6040804d000e00c420388b9017617243fd40bb8816214c18586a506d217245b28ae3155e29cc7fc84110462289c5128ca119fa25c41f88c571cf6371461d887708da082405d47a18f8e1cb236fc8b90246214c2b6875b09a6126c40488130f4e0c0c03a81df0da21b3c30886671cc239ea31bca3d1cf500c602680071172101c31b80310ff518d631a8b1880631d6c2b688b902460cd4018805303c2204c36883030ca2193403a4637800e013445c81230236014c04086df12ce290c73d86110c6d1df639d882e8c6f22e4091856d0eb613443688813101218dc2a681db05fa0c0c00d82208dbf001c02688b90246046c0298369010230ec10388b90ada1d6c2688637a0be204c40486fb05fa15347614081809a001c2bc80808b77172c2dd45799166440a244c2b70df5092e45990128103013418580070102092c1e98489173a0dac2e48b6708de175c58d448989122bf454688ad1b09136e24f89988913136c1b5830b07a63fe45138cfd06720374244833704121c246398411115a1024205885307fa219c308863f07563b9c52b8a5f14f23ff43408c0089b7136c66245078d0221da26dc64f0ca618fc1d58a751909092e203830b04962b2c57f8a8f173a15e41b58ff90822289c5128c7319fa315c6e285c916ce038c19d82091b5a141c103885320be2e2c0a5c6851a75020602688530616001c040814b151a2bf45ce88ad04960f4c64286530ad61b1c3688667089607844078b190f4e32bc681414b880e0c2c1cd836b09b60f4c237814b163622e42f1c1e106fa117415c8405033615b436845838ad61b420a5c8ad02460c2c1b583d308de33143298c85006200cc53281e106fa052a26dc36b080e0c2c26d846f049615e226dc36b080e0f5c1ea824b0af23fe45138a2518e633f462b8dad0c22136a283cfff221a1444849859a89b7101c2bc80e306160cec10482071172214c82f8b8b09b621dc333856d0d8d136e5478aff15960c2c3db87c117263ffc88686e32126422c680447188b61b1440943ad8aea17aa040c04d01022a3457e8b9d1b2a2d920aac0c501fd020602680070102136c238867d07590206026800701022bfc2388ae281030134003808102aa136e31b8b6682ab101c02680070736055423888b909b62c6c0f0837d08ba0ae4202865101f21b443658ff5028a159408a86a289b72c0408d8053066911c64568c6a82ab101c26d850702aa11c42bccb1b117218d20aacff906d6214c1858a27144a33f41f88c5706720cdc43b80d7041202ec0aa45378606203a19ac56d066902ee429857b0b8216fc47c8537221902061e984db0a0e020405d4507951e11c453944db95962abc238c8ad189102ee7fc80bb10a6292c43b89c707420f541eb836b0616289c67e847109b644347ff88ff11ee160c2c080e9226e230226dc5330af617c2238c40707a602ec2388b67161a22b431a447187a6092c1d640bb9ff2214c5258877138e0e841ea83d7144a0fc405d88530af616fc2f885eb0a6e141c7ff43ad927e2dd21cec8ad13190bc61788250849722b443440bb90a60f541eb83d306d61024205830b0d4a02ec88688eb124e074c12580d702aa2d9c5728a751ee62d6a0aac1551fea376c5ba424b945e33cc51283f1144e33f419d8129041223e205dca2507e221dc3f987bd0a6e17142df810b0ae215f405d8b6716b622b469240bb944e33f41b580bb0676035c2d881558c9e18ec5ba40bb841223144ff87a0809b001c026815315ae299c5518b2d049602ec0aa83ad073a175459743ad87b2214c1858a27144a33ac6508c571cf61e7c43d862f0c622f64238439d9b4e15e20aacaa314ce2b5c42986a5164617342e58b07165e369c1d68a27073a21ea05dc15515462b5c1ec8853061602ec26d8a3d146e25841d38c570766))) (q (q (ReplayFast.packedGroup 6 0xcac4184a6d86c229b41af50c580420402861c317069a0fb61f683ef00e9430639a8ce0a17f10ac3f08890939f0b0c4e750bb90c61e741ee8dc08ef730e41f8877aa1730e3c1c88052a16f272452750b58dce1bfa817c581205d42ce0c48170a163219c77390ad87e621a2854c56d0b921b1a851c8b5214611640ea8074a14722d41818456a13f226484ec7e514e932ce44f8cb2a13315b445c86d0a12b1cb439584ab04820122521c5851486365a848c0cf1845423e56a801b003a006450350898aae189482c5055904e0d741b081c1023127fe26989ff099d032e0658102932b118c82a401380262652118c013046126660098998849b004c1264ca9802632a24c6c01313190cd60098334a0e3004c8384d33802634ca6c1c0131b05024e00980928123004c048404580260112554c013155102560098094808f004c023404980260122552c01315493ba60098ee89dcf004c7734ee180263b826cac0131b2935ee0098d7a990b004c6424f7380263dca5f7c01317dd2fde0098bf680eb004c03a4fdb8336063c1e64f9d90a219f443b4f858ba203fa0a1c0131fb6287c847802520fa42443278a21105a28bc4ee8a2507e2315c04a86570ade19144f389e51dd20a8430880450092010c01c89d3130619a47c28a950d5e1aac0e481a32112050c50381cf1f3a0c7474289e913a228720a1c5d102853f6e84889e50cae004c4558fdaa123219c848886ea127146427d4c1b856a306a83ec013104a011c02487350e6e41f2848c01308721124554508f802627946ca508b831a05ba844c1990cba16b42d584caa10f0acc14c505d8026417283ec72f13e941be39b8d549ad3004c023804506e635a2835c19108b5419e0ca81e2a0cb0fec691505d8f4e1eb455289f48e671ba43994a35802628d282cc6730d55069e08685c1034e04a26dfc5c11b7e04a2826cf2b067d412e1bd84131ed120de0098047008a0c24185883713d140e620f903786f60d8a7f0c5d51fc140d666b859a8b7722dc2dd4bb7976e30ea818c6e90fba2fb280bc7d911153ff644a888a9fef06ec08c4feb8cfa38127e9c8a90baa20f27e5c57b0cd216fa06fc3e101be0cfa77ac24505c63bd2403c45908aa201c45d4d7f8af635fa713c7b71d7138362a984cc9aff19f42e04d5f8aca2022694c1c91e4134960848d5e98ef214433e887a952b15ec33485c0951b1cd46ab4a89913e20fa542c6271c112a06455883e94e317542674a5f8c4e389a52bc5730b85210636b86d911890696303809d8a9e1e2201bc7df0d2a224201ac1a5034e21ea019c8911002223200bc365002b0df408c4013806e00d4380809d151a0dfc00a809d151a297c52b876114da005c63b83610026070442080331eda107c0038a70908322a442085d9023129b6170824494bf00dc01a903494af005c04e8a8d18ee0054009837f11560d741af8d29108220fc3a38245012e0b5422e81370231005e00a8013002e288c7f5809d151a00dc01a8dc892f30b8c122403398ee00cc01a837906a1027601b8035013a2a024a0c84910c5027601b8035013a2a243ad87008a6b228c70a409d802e00540098ff713e629b454e8a2d182e35fc63b8535102a3f2c54a841f013a1c6c111835d06ca0df44a086e3150a212452b409d9f962a5420f8017002a004c7fb89f314da405c5098a9d144e32843d387a91ffa22444458a1911321b8c5118979109627a43c589e7052a1a5404e4535802e00540098037006a14d43d48d248a6b14d420f8017002a004c7fb89f314da2a745168c171afe31dc4a086d30e36088c1ae836506fa3f4c52bca2318463a1229ac017002a004c7fb89f314da405c5098a9d144a315c5168c170fe635fc52f8a57006e00d454a87ad02a633c443b81b11c1a10344c080890dfe14d436987189c1b005c00a80131fee27cc6bf8037006a0b34706501798ee00cc01a837306a129b663b836706d629b27e5c017002a004c4278fca9fef1d8c7fb500b83b61b227fec7a70f5a2a544528e149fef00dc01a87009b7f07246df4feb804a3f4e00b801500261e4c7e5c9410dc628627dfc84914353ebe30e884b10c53d067f580e69e7b15d430e85989dfb189c73d4ee5852a0f42761c5350e313aa614a842b07a139fe14d83ce9cc3082c8754e4f8f563ae26edc2df07a130d60718c351b5936d639a87008f7b1ef44784d858a561562540ca810dc21bfa6bfc037006a1cd439d8d7e9af302d40ab4d6b9062358e70785c29a4b418c50c4d23915e21a2680c5850b693316336885110f617ac2038aad829a0f2a53ec8af1ac510ce1a8843306a528163c98024908b15d4422497994fa005c00a80130a4e39ec5158611155a161450243e3919e25e41f149f7909a27da422c0e31089330e60b8a2d176932be4978a24991f0fac1e44a6d9cfe29b2645c3e5079131de412894098db0b641834c6b8cce2242630c85308163d02624c8b110d11436285850d1c1130de0c381831bf930ce2ba8da298370ef414c4c018d1a2232435c8b110d52ff611b841b06c52fb614a878a813b1a5c04e4bd587e2199c83b4ac98392050255ecc350b3d24ce267893309a52a6e2a4860e9523106444f888c94f31f5c53ac42f111529964978a3694a322ac4334a438a8e1832518c0fb069d28062e18ea90e3927fe23e853f0961267e25184a51775) (ReplayFast.packedGroup 6 0x165c3a48fd49bf305242ea812293ab07f41e8485d8b1620a20a4ce971172052457c88d310591a2641c89d50d11052651283f110ba0eac58081490c5e18c42b98ad51532027c52e88b9114a2be45828c0b11a637e43da90bd1c8b043434385c09bf3289462b83ab16021a9443b86870f3e36165128c57145a284454c809f14ba019c5ec89ab177236144e787fe99cf0dec77848d3815a02a439a87370e7a234a605c3f118ae339a4b7c58d181521761d58b0110ba05261d58b011e823b247228ead02921cd4416875f15f905262b98ad5015e02a46fc8afd00be17540a484d309a2121c250896e9bf320c44168df90e6e2bc2756c57315aa0eac58086b7013e29745138a2d18e6328460b85990b2e218c07084870a260abc033898f0df22294582873509161d2423484631d5943265258e9b1faa165a7a0c8471c893ad635b860910520c5c75a43ab91620eaa769c4f90c0d2ece3a58bb29d4711dc41443ab90ce18fc1d54def86a203147704d3f86da11bc0718d3e9b6f15d480d4db3839a1aba23fc47f0961359e1fd886e94a303b40a0494786ca09941af47878c8a0eaa35bc06d011e1b8c37284fd0dc21adc5808823015e02a4046808b1b66292c4a386110f0e181c7ec8d671bde2be425884cd093a2b94433861314a22bb26b3c9470c2236cc5258d671b6e2be23c3c667128e18446d98a4b0d6e2c044338d6711321e1c57c4da5890e3a8a528ca5115fa01b404786e30dca13f457a86b71602208c046808b112e2c1470281270cce19f435f90d2928f1b84372808f096236944a38a5115fa02bc054882d144e31cc2668487093a3a8e7048ae49bdf02bc056808d011e203440988950fe13696769875b15f1359e036808f0dc61b9427e8af50d6e2c044338def115a2c145768da51d46359a769ca5115fa1b845788735105a28b460b8a2718e61b9c37289e501621b8c57a86b716021b4c54c8a5d0f521c646db83ab094619145728e090ec6144c2458ad9130e40ec45f4db78d6e2c0443788670da61cd43708af114a22bf44168a2d182e1b8c57a87a90e36088c4128ee28f0f1e1c5824db394a22bf46758de919d6294457e882d128f1b8457886e30d6e2c045288afd015e02b4046808f0e6e2be44a38ed28d6f294457e80af0152023c6db86110dc236cc57286e509621adc51e8e9b19d6382441684870e6a133235bc6e70dca27946db86b70756208c036808f0dc613f430780c71d062b8457a884900d2216c3708db30cca184441280af015a1e4c4318e7b15f20f4c56e835311721bd44094db3811e1b9425886e315ea02bc054849d099a1d6c6d94dd382da0f3a6dbcdb710460234045808f00da1b8c37286e709fa27943038fd91ba62b547a08ae501de43827a0cad50af61b9437389e501621b8c57a884914a22bf43708af1013e297430e90c921be20c47198a2718e632847df8e091f5e144c61b832f0f363d0286fc0ab01520d9c0898140a19318745288afd0da60234045808f01ae03b479e8e33204a26b48648329125d374e5288afd015a02a46e9836706da0dbc56e8ad921bb08743b182729ba7022c046808f104636dc03686e30dca13f43038fd90af6294457e86e115e21b9c4f2806b05362bd441288311ba6289c5728fbf093a16d406380f5204a0c2c570841307a1374e2ba861d0dc62bd45288afd0dc22bc441286d3015e02b44188e33144e28b406b80e318e6328460b8add0b2e3ebc3c9851307a60abc57c83530dea08744068ad90f4e1cec81d871908c6374a7a3ced51609396667e8ca107c20cfc1638f469b6f396458288471b6d4356412837b06bd36de5288afd160a199c05780ad011a023c37086e31d462bc43f88877149633ac41687351b6d3a8e37086e31d45396672c8af90eb6435286dc9a90ab54366046808b011e189c30e8aed0d1a3f6286bc5751cdd435605780ad101a22044094eb78cce19a48694a519d6e2be43718af500be1e4c5288b009d6f1b8c3708759015e02b4046808f101a204c44d87f08f0f3adc702887715ea214c57086f10dde27944128823011a022c047887710fa21442038fd902da1e1c3064da590463692769c7f110193a9e0b6860c9b6302b40558db09d431adc4334e798c2238ca61cc30d226d1dee05580a90ae6166c06b80e31d410a0e4da85c0829302bc05586670ce61b245764127824e2bc405780ab01521d2414184d109a62b9425084870ae605244dd89c118e628bc2cd883101ae0d9c6fc8e78829315cc0938af1015e02ac05485bf0b86199c339810915da1b24308859718e6289c4188367029237e456a4127953202bc054809f14ba435461c90d7144e28b45128c73182e315c1f8877b15ca15cc83b85bf0942128c2528ed309a2121c3b1875b0b362b6457c90f90f5a21dc43e8815035e049a3bdc7031d4e1d6c24e8af91da61eb43bd50d7a1aa20b261cd0d5105a30e451250d58e0602bc054808f0e6a24b261ccc3918ae19cc576808b011a023c33e8fd90156199c05786c90c762b942b9863f1602211c30886850d0e2a6404f8a5d105a39bc513848718e63284769859910c6060c28982af17b22ee43e1871f059a3dba869c6071fb124b6268892d09a53be605680ab1df1434624a87890a9a1212867c4132196062c5e150cb86e60d3a658c767196143264318a3d1d3633ac4d290c78b32)) (q (ReplayFast.packedGroup 6 0x1e7457a8ae111d20c744a5844907920a5c12283651d5604624a5c75b15f2023c046808b00be40941b5874915e22a745168c17144e33f439a8a9914ba36c444583d30f4e135c81d88c50f0f1b5c25187188ef73a1444c8ea08157023c046808b00be4094185812315da0f6473d85270672184486990f115c901ae3a4824700be02b4055808d00d601a43bd82450f0e385c88d47878eb6017c0918247105601845708413024602b405584551e3a11723bdc75b15f2023c046808b00be40941b58749153a28941f88a2d182e289c6508735003e008c3c3877b15ca127408c831f0d6e1bfc0fa83608ef71d6c57c808f011a022c02f902506d61d2454e8a2718e61644091808f011a022c02f9025105602bc05484b10bba0464726877a8f0f008c00f8af100be048c57680ad015602a4034894b15ca04143c381410212414c18f8b05083e385c22a8b0106ba0f4c313822310c620546f08c6a929702bc054808f093a174475b478780be02ac05480690b22041470e814080bf017c57e8787135e2b641b78ad506ce252c4f282171bba452c572875b0e92297c2b98af915e204242e08e0f175127965288787135e0c541b3808d13ca12447a08749048a372c5f08b049b97297c084805f15fa1d6c57c874915e21cd44a587ad11ad297e3a48af10eb62be439a805f15fa388c570894b19922c14429882d144a1eb46564a5180be2bf43c389af15b20dbc56a8367015602a40898a50935f1e1c1b380ad015243724a5c05f15fa048c57686b7011a022c04786730cd22c147ec894b0e6a20b45138ca114be3ef4744494b8d6e1bec10b913c80bf1adc02f875f135e2c048ab89ad0df60fc410b8eb51d322b943c383670ae61d7c0918aed0d6e20fc4d7889f1c462c0483b8b051972189c08490c910f6101c648478782462bb435b87871d3226bc3af838b15ca2c048ab8573135a315c1f8894b0b7e372c250872b107e1e9c44f8f469b971e1c4d78b010ebe455c4d683f11d322b944a5907702121adc37d82171b9602341228c4692971e1c3af86b70df6085c02f8eb48f0f252c57e8735106a289c5128c570f0e328476d8ae514bf048c57680ad0156388c1b9841f15c2385c22a8b0107a6297a76dc94b15fa1cd441a8a2518ae1e1c3a487630d6e023424e86ff042e0914644c31506e62f8620f835c8f0f2bf43a48af102462bb43ad8af9011a023c58287ef0f5a2f8464491411daa2bd45808787225d32265788af9160a1eb457e812315da02b40558673024e3b5443e85dd1602101c1c483fb08a92f8658284bf024d252e57e812312962c140938f41093a1244572915d0bba2f842b989e5071220c410b8cd71db5252e57e86b70df2451c4a58b011912455a8a3c49d090e048c034806d228e19928aecafd15ca048c57680ab0152049c41885dd144a0e2407683f1224605028adc0d7069d456635b8baaa2af1adc37c9157093a2b9276dc6b70dfa3b6c1a8515782462bb435b91558c4e454e7ea8e08a2a3007c10b8ee0a29f0de41a7514d864620a28a5c6b70df545260918aed0c2241628a3c6110f0e20c45728a2718e638228a2c0d9067505264e78148a2871e9c76a4f418d6e1be21a1c34310513ad60918aed011a022c04786670cd23f647a08eb4a28319cc702511b883e446c89fc31d08520d72163c2c710c544f635b8f411d1144e62e28c651a3944de00f80fea2670c547708def003e29b2898c67719c544be35b808d00d61e2c43786ff03ee0fac14c512b91320fac6d85127a1923b52892c75918c5448e08490529b2302b4054874b1b21446e20284549b971d8405680a91b95446633b8d3aa22f03ec1c683509b9708746e55115870e0d32888c89f1fd9443e2e885b0a20703ec2da50fb846a0d7287bc01f0209434e0918aed011a022c04786270c2e434c5724eb78962132a4a5c899129511f62b984a102462bb4046808b011e12c42df847d08f63ada879c41f1b1143be06b83d3069d43ae3e78d64a1d30fac4374db9815a02ac1bd8db89c470dcc71150e5804203fa86fce6310f1436667e833ea1a716147ec4883862a220a85ecd571edd3ef62c28ae49e8316342c589e482931ed43ff412382922b940918e9915f9048e0a48ae50b92048c0938b04824722940914ef987062f72764c6230c422f62756ca99013e252274bc7ef0f152b7600f816e8247052457285c9024505260a485d715b93a1e43d81af0b81388e2098ef895bb2b745828123116e049c57e47f5908e26b46398c57144e21dc3fa882c9c4315cc7374df98c62218a4e5c74713952b764528adc9b0b0d7c7de836295bb05242eb812291bb3a1c2f443ab81ae05020a4c8dd160a05241d58df915fa388441843ab8292237458283ab0cce35d21d5ca2507e2289c63988dd160a05242b98ad5015e02ac2e0810907561b343088e22875731cc46e8b0515aa0eac58090d91c4523760a488dd15f202bc0568e9091bb23746c28adc91bb2b542b983ab160237e457e88dd144a0fc472288471816315c5138c7302922a6405780ab013e29746d6879f0c2218c43178bd90d9a2ee433387b510ed361656a857307562c046fc8afd11ba28941f88e45108e302c5138ca118e6052435280af01563ab433386cd0c223a5c4318af10f3a0abc61b87ad0e6e3612756cc57015a02ac43d840706e6117274bc6b70c22) (ReplayFast.packedGroup 6 0xcd602f83349a67017c6994d8380be360a00dc05f0035006602f8018803b017c00e4ee980be3ba2773c05f1dcd365602f8d949af7017c6bd4a3580be28d2642c05f19093dce02f8f7297df017c5f74c2d80be30b2029c05f00a5309e02f8c2680eb017c03a5121855e0f8a88dc573195e20c2889c899196d43c602f808d0032007400d80490e61437602f86470c8601d2869ccaf176908c61bb8230a1a31b943738a1ea14f017c00e91209b37017c34a86971b35426e4458afd06c9421e4d18c7687db017c1f6423180be08c45185071905a28bc4ee8a2518ae289c65086730ae6189c76a88471e8a1abc6d1907f10f600d41688ad4a05b1bac37689f2a057017c00e9128a023017c780899897a7017c1b0872f17a61cb27fbc79317093fa60c78d909e9707147a54fe780be193432880749f873ef42c6858b1446211c50e4fbd9f222e844258b769f23211c4288b749e8f2e644238b9a9e831e3c3c482df05313c7602f801b003200744f44edb8f121e343788eb785ba0a6275acb5310b22dc2756c05f115635ea755c05f1e02263227fc09b052a13fa750c02309ea0a6a74cc05f09e201d4320815f0c113a3e1088f929cd7008408c4e4d8fca22426c8c1bb1b213926147878a9c631edc59f4b018ed22c026e5c1c51b9538960f086ce9af31e4c59f41ad8bde17a40d68d789c471f544444e17884610848124e118606117a707c05f0a6e3b9a700c7850c1d044608880909bdb001c59a4de1846e36226eec2430e5937664e28a4910fd375e15d83c89b971a2c8124a0998ae261443d88770bd20b442998a089b770dfc1ae4db98a3613f26d8c60f0c0e063c0b74da580de19926c8c0cd02dd093602f80190499140e2818b5d0c3a2daa6b6c53d0a2e15ba686c23706b9327e16e878a98d7070c57e4c1b885e2ff63f0888a97cf0b943f54be180be006c00e801914452f4e0e08c269797121c2674b0580a209ca580c05104e12bf6171808d80be023257cc047008a0d9257ac85915e91fa640d8fc280630c9c0184153848e054a237c36d08dd0136439804c804f0c9c01344e78dde139a3f3c05f031601d232fc7e701361fa232dc65b00e2197a57ac57517952b067ef8ac08063091c018415390e6054a578c853214d267e020899e809b0c9c0264aed909a444a572c02d1bad009e439802695c3213c8084ad9807e3fa2273c4e721a12116185884495ab028c7474aa194fe40b246fc84d11bd14ee42c853a953321548154a5f8a9e3e3252ec6d51bd918d6428863494a31bb47c849e58de22f9a4d7c7d90e65252e1bd8bfc91f30c7447c4713854a1c4a47fc6e51fcd234e16d909a8ef7080c60d46df83ee421a35cc6e90dbd1ade5c28793170d178e24384c888fb133c29f84d2858f017c00d8019003a27d2093cd6d0159048e0668ff6815b017c00c801d00362a92054c1c306c9023e02f8d0c811b006c83840618c4e20d45138c7319420182045cb6720a62e82036c2210dfd018643188170b2d017e0308afd06fe017a034c3eb10d9017e034806115fa2b64047808d0116017c812875f0822017435c8af911562c140a98c4d16022b843c9831d19aa2bd47088d2680d3018457e8e9915ca1d7c0918aed0d6e15cc0348b05082201746c88af911562bc458087ad0c4e449a034cc9f00c3018456c876300d24564572406980c22b643b1812315da02b405480691602392457c806d06ce38c41388b05044608ec4698af1105a1eb45168a25182e315c339871b013f205443b406d80c22b640348b0101160234047806d0c221d8c7248af900be409405680a91b220dec4698af11c2e09cc1388835160a081c1118a27145a1eb467e8c170e36380447f406d8ec601a45808e4915f2023c046808b00be409454c80ad015229746c8837b11a62bc470b827304e220d458282070446289c5168a2f0f5a31cc67e8c1713ba1c6c38f881b11fe3f0c1e9914910dd01a60918aed0c4e027c5138ca100d201b2057c2070157121c380406d811e0234045805f204a39ec5708763015a02a41bd8db904e60f4c10382c680d3048c5768627011e0234045805f204a027c5138ca11cf62b8451283f118e601b4034859110b619943b180af015a02a41b38dbb04e20f4c11d8863102e11f45e98596813f048c57686270ec6023c046808b00be409454c80af015a02a452e883106ce09c411d8af117522be42b98813101a228c3d38b051daa211c3398a4b190201ae74d832b0b31018603580611602048c576915915ca189c02f82470d6e1bec37c8e25090e027c5138c731cd6165a04fc08f011a022c02f8ff9204901860358e4915f2027c570808f011a022c02f902506d6091c03086b70df2451c612406180be20ac0918060813f44ac1f5839b00d6023c046808b00be40941b5873d105e289c639809f0d6e21bc37c8c590c22369204fc7f3160a01ac123805f0d6e02340478af10fde027c6ec8af4813f1eb4047808d0116017c812873d06d620bc5128c57145a305c0918aed109e381475c8de7226219e41148eac80d7023c046808b00be40941b582470eb61d2457c8a9d144a315c0358b050fde048c576875b15f2017c35b9141024e2bd425f8aa080d701ac3ad8af9011e0234045805f204a0dac3a4812315da2a745138cfd1942091c04f8a5d083e0df456a877b16021e4c3cf85e30156)))) (q (q (q (ReplayFast.packedGroup 6 0x18e40b7528396ae2e840268b44a5031e4c5b1527f944a315c43d926ea4fb442c531527ba346288a93cca231456288490e8a1ea4ef02646019252a4eb493493892739af201348ee5271800e2d62937cb9524db1e4c5cd470d8e1a29ba935c8290c12181c0689269980611d404a4e319c622cf2933cb930f6e2e2a932c0190049498e18a8d6ea4c31a54303925f8b16163404a525da4ba214c4278b50a4bb2d6442b8b94a49f031c9274f899f122d5c42b8b92a4a31fe45ce521f8b16163404942e1a43e494437386f724b60b8400d816b038a182c60182970f161d243ad87ee85c30c8c17082910409496e215842d003548ce9119232a4a31bcc90f86f724a2300c64f841d0035496665c885316ad495e43d8879244a1eb49134c9f85ca327a928d25124ae071400d808f05ba0c7c10252578c16057c00d808f05ba08144138606a46748cc5d052559172203a928d25124a707140de860aa4a3007c00d808f02de0b7430688270409084e18f923b01fa084c03a524f831605ba90fd21f0b0a3072926c00716ad33461858cd0a43f104c20384870e6a1b9c37b921f09d213dc29e85471b3a12fc3a487630eb6107c18f923b247a4864566524b96c23cc45b152498f262e7281ad0351059491e36a871aa48b15cc5b1524396c21b545af52418f262dea907c627241d48fe5b18b4119822c5a90fc6f70dce3674209841f0e920c7c37b86e7080e121c39a875b243e1a2c2a787890ec6126c91d8acd247b32144374acd959a001c91b523ba2fe48e61b9834ca46f15cc5a4521f8e920c7c37b809b0132007c24387350c16181c0b7857100de062c0c6818906a612fc25a84bb0ec61b242a883070f4e21bc45d922f08be48b41b3837d243e2e745ab8b9910a633c290fccb9243e21e46788a4b16ca2d0c58c8e9b198148d634a860aa467211c4278b92a4630e2451850ffa1fe2e42917cb9f17422da490e8b82a45b2e2c55d8b7917122d7c8388b3ca4570d341a98377020148a65d086731701489e3398b78a44b2e6c3398b7c9f073e0c58a4e39909e38e2911c84710922e526fbc6e71bed1fe63fc8b96959b2b345cc8ba1173a2e4c5c0882d18ba4502566d21f0ff220b45138a2518e6315c91088471ede3474566522197062a145b4521f96c62e5c5be921d8c4e39ba90dc9e50cbe154290cc6c708861b2290bc67316fd48566ab887aa4271bb44145211846a0812907ce6f0ff148365a28d799af22d02905c3f500e9417682e87ad0f561ae44fa520980ea13c43c45207838206ec1e85205971618745b6520380e201cc2024e2591723892769c58b1da5480610e838706a947fe11487bb0e350bc611382f0a36b006c8da45839172160a8fec2f923f7106c22e51f9860a1d4413851f797de0ff4325863f1466104c0b5845708b60df40f151f58b0a290c601860c924316d406b8920a30701d48bf918289cb139441951f38a4245fa8f8c56d1ae147be189892ea3db1f6444851eb904a0d428f4c21d0e961bea8f3c21906a905fe0bf8ad49fdf1b843a5872c829f053c7f751e58dc245728f1c321063e050a8f0c1bf063a0f447a582b50535477e593873d16f947765a891db8f262d4a8ecc04706c9475e18f8090a3ab24640ab51d3829a304a7fec7d71ff9474624b86e50df1473e3c98b8a927b1d5c49e51cb8702472a8e6c793168909ae17c826aa39710c48e4c11506c546fe8df8b82a36f46cc8db51c795fa1cba5d9c6e1176547161bd9180a387104c1e551c197a6339a8dfca35174146f66428868a37706440f151b989aa17a28dbc1c50a9e0b948dac019003a28728d9c54f038a0b9400d51b1883a023c18a8373083609341b051af8fba1f6c12651ad926a23a28d5c793165546a63e788a3111d469e27c8f40a34b0c541ba8ef0a347281450c51a187f2078a8cfc73d16513fde3f08ff6a33b1f7c448519b99da01d28ccc72d0486049a8cbc2b7060d46562e68fe70b61464e121842f06b946463f187e50499463e10f86fe9d331a3c74c518d85f62032689cd130d61462e2b98a44a3130b5418347bd8f7e1ef28c3c37d19a9358e2b98d63105946166ea888b0faa09328c1c0f7069d460611d83608bdf18742f7517f87f20fdc03a517d8aea184c719517b8c12181c0b284f100e945e62c5858d13e93d261f98f48a2ef1dac2e791758706210a8b9c85710aa2d2a8b8d055046a011a8b7c5cf0eca3b5a8b6c23b083e40e46c48115104a2f046168d209d9310bc72641d983b210c408a81c69c731edc71c8de695e3127c4bac2170dfd1a0e5138ca107b20c2c5788e7a8a0f21645138a251942315c4e8868312ea1ecc283497588161e7c42c897511e242ea341ca2518ae27445138ca10f3e216443d85390d0623c45dc8ec9217545ae10b8350a2d3014c26551678526006a654c899195145964348899000d458e437843910cd434e36a90d2a2c31f94445514ba2c21004201914aa2c3209c1a985a510dd457e1f483e700e945763a48126a2b321bc8abc3f507e601d28a5c8231a65452637f81f506c9451e43483f31dd144f61e881bb06c944be45690b0a257104c1ae512982e201d40de83f321470a2c1e443af8bbe2ad41d7405f80be428a85cc05f2171430e02f90c2a163017c858401380be004a4ccc05f13310cce02f83329953017c65441ef80be07ba4c6c05f1319) (ReplayFast.packedGroup 6 0x2c441ec8d3ea6032a145a483d911be29cc5a48b5f161a2c8c73d84a306de135c28a90eca5ab213496a52ff853a1bcc97ed1d710514bd659b8a8516754bce34b8097013222443a487eaa43b1a5c1708032853b127414e4a0786f62aa2479c18d11e50a7637b86f305c20a743468a07104e163444892f9241e182c2a48afd049a0d92907c16f031212fc25d86c8940f0a7434686f30c1212fc25d86c9031218e214ec2e1090e1cd497a85710b1a0a7401b8a070fc24b4490f4a07a14e006c47b8be1243a28aa14ec58d0ae2121c39a829d0cce1a549079251140e20b400d8a2507e217040849261904e08f41b2520f890e1cd434a8a0700361f5c451888a853b3e242c688270ae21bdc37984870e6a224401987a725ae4944305882d249e05bc5138a2d00e201bc0c6818918e6328460b92870e921d8c636845525f21fac14e9261040a088c1be920f1716491c5c9520fa47e4bec935920f25e62d2297dcb7b01762de297cc8271f26487a835c19720d50a660498298a5eb1bcc3b192f510514bde7ef8aeaa5eb3a2418f83211426288c5158a2113d2287c4f9836b0a4d281e34a8a0714454bce1ec8b36a5e340d40c28e6e995f32bc4164a51815a294455241f183e220ba977c0c500894bb63138b78a5d71e2416f878ea5d349647eb52e7846e0b9a972d2d101254b8e5b38b4519822c6a970c0970fdd4b7e5a98e7b16814b763f082890f154b6e0b48090a3af0c848eb52d984320d3296bc54918054b561ec83b6a5a70d9c1b152d18de2459c3c552cd82be05a49668074a59f181c963860ca59b41e40484abd96fe2d943138abca597209c1b2835d06ee4242964c35f06ba011411e824ca58f06fc9274e9f90ee0d7452583671d3d390e62b8e42a58b12fc25d86c6a5870bf440752c1803205ba95fd2bf0f5a1eac5c252bf970e1edc5c74e7f884a0c7473f52bd851e1e3a95dc31d256f1bcc4144f5f8d2a1f7c7af529b862e4a6a170c41305c14ad664f828f0f161e3c27b87eea15b42b45f744339c4228aa170c6f30dee367420f84330de6327c37b82e10a42121c39a92b70b0a17e43c4878f0e921d8c3ad87ef24be0a3403a864125694ade17092bb0c764ada95dc2e1083e1bcc30884870e6a1d8c3ad8e892546388494552b98bea1e242a787eea56f107c170849d0dee148424387350ec61d6c95ac61125694ac65aa8e7b16853296652882ca3bb4a7c51551638c8201d2219c49d0865372e95891dc886710cc17086f70de6148430884870e6a36743b1875b22c6372c31f92b5a4764a926e5c667080e1cd495a8dcb25194ad62f98e88a56715cc5b351638be61844243882925424944717882d144e31cc6508315256238245b34a078126458a219c2e1086600842c58a06a56339ec6bc4abd96aa2d0c1ec8b6516aa2cbc58c8b4301c60da41858abca55f38845b352ad8332066c1a952ab96a2476c5ab52a986ea3542219c49d08654a9e3c98b5088671bdc37982e10a4218442438735097e367426184b509761d243b1875b083e10cc5f7863f1af63214220843d057a4a941a682dd06320a7a952d28b000e38be5a492371cdd10ce29084330332199491d8105020e03140f08e2ea4770c5491d50bd840a024a219c65f0836107485e88270bf210ca85ec41b21794a8e5a48b69009a2cda219c4330aa23c74812804d23694a8644c8d7aa53f3254704529986ee354290cc793143142f685e921910514a3e8bf90ca940f11d45035219863e0c8404a50bda17a300c00c8a06a17b02640de8c030c1d281e307818f037a05ba170ca0724321bcc170886f07e60fd41dd80750a321e3a170ca070de6327c90c82e1080e1cd494c90bd038a49dc3af8491143a288c423928ea17b4a6450386f3193e1bdc90c82e1080e1cd4769896f252a025450e8a231b3a1d243ad90a7058e00943d690bca53b31747b7529b87da0d4a94cc4292433127490c529780324a3a948ca491edd24264788908a433281c3798c9f05c2121c39a9219038a297c24d875f252248f45f05291838a006400e8f1d0cce101c426929122c70064853801d14561a348b188f6a433281c3798c9f05c2121c39a8ed3097e12ec24d875f252a399c91e92189ccf16347338018a52b06f4048858d0c1148665158a23012a287c2b98e6f0c4e486447b52859da628ac04a85730dee1bcc24387350c1205bc6ce84bf0976062450f86c925094a3e50e8667251d4a4e8d18be0940f104c5035291943e485450e528f90f6355c50f527f92de49a430352778032151c753c58d1d4d458e2b9921c940f458c24e8a069ca345fc18d8e50a4d7218c3138f5c9b973e245128c5710f62b369378ba0940f1d7c20d841f1f1249dc37b86f3080e121c39a8a0724d61d6c93f8763080e2b343458dcb236a013478e527f9f121cd43a5928b25121a2c003882d24fe2d5a944c7ed015949fe5138a25251231cc62b87a725221a2c056526b8cce101c18a91b106e60d342a785411aa210d421c80d7101e49449358b670ae640d2935d27f1059281e93b86f705c249ac413858b0b1a4a3c4f48a1f1456288c023804514260f64185836108de0df4503526b8de60b8493550aba1562d1a948d221000e34745a6528fa4760dcc28c8d51249e182a946c82d25172d545cf804d16854a265128c5710f249ba943d17f06a54a1690e88f68c73)) (q (ReplayFast.packedGroup 6 0x125c95d812098430fcc610522b862a48aa988c73526494abe92892af26424c4441652b789224ada996c5f721ba0c74493532b86460a2c1e852b7847a048418e85f3256d4ca6345868f00394c5e98b8b7a9997457c6658074a64f0c746dd5325a4a2355c96952e785f64b9a11ec49104794c8e182837b08a91c3e387822c877f0efc414532196c618047104ccb850e332a98fc5410a9e203a98cc58b00fe069498ad2eb003949de44d8dd49e170c8c7854e97a63e180c98d81a50cce0ef41e8828f052a01d40cb8e97263249da74bca1f13ea009450e8a2324f21eb498a43bd864a0ef40498e96a0bb199c986860307960c9450f8025143a288c93c905ca63f18341e0878ea6370c8c98d53198386035296bcb290f6e2caa969d2bf10ed4b0e3eb88a3258549e6022804725a549ce0b583d0a0bb417498a522f8dda453211ec121047a4aea8acc323137108f63af823ca147473c5c34d4d84d244fa5efc6671fad26e6049809501224a2225fcd4d14e508f625f8749047918069528b62847b1614090849b22b21bdc379812105c21cd425a84bb09361d6c5ef858d0ae2121c93c8827090e180491789b913ca48cc928823d105a199c939423d8c16486c0b5823c9373209c30283cb07a20ad41f480748c03209c85185ff0c0227941e589b907a1428e4138c0725ae182c0b2807507ce428a5efc58d104e0b8457c849b104e048417093190d161a3c3008bdf00354c6625d882702420b8436486c7089e077c98c531d851601d296bc82725ae181498dc29707a14c668518074a62f189c5b053139daa2dea91ac60107a126e61e08291137248d49895315908e3f5a989c69700354a4e00d9292847b006c148823d04094c465138c730f26483a987c9e5012a4c363c492eb0fdd4c2e93a81189dbb026c76e530984860d72983d2ef14d94c162c292cf23ea300c04c924e9ccb4bac0d28e64a6030dfc76641218ebe0482976ceb316bd4a965cc862716f93ace9768b8a9c5f209c306807f1d65300644e8c0082431cd437b81211c5e1d8c3ad93010c7e19143088487254a148491d5301a54238be3ad8e2ea5eb128452e51dd9972218a717ce2f024214848ee86f70ec648ec94551dd9c5e477409052ad86f6115a8eec5210c221bdc2438735093a1d8c91d8e21254538be0909301093a148430886f7090e1cd43328e2f173a2d947048e9b147a4ac495683190636287a717c19b03321844717882d255e289c6398ca11cf64bd4956835506320c6c1b391dca6030b849805303822a0932980c68d114a223297fc36b0ce63f5a962c8b110cd478e8f1882882430484962886ea5e32b6438e52c589363212090c75b024149ce5138a2518e6315c43b920f0f6e2e2c5af8a8516f1483e5c98b7b150a2d82805c08d049a0d8a7c1d27325053a963338ea488a70db47c1429f96a601345a0429d96a2013459f4189819a0112090c29d201604847c486f7090e1cd424e87490ec6126c32f923b25464a0c945928d144a388462b862724de4afc43b86670312001c5a64189897612d425f82e1053e4b1430586c90aa2483c0c48451089e114c00c80cd00ea0d8c16d82bc853f12ec25f8c030136151c96286c903be0784228844f08a601d415e829f003e07f408c8362a0171d6c805528596ae2d343138b48a45f43e4917500b82420a748055275838649d290bd217173d49d60dd860aa22b0f4c93550f98ae62da2805c7630dee12fc25d849b201648ec93a41218eb604820d2c4f70349399e1448ccb85ea0af204ec4f70139130e3398b4c85330c5488a412185320a7437b84870e6a12743b1849b24764a8c941928b0242001c5a68627254904863b1849b0dee48ec665849d25461d2425d84c3097e1bcc17084870e6a402c73386670d1620b42b98e21144e289481a92f10c5e33f41f8802b01ae43e416785bf0b82042494283670242051c1b1908f047a3bd2942d28516b22d1c1ec92fea50b199c97487a70f124b442ff860301aa27d43d680249ccf12ec25f900b0936127437b82e1258a1b240ef845300ea0af4144828d1cce025400a9284a5ff2c0c5ac8b8d168e2ccc25190eca2cf0ae42024cd98e2221da14cc749053a0a641e984870e6a12743b1849b22fe4a8c003928b25062c845a68b3506d6018214cc29d093a1d8c24d917f25464a2c3b1849b22fe332c25f84bb20160b84243873519b242f44168573144a40d41f880d70531332e665831f064227a40268a12a17b13dc3458606853315cc17084bf0976402c66c87630dee1bcc14c801f00323bd497590bd02c6182406a86671c3942f6170908b0c063644962844906c5422e30480d50cce39da14cd08b22ce0ad414c508b8f162bf485e87ee99b316348458cd9002b209c96480151579402e347900aa5e72bf41b15261876e48fe1d9921d8356056214ed2a105392af64138365011a498402349b991224b5c30542a985521ffa14ec2e1053a1a5c90e92f323da4bfc2b888270b0a223444888a513710a161db83b505920a124dcc7a70dee0b8424387350ec6126c91d8edf13722af45ce49b9905a28941f88a2d182e28445138cfd194231cc91d8edf25c64bd49829303044600fc91f8a8506ca2ba45af8109260226e2982c82d144a0fc45168c171422289c67e8ca118e64bd491f82cf15d24c0c54293010e3e2d7a981cb4d16ba) (ReplayFast.packedGroup 6 0x417610886fea0b7289462b887920b60c2c857497399fa25ca82dca2518ae21e4857905b19d60f6406d4f8385ce1d6c3b18f829fb71b8c7444fc39ebe16347444f5f8122024c74bc373201503f62c280fd1ebd2ebe0b1860892e72ebc61d40db92e6292c1d980db10f1388e1ec830b076509de1b5836f161108a611482769c031a1c43f4dd3a2be2be26a9d2bf10f133961b2835d06fa4c2a57cc31d238527d686e8d9687e71a5471143bd8faa203a173c23d05ce0fcc37186ff0c0617fc4fa8a8d077a2fbc43783f500ea13c4753930e877b1b8c15d92b5077a21ba4fac6e30eba200483445ffa15a219a1f9c5ff0dce0fcc3728a1d02da28cc17345ff8ec60b9c11e86ff0c06291c18e90e917de0aec20983c887e717fc17390e917de0fcc20988251c02197a2ffc2e7047a1bfc57c89f505ce08f437f8603148e43a45f782bb042a201c2ff8a1e97d718fc96249f585ce08f437f89f515f3086c5f549f585ce08f437f89f50e6a2be410a8beb97de43a257cc6ff0c06291c95f8221057621bc403863f0bfe28644f98a211426213c97f45ff948e088415d88070b162efc2ff8417082a00724facf7305cd201e1928dd28c07345c10f8bee8bff088415d8a4717d50b9e11e87350eb60b9c37189f5100e180c5468a1d0b1a354c04e85ff193e07148da4a8d8b162be2403c807013a17fc64f81c5214d27d6371832313ca0a5c54684f109ee1e2c10a80750fde059464f931a900f201c2c5858d143d201e57c8d53143d180e17386e30eb608f439a8603062e1bfc10b8d270b1616348bc930f004a20b427886050f5a28941f68c5719ca101c7e188788c070b9c371875b0e6a201c04e930d09f217fc2038c9f038a006c5f08847252d17fe04e930d09f2180c2ff85f509e24c6c74b905c900f0b9c371875b047a1cd46f48a2d100e305c40a8f47108e2e2c3d6871b044627d42c5858d1f864c3c14b84f70c0a48b24fac6e315f2354c9878a2309e213dc19182971fb60812403c2e70dc61d6c11e8a2518ae418c403858b0b1a4c3c27b860513ea0a5c916d31b0f16327c3f749f58b16163498784f7104e024c02289f5004a1fbc3d6878b10f2291c2038946900f08f43ad82e720c6289462b86e315f2354c987880709e213dc14b8fdb842a1e2c8bd80750fde327c7ed4d53864a05b490d896f0c1e4ad464f84f109ee01d495b8018900f08f457c809501264c3c4fa80250fde13c43d6878b10f20a3c523840722f601d48b18269033606544034af989f212143c4854d26192a364f28297040a13dc3c582e30fdd0b9e173875b159923462c5858d14390b9e919875b05ce2be446892512466199c54692d291a3494437a83171aa60d9c4684d53a57e1cd4411882f144a315c43c84072436197a57cc75b24662be4333931095f30b9c11e86ff0eb6494495f92330e6a354c57c4f5fa1ba16d257cc217062e3d7c2c5858d15f13d7e10b831724362efc10f8f5f0c12181c0b2816b00ea13b4049829b07920d148054f5fa1ba458c7af42e78ec60b9a6a9c4071aa53a7e5c98e5317310b9e3ad92bf24661cd420982e710462094373865f02da486c1e889270cce0a6c16d8e9f24a1486e0b6896f124e0f2c30790dd22c6066c28d86648cbf1b9c3728825096a4762173c413047a0b9c37f8a47243605ac32f521b8dfe291c209933104420c8c1e883c90bee180c8af85230a82159c76e801a85cf104c11e82e702d61bfc523865f89760c8c1e842e7a45a08f43ad933104420c8c00f8a4707920f440c68075266a49441e9822103ea291c32f921b00360b9c226844b265e4cca99ac58521ba16d47c285aea6674afc919873526662cc45a2836b24523f5a999c735105a289c650886324d64904300532fa2c64cba90dc23d0e6a1574274921b21ba0202998ca4705764c4e2098bea977f2efc04a522d847a1bfa227c6c7089e1b2290dd2bf0aba13a4291921b22c61284916882d145a289460b8c5714ba4c4c5c9532f8d9a131436544bb948e12ec110532b8712460a95bc1c1256d429e00c90a6a577162c2c68090a56f066406a52af9fb619925f6c7cd17d93cb664f8f2ca2c718f48b14dd79bae0882934c4f70f961e22868c3df10c542fe49390dc9ebf0f9418b841306e6433c5e183c911a20d3c403816d043e085c080813105360b6c1b14e8389e60072700c16d079536960398da49b3b33941e782dd0535332e86888290dfe162c10b8a1e8bf3302c55044bb85760f3225ac6e50dce0112219c58b003a05ac307423d8e92048611e8491024108f63af85f9254208f2170c0930fd508f62fc875b0de64aec95b823d0a420b842438735096a12ec2488ccb1ebe10cc332816503363f6c1e58891104e3802219d0bf0c22190403a92bd0bfa4cac49383250865332e30892af0def22946ba45f98dee1bcc6ce92bb256e08f4290861105c2121c39a85f900ea05940cd8fdb0796209c19183250c1e49a427c84f7052a10ce04884328bf31d6c37992b7047a0b8425a84bb09220ef432f8ccb0aa217e42fe932e99970b8411e86f30eb612441de806f25761bdc95b85210c22121c39a8e83199610cc0b5932b012110ce853801b08650ef695e828f0bfa13dc9958927077a0f32997c60f2656249c1929268a577161495d53258606457c15e42b5856a1e3a990d15f079935066a08e08a577))) (q (q (ReplayFast.packedGroup 6 0x4843ad8735105a289c6508a1319cb1b8c21893b5104e162c2c68edf096202442ee8053099635b42b7851f0dfe07d467253b58dc620a48eb93b39da636948d34a13849a00746648a12975f4eb417387e10fbe1b8c090858527622ebc97e8be0975f0b9c09093ad0ec61cd43ef87e1175e4ec42c286e325f94ec68d3906320570acc5e84baf8dc64e1478e801921ba40ac8318baf043e40929d7c21b20c54eb675e82e6a75718043c992c0a7231b8c9c84a138036006499f8a12a74f18449d390dca753437483182b30f154e9e37f821f1b954e3644682e527194e963ef8f62a7470dec8eb835ca74310849c6539f85fe11529cec4f125994e6e5b38dad16894e663eb8421111d4e5e21890a6a72b10b4048921b8b1a486a934c6e324d14e4e81283d91e39388e4268e2284630c541184d979b2e34040de924ea7231e2c36f86fea6bb10c421783f3214d215e42b935ca71f228c6ba50bf8bee42fa960d317172537ce960801d1be54e362188be0a7170c2c4905389872611729c3cf8f01254e162c28609249e16d298cc6ef09f24c6207ec06f01f94e0e2118697111d4e063e4853494ab162c52a537f958241da3d2c7b10fee1e945dc5375851e4dd45e88a1ca6fb4b3c680537b8ae6403a471c8e3131d4de66b6856f0a861e229bbcb3506da2c2a9bac28f100d403e4298fc9201d4dce0b680949f93214c7e453718ba216ba9b7c64910cd232643d853911914db62a487ee84d715bc2654233846609aa8b8c58b0b1a45c20c8c19103260d3a9b5c37b08260d8a9b4c0b901d14d9e65091dca6cb0f9457c536396d211bc58e51efa06647bc45f5361884e0f429afc323079d0b7616e83caa6bb0c2c4974e038c0e380c305535b81ae37f29acc6bb03c245a29abc3fd10e1436686c8a2691ef007447b5355a2be105422d4f0d909e3c329a9cb4d06162cea9a8c0a701461ad287dc31f21f54d3e8af92c4a69b025427e534b8de249a49a5801aa34f008c37791a6a6971f349685349969a39ec59d5347929600629a2c39303c2117a509c9e91cf6284a9a1c4f113c94d060cc8074a67f28ac3138a20a3ef2fbc18191f69f1f1bc47c7533d93ca3c2c99dc4f122bd486e192921a9bf7019c5ec89ab1bf54ce63e084a50e3137ee5dc855b1bf54cde2138425214d4cd61228362a663457c2099330a66713c42b484990c86148a998c31d25894cbe00c902aa4174b147a4920aa6232664437530b8e2216fa97fc8f10d664ba64d3855aa58b0f2c1e48165256d0f1642983c494ab1bbc52a52b7851e01d295ac041007e1c726fcc3e11bf14a9e3188c3710c54a5e45c91f183c247c2947c63b21514a360848c90975f0dac5d7882ea3871adc5c55007a3620d7a6bdc36f162924265a787b716a10b9e48490ad200e24246bd88b105ce1d8c938517981ea3402834d1792115401e484812105ce41a437186ff200e4a345aa8a352386001a803c121121241a437186ff05ce401c946c21104363d045f7922d89e248f2803c121121241a437186ff200e0b9c39a8a352386291c3c784f1247a18445f78645054220b414f92a3144e2894517800718e60fc44ee8a6f166a2d3491b85991b4619cc82980e51581470e1fd908aa2f30aec3718217133213c47a050698ec641a448490ad200e0b9c9455069921241a4856c31506e60fec1a6908b843e2fbc43750698ec6401c17389090e6a355c6bd88b1053a0a7c003905ba2822d32526c9fb1499401e7b989098ec62424173875b173e2e3439a8acd200e0dcc371831502421cd45468f83043e085c7a08a1d09e2163403a80fd01e2058c87c834f105a066c51283f12115401e5998ba116b221345cd8b9f159e2a4c5818b47000e0c2c1b583d903e23d6c41792a3144e039406e8ca119fa39ec3ce8595200e43b25d7c973144d24ee318862f1b8124263b182e712122d543ad804d16860dcc484875b05ce2d540268b43062a24ec3718121151a3e0c10f82171e82287c278807501e23e6249dc9090eb64942484c90905ce49643ad81210e6a24ec75d882d144a315c10e92a90242354c20386ff0dca1b9c97790d4927724ec48482e70eb61cd45d7882c9f87044c0224f83862a1bfc1a886e50dce4c1a5d7d259175e1b8c18a81211f061e9c54686ff0f161e2410f82170dbe13c403a809301e24a3a7c1c6e3144a315c0908879080e2a3437f821f042e3d0427b8fc2975f289462b8a2d182e289c39a92bf1aa64b4c204840b175e2a3c57f8b8b16622e4c81d86d514ba16e44cf831313892ebe5128c5725a6102c20492bf145a284439a8baf15d21e4c5c28a2719421e7c2058409144a315c3ce8793157e2a0c339814b16f623c47ff8f5b217618c45b04bafa57e28b460b8a270e6a2bdc5438b2d170e2e3c81d8a5d0b72267c1898fbe92770b9c5ab890924b21d6c39a882d169e2d4c3d68121144a315c43b8667254e3b545a686e3151a1bfc10f82171e82458c4f484f10b1a2ebc03a490985ce1d6c39a8f830dc61d8c9418909000e3d6c951804d154e29ac56d9283053e49649468a27144a416c2b98ca10812102c605879f11e224ec85d49098e6a49643b1829f02422d3c5908b350f5a0dac974882f144a315c43c81b1053e2d3c5908b3506d620bc5128c57144e2b7c5558a6f02961e7c37186ff040e291c72c878b0f1e13dc3f782bf1211) (ReplayFast.packedGroup 6 0x424a9f5cbd91b822ee49f588be94cb0c2c313884d14ca39ea582c39316094fbe2b98dab0d561ad433a81d0a7db144c24553eb8f6208ac38d53e98f5e2ee29f3c6731e194f9605a8284a7c71b8c83486faa7c31284706405ba7c222ac02d53e1836601729b7c6e326dd4f7619c885712b94dbe9b7898ca767087414c844d04e5234614084e080b706cc02d88d11f7322dc64d48d18366016c1c593d515124ecc4688b8b17022e84914937924b221dc525890f0116042402e831527ba32fa468c1b300b64ecc46889631aef0e2c6bb8a891dc23f6c95f8fb9248215cc65c86271daa43245258a490da63a6c4d28ca1275a4ed61e991dc9f732df43009225276a2c5a468c1b300b64ecc1c58a8927aa23447dc53df9dc23f6c9374d77871635da9eeca6d27b710e49ebc21d053135de5b189631dc23f6c6bb4ddf8afe377a9eac2171ab54f3e3cf86270ce623ec46f937e8bc712842f153b38366318c02d44b78a421be202dc1b308220dfc02e889f116e016c5ab8b8b151e2b2c5b38b81168a49345d0922926f20c2c2b9925915c221dc9bd8b9319021b4c4b18611120a45c44148ed3096d016e4b1805a86af0c2c2b98e7b219228f492b8ed502963a6c4d28a7b156e2bac8868bfb0dae1b64460405b8366017444f88b70822016c59b8b3b168e2c2485786270ce64ed202dc1b300ba227c65c88b708220d5c5a78b49169a4a1491b8b5916a62c2c3398dab0f5a016a1abc1b300ba227c65c88b706fe1044003917127aa4f4c9e786e3276620a4482831f15520d5c021844104e14f3e9ec830b257e4f3c9eb53d9a5da236458953cf8ae60c2c9e788d90f264c5a46cc8d91cf54f5e5be8a87158618049128c811da94f3e58893cf16294f4e9e9926ea7ab0f6465c8b5f16ba2da45b186730f5a21dc5248ca124d639ec37193b31052241418f933ea7a71b8c5c18b69168e189c73d8a3d1d364f467ea9220a79f19cc5704c0398061be29e6c4a319dd253e7ea894e942f1b8c7ea48db91b6285a9e5d2eb189b1b7c3c74391872231329e4c39918994f1e45b805ca78b12842a984c8a6f72e84914937aa76b019476a5055857601d2770c3150b1a162c82a8fe91dc10406063818b02014eb6184881f17c60d3a9d5c51f10254e6e010858d277a183a9c8c007169d411e82385969c17101c7054fb9959a1b8c9d98fb883671d7c0d95383853e2e6a9bccb990f5a2e82970c09925c149969cd8b1aa43f024404a80931be509ae024809504d53e0e95f87a917291bd637a8f82a16b085c85a515180364992701d15114d9313e18c9150951b1b8c37f8a8d043e085c7a084f71c06487c62780929c071fbc9c84a1380e201cc278863d1426380a97ec89f1ae949261b4894e98fb176463e4fe983ea011a70ec31523624b22665ce31168d325604c80710c7a13a47014bcd856e0aec22d4baf992a37f244bcec1270506ce3ad81b3172e225c5c893ab2491287e3038fe90c1d0af610d82bc912f04840d9875b05ce1b8c5e693a50dfe41a46658a4717a21e2c3c787e109e2429c258843123ae223441488970b0a16349bc8a1f175e07d408a836499971b8c37f93af04222fbc8d38a1f1e82163427893b4979b04843ad81b3172e0b9c39a8b9d25fa209c2c2858d16ca4f1459793ad0f4e1f7c3f090a71c3a2dfc3138ccb17994f160d992fd0b16163450f86e3024241725e6cb55109a2e2457d8ac715162d0c958830b147a3a6c71b90751c122fec6fe903b0dae1e7c2898bcca5fb0b9c0d98121275a1f7c3f092fd214d4ec636b88c4a5fb1b8c9d892fca72f10849cb53c3842a1bfa9e0d18f17dd4efe5c39245171e18e45a053bd8a9213f2669cd0119a621ba9ddc07109f94aa610e92a885c316342c5925f05c14ee65a492370b314ede2178890a76b21bc30482bb031a01d20d9c1b327574a8417353a786ee04628b4c54d0a92121404a4ec18132025c3f54e1d914a36ba0d9c2e70dee06ca509d1631d32181a32fc15f0c1518e636a88568367284c7c493ad0eb61cd431c8be70fd60b8c0d9882d144a197c5c58b5716ce2e4c2b986d510ae24bc5a2830906e60d7232fc0970cbe38742c5858d002938764168a2719424eac7448dca99cb1b5c245465f9046209432f836503970334760860f0a3618220d9d3ad0eb6284c31c87eb057e025c3b187a702421cd42c293850c22437432182a1036613f423086e519ca2e645c58b5717022cc45c986d515fe2b2c547882d145a28945178e89182e27745a28e532076215c3ca857f0b7223144cf86af039623a2672c8e5274d18e63ad876314263e249d687a702421cd404c85430a9a15240d98baf105a289c5168a25182e0fc431c8b99151e2bfc5c58b5717022d9c5988b931ca6491c36a857323fe40ec11189c510ae0c241898b45133e0ddc33a8e1d06c118e6650854901323e240908ce50c72497c9d586ff042e372a31cc60f0c0e063c31c4ce59046209437a860f0c0e493c308886307a60d4c6e541b382421cd42c293850c1e1844323814d249e05bc2d980b10ba220b45138a2d145e33ac6508c1713ba33945cc8a8f15fe2e2c5c08b3117262c6c72986d523fe40ec4cf8675125204340e681b299cb190c30893a70dea39446e54baf8bba45a2509d3ad14261d8c5d782e70fbe1f845f081210eb63392509cbaf0ec64eb417387e10fbe)) (q (ReplayFast.packedGroup 6 0x32fc62382230e361ce450993db1661220e1c5888318a33ab41c8875f1aed220e1c893de86af016c34a8697113e0e2c20f888306ae402a401c05b0cce2cd459d8811168231445a388530f5a21dc5258a49149e32844ee8ead121e3a6c59b8b4510064f3a628c05b166a20445a086950d2e227c70b902511161f8459f8ead2399204640886950d2e307c8124a138ebe326a4decc731942271470993ac872f08746f7435785c6222a06dc0db0cce0d5c5b28b8916aa15cc1cb868f0d161a348538b9f05ce214c50986d5172228845cb87ad009a21dc4a58a4b021226f2510c8b905fa1f344054a138d1a0b9c5c4868d173e1a3c34590a70ae6199c509900f172d284e45c88e785fa3c1a1cbc35716aa2e245b280db072e1b4c36a8b9111ce3b749e18f73013a4c3495c922c91cf2dfc2b98b551516199c19392a1173a189c9588ef718f628f21cbc8e706af29a406d83971d5a0d5c5af8b4f064e2e2c510939114264f62510cb8b16be227c62893d886af207440a86671a4a3ab41ab8aab14de2d245a68b59250a320443b87ad104310445a94357902a349436a8e8f064e001c4108f7b0db21b5c40e86d30cce284c1938007072a0d5c5bd890522e220a418f8e6d09f228821abc327000e1d841ab8a8f15962e849bc8b1b10ee292c6408e9b121e189497190530916042c7e64357864e4f4c31388d906ae1eb458b48218cce2d745b48b630f5a21dc5248ca110413a3e19388118eb2001c45a8395060a204435081c51e65349636a86950d2e227c7478ead1a493a3e5a88c1b1e39349644f8d250daa3a3c210888b0fc22e4c96088d918a22c52747c019003a006c5f0933f11b231448474d25a486306c4b24c7b9d36243c3f485be872f0e5c5af8b4f16f231ec7568b8a872f036c1cb86671d1e3b344b18b5916163ab45a68573250a46dc6924ecd9d1e0e5c20886671d5a15cc7668c7b16fa403c5c14ecda6f24dea747c3970822199c5a48b6316ba2da442987ad10ee29246508ead10433a3c41086a09d1f214c5b383d924d61b8c04e482196d2199c5b187ad1692214c43b8a49194207140e18ead16ba2da45a48853064e2d9c95183d923ba0e0c935835f0c224c648eb43978d2e1a54208839716a63c7444f842111161f847568b510f262d5a1cbc4110d2a1a5c7478821072e176c76648218d2e1a543338ead0616227c2b9882117c24e844458afd0fc23e244e289bb20ee0dfc77d48218ae60c2c1ec884d138a20844dd896720ee042463d8b1111ee340c4a58b269d1f227c4b2842111161f84756924a9a4b36ac4d68c5707e224bc1bf8d1d20ee0c246924cb19b5a2c7263dc57314c9242e45a890a983f108460f4965803200744b24c1f91362fae3eb888a9427176c028876b1f421a840e181b91e2525de60d8b1492cb006c515490b9962001a25ec7650bb63b5a199c57d0946291206dc05b03662e249e080db097a2d542ef86d506662e745c8881516ca0c9c37b928b12160f644b28ed303c20dec2eb80510d923d646b98561022a4bbc12692d1063e3a3a4b2c5730c22458c431821b147a1c0474d8c1e92170c9c945837b16aa2c648b888d91426184476990bd0c12048c4a587ef259a429a25ec6d50da62d9445c84bd12ca31ec8f88b191faa330225ec8b916aa177c1998b9d07b20c2c5b291f11632038c6818339067a2cbc1b38207060a1c0413984bd1025036e9e08beb00b64f045aa830b16ca15cc5c48b9d109a24bc41089a5146e25744bb890b24a21b8c37b80db173d4fde17f821b1609242e02d8b6516aa0c2c2b9884d125e25744d683d9278206cc45c890b27eb038c66080af0679242e8f88b1881b7292c5aa83d9109a0c2c5638afb15160c9c2ef92b11bf2052c06d862f1ffe443420582ad054a000c48553f385761c029f8c49b00e94d769ae888ca783016c5b28b55171206cc19393c10da61b545c893c32542338400386f90936086c5f7923ca7872dfc5638a8b173a189c1ec86d90dae20542b98863147a290474d89dd150a495c5fd8987917e248c4c393ef0a16122a9e0c05b11cf2d944738b54a4af0394314859891cf2dfc2b98b8914ca2e7447392a1173e485c807c7ad201d239e5bf857314ca2e747b98b968f7f1efc47350bb8f3e42ea37ac87324ad05ce00f81728de71bcc37a4cd3a782334a8acc32522b14ece3528026a3c307148f050cf8eb63aaa808c75b202117be2ba85ee9f071fcc7c143ef87de433a7efc7d9113a222437486911116071464f80ac8a5b3f7c2964dfb9fbe37ea504c8511411036e42980daa177213485d47e980821fa2894c373276509ae021826a82e744a40b950c1843a4302018c873006125fe252897ea6b31af49ac46f58dc21bd270ec3731c39456641291589b3b0c5c6ce51e1812e4782707c8b91c1d054e1938152a7531b8c9d453a3883a4e8a5dfd25f177d4c9603993249ebf02547af53058b5a4c1294ac1c5252947fe36a91fe992f214464b45ef909617ba811c6131c0d360e6c19022a70f1f849c34f838e063e0a96ac30b25a933464268cd083b31a4c0ec51fd86f647f2747c6e71d1d30e61b58c38a19f0c54867433391620cca9abc8af26ad4e664519398a5f31b9c9e1526390464be292cc37324c545ae18c916a9d43026c75044db8dc2136a8dbc87324b1221e44391b6a16706d4859509388ea) (q (ReplayFast.packedGroup 6 0xefc22d86bb10790efe8af863d077e183299fc54b0a9e1caa628cc5107a11e463ee82950f22303427c8048a6531a3c9948019154949ce16c82d50e59349616d82df0e5932c69398b6298eb32c45b449b993723c0c92148079b4a199414d819b100d26e663a89b92486349499f874724863d340fa8d58a67f3494191921324854ae614583ce9a4b34944dccc751372490c20b92af0e8e490a957d2cd011e309c39649b99372490c931c74d1b39471e17e87d310152a9602380490e5d26e69218f6d243631d44dc8aa5238d2ef62578bbc954b026c6d287471e9a2a9437d86f903ea148414d92ae954b1f6c7c79005095e2a928e3d1c724863db490d89b91e771d1c37d86f9264e11cc29091590092457c79d51c7a4863db43a3933e937331d44dc92430e8e3d3496292b898eb1b8492149b9a4864dec2c5896f238e26e4413874718ea08fc0b287ed24c608549c3cf0100e9471e9bd935d12de490c219930f0b16490c0248747238d4dee4b792430c0e4dec9c39159242626e29c3c47b0e8e4c9a9bdc96f24863b4c8bd83e71e16011c02487470e5d4d7645580689d07026c04c858b1d06181a99fd21b086640c400e801b0092471a993c72f0e560b8c3f6530f9f1e1f7400d51c7a38e2942939c7ab16c13ea67d48b82847f1cb411f81fd24e643c26bbc64922ae2fbc1478d76a6170e0c7b452cd8e5e2bf439552c58a92151439552b992de181c2c58fe91ab13d36396854d0e5d31d63058f4d18e90f0e307816d078646dc41451698a923c4c307816d236e45a293dc3831a19490e5348896a45b126c26451a38032468a8e6c6e50dce024a8dbc6e50dce02525dfcbbf09220252606c32518192f9614a8be4a1bf211c86f51558dc62fb28a6c2f526a944a60ef819ca24b1b8c95e50c3a57a458a55ec58b24be011455e4433886605ac90d931b012110ce04b8099086542b610f8352a1170e645ee500f915217fa7fbc41911193f3617e880a9ed72c1458e4e1781c60cf25edc2fd0836385a541ca83157e2bcc5ed4ef3872a22d47794f3385f63cb611b82709e271b9c8a642dd85ba0f3a783c0e3025d3bee2bb859f1def019c4c7848a9dbb1344267851d0add36e63078db90c11343618e84251a193b5e10d87009d9f3d4c5f74ecd88e61be2716c2bb1e5935de6bb92bc9c2f117422b819303c527364e688629b3b22d402e48978822225c1c58d9d113e38b26cecead1056005444b8f6b042e087c1c5831707ca0d3c70b8d9d12c6040270bc0d707ca0c5c70b92c500ea1f9c2038417082a06645098be1236a23dc4b28ea9908e189c339887b17f237f2509c4f724be183244bc411105600545098ea9113e225c20c888b111a1a5457e837f227d284e7548ead105600548e18a13122e2d745b18b6116462da439c86731c72088c209932694273ab47548a1316fa3ab49208b80942748cc5098acc9c533a6c6d64a138ae64afc33988771496292474d890f1942333416790530b7e128c509862724d635e46fe832f1901284e66686730ae62d145c98ae1061a284c7144ea990563aa400a4e17a6861b8c2788e1724be4c32754c6e308260c741bf805f120a335499e80448f7315cc3dc4beb97d62df2747c6e70dca49ea736c21f0df528767538a1c9ccb26f45244e178dc613c4975930d1cca4ae4273860f02da4c3a709c31707da430c1a7821f01ee01d2301c6e30c06382e37f823d0df535de2fe83cc9a4b497c7584cbf861a3f3a5f5cbeb170131ee046824d1d9d3146493829a983f0c741ae4a139b5a33040858a1291c7013c471848a97d71e4c5bd86e306ae4e9440888f6951b1d647624a138c4a3f3a441c62910bb073c3574811885a20421abc357064a05b4754481182d64c6c04b8697272a10ce27c843286af1f8414a93870dde13e43c840db90ee1e9c7c7405f8dde217202dc84d10a62e8200ac0db00b62d945c48b5516862dfc2b98015173e0b9c90b885306ae1b4c36a8b9100be2e743138803219226ec985887686af016c00a8b9f16aa036c5a1921705ce2dfc856885316ca15cc5c48b9d0c4e0dcc9ea89bd13762924829887b27ce04242038b9106c61b8c6638ef4802b016c06d8b4317120d5c36986d51722107c18a83731d12241401b858b002a3b7c770480398e645521abcb6516fe2d549508b9d0c4e21342b9841f062a33241b9835d021226f44dd85c10cce06cc6ba8ebd27aa0b8c122821d225201446f74121914604841f98d9b272e2faa090c8a326b9022e37d90112115017e83493e302421bfa02dc0db00b6199c40188150da63ab4408805f16f22d7c5c5808b171a0d5c6398a85090e1be43ac8a8d0d6d0d5e4dd8a4920a6382c43d408b9d5a284c5c5405f81b620444018ead0da6205402d86670daa0d5c4418b8117422e4c02f937910ee292c4878a5f01161a8408481c5197d017e1c5805e9107036c40883570822220a5fec21f2655017e93487590df21a8424d81c522fe017a408c8031d5a206c369805b167a2cd459b8b3b10222d1436a8627167e1d7c8648bfd168e42bc76a4bfd8d2a1a5c44f8e1717fa4092401c05b10062cf47568b8b14262e342088c5094271a5434b889f058e307c2108b871fee222a401c8031d5a0d5c8928a1316ae31445ac4a139d5a0d5c892805b0cce220c5c08ba117324de442988771496243c71b808b0212) (ReplayFast.packedGroup 6 0x3cca07fc0511259031624e80c501fe30340b781b31d8905be06280ff02de073c32284831021073e80780c482df03fc0628585178a3b4c30481cf01fa45e40b78dbb270a1a74048416f812e0d5c0b741cf839a03fe06280ff039e17d437193a920c61f8462641cf81fe03142c281cf01fa340496784f1234601d20e7c0ff19521a5c34a80d10b0a16bc2e881cf1b362f8478e9025211e4e4c1858920839f03143f080ff0b0a340496784f90d2e1a54371882901924b9207fc6970d2a3b64062cf5b093a221407f80c50b0a073c0d98daf11ff3abc86e41cf839e1d243708d43245e2ae45524885893a03140e6864301fe397c0d986f90dce161437288251d7a4ef450f841f06ca43544bc41bd9d8206f217ac3931ec909ae03884ed012205ba0e6c58526e236f207fc0c501fe07343228d1681ff031424e80ff0c8a073662c849d0b0a3af418e8429105245a43f5921b239903fe2c2860912de05947c240c5818a034465d9250818b127406290dd0c86191407f821f231e394474740ff818a437415085f50c8a184424e86970d2a199c07f826b20ce221400c82bf08420bd40e6882d10621cd41b393f308a907365138a2f194227746e58b99151e2b2c5c081cd1635221634b86950b0a221441d9292910b12748e686f90e6a1d24442426b81fe031432285f50c86184424e85850ba231642d980ef04d647345d58735110b20b45138a2d1942305c6e58b8b1d3e128447f8c1d012509ae34b86951076006c13540ff818a10a499640c5893a1614062917901fe3a3c74440ff8b0a34642e8849d22f2308c6e88cd3110a209437386e523b1031624e8d010b0a34642e886951f8218346b692a1039e49dc601928901fe03240629213167e2e4c5a88b1506160f64490c36d1241484e210894b06ca496c0298223106213345168735182e4aec5a08b5324264e2a95dc0bb239d484e5cc8b4107b22d4a6adcd5b169d03fe2c2849d1a0234642e88fc10c1a3e1490980ff00de13f45d586ff00461d8c11052898b0a12746808d190ba23f043068c030d2e1a542159289064a0314461909aa513127468085851a3217447e092131ba5300e34b86951076006490984fc839f1d2460141cd8d561abc0e781cd1c5549de23d8f80a4c3144428586aaa4b70d9c210835ea46b2e4c5ab8857168948be2558484a43b014c266521380e212647c2c5850b5e3e1468051c785a61b7a888ced3222106f60de8890a347087c83144838fbe13dc61584829b7b16146de4fd58da63f528accddf13894446303939d0c1120464088c7a978f19145e3506b91e227da807c7e1276d365e3ad8d9686671b5c1994fdf84ea498279dd21d076d3b661ab8c7a9d9b0ddc1af4eaf843e1c02726d0dd08523932180c301043209ca6e7c5531b9d393618e8c07124e1f5c3ea8dbb82d631ea6d7d3851d8230026cbc7d711463f326adcb3d07b22e2a6acc45922ce117210ac2151ab532ee44c8dd082d305a46dc4c0d8fb247b43748f631d9202b621180ac98071b849628c029803365c4484bbd91464272548c6eb177a00724dcc6eb1371290e0eb8eae913b0c7c909489b82460d9241dc6950d2e0072241c5850d2a1f7c27b8f630c1e1bbc9b943f38032007402140ff8b0a16d496780ff09064eea068c89f01a21a546ba40d19076034441283f3113e0064210888b15fa36ea41dc3f3113e161444d869515222272068c3f3113e161441480d1003e0c8c41d801b0d2a227644485491b6120ee44f83f301a2161441481f90632007c88884211802222c16c889d10761bea44ed06b01fd03462c2882907e6227c44e80d1181a32ec34a8a431112190c9cd4cbb8b0a227c1f9889d1052034460680c90042444400c8db908421a3444582d9107620f437c85a923e920ee2c2823d0b6a16cc833883a981b306c00c8695197522761f9858511361a5404a84f3152236c244dd11107e6227c97e841f06fe222c61192f2900f107c1bf8d8480bb227c02e43f3913e1a5c6d743c384760e0c8e040478092011c0498aa50e621ba43f6423f877e08fc34b8a90847f0efc921823f0e9a226c93b83f30f9e43c211fd2430e8e0efc1e18695248608fc4038019085630343708d24847f1bb4191801b24b61f9411f4807877e0f0c34a92430dc22a9476692cc878722741df9243149a201c3a383c2900f490c1df8a4d003e16340b6896f0032183c3f184f709d23b644034a4d885639321e1d243149a1bb41df801b0fc63d34962889103ea35641e14a4d877e490c3708aa513724abc726801c93731f8c257872a913b0efc9218fdf113a1a346008d1b201e10ac92d8be1003a468a1dfd2430dc20efa35dca4d0efd0efe4dc9243077e1d3445a86bb1d62209c41f8f4b088a3c3c8af4e63812e02441928c509b17362c00d46bba4860efc3a688b513724cfc350933f238e006c99443bf93720efc0b581c50d764c6c95d8eb08f23211c73188768d7726e41df81c502d6025c921879118a2209c35d4791812e02643f683230ea608fa35dd2430e8e26e41df9243012e07140b58c5122b20c9404c932708f63cec03f43bfa48626e41df86bb0e8e4cfc35046bba4861d1c34592af259a4c3c345879126510efe92187471372490c99f9289255e34941df882724690efe921922f248626e499f92af251234946069273259a0124350847b116e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fac60b847b0c4e2a146fe84870aae2e3c39b871b177e205488a8f188aaf32849238fbf12821cd419786fd1af111ee5c98b990e6e491a00bc31d083e005c89f43a7944e2ea213dc0c5254204740688a571572261c20f8d751d7a1f8c4f7827b254a2df45a983a716820dcc5f38e96874f149c46c836b162e21b4596427ba54204740688d751d7a1f8c4f78f89130e2ae4920881104f6107c0628c0084f715cc0cf862714ae177c6e58a3d146e290474d890f19d60e9c4ee88fb1bfa1ea4418882d0e7a11ec5908b1f065629944c98b2b1d362fec9a8907b0dba09ec45f855712464fba23dc41f19ce08ec5d9882723ae40e423d8a1e93df27bc63d4811803a2042601c8e90db63f724c3cab901a20314950811d0bbe2e0420f8d751d7a1f8c5f0819f13de3e245ab8987168a30061b98be78fca3b84604498797262b2c5478aff130e0db41b58b1b10da2cc24c3c30b0ae620c488d8a270db61b746398cfd12e2261c4c9862504f603742cd833907aa3bda4f7c41f063a05ac4f78c5104823b8a13dc8bf118a370448e827b07aa2ef60ac83b6930f20c45138c73132628bc4ee9083130e382255cd2a1018a2d9c5b080d12502295e3e78ebe8dfb1bf452b8e4a954b035c9544a57842e497a4f7c16b085a0f2a4bcc21d0e0125be0fb86fa9243209418f8321177d23fe159829a871b08741c6834c8ce3129433847e5862a1f92436cbb3047620ec8e58c2c907708ec7f747e5822a3b323d4c041007a295a34ec6e123d119c63388ac48d2b010401e8d62823b047406880c51d92490a33ac6e11ac90d5e0688e84823b034406292a10d2a047400a83572732494208ec0d127320344807811c83970014596411d818a03449508695023a06cc3d487e50ae60afc04b809b276e1e9c5f38afd05b21a5c33a8b7d16a62e3c0e586d5105a20c4532873b06ce2d046378b2c8ceb3e245d48a2718e632843c98b7b241e2d4446f83f30a261e7c33a469797262e6457f8a8f15962e0439b8ba9145a1a745088c170ce21e1c34b47e5a01e470a3d4cb672732403c7ae411d823a03449cc411d90764a841ab8695023a470c39b873b17324a945c78b2d0fca289c41883671a19073e5bc873716f9047606292a10d2a0d5c215883b057e20b45138c731942470c5f581cf25822e4c5c7811d102a218c1f9879d0f3e30dc33ac6750ce22a0a08ec357018a20b45138c7315e615cc51283f1059e33345168c171422034421582bf18d24edc3d387870d2e04720e7c82d144e32848e18c73199a15cc1cd81cf15ee2e649528fbf128237f461b832f0f3244820e7c573105a28941f88a2d182e1b5463487a90f0e15cc4168a2507e20b3c5138c73199a28b460b8a1115d21a5c0e785c090774a840688357018a2d9c9cc8f5c8d4f1bec10d80748397025c04d80c5144a4efc9db842f062a2bf435383650b1a072a353c31506ba4e9c1b246978cea20e45dc898f27da388435382a9207d1a5676480d18d2e1a54068801b10760064024886d018a490c442c7470dc24b32436c6970d2a034400d883b003223dc06289651b364a845f08c7b1e3a387420f902524f2149a408c019003648622fbc03d1d29120e5a98ba9169d0fce3138573144e28945178ceb18e60fc44ee8ec71bfa2b1483b82cf0d561abc294848281a3034437180d106ae1f8434b869525a24b748d38905012505fe0d18e9481a303140689243113e4272068c0c507e605fc00a80d11b2e49420bfcd9707e6031421082bf0cce17dc950811d15ee2b0c5be8b8f0c022e645c388490daa05fc39d8b2d0fca26ec4ec8a2720ee2b1435786ab106212940d1812510722b544d580630ab51f962b98c7319423efc6fe894101ae0f4c1979201174905fe2b9882d144e28b45128a2f19d631cc60b83f113ba3b1c6fe8c6920ee120c357411d8fca2afc5bd8b8525822ea45138a25145e31cc1f889dd1bfa41dc56286af023a12940d1817e8fcb1a7439b91ce8d3b20b45168a25182e0fc483b81cf0d3a1b548e7469d821215cc66487932469073e0848793039e2e2a068c89908420fac068886c8bef03145b08b6325423cc21f9d09f177a49442fb87e50cce1a74416873507e51a763f28a2507e22b1425086e11dd917de062909f177a492a241c1a3023a2b521f9c6e11bb9073e05d82231c8103465f785f71841031606280d10d1a228494740fd8dd2049a068c0d127020312068c49d01a2437407e80c50eb63aba0b4c2b71019034624e858501fa03443048607018a1d6c8bc81690fae1f546dd86f90dce1b94135934c82d303440b48c0081fb127407e416981a2301a07ec3f3039e0344062875b0b0a03f432390dd0c86085437c87010dca0adc90f81690faa27ba0b4c1691be50fce06880c51c9a073217bc29b11f1073e06280d1273103f60e680d1893a0344062875b01fa23fc8bc40fd81a203143ad86950d2e00643eb80fd21ba0bdc451880a81fb03143ad87d70042007c2c280fd1a024b3c27e870100e615a48c6822081fb00840628ea709fa15a496140d1893a034434b8695018a03f40e7883b003601241f9875b099a15a4757807481a3127434b86950cce03140688585039e366c41d88f70036409402483f30eb6133c26685d10aa615a484784fd1b4e28bc4ee86ab0c2218347c2818b1a01073e062875b239a2eaa0b7c38100a2) (ReplayFast.packedGroup 6 0x221600e801b0032010c046837b04e1011e02388f7110a3c7a5e3cd7f0cfa407a442c0470baa23da023c047110a0b1a023c047049a02343819039100d011e00d8019003a104401291b5008e0b1c3d68019003600742088047178e0b1a023c753008d2f1e8da86a50d361c0c6d2801d003600644238851109e214c51189e704d627a492185850c8a2f1c8bd4da58e0619cc43b8a4b1d3609340468c47204a1a94208801b003a006402480430ebe258c76e908f0b9e28ac921895b1fb1221600e801b003201244424d9b883e0d8a6cbc8b30b96404a608c5671821324e41889f3905a1cd41b3801d00360064021808d1b2e0b1c5d4873b06ae324c4f94d9786ce007400d8019008609340468d9713e647e4012907d2301365e00e80191ff238748124d8198ba4f9a6b9c57d0db627126b6cb690c4e2e826b2c05309a5303640f836d06710ad60cd86ef0a4211d415a8074943b15047414a03a63228722f7c01516e24e045b740e795ce0054581400d994231cc42585751f5e165c15781830a26370446780671206263c501800d01ce0cbc2f78fb113890036006848a8bdf31cc2cb851317f6303445f45319096003405a85ef075a14c427147718ee217a26adcf971741350e2a38ab89a2f15cc5ae4cd3a1f20054641c573190532ee9398d8098c71d346314c6f846e43ca626c84f10a22dba61fc3232571309e96c80749843087c03a485d8c322172281c50316ea2e043098b66981b0c343d186dd13892fae3aa883e979712845e543c38dd21d541e14ab983861a6a4cbc839132e15cc83b85bf1d2a003425349efa7ee4fc24c9cb6921f2166a496c6e11a422ecc20e8c268a3b12ac782448d904a209c24243019132108c22c423396ce2dd43098d4a8263123400e84a91571048628e83010466048409883931e42324418a8437069d1476098839301ee0774790430182621d8c20e90d5000908ce09893470ec60e4c11985d102620874582894b245610d4805423382620e4c0288d7313262fac119869d0ec624b42678edd0a3a0c0403a423382620bd40288393028e03b45f581d7046627bc0244c018936134a5f5c13100a20e4c0a3812181da1d8c0904233841e08cc00d469b8d36005435049ef929600724c9c39301ee13460ee8f5882631d8c0984359802a0b9a099c57313de1662098c11502660e4c028813109a20d6412684a90226264a1acc39300a23002098c1330726014407680f702622fac9778359099e12a41268c0185f23cb25f5c02313250d66977848d22fe01d417f835897cf4e7c03a4be384720be41384bc5895a2ae62ae84cc943f2dc454a8b7c9433184c3348964826704cc95449ef8a06184c5ba435984e20d6422a408f8136025c17c8271011e1152268c39300a23d6426884cf03ba14748bf91e700e9264e022820f046a09ba4c3c36d061e45124b2ca27144a28bc63983f113ba38247e586ab090e4f8249dc38b1f3524862ba8b7686b70fec1ad46978ed60012346d02b234d0d5e00e9150802b005434686f684f71e643cd88e884d7007400c801b143104868db800481a3075c9c44015802a034497e411d8eaa37fa062c0191b7236c400c826b09f902be0b58db8815b1b847c54037890e167a00bc8a30fd500560628017024200dc00a8f61002e048406880c5006e005408e80ac806f048400b8357015e00dc13d8823274909ee27b87df018a2f146d28eda815f03141ab8121002e047406880ad083e3a0444887a70d2e06cc371893b015e09ec31389871326248431385731006289c4168ba9174a4b7c46c8a3d162e3a6c5f1896493273a5c805902506ce149a4c3cf1d0906289c63993b901ae25945858dad166a3f6c1b98ee092cb0df408a81d71e42361213dc8f7039e20b45138ca112424d249a98b3b0c222184769846f23ae3b7c58840af8ae62d5c5f08b990e6e2ea45138a2d18e633f460b827b124202ba13dc6d920761c6c38c8b310446128413d93a2815f2d1418589650c223b4c8eb8edf16364b8c1b680af1c7525965a28737182e1e1c5658a8f1c422fec2898fce927715cc3718b7917164bb45a782c7170e21344018a27106220b41b3873d165243046ad8b3d10c6236451e8b131d3604540eb859901ae3c8234bca7315c62d745b38b4912ca2d7c5d18b63105a289c5168ca119fa25c460b88df13ee1e1c34b8b3712433f6c1b987e51dc11a5e48c819f109a2abc53985df06160f6473d86111da6475c76f8b0d06da135c61d88bf0aaf05640f483b685c31e7c49d90ba815b47b43ec86e9015909ee7698c3f14a9048600b811d01a204842148037086631ea090c017023a0344214831d006e3d249058c7b17de13c40b5860a802f005c950812124a1005e950811d01a209ec20f8d751122228c3f58549002e470c2ab8831105a2ea41b3873b12422cb41af90fb05c2287a2abc0c501a235d445192ab1f12492c2b98a27145a28946398ca1182e155c34b8b7b258249ac6e58dfd07a61bf61b9831522b51a5e7c486d50f264a949df83731379155e06280d11aea228c925811d083e22443f587a717262e6423d86970e6e248411191ff1b122cc200bc27b01a235d4451841f11223b04950921b002e04743f580c5249646dc8e18557105a2ea439d8bbf046a2cb22abc0d12436047444887eb236e15cc11187a7018a289c5168c731942)) (q (ReplayFast.packedGroup 6 0x3dc1bb834e81e303c40484e8f87f621aa348c6911d1d3b262ec8a589d5f22344458ea79d823a8e2a7869a9d3f30841a64e99862e0c6c7a0847501213a5e22c845f05ae0c1a0a1cc310a42050a747c69300310c9619280909d070e048e44e7f86da3bcc5cf4e199012202c2b29093238e1e323e6c023003e3fa470c47cb8f961f3400c4e519d3201fa726c8ab20311fb600f8df5212a15343f64e4b904639063c585490f1d38761bd8cd49c3710947724e0187061dac5404dff935a16626f9ce7f079537463d68f9c81e703cc0484dbd8cf241aa6ddd23325a536e6089835e83c706440f14d0f9a1e48ea63fc58b18fd36c614b935e9b5f1f0c20488789b4b1b5c8144d778b12161c04888231ad3127482e4d619fce466a697c6fb0df2087c24f807499f72c743d58b1499b70fec6244cc5a35e1e2481884eb0031324e99f92cc8b3b34bc2ce4c7b8fb61f7400c4c65882e0062613c0750cba0bfc9a2458d8b1a162c0484be19f4e21da528c7ab172d024e8d891a4812302440494095870e3e6c8bf8c268127025404980189457145c3c44a2382be183250dcd5f0031281e8af841708b527a60f085d705e91e8611d87510f4118de2c8885b170635b49108e9b0c6d279e5b2861d16e5274e3e987d1003126be2b686cc931b44347008bb8930722c46428458927f12b47c547a18dd21e8247bcb9d0f222e7a464c45908ba23cc8b3488585620c1a408c07f034a1a6a361c5c91a311ae663b8c651afd1a0e86e937c85a321dc168887a8b270e4c66d457d8ec22a2221ec76317550d263af8d1f093a441c85c84d30d8608942db8823069110c63718eaa877f14844c642c795a62b5c7938afa84d710c400c424d90fa21ec42887ad16e1036675186f8818b19141df40499f423b7200ecc57130a331200dc9c318ae331200cc01b003a00640128a23008646d401c82c70dc222146b4889910ce21a464283fd0a4201b2012c039058e007402191b50032006c024808d10220092046c043236a006c00e8019009200e416387cf0159010e2be8047110a4cbc00e801b003227a4021840700623d7c8124043803a006400d8047214e010c5f08c93144a315c4238039058e012443c887b0f4e199c33e89e714a200e4163801d0036208c37480c480870364135801900720b1c35c808d110a4cbc02390a7003a006c6b490251ff2289462b8873008609340f788f7000e27a41f58d2310de21a401286110e7a396c4f38d770c8a192c203843d088628ac08288790282205c6d1908e81b30234442932f008e429c00c801d003635a48128ff9144a315c4278877146a19cc47b408d8032007400d8039058e012404687a70e62036413587ab0e8a0d5a06cc7a700720b1c00c808d003600740248732811349842cb4039803a006400d80390afa27a201cc047214e2214997873b0032007400d8039144635a4812836b1066289462b80d9236a4ecc47b81ef04d600c406c8e27236900e606c91b5110a4cbc02390a70e76007400d8019105a0224515857d1c3a00e22bec24d011a15f201cc847008e429c5138ca1204a37e4442932f06d6289462b897119fa007400d801913a600e44f4939300621a0c46489ae85cf2074186830f118a2b6447a87c30e35022600e8019003602242c88047214e2214997873b01b246d44168a2712e233f4650884713a6260c126808d1c3a40941b582e7103a15f44f49393276600c43418cd11e2a39ec0f881790b2515f62098e4085cf27147e4830913d2104c1b240899036011c8538885265e1cec06c91b5105a289462b8a2d182e211c00e801b0032274c4c1814b0afe15f404486870b724bc2044c70301b2011c00c801b003a15ec4f382e7214e46d4442932f0e7620b45128c57108e28b460b8a0704d601240218e5d06ae4ccc49f88f70112318499889e88113007400d80190086012438180d9008e15ec4f382e7214e46d44238e5d06ae274c442932f0e7620b45128c57029621ec49f840710ee1f0c01c824d011226042068c91000d24fe2e4893e940f03648da8885265e011c853873b1e1a16e452e49f390aa286a0a1c6e31c35036600d801d003203645118047214e2214997873b028628ac4168a2718e600547ec824d003a006c04680191ad228d46cd902511ee0df44ad908e8287050c5f080d998f600547ec857b01b120de0a7828481b300547ec8a070c46188400e8019003627a402390a71926289c67e884b110a4cbc39d89d3130600e4126808d13e633246cd902527260df441b8f15187607c484789c511d2082406c93b0940f007400c801b13d2011c8538c93144e32841268e7b199240920a1c01d0032006c0a1824d1132107c84d49f386ce366a4d7c047214e4a746494885808e429c4d7888513e526be02390a7106222165128c57110a23dc4d791b5003a006c00c8a070826101c6b089e8945341fc56a86ae935f09340469038910b09340468885207246d2408c08d135e2042502c3050ed228a2442c01b003a00644428a35144526a618288b919f5221602390a71926289462b8847110a36944d4814b058d22163b1801b003a00641358885060a28124d4cda5058e1d8c02390a7192628b450888730d4a007400d801913a6260c44282e9060a0bfc01287ef0e6e1eb43ce87ff1e9e156403a879f135205d45ec4da58036007400c80491765) (ReplayFast.packedGroup 6 0x2dc45cc8b7d0c2e2bdc5618a8718e600340994db987f211526dac1c5255d31165bc90a117051d9e3b388b51e112f6e2ea8c44819b1bac3768090818b033400a923324ba03149ae40cd989a1fac5ed80cc9b0f10b400c4bdb91261d1c3708eaa8fd73dfc5ed8b92819b31343f684b9112603321fad14710cd033618e84291fee222c2a78ec10fd6426c16f88f907a20fd40668170989b31345ca885516ed308e3c98b6e91bb270c46e4bdb90aa2dd255ecabd16f52efe3ef87e100312af655e8b6095a319b47864abd962a2dbc4ad8b3e95532c4c5b68b79203a2cf2548c35f06ba308c00f82448d831b046c34a418032045420e8d84943b070c8c2498380e601bc32e9356924315ec5bb48a78132025c3f840d581aa024241ec88b038a222208bcb5906162d1a022c11700891fb68b98b5110b22dba35ec92116d112e64538759097220fc2228868877f0efc43344b98eb2229c409883d10ce21a49d5819b00ea12e415d8dc88d73227c73846a184d622322b1c09717b514663ad8f0082ff0c5420f835d02fe1a4444791a90faa2bf412281db03ea117491d9133100a1934366417fa7323c5435e92c2818f29e4782405f80be2c7c1b68367018e05fc59285191642001c20f8b270aa22cc47428ffd1ded15462bd866910b2185c7cf8e7b147a28dc48789851fa22a5228cc17f164a017c5938367063a104c334857b0a32323c59886170aa226ec78e4551909632844e188630bd60f4c0a683cc8a33017c593841306ce2c7c1b68b07063a05fc59280c71b7214649848edf230e0d7400c89d30212090454a9279138212bc5178de915a114661b38b1f06da2c1c18e84131b7205fc5928b290ac6146414b81fd0aa11466209817f018e017c58f836d160e0d9c28c92788ac70b6c14a855186c644fc5958109166621543db8bc68a332ca4592824506c644fc084811516661a6400c88510ac612a45e387a70f6e154427a8b2a82ff017c58f836d160e0d9c00a800716420c742098db900be00540038b2108260d9c18e80c70d7205fc57c83c902d6291c55486a126121464181828b0032274c93c8abd152208f450e880c8d4320ac1ac831d0e0212441ae8f1901211466984835d04820a6a0bfc6b900be2c9c00a8b33163e001c590836d018e20ac1e9915f07d62cc428c817e889b203422688088a331a8428c84ed0122136c37383590df11a862c280150c0e01fc3508541093e148a0bfc8470ce62b5c5518b232082189c4318a3d146e05fc52046b980be2c9c00a8b33163e001c590836d0ce6031c56b8aa30c221ae459888470fda0f4c8af88630c8628f451b8a41164641040bfce9b121e315c60589dd17f641dc168817f0d5d1fb602f8b1f002a001c590831d0826031c35c8b3116662c9c55183c9148e1fb42908643164636d483847ed80be00540038b2108260c741e48a4715f2059406386b90c222c9c59983670ce6199403a934f06060a2c595845524f2072435789d718ae4f9c59486e117591ae645791f6818f017c5938b1f06da2c1c1b386b9018e00540038b21063a260c59883eb146605ac0b687ed1e922fbc55447ed802a2ccc3398b2d165645044278a4b1cba33ac594882d261240b439a80190fda2efa554cf0b263249e24c1c05f164e0d9c58f836d160e031c00a8b330d72001c590831d0ce62cb44238e5d16524c2476f918706ba00640898241205a2efa063cb25163e1ae45938669018e209418e8321063e2aa4590800713062cc47968ceb105a12445fa49838d722264742888b0a9e1a6c0eb8982818f2c9c5928669163e1ae479389db1e5a2cc4799800716420fac0634f3391323a1476f8f319d46222a063cb250cd228cc60f81c921661abc06980c70c22184c8878b229e5b28f44ed861710961abc4318e7b03920f4c60f8b209e4f243c78ecff1152914de33e8e5c80bf2c7c1b3836d0a6e22c459888b9165a2294599804d16421ae4583831d03c2307c1f3915f07d23b7c8c3835d02263c740b891ab1e4e0c7402f92c89e4f458c2af868b1e3f175c3644f1d87a207f416d824518a233163748cc4983f0c7422a8c1f05620f2260fc31d23120d7229bcb0703c22c7c29b86b91307117422c86b9057231b48c4898311162cca4c1c6b9009a307c59046b9883e104c599804d164114de58381e11e2a384429b85cd1fce0c0c22e841d0032159498f86ce8a6f2c1c0f08e111b0e2cc43088f151646260c00c85651e3a042435c807300de0c0c331845f08ba00541e9840716663c7c29b46b99b0e2cc48b18b250d7211641e9819b1f5e101451e890f1afe41dc59986670faa301a35cc407083e1ae45994d879b0e3b9a78ecb0703c238443088b1f16623c7422c845f080e107c209830316662c848b18e7b164a28dc62b8c769e3b2cc458381e11e2a260c00c85651c2218441e98f1d080e107c21a8b3324aa3c7e3d390de9e3b066c58381e11e3a11724c1cb071c22078420e81151306116422e819b1e3b0ae478e4e118bae384278ed187080938460f090989b0f0ff4708498383c210746c389829e2b0bf48fd4f058d2235d277bc5350f9e1f5455c8d849d1f3b9c74746d183c2175c3684e9986323a62779cfb30ce600545a3425d84ba1bea776d0b70bd5036608984b501b20242772c7a720093b86433902110d13b66373822086370c6418d80909d9b))) (q (q (ReplayFast.packedGroup 6 0x12742b78bab0e0201cc76c50138dca02426c2c3830af9315654a81091b091d663ac8c549d5b3ab45a5500f8ebe3f4a805c585263203d46934ffd83c20df422e4fad8eb620223f6cfad0fd93fc65ab805b002a2ad2794c6452479156e2458f290ab514c62ba884b0bd617a42988157010a138a65ac3051146107c6648fe9196a06dc8d04fe9883e4ab27eed14b042e040a7e8c63101c303847194fbb8c5e144c16a4fb78cf200d43574db38cf236ca7d9c74b1f6324b4673400d98e6003479e4fad802a4972046c41b083a34b40464f978d2222327c4c6eb0dda4bba7c2d0c91f393d96449888a8e471c8c1208f4d820620a27a3d2b527d514b6423852c8aa3211c2a841338b2204ca6ddc8731b753c7e3399138940700545014f1b802a4dd2341c5850d053b364158030837b06fc0de4eb5802a4c326d7c8531b5d03f63ec80fc9cc7059c73143198b1a49fa102c3190409386e18a8ecc878f0f1c160493d863a386a2c4c58721c50c8649e80f48207161c19040f5863e040a048c0f5012105860b0809082b7056c048416782ce0242075c0eb012103be077809081db03b4048416d82da0242064c0c90121034e069809086431624048410386420242067c0cf012102c60588090804300840814105804204120b8c02102e1007e00f81708233007c08c4e95961a2c3c7d78b1a9cd327cc39d8a3884db08443b1826c9ca32ed4417873b1659379604d80970d36403a6e4c8a51b7b306c78241d183a224ac4c74d6f92c62c5a66cc0d71e79319e3af8bd6808f227c60d8889111a1f7c2118046840b085c1024bf3a40a2d7a5f1c45f1f2e1162564cd6d170525965d08b9926f2319c5d44905920a28ec048494b8c4e36aa2a8cba91cba289c51286771942315c4e88dbc8a77369c5894529a2c639420b1c1630121131e9ea80f1069d016e02d8cb916ad13062c284f9092e1a0a25ac57317e620c21d5c19508b50d5e98d91b318550c962b98c0a860316b485690dc85ab15cc734883085830c8c19242b18bae15445be420183c23c7a0dac0190fb6049a066c0cd16820fec4378309019a2d041fd834d19b606d410f8ee8836b2d8c18480cd168235bc30880d707f62e5c40f8b7d1d9638cc4d68c7318ae26144ec81b5180a2e6a0dac0cd16820c246b783fb069a06d45a981990c222e5c40f881918c241fc10f821d17de01d45968b710a020dbc336853b05a208020dac0d7188222c444c8b7d1736104c308881f061220646478bc3056605345f78ee916e22d8c3368fac819b2e5c40f830910322bdc561830b061e2d4c1f584131466323c0a68cb7116222645be8b9b019a184416082b1050e11540e481b51b52006408d8525244a1abc4ed89d7121e315c2e082d11f0a21ea160c611103e20645f78ee916e22d8c33683ad138e3a6c67590c6819b0c2c066425986ba0b5478242558d4a19a47b2922484032bdc5618ad525fd03368748b52809717445b180cd144a0fc412a8109145e277462b8a271386154492286a506fa012c0908b4104b22e6c9128201158a40dc11d8b8705822d4c1f58a331e463c840e48f1a85833f244298cd884b30df4084924516c6046c00a8e8516e23354333861316a63ad47e886ae84ab1a948298a1f002a2e6a100c407082634744298b5281ef20941b0820114d9012e025837d019a28bc4ee8a2507e2289c63985510ba22d8c07b8301104a1b84373811381b229b207bc5d116c6258c352874906b2131c5b88a1f0cd2184c0848dfd0d5e035c564404b86fa033451283f1144e31cc2a885d116c61a940ee80f706ae012c5b88a1f098e184c08483ab1bf903de07b9258809705d40898b2d019a28bc4ee8a2507e228b465e8a2718e615442e88b6312c62e5c352811b15ee2b0c5438b4106ae0dac5b88a1f0cd2184c81189651f9638245fd86af0a1a012c29489951cc2068c12c825505823a52089cb2d019a289c63985510ba22d8c4b18b970e6a1cec5c386e102260c041ab8b710cd2184c4b284c10df10d5e00a938302ca28ca180d3870df201cc2438e090c2248f2089c31507f639b47669386819b15444b18b97105a20c439a8367019a048418a83fb165a3b341a6873b170e1b8410f9386819b2d044b18b971ff22cb402886a50ba215441809225173620c41b38b63105a1cd4922894b021204540899053137631cc06684b506560c2c2cc8b530c2243a2066c23b17c603347a68356896b1cd45c38ae1096a2e3c67082110df21244048494b97361cd466a894b16a60c2c6e48b8715c22e3c3718ce10dbe4f2c9b6878a9b9308ec49683628603258c5cb883106ce226420f8e8511163ccc2a7831506421a6c55c8b4103ae3fe41808b2d07fe041479045518ba22d8c4b18b970d4a046c5cc8de5002a2dc46e486691376289c83b883102120d9c6648cd50aa22d026f2c6a50ba218047a38b99248a2d8c4b18b9702362bdc5618b9b244a22ec1f9882d10620d9c7c489ad146e275c2cc88630d5e035c19883d303922d046f2835508b204847cbc2d7232d3e2662b83f118163b5443d82d1158a414c0d7870b132d0fce51283f318ae0b420c3c2af1f7506060c081870d5d3e160d78e949e8f2e644258f471ecb00545b84f5f81f64a627a7cfb714953cb695e90dc8aa315445a94f27949221ea4e5c5d313953c7620c84589def0e147494dc996c6) (ReplayFast.packedGroup 6 0x292c4878e9b1c123334844899517f632fc640435b9eda0d6c032900f000d41f63718ce127961be4849849b0922026c36f8d7e9d5303c483e4a6988221d7c4218a69115610c2534c75f0822210c37186fb040e1be4248849b14d2319c5998ba115923aa45a38a4712c62c741b48bb700ca08fc6bf4ea98822210c371875f0df2124437d831b042e3aa4872c58d10513aa653484111086319c5b486e30ebe1be4248849b0df6087c03a821701e22e8444e8ac9090e1af42cb8e9b147a3aa286fc93d18c943461208102a18f0b04414489d913a32e2860c0fb06694286078914e9fab035c83e4ee59cf62d1a754d0a110c539360ed8a069bbb22dc0034d7f8f161e3c2a484fa9a8b187433e879094b30f24526c427084a006249dc09b012e1a8a44ec23f1f7915be45b8f70872b258c1ca438f871e2f721cacd1f07160e54029856e821b04340858bba908749bc7268ba08e9b262424547238136025c34d8a4c8b4f0dfc3af812715022a24566438587162a22093c385024e39345cc4127870a049c95f87a710860dfc2d38cb1070a35bc43981272156038c11f8cd5216e042479e89ad07e235fa093d2bf0f4e1d7c3708ddd27aa0c5464d85a7196221cc7dc8fa90e461d348a7843919220114093474d81ae4bbc64884071d511c8e95f87a7095640122d3d2bf0ebe169c18a893b0e99169e1c28d6f10e61d7c95f85a71f522e3c57b8a87158642ac39189db147a292c3df8db318c2185c5a98b71063a3512391c3850ebe4afc43985a7244a0dfc3d3890f0e4612842e2810919aa210e41d829e8e473b9495f4385a57e210c52c83850e45210e2ed87238f561c8c5348b7a8e471eac72686a510861c8c4ed89d91d3632847ea889ca17733540918af89fab316495f489d97264b0455e823f1b951c8e3d58e4d0d4a1c8c96090b88e47210c44e80530d4a1c8c95f489d913a4afa421c75f0716210c35287ab1c9a2e4c06285cf19624b042b990b913b6276474d89bd1faa483a85cc7f720b142de5b887ab16dd42ce7c18b8ca15b2a441af809b1571084e1b983150b0a0d3c96784f909e2084c04850a7a6f22e2a850c3d320f942763e3878a981f303c16e86090c1a151c00c4c0f82d6303a847c7a71075363e41385ae94eb1d5c6c742b9883e0df40f08ffd08b20ae41838c6d14e90d464528f96866b0d4410f83350b660d3c24b831a86a3423c1a8509581d2002c9f2456f893a1d7c2e784d3099e14fc2b7507d862a453a5d6c6e517590d0e1a184019dd2100483e43439fba427484a901306861bfa809c6e7202542767ee85b5212b127c988507d9dd2087c83e8353211f20945d6831aa0fb3ba410f85ad0dfe4be4809506b8c2e4342036c07300d9361e3488d86a0cf2dc46b7895b168141766118b709c97392c3f7503f8c4623a2816c5d5260140ae3c98b708f631ec49f4442b911622242158690a053222453a8690a04b2c3c0718b5a9f2f45847cb4d879b0e2232810cfc10b65407e2bd867f021a170280ec54d0fe1051e0778146830319a430b8a27144a28bc65083f113ba218c15789c30af617040c086af26a227142f581a3017a37041d191d4a00f22e40634ff39fce42a27a1c6231e850ef62b283bc9fdb22846ea8691111120160ed88b9100a15ac5034fb58d263ed27e9c2d700313f364188c5d1f390ef645183bc9da7202c69687f0801b18740064d5f9172274c6af8ed29f6b108c8d44ed393a63f340124ec3860a2032743c6871d0d38be45a8ff29c4b106c20e80189b3f0c548034d3b917245fc22c845703be0c0c03a4d378d22223a69ac7cf0a6934be45187cf1ce100de01b86f89a0334040dd801e9a0306240dd817099ff22946cf4ce39c4a4b0c34847c19a761f047614ca397a60d72649c03503a5311e3a58358939720b46518df88b4b078445c859280cb01944558c4680cb01943a985a513951a0e40189d88b4b3fc45ab89631616019437087530b4a2d243418adf1556324c5a69237100619cc86489bb13b234741688e4520fe252264ec7531a6d324e45b8c47a01201924e5c05d16b1169603285a5113b0e5453045a5882201943a385a71396169402987238e8e173c24e84cf09a612b42b745a78b9632722d2c0650b4a22742d38722913b0de42d28315069e204624f917e8b4b0de403288110ba63fb407d8d350b6e16942d9481180ca22744088c4702061c8c2da4c4786f20c541208c46902301941bc83150b560d3c0cd8810913b01941bc8d3519fe324c2d285b30e470c5444e88290dd602422d2c3150b4a1c8c771834e992734d41bc83150b5e040c3918c4786ba311c0e0c1c102311a0e6718b490b761a0a408c7470e9b1b84697468399c62d244088b5300ca2d3425c8b570c2e2d2c63186110d061b8403246838b0a22743a6882901ea324c037868308ea2fda649c5851c5e11d468085af0ba64392341c58500fe1a0c3038473192520464088b5711563ed2408cce316922d3430b8b4b0b0a1844032879316a21ba44828ed309f22042756c1f50441272e4e5806499c7164467186a50c263ab494243c386420f0a76cced3063620a2671c0650e8e4f1c5a64bf98d0a338a032c6a91692490c5a5875f00ca18743098b571fa62d32410cdad17f23742032ca6906fe1aa45a4896316162d34410875f24862d2c5a78a8916b23e940328dd08adf)) (q (ReplayFast.packedGroup 6 0x60c5998a9d22c606cc5138ca10f2635bc5ca831d224a0a3c7b090310bfa4d8400c423d802a18fc5f7892125f2163411e85ad0dc230243a58eb124e108f64908bef25f218fc00a823d0886087c10d82b305762094372927102da0f3a2d6c01506b2174c5344301843e0c0438045ab81b2184400a91630c7a22e4181880b102634b43628831144e32846b7880526aa0062221c9210df106ce3709163043e382a01bcb9f1062289c6398036822740c400c4107a1ba1be41f386fb092e0854159816d05820f3a06cc113002a2d1c1a080d9020b1d2c7d840d98366044c06c81990b560d9c08390f71e4604144438a9b1c4906ce06c8199002a044c5a3834106ce20ec08390f7020a38940898015168e0d0441d810706ce03640cc90f7020a16ac22181b2820f00540898b470682174c06c90dd0b5a3b5a082c107020a3f0c07a835e8b57161487b858c888700540898b470682174c34585411d8600540898b470682174c2d584428ba71d841ac45ab802a192432192430305110e06c8199002a044c5a3834100ea086c11e8665030616ac77c423d92421c020d9c0d90132104c927801502262d1c1a0883b0332183c0d9851b09ee14f403a82ff043620344218b9f06da3daa06cc01502262d1c1a0861101b2382c10d8bef22c643745d0838f173e311c11e86f8871f0054705821b04222fdc11f84871ade28f474d922081b300540898b4706820d9c37086e301b22e7c5ee92431086174c73f8b1c81b31b9c37286e1104a208c00a8113168e0d9c415836d06b22c7406c80d506be0d840b1838f0e02248411e438f802a044c5a3834106ce086c12d825f17de458c03a81410306110c9d5434194d22ccc1b58b9e82270d9c00a838f22d6300c10f821d17de458c5348b3303062e7c1b78be30c6e356c58e83410a421be43708112871f0d9c00a8e21173e29a43b0883f071e1afc2d5869d112d38860cc80151056388410b821f043a2fbc03a9163166614840c1836f17c62c7485086f89c430d9c710834d104a382a710c82b1c161b841ac91f30e01356e8bf8636980747ac705463786ce3b4219ac5ad0b520cd211ec367002a0db41b58b1d166608f424e8b68847b08f4415863727ee458a31bc5910a42121c00a8ba103061994182819b032a1154209863716b124862438611002a18fc3228b6912421b845c68897173e388439b8f731735248611e8bef002a19145b484870c223b3c7368a6916662d1c5cf836b05a90c662c6831920a218323fbc015246608fc35281830fee2e846b68b9507362a4c2ef80e718e632844318799124244825f1c74506b1248600a8c3716d11fde00a8ba1047e2e7c5b48921144e45143fb4921905a3fe46d3873516662c742098305079205bc58293f704220a6a3fbc015174235b45b48c731942218c3fb8883865e3b2a3fbc01516d22e845ca8d6d0f362a4c2ef80e718e62fec5678cd318e6165c4e2851318051d467a584328cd71d441ac45558aaa19ac355466f90ba042c7a341c9862a48e20c1cba1173e2e6c937818318b22e3483786e31756440c62c8b8d1f7a356c5bb8ba1173e2e0c5498fa512423b1c5d489c70bd6276c3cf87930f3a28941f881810dae1b648738fe083072e8493786e317361e7c3ce8b9f17062c0c5498acf16d22b243fb89db147a07244418a27145a31cc60b8be31df61d248818b8d16ee1af47818f3d0cde165c0c188e917b2262c3d8914a9df71b8c9e84be38dc61cd49e84883905a2ea439a873d171a2ccc00287fda09635ba3fbcceb227107265c18b9b173e2da4564914718e62e843cf879d16062a4c35586af0ffa1fdc0e4882d145a305c77d8b4717c62c7444188e9131648848a5c48727da397c23484630e322e325f1cca118e62e8493786e3117604841c49221090e1be437f910317c60f4c7814efb97063bec5b4514793b2289c8a586aa9df72a4c5818efb228e44e45128a2f07e227749bf4efb9b4e038c1b68a271c6631cc8a28efa882b105497584f1269d452e3fe882ca28f45145139138a28b31cc6508df9102e495a89cc82d17521cd439e8b8d16663ec61908fb0a2071d241ac50a18dca03b27eecfdd0802440a5d8c82506122ec280cc8cf11d2247c462846503593f863558555002217a2781cfbd1ab6218c5d04a238b1a066c0cb8a2309f20352772d30926060d7a73bcb251672054c5a54ddd81de16ca6b7cee516b12af601186f11afd29c615d819700e92356108821b00ea058c4fa435b9f7a08fc02d412794d21d7c75480c5024e0e2c9ea835b190623547dc8fa525a6292c48783151cee29b246ac8d5024d0d6e09388d52485049e6ee835b1d52258c029875f14d235bc5388f031eba049c0628fa5157a21da6b7c35b1d52258c029875f14d229c41ad9019116e140c75489631ade29a255eca4b1d362af43c9906716f935be0628fa525a6292c74d8abd1af21e4c6b78dad16c53aa674c8ea91bbb490c11f8ddd00c93aa687c8e998dc61d7c9ea86fb0df2087c24d84911d3245fc850807491ab1d7c46a821f1cbe1d7c9ea849b092245fc75480749bbb001c6ee8fe094e32dd45cc8b931fd6292c74d890f24ca4b8c79c8503090e128453850f98ebe1b8c37d90f90df144ce5b7861d16c144562b38c00a1f3291c24d84911afd43ce2438e5ea113382424386ab278a2b1265fca4f13ba) (ReplayFast.packedGroup 6 0x21341ec88630c46201c13d423d994216443cd83d9109a218c30885150d4a11c467e830b0e1230ec19c82ed0c66035c13d8a990b6224d42e68807001200ec54f823d0419201e28a847112e221341ec830b0b5a1d444e24805a00e14122d6c84d0dba1e6c2d647f7958e2a2c5dd47d79f6a357a31bcfbf171109ce3ae830506f609ca282c0150ade33f4650884d07b2216c18588630c22140c7d186370fee14143c98b710fae30ec103905f16da3efc2b890f48faf0054193836b06da017c587875d060a107c7848d2d01a21f5c7ec4505802a328442683d910c61fdc5b786e30ade3e8c42d85030a0a00545b786e310b6140c193836b087a017a3fbc0150ade328442683d910c63e8c42d850306160c9c3fb836b00be15ec4e286d308791fde1ec839b19420ebc53d8ab7109a218c311851508e225c467e830b18760ab44748751138a1b4c28245ad92e22a643bb85ac8ea3179481781e925a918de65083d9073618dc1d7875111462df23a8c3d919422134431875110b6005428187931efa1b8c282475187b20e6c6508637075e29ec55b884d10c6188c00a856f1f461454238897106160c9c1b5836d00be2c4443688a316f22df46d287930f3e15ec47689c512aa1b6441b463790b60054650884d07b2218c281856f1f460c9c31b836b00be228c5b886c58f262dbc31fc6e3087918de650884d002a2dac7a28a7710b60f6443185030b221454238897119fa0c2c61d8339055a23b44748dc112aa240448c88a316e21e4c5b790950dc6135c4b9849f092e3f7c6bf45ad829e0eda2bec2ad235a1dca2b7c57d002a0f0c2d6904910b6173c534856f1591174e99f8db48afb16b41e18ca107b2216c2be8b771e063ebc2e58b688afb21341ec85d319420dfc44f857d1d26107c44f902d10c61e4c7be8047183617ce44588070fbe2ae22e9d02d19420f641cd841116fa0ebc5b845bb84ea07f445e83b28b5b0f0c77c930114d10f0e2dd83c30b5a172c77c804c8b770f0c6cb85ad882216b2041c08302b116b61ca83c399fa32841ec830b064e14bc92185ad07863bf43708e0b040e0cf44b18c18878716b4297887316ba328442683d9248633f4193839b0e8e1b8437d820713620d9c74988b524d60f0c95145ad916e14bc9218cfd1d260d9c4af8c3a8a5f33f465083d9061614bc5ad85ad116e16ec5878d031ee22c922ddc8b718f916b642d85031cf514be650884d07b20c9c1cd852f082221cc42d8863254615bc281452f99420f647d744a78dd24272238c4a715f610442538afb08e22b8c6508af7109a0f641cd85bb15d60ebc431879315ce18448058af2894f20ac2388ae319fa328442683d906160e6c2538ae701ce161443186110a5e009c62390e10b57035c19e82071c161c0437193048a5f11c457184a71eb62b9a253c57b109a0c2c4e286d308e22b8c253847115c6141624e8972894f0dac21e8ad6811b1d7418288b9011a3ff2238cca11cf633f4313861d15d62b9c073847115f6129c0718ad30bb2092c845804c894f164492183d906160ce41b384a71d922b4a253c3690ade2b5a238c57308e22b5c18583d90c3a20ac573861119fa31cc25380dd067a081c62390430e01129e426830b138a2b9c03c807700aa25c4253891d12a2056438992d4894f213418589c515ae2a5c52d84a7118a1b7436c8af315de4c6407a8fb2894f118436b80f51f662bba238c61d01ce20ac03c807700aa25c467e884d07b20c2c1b580310672388c66880dd0b2a05644e2891f187a1c4a1c7c49d0b92244a11ec36907b20c2c61d82071a06135c6e28247064e254c8768925155e08f41c788330e6a1cec6be8aba871f01f401e8369145e33cc0e9812c847b0e6c3528007075e005455941b388ce4232083c07300de198a06cc4690bd22b14282852f0157122c4c884a6806f184400a823d174206cc01b8a691ee23be435f841110861b8c00286f90b520e3a01bc015047a2e8408380370b5a2e54238926c806f0054083863b16d200dc8b1821b047a2e7c0d98ba101b2184405580151062289c6398ca10b3e2a946b74471836600dc083916304361c0424380150c762da45cf823d174203643088831144e31cc2cf8aa50b55041e01b823d002a2e7c0d980d90c222e0c0c1810721ba110e10d8c70820f00545d08831144e32840838d6f23ba0c0610e83d30531041e6508c73002a2da45d0831d020e218c1e98300820f00545d088172446285c2cb4037847a00545cf8ba101b2184422181831062289c6398037102e32e4911831d0dc6455493491b5084e05ac219931b0cce17cc2fa932d15722da49108e33096a121c06b84a1090a035201bc01501b208f45d08b9f08862e0c4188a271942060c0d9861110c60f4c0838b69006e0c74180c7f722aa49a48da84270ea100de938831506e64f541a780d7006e1b843729306820f005411e8ba10886184406c8b9f1062289c650886307a606cc86e810724e20c5418041078366437410a8643020e374c372816c888700545998b9f047a2e842388b5900b6174c5a383d90366005411e8ba101b218442d584428ba718f48b1821f247511c600a9163036608f423885ad863a458c892828f0bfa13dc86f83d088e32e845ca926d11720c0c20983e708e1110e5cd873d194d06ce00a823d1742036430885ad0e8e1d143a58b9f1736)))) (q (q (q (ReplayFast.packedGroup 6 0xf641cd823d050a009c12382a505620ebc55b82a28563328442683d910c6009c123851500060ab4016847112e233f41858b0f16d60db479f84d71b4e233c21088e8854b08f42b78285004e328442683d910c6000c1038c730bbe19ac3808487056231c40138247194221341ec88630a2a000c156802d08e225c467e830b16ba2c341528f4506da135c6d3827b119e10865128935123e315c1068c610aad0ac63138d3f16210a965868ca1109a0f64431851500060ab4016808308e233f4185836d1e7e4422142cca10ade08f442683d910c6000c1038fa316fe2f8c77e8c7116c908f600180830ade11c442683d906161d6c11e82a51632081c67e836909ae3cfc158879905090ac61058ac7005a39846b99108854b15bc11e89a9165d0a166708b90847b1a9467e8ca1109a0f644318043047a0bb405a423d864e26a402f40b5909a0c2c2388003005a32841ec88630a2a15f44e28571055a23b44aa86a512e233f419c85950c660a8c2f28009155e08f4142404380063284156884d07b2218c28a802d010611c44b88cfd06163b341b58cd106720bb488480430b2a02d2151c00319420ab442683d910c614540168471084240fa074c5650a9e202205cc5d7028902d62f28632800733f418583d9067a00ac4d8808308e225c4650884d10c614540c280b90006233c884891f120603a41b689c50eee0ecc1db81ab016a16ec0ac40e9861615bc05c84710106328442683d910c6145467e833d0056061400191090c6e03a458c80e318b22d92074c11b05f215bc5cf8ca1109a0f64431851519fa0c2c19e802b030a11c40018bd912d2020c88480b913620dc4021c56f12e2213418589c500621ddc711400399fa0c2c1ec833d19422134431818513620be42b78971054a2bb41db81ab016a03a430e8e1702b224744b580030e262e7a001ccfd06160f6419e8ca1109a218c0c28971054a0edc05a8aed035603a430e81590006385c31385910f360a8405c82b113620d9c17c847110b60c9c1b5805f0eba0a8c58e8b11162a3a549349171144214a402142a3880e1694313884d10b62e0c5bd8ab70f4244344bf8eb281d333f418583d9067a21344b88ca1054a0edc05a814d15da06ac203879b0172218c0c282b101ae26c41b3885b064e0e6c260836b06da271402f80e90da623f448c81590bbe0ebc1518b0d0b4a140a402c8b91ff90a8e3ae839b05461bec37c8211092e03d406a8fc3008a2c4458a87cb11723862260c56f09822d92389c03106e11306158856f0f3634145c840b999fa0c2c1ec833d194221344318185136215bc2388971073615c42ca80b90e260a843cd82a515da0edc0d585e502b2247448080e906da2e445b28b730dc613044824713817216542b881850c22145406b802b119e240c074836d21c22d922ddcfaf01d10ac604183d919fa26c42b78b9706da2c5c185833d1942213417c885b10c618441cd83272706035c1b389710b7618040f082b11eb116ee88782a39046209c08182110b764842041c56f08e225c467e8ca1109a0f6442d830b0fe6218c3c9879f0a2a020c2c887130c460a8c4d8833d0056233c476890312aa42541b6836924a218fc59742a38e2625c465083d905f21fcc3c9884d0f3e218c28a84710c4600b447689550546179449b8207010633f41858327138a1dcc1238153000e0d0419c80d7071d1c4e0418591194221341ec82f910c614543cf847119fa0c9c3898805005a201c123836b000e0bb441bc6a50c65201e3898805194221341ec88630f3e1e4c4b8883e8ea31b8c705471387360c9c42d856f05f21fcc04192510c7e4a2a041cca108e215bc41b8a8b05f21fcc5b282e1129a24644268df9173e1d441ec886312e233f41858153100e0cf42ca80dd0106271438983b4906f1d4465082f90fe621343cf83d90f26218c4b88805106e2da40a9883f900e05f496a82a303d241844a84807805a328442683d910c614543cf879308e225c418588cf11da15f448f893712aa271410682a30186201a41bc805005a328442683d910c614543cf879308e225c467e830b1bf20b844768919129a24dc151808306720dac106800b100f07a491f4083994221346fc83d910c625c4185859501ba27140ac81ab01052016650884d07b20be442d87f310c6184428a879f0f2611c44b88cfd06160c9c4d8833d06ce0dac1b6802b030a017c46788ed11d2247c4818955212a165406e89c50106101c3898acf159a2ddc98c80f51de221045c647138812102c3898bbc8107388c66880830e251d46650884d07b215bc17c87f310c614543cf879308e225c467e830b0bbe3ebc31189e716d229cc55788cf11da23a4481895502a610844d8833d06da4252210cca1109a0f6443186230a2a11c44b8830b0ea21082151c84d07b20c2c1da92d505920a8a210c57d13890be62b78805004a2e5c3c980250a0a22942b78dbd1721076645287d92051009628288a51e0a33f41ec830b109a3284282802503b20ce406b8c3b040e005417c8863071e44ca17cc505114a306a0ecc8a5064e0d9c1b5836d00be1bdc348842105f211740f08976804b1414452880510b60c9c1cd8793100e0d9c1b5836d165a2c5c20f81e11ffa232422c91fd05fe07642028691004a34dc0cd85430d99201e4028793150e2b0c00a8b7119fa30ec384c4711942) (ReplayFast.packedGroup 6 0xac6374878b0f1e1f6c84942a3809a2b7a144c36b04931cf41248a9c840b1d243748ce10862081c37c8487115622bc57d8af70e7a081456d836b050b20bc124c249212d08161fd820510de2b9c308840121ae2b8a102c60320d107a61b58c4115b507563d38ae882c73e74559415f939e0bba021c6e302be010c1088e0a80871d4402193cb09e207540af821b0b1a010c5ac8b470006289c1ec8117006e4c6403a816303d2081458e80f51f860352102c0311b4e2e7a0f4c031173e03cc075936283ab057c10e803703aa16340d2815f070e4c6442d803103d2060c14291b525d613c48bf83551cce03c403a41e9918e057a0eac15f041e382a0afc0372632010c5ac885b00622e7c599815f1736060c39e8213168e075437187890f1613c427b81e903ee48ea0f4d17f0b1a0a220eac6e300622e7c0218b591666057c5cd873d04262d1c0f4803710b6060c97082a31d6a13c48bf87ef05be2bf41ac9319040a08f40ea42a3a6320c6c27b90bd0d16182c4118c95249e4f2c94341e9806e4c640188b9f00862d64599815f17361cf41098b4706361ba40f482a3105200c45cf873d04262d1c2c687cd04090a8e0f487dd0dd2010c36f8e0a83d300c45cf804316b22ccc0af8b9b0e7a084c5a3803703d10a2614291b505120752142d2db0d1e18220f4c6e90f164c6418d88290b1a07dc70541d580ea03c40b1912882bf2ccc0218b5900622e7c0af86e90f8e1e2c0ea8b47148e44ec10941d582be1ba43e3878909e21e2c7b08037263245fc0ea830320f20a242c68019252a44440dc8e8a83ab057c37487c70f1600dc98c920903aa07a414280f10e6a25ba0f4c7c70dd21e24278917f26320c6c86541d5863634aa0afcb33006e010c5ac8031173e2e3439d8213168e0a8c0af858503d213c4158415f854600dc98c8031173e010c5ac8b33171a1cec1098b4706360d6414281d5056213c427b807522fe057c8da934b0f960bf40b1834f101611440ce42b180fe4d2c3718f4083ab16349a5815f09e2494c93a8c9082bf01d48bf815f03aa0672142c031173e20b45138c7316d200dc021885b01ae0a142b8858d0b324d2c56488b90d1e0a960ed89ae850b035c98c92cf09e213dc03a87e701e218249a5809705090a8e0188b9f00862d645998b8d0e76084c5a3835904790a165b480190d1e2b246fe423d8dc639b2109c00306d628e20f4d17f042505f68bf80c3862a432a021c04306461bc499e89e5082a105c27b91b48087216c01880c303d216340be9163058205b4021933b181d07a61f38f1a82fb1bbc27c90c32631030e0c1803724d2455498c8043236a0b042788417269d02d63719103175500c601888b71ee229a2021c9e5140500c6021803122ea29a2021c76114d100c65348e01174200c45a3841110861b8c34b403190b6173c2ed8b69113a2b246698b1d11b231d45ac89ad1d3608fc4c28a3d16ee3e942f58f03029a0f4c57c400387b20c2c1938cfd05f2000c103803100860d04003833901ae02d4839838f16d102d667e83d906160be401880430ade2e7c5998003041240f4193800701062b3c016820708e231cc42680b5018623a481789c50b5a4422061c5df06820ce406b85130c420e3c5b486bd0b2d02d617c80310006081c5bb80b50f321d445ca40b585f200c467e856f173e010c599808317362ddc5f1830b0006082481e8acf005a081c238884d1b821bec3699158808705f405a824705f200c4001802d08e225c4650884d07b20c2c1cd8b83075e218c1568515119e247c02180c3001607a479d417d85f2020c01889a9173505662e49098816b0be40418031173615bc5cf897119fa328442683d90616218c46f817d05da2e0c1da836d080e169458e4043800625c471181e9018500c62b7808300122b1c11e8003005a11c44b88ca1109a0f6443182ad0a2a010c0188e2303d2030c12391090eee000c0168ca1109a0f644318515055a11c46e082f906160c9c38489c5000e40cc41b4031800600b4650884d07b2218c28a82ad08e208f40048043119e25b4481856f023633f418580310afa0dc419c89c50b2a4da2021c56f01062e5c4b88cfd109a0f6442d830b064e0e6c0ba862d02fa0bb45bf83b506ce22e40f084071ab1002611e8003040e15bc4b88cfd194221341ec830b064e218c14280090c5a188c0be82ed00860ed402f8407060a20145b5866b16090026650884d07b2218c28a8003055a00b423889710616233c474891f126a02d4013824700120a8c061800b03d20ecc1db840b02b1030e0018ca1055a21341ec88630a2a11c4016911e8013002410640b5800600b4650884d07b2218c28a82ad08e2233c48f8dc1050a08f44b8830b064e1a9445c81e1008615f405a89c500be164c2038e2319a207a406185e50c66056403e9032850b328442683d910c6145411e8003005a020c238830b1586054c1518285054a16446fc857d248a2712152c08316fa2dc42b7839b05f20c9c9c183d919fa0c2c5b185cd188e16ac7fa42858106054c56182a310b615bc1cd82f9064e4e0c650884d07b2218c00186a50c022dc41038c4718e108f6001802d010615bc238897119fa328442683d9061608f45cb8ac3162e054c43182a306da11bc79f84d7055a145446788e90c66247c49a8da7041a28940f48c57076e31840ac423d9942)) (q (ReplayFast.packedGroup 6 0x1cec0b4825303d22bfc4178a2d182e1e1c4238fd7014a028465e8257044e28bc67987f3152e028c52d82b1025a02cc2de88bf14ba27f43d1425382d201dc03c805700f6015402c808b1542031457d873b048e2bdc3d68ae9141e33ac72841e980ee01e402b807b00aa01640458aa1018a2bec39d83a503d22b6c1fd807700f2015c03d805500b2022c55080a1018a2bec39d8315212e081c051834d06a60ddc06b8ad319ee20d2124c31507f648e20f4c07700f2015c03d805500b2022c55080c515f61cec05280a103d2289c5168a25145e32f41f889dd04ae22bc0b4824704922bac9d98adf0bfe2b9c33692f6849305a403b807900ae01ec02a805901162a841ce912f15ce2b7c2bd8f390e2a3f220f4c0c515f601dc03c805700f6015402c808b0efa2a820bbca2f13ba4d420b4cb0302d22bdc0bb8aff112a031457d81e902ee2bfc0b48af71606365457180e704922bac30980c515f601dc03c805700f6015402c808b15421cec05180a7106628bc4ee86ad0cce3a12124c177146a2bfa0bfc37302fe09246ba4177818a2bec03b807900ae01ec02a805901162a8439d81771059092634881e11e2905de0b48af7160601dc03c805700f6015402c808b1542031457d873b014a02845168a25197a0fc40bb8adb04920dbc5698cc9114632246ba81090446199c1299077040e3d7c571424982ee2b6c5168cbd160601dc03c805700f6015402c808b1542031457d873b014a028412b8223191105de5168cbd02d22bdc581807700f2015c03d805500b2022c55080c515f61cec05280a106d6084c12b8adf044610a418e8365114628747fb4169818a2bec0b48aff01ce2c0c03b807900ae01ec02a805901162a840bb8aeb0c2e4d446858ba882ef1e4c6e48af282d32c0c03b807900ae01ec02a805901162a840628afb0e760294053889918862b6c1b58bb5145a28443ff87a71c2903160b48aff018a2c0c4498015049212e40bb87a70b4e3d9417688691dc201cc618878d07763b6a176c16915fe03145818893220d05de0b48aff018a2c0c44980e704922bac03b807900ae01ec02a805901162a8425c8af70e722ba450a89dd014e441c8118ae2818b0924575807700f2015c03d805500b2022c550816915fe12e457b8739048e21cc3d68ae9141a315c09385cf02ee319c57380c5051319b4969424982d2403c57f41698116091c208816915b6092481685d50692049a124caf715d6092457383952485092605180a70c2e19a4358879313b22bcc371875f201a200c571416990b6022c69c85cf0bb617540b48ae324862b4c2818e2913b508f667085a682d32bac42d80a3014e0a8c2e786b5002a140a045c16915ee022c4128745040b1be40eac49101e905a60ea8afb02d2022c412874904910756045882500ae01ec02c807900aa01dc0ea8a8324c62bdc102879315fe1d1c755420591561e4c57f4169811605a457d805700f6016403c805500ee07545418205115622d411e8afe840b022c0b48afb06ce3a4a0b4c36b062a2b6a0adc82d0c2615d46d0408b98b2022c0ea828902d2056c37087490e5e3e2c3d381f50f9e2c0c02b807b00b201e402a80771506213c11187d1040a2bea127cbcd044108165718207040a19f48728ae6840b029405088771496232c4878ceb049e41dc7fc83670212367c56d415b8e922f6c25c8c59200a2bac57f815b15c505a63a48207048e05a457d8c5900ba049a0b4caf70e921b8439e80a501421cbc39582230f4e094c46d8ae881170a241038247095a022c57b8c59040a2bec39e882d145a32f40b4420595c6028c053812710e640b40738aeb0c2619a435689db1d3643cc7044169814a028484b825306ce088c712835c81171d2414486e1048e022c57d8bdb0972318c5758aff18b22b8c0ad872d0df207d425981690441056e31385730dc21e9c3e791271605022e62c81d5095612b437082890a3213f42508749048e2b8c0ad8aff0df2121c259808b15b60dac1768075056e0aec4098df1115a2c0c10284b485db12b4250806f0442362c0fa90eb160612d416a86670cfa184432f8ae68117146410f82172022022c03a80f11be22b9c1778b030cfa12d20adc5730dc20a2428c84ab0942081c05280a105da2b6c10f821700ea03c41778831145a289465e8c5707e2093c2e182230212056a177c3671f31056e25586e10cea43ac3d389d31606056c7ce80d50b1a2b9a176c57309421b841448207014a02841b58ff9145a289465e8c5707e2093c2e18223021219d487587a7160637347b742b186de0ac467a883285630284051836f025d0a2637087490df508f63c98af6840b19cc57541d5840a2bfc3a48289047a3a6457d86e905620764581882d145a289450883f103aa128418a8f3915ce20a42c682ed04821cb2176c0a5014e1e9c3e387ff15ed075637488eb0e56075457b42b195d620b451789dd25ee4d4433386110c2e189c5738ae30b0a3b62151caeb160619cc97b423d85121d2411e8afb1f720a8a11ec74905121ba439e8af7062a146472f905f047a45fc03a8491042e03c48654249a02a0922151c20515fe1d2457586e918b22b8c313868326a10a2614487490dd21bea144cadb048e291c1448749209d0a26103820515fe129c57b828915f61ba412382b1002a010c5e882a30b0a3aa2151d0c70545) (ReplayFast.packedGroup 6 0x39c5618f5b155e358c39d89a91545039e0538ac7002a2b3c01f80410e6e1eb44f5871e814f1c0c9218585014e172c31d8d18814f005456780a3156e19cc05389bf121e305c525809f1b3a2b0a04fc03f00821eb404f8720814f00545678ab70ce600f487e40a381461d7c56340a38e0620ac1ac8ab30af61cd4045c9b5059d01ee41186e70dca377203cc315047646941ba8d1517a63e241a74077956a21645ba4059902a212c38c8b6c80af3bcc59d4055852e0a3c0b3815d09de01d2027c6e3219d00a6004802910ca013a004c00915f60a8c0518ae724863d6c0048afb0546028c1778aff01ce01dc03c805700f6015402c8aa101162b5c57581e925ee275c62b8ed50f4e1eb43b38af681470ac41778aff00122bec0458ad70146029c2ef884b058a2bac0f486170d62276c4ec8e9b194245dc571886312b604cc1e98fd515b50b160048afb0baa002457d808b1df22b5a158c00915f6022c56b8ad307320ac457585d917b90ac60048afb05462b4c158924315ce0b14581867d15c60bbc57f808b15ae029c81189db1d36243c3b585db00a22a145e58ac4858b002457d808b113e0b1a158c00915f6022c56b83991a3d0a8e0458ad705461a7456d42a381162b5c0048afb07062fac45b800915f6022c56b82b1058a2bfc423887315d60a8c17c89d9080e0f0c9858ade85f3028c05381e91a223472162c00915f60b140458ad70eaa2a02177c08b15ae00247008afa858b022c56b800907062bea158cb0300122bec0458cb315ad0a16326858284af22847f68dd50faa361a10ccd771a31031618280c4841f000c64340c587262c02050c16100e900260508aeb03d2002416240a1818a2b6c004808b15ae0284051820f15a608644198a2f19e604bc06b80e315c635dc24e85c90b6508660458ad704ae26a457b408f83c20dec2eb876313d201447ac93f7022a445403a81970332023c00c85611f420802062c08b15ae04840458ad70012028405180c515a507a6334867301cd031695480d719f102fe3b18f76816b07a406240a58eba3dda004c00915ee029457f80b511322c0c12b80bf1a9d05de10e8248814b002457b80a515d6095c0bb882d01ce28b405fca11043102d60528aeb00122bdc05f82570146029c05a4219850a2ba2004c0a515d6086456d836d15a6002457f88af017e022c56b830506ce028c05386b313b633ac416873500a205bc53a82b110263b4c2b48c851fd10ac69b78d82817f199c7428b030cda2382004c0a515d60ac45818673014a2bac10c8adb05622c0c05180a70d66211c1b6808b15ae01ec03c807700b2015402b89db13b2275c4878ceb0012315c56f887b10ee412c2068aa113022434416870b017d0ac60458ad7060a028c0538873114635d47f480e70cce0f4c30b884b1caa218a0bbc61702ee20b210cc21910e6039c4518015014a2bac0458ad7062a32d420f8cc91dbe3ccc8c28aff156a185c17742199606022c56b8367014a08641588aff108e0c54575882b05de185c3138ae715c619ac7bb42ef814a2bac1b3808b15ae4d444ec8ca11222218a158c30524b20fec4578a7d08be10748dd42198116048456b40a586ce083c569836d15b60ac410c8af704ae2bdc05280a70ffe355450742198562022c56b83051172031c10c8b0315fe0bb44168735043a364c91d42ed908e22e41828a2518ae21e42038d3b05971d746c942b181162b5c3d382b1140a2bda10cc24904323a3a158c08b15ae0c543d382b1050a2c0a158c8a5083e31bc69b420f81162b5c0f0820f15ee095c4168a2d14222ba43d382851606229420f91fd1a6d0a163d3808b15ae1eac3d68af315de1ba43ab8d2084af022c56b8737020a2bba107c08b011a2b5a0f4d117041e040a0b4c76312f1031607d911704324652059c0f5091e363a045c0c515f605a403b807900ae01ec02a805901162a8439d80a3014e02cc5758673016b38f435940b3818a2bec059836f15a607841b58adb06ce01dc03c805700f6015402c808b15421cec4168a2d142207a457b88b9016a0f9469e40b5818a2bec059836f15a601dc03c805700f6015402c808b15421cec51a8aff105a28b42eb81e1142207a457b90990c2222e45138ca106ce05a44398adf10a602d420393b508b107a60b4807700f2015c03d805500b2022c55080c515f61cec05280a70f5a1ffa05ac16900ee01e402b807b00aa01640458aa1018a2bec39d80b505962bda05ac0c515f602cc1b78ad302d201dc03c805700f6015402c808b15421cec45c882d144a315c43d866723e102ce0f48ad300ee01e402b807b00aa01640458aa1018a2bec39d8285040e0ac406b80b306e63542059c16900ee01e402b807b00aa01640458aa1018a2bec39d882f144a0fc405280a1145a32f412b80b30e2e07a45698f3915ce0ac43db8af315b6038c05a8ae284a70c7489541e982d2031457d825303d22bfc03b807900ae01ec02a805901162a8439d882f144a315c42382ed10f6199c339929715d50bb603b807900ae01ec02a805901162a8405280a1018a2bec39d8169105e28b465e825701661c5c1118a2507e2101c43a837d1ce60d8a059c07700f2015c03d805500b2022c55080c515f61cec0b4825303d22bfc4238fd70cce3d5c57580b3252e2b4a059c07700f2015c03d805500b2022c55080c515f6))) (q (q (ReplayFast.packedGroup 6 0x5b418c45a78b4e1a22356c6e50dce03b234bc7a710764afa34ac09b06f6389461444fd9aee43821a3c31d068e0062057c4fd015e161427c86ef1e5a01fa27ec0af004605ac04b831d068f109c628413f851e4c82057c16b015e27d41608427124d02be05782c10b0a07140e190bf0d0601fa057c5850582026405781c5217e01fc27e807102d60f4473181fd1e9616140b591f50b6a070c0e2813f068e0d8a09fc58502d647d42d785b50386071489b813f06c51a265288b908d0705ac1e5892709e24c6c51180748cdf16340b6860c8cbf0d0443d46378f361e641a4461996fe485c334801516e514a62f885ed0a5218641a94633842e1fea316c9dd211105fe4ed817e89df13bc3c44623873a0d22310c38b0691180e8af8456801300243fb457d801215f22ffc009221117de004866e807700ec00490188bb700ec65f400d80760024006410d8076002408645d9807600243d84551807600242a845cb807600244a445c7801200ec4c645c5801200ec73042e7801200ec17345c3807600244cb45bd8076002434442e180120b8213dc00904f516ee00485f68b6700ec6ef45ad80763f3a2d5c03b23dd169601d80090f490f8e00483e28b2700ec6fd414f807600240a74583807600243de4507801200ec283456f801244822abc03b00122822296c03b20e114a601d902e898f00244fb44c18076002457a44bd8012267a238c03b2065117e004803b21d9114601d8009210910c601d80092219108601d800915c91056004803b1ffd103e004863287e700ec56a43c3807638aa1ddc03b0a590ed601d88cc876700ec46043a5807623121cec03b117d0e6601d800917710e3e01d800911e90e2e004803b11e10dd601d800910710d6600488ce86ab002447640678012019a1a9c00911d10d460048bd8869300246e043418076320217cc00915b10bbe01d8009081d0b4e004803b0f7d0b3e2a786a2858f279428d8abc858b175c90e41c186c207041ae42b18ed2132203bc0771fe10a8e18d82a283d3228c00a838907ca0c5c64c841903d223cc0eb8171003e0a8e076834e84f30b4c4424205956a218a0f4c3e51e3905fe01d82d11d8e28a20b1c009199a058a0becbaf16cd058e61b91208257211c1f940418dca13bc9e5403f8636131a01dc03b007e316455d403d99d6369a01dc03b154600fc0828aba807705fc39a8041158e1cf456181e9155e081454f8831007e2aec3708519007600f45178cf30256058c06b817d154d081601f8abb02fe1cd40208ac70e7a2b0c37082051dbe09ce4e99198830f1b840c341e9807e2aec3708041158e0dbc1b58a9f154e061e18a85191cda4caa0bfcaaf00821a545634163807600f413c40e7883e0d4203ec8a502fe0ae2020c03f1576316402083f10f522aba020c03f15761d4c9e389ad007e2aec3a98ab7008200541c2889f15662a9c7f18aaf12b63bdc54f4041956e00fc55d8753159e01f4553838b193629840208aae80fb2adc01f8abb0ea6039c1d88009155e26b42b99257159e19cc4eb8a3700fa294c565835b0c4e2a144a5905910c61abc2858186808319cc0208ac5121e292c4eb88b511562b0c565862721723b52073c03f1576173c64e40a78ada3eb2051d0130dfd022e10e8299009f1d7410e917f09361c0201fc04f159e00fc44f80a7156615ec01e8041007e07a42e389bb18e6013c567902d156e022c0518f7115461ce456184bd22de2a7c557895b070a2a9a01fc04f159e022c56387371586228c0738acb01161cec55187371586013c56780a71566028c0b18aaf175631c4369821d154e00fc2bd82ce807f039c565804f159e00fc02089bb137e000c60b8aab0e421e9c73841638f5218744dd8c731c12121c380821d154e36b40018a9f15563c241828419018a1f540688afc81cf022c39d8aa30e6e2b0c0278acf014600fc020889510ce433c369809f155e1ea44df8c170e421e9c44488091116202c41e85411fa5027e638821b1dd1013e04580a7156615ec051803f007a010433e85c7137626fc6398ca1182e33bc55f809f158e1cdc39d8ac315461b8c0028e47154e2abc0738acb115e013a073c8510af600f4020861d1ad63cf41988862813f029c559857b007a010433e85c7121e292c4df8c1701ce2adc04f8ac309722b2c01f8cef1376270c6508a530545039e02080a7156615ec01e867d0b8e243c5258163008200fc0538ab30af600f433e85c7137e305c6778abf01461e9c3d68ac311661b8c54688090aca424c3c4408b814e2acc2bd80a3007e00f4529804101162b1c0738acb03d2171c4dd89bf1942270c60b871d0e3e1b4c36a87a7157e09cc56787ad15860a8c55b88b30ada2022151c0091096185c43185e90bd60abc284817b221109ce425902d156e1e2430b91b883d319f43348031205a2ada073c08b158e029c559857b007e00f402081e901ce2afc36a8a0083d312e456180a7156615ec01e80411152224c5678fa51e9e3742073c0a30861022e0538ab30af6022a053c03d0082005456780a7158e039c55b86730b8a2704517882d014e2b1c0738ab7002a2b3c020803d0ce617144e08a2f007e26fc60b8cef157e1b8c4878a4b013e2b0c93480a30e762a8c0028aa71062369c1b38a9f00a20c14712827302de00640eb811514863c8428c8a7081cf029c563803d0082) (ReplayFast.packedGroup 6 0xeee42389db147a292c76386ab10c60eec287856e90730c545ff43818ba20e0241bc49f1fb920ae7988d74904347844ea836490231d144044807a552035c641859a8a5f216c7de8f7f11421f24297457d96b618c43178a770afa2712234c23d16e62d6c0718c7306da33f42cc846910c20cfa234c23d16e62d6c6d38a2d182e038c63985990c6229dc317879f06a624d42cd848710b6140c1038807001e118c234820d0e7a1e4c8998dc90e022ddc3a48e9d17e5201e0718c730b3218c4317879f06a6262c0718c730b3218bc64647e986da038c71d8987067e0c341ce83df06911f9e0f0837707ca104c22c88b9183d1d9651380830a0e2ce21dec56d0b924b0c3488ff30d9e0c0c0ed83bd003108663ad849d0b9215b410c84d30436014a10cc75b093a17242b68fe7043235923b0c14702de00623aac4d90c3617a23a9ca2f13ba289462b8fb68bab0dcc2b585651c4a34ea299c30526890f1e498924287232ca47868b2a870b0b442e5424b967e038c58a40478b22011c81685d504963be40934379930a0eb21adc53f091501e6763879f26fd011e023807906fe1d4c544404780f20dfc44f8a891ee21d940234301958a33343f4902280f3104403c411d98ae261443d811d10ed06ae3368c57130a21ec16891190bd606ac2e5411d85a217a42f581ab0a66172a03cc30110b616441ad8627078e0474921823d19060e1403c8a4906f232844e1831d10c617ac1e98aac80f30c041e38079023a0e142c89243190600c442d835b0c4e4b4c43b86e30f4e42bc1c888631dfa0f4c0328d47063a349c785837f19aa0a3c067847717ed0e462c89243147a3a6c83387ad12c62aa21c2c03110b616441ad811d080e1bd42098379949232842c8811d2486320c03c83010c4e01946e580070dc61d84864411d8b221f9a03cc379070a04748d28755087201e21c2c591024d0de62c881270b22490c641803106f20c9c1e3885b06b60c043b080050c4e216c36986e31b7639946bc4301882216441c2812727920c045be43859b0a0e142088b7d2482005487c4385872210445be8591070a049c180c10506010e163af83848d731ae444f837f1fee094c66a854f18d50c06180805d17050c065888b790b22490c11e861d0fe621cc8228127078e20843c88301167520161ee8414872b292c1ca8a4e8ff7059c1e545cf85a20e62295c52b07164ba2153c55900ce26aa09dc05d027608ce1bf8411020a2984093413b80ba2e843af896316360dfc20893c71a3e429c5c0922924862d9c1ad88770276292c52782a713ba08ca09dc6110a06173c09d47f7a55229b22f9c0290259011e3fb85f3008d1fde20f889f205a3aba3d8c1f5048906860d084588ea3025c2168c5088eb1b9423a86f8878f10441e387b08d1b1e4c3e643c78cce011c7d287f70b0a1d4437183c70d1a4f2c414806509e20c6c46a80068fef199c0238fa5112e08fc03287f718c6242a3fbc667008e3e9444b87e7820a049a3eec79d06a11ec63d887cd84aa2df23dfc18d1a011ec63c987b08f7b037407286228f632dec33986690062005411e43c7847e16141e38d2681a3108c068471f961e2d2c1b68dc48caf0b340d785ca856f3f147d38b5881f303e415b457986f61576190823b238113463718ce10df2127c24b8c851e5235fc43782b31dd1123e8578f9c88fb436441741738cae3ba4322915702e630fa1c0c49d00f6391a146c6571dd219141468abc85eb208c2d842b787261342137c3811f860d8211bc0510702051c00c823704de01d424c84d30a3e16ba138c11505e9051e02883810aba01d423e848f04de08d47e1814684df09bc15b82708abb12642ae84d2820f22e42b686d116b615e45b9808f164a1d6c2b686110f620d9c1b58b39030e0c5462093d5020e1c7c28c932a8f6304242eb873f05aa199c24386cf026a134a316c23d105a2dca297c42b1f7912e692a85650ad6393400c43959d36243c316438f93a20e3a11ec4b9113e22ac45a88b700623ef45b88b6b072a2d6c281823d0a5e08bc59c8963161e3e946d685db10ee1ea663989d9217114be25c889f116a0e54093423d8a5e12e445588b7072a140c5ba889f006222d47d281270ebe4f5c10e83d3047a1e42297c065097222ac45b83950a062d6c5b58b75113e3ef40188b391cf614bc51e8a371376292474d8fa5190636b482982d118163a1c5fd85ba872b12e445b88b507291e962508f1e8f471b9c370871e8efb291c6eb44b99ee21e8c3be87a9097217ce60d902d083e17ca25cc77d0f462dbc20884b90f491ea63d1804716de104474287a596e21e4c5ba405d8ebe01723d1c7a308222dc23d1cf710fe6441c093477d905640245b944b9a05a12e420f8eae891b12341604777862e322a387c09b012e1a6a201c19908060d3a1c7c70f071d1dae3708e468ecf3aec24f80948e8f270c4dd472f990a21aa35ac1f5038114fe033898e83830c7c0e044cf87a20b6c628447f893a133c269853f08fe2eaa112c6b509c504ee24e8d1f044a1d7c4ff85b71aee04ea04fc763013d1cb608185b48e3f1b947e180f68e3b424477747178852226c6094715812216c2389c0fb218245ac0814709902216d235ec49705811ad64cd8398827704ec029448989122032217cc21247509ae217826a8d63208c4ba81028d131b8c9e586fe8633)) (q (ReplayFast.packedGroup 6 0x2dd40018f26823f383c43840c7860a2c9421f843b088208f45b9809316721b3c36686c116ea3fe45138003012b104c5a5409381262dc445c8095018e2dda04ac09316e20a64027823d16e61754117882f023e0c1404a9254823f08f45b98299009e08bc4178a2f19e628941f88c57145a305c65e8a27194231cc0498b710baa14bc3528b25014604cc5ad8b0f00a60e1c5b68c831c8a0c94953875b025a047c81a8487099a3b1497a8b6e823f035c08f80c31ac645fc250911509360b12096c37304520e2c49181d3025a04bc08480d701ee030c28c917e84531f0c1148878870f0a6411e8b73009e08bc4178a2518ae024c5b8852f0dc20dcc42185191a7508be0498b710baa0dcc45c823d16e61cd41178b250e762db4370851919762164138c41d1a7508be049810781162dc205ac23d16e61cec1424095870e08ba049c0931696104c0c34093847a2dcc14c849316ee013c1388b6d05da20bc5128c5710b63ef424c887b0d0e1fcc2498b77053208f45b9885b1f7a09c45b68499009e0bb44178a2518ae3dbc85b87a70b0e0e6c18a8a27194229dc11b8b5b020e46940498d15012a02d420e84eb023201cc75b878c8b0f013c29c84d3949633ac4494499847a2dcc0278a77080e102c8d28b2501462a745ad8a27144a328462b8bf9046d09c614c885b09263ef45bb823d16e6013c53b8bb519e21eb439b8a27144a101c7eb8ca118ae06c418a818716961a1411b8b5b04e2041a249c29907ef372461142ed847a2dcc39e869d16490a6666d8b74850b31645b6420581162c920f1c23d16e6013c4188ceb10b629dc5b585030775061e64883ef1a022f0a099c23d16e6013c0518831144e32846418133030e0f4c1f28204830f08f45b9804f01462d6c4188a2718e604cc37e8598826708f45b9804f01462d6c4188a2507e2315c5138ca110b629dc3088503113a01f43f38e1116ee2d2c5b883251d0e08da051c3730146228458740a386e604cc6a8923b0932028a099c23d16e6013c4188a271942046c1b9813301860f4c8bf83e5040a126430885b50d6a040a099c23d16e6013c0838b6b1062289462b8373062a216c09981f519122ddc7de8cdf06b904ce1a5811b020e0dcc18a8f9b0122404c217821f0a32061c7128133232e462404b8e6b06c5061e254826282670dcc18a8e2508aa078c0db8d9e820f0dcc18a8f9b020e28c41a6842f0b9219341b98132820f041c029917f07ee3f9c2e4818700460dcc24c85671822134c22781c10e4e3e02099c6b5030d041e1fb8fe722fe03ec2e684990b6d013e11e8b7306ce051c027810716b604cc592836f161e17343894133828e0c540998b71028e041c1388b5a8267051c027810716b608f45b98133161e0dbc0528b24830f040c2498714826707842e682850461041e2c88147047a2dcc18a810706de2c947d98b6d01162dc45d48a2718e61e4c4038b6f090e3aea083cb0f028e013c42d813300ee2d2c2c8836714ee023c03e8187190618b45bb8a27144a31cc6508c5707e20c94743810716e208de4e8838b05c1041e0f085911c22041c308935b017108be3d382ec8267013c0a3822f047a2dcc592836f0fce2c3a027c23d16e6013c592836f161e2dac0a3836702660f4c1f28187046e22845ad42378c4e08da0c3cb25047a061c5b94133828e08f45b9804f164a0c541b78b0f16d60d9c42d834f2462035c5ad813319ae22aa11bc8e50409013e0a3823710b6140c10e829907a60c5411e8b73045e3ecc027820516da2dc48378a3c846f051c18a823716e209c63b38c22846f02940a3c23d16e62ce41b5836d164a2c3c45688b30ec603e62e880f904e21d840288237028e208c2c38edd0af212c23b0c5d10ed21d82138c1d704e122b65ad823d16e60db4587836b164a320c4598b6b115a2db48258b4b000629945138a490da620b439a916d1a42450c5bb48b3847a2dcc1b58b2506da023c58748ad99062d6c11e8b7306d62c9442d8b6b0a0622cc5b787eb0daa22b451e8a4b0f26218c9f38b7107a62ddc18288a31fd122ce11e8b7306da2c3c1b58b2506ce216c3b688b3156a3ef4209831d18de17bc66a8edf1752042400c8a2517aa4672459c23d16d62dcc4598e9b19d62a1441684870e6a3b12459c76d047a2dcc51e8a4b10c60cc41948dfd135a31cc4978a27105a2ea438285ef1daa2dda456ce9b134a0cac6fe48ab847a2dcc5929105161e224c1b58b39105a061e39a873d0e762dc40c38b6c91431744389489f847a2dcc44f8813101222843e78b6d105a1cec1828b2491531f9458748a1913e204c40482d90a9e00640dc81c50cce1e9c5bb879107a608f45b98de308b1227e11e8de916e52086214831d0faa3a8c55c81bf104114be2978ab4913b216c7bf8dc91f79225e42d8fbd047a2dcc5138ca11bf231cc5128a770ae638247dd8dfd06a60cbc49781b3112b1b641d24893847a20c45b94889a37e00545b58887946a2dd2442cb8d002a2db2435c831144a211c6058fbb0c4121961c980eb0281213642683cc90b3274c8f241cd8cce3e9486e81cc909b349414d4843880e107420d88790f4e4792420c78f0f164b842a48afc8b631b9c6b440f3820616bc2d8849901e601d238ac1030e2920fe51789dd0ea641fc2e5417f99d61d4c0bf483d944e270c42a8617204e060235ec6bd1761) (q (ReplayFast.packedGroup 6 0x13c1c388732106225c5b687db04530df418e8ee4841301cc03885cd1fce082436440df946a2dd47c882d7007a078404980b516e21e4c5b786e305321e743cf86a514ee184406f85910b9a103c364858902ea044403982098a2e35844f2810282234adc6bf40df946a2dd47c882d7007a078411e8b730126009405a8b71009e1e4c5b787a70dc60a641c3839b0f3e21cc5ad86310596289c5168a251422315c7b788770362044406f915f08aa0ba416c82290aa6150c3ff87ef0e7a3da459240df80e2037a088ca351f222dd416b837d0079037e05a8b710f3a1e7c53b8b5b0c620d24430809316720094027879316de1e9c3718299070e289c5128cfd18ae3dbc43b81b101be0ce42ca8b5b01262ce40278cfd0672037406b833703c2009453b89c50afa08241ce84610dae02e45b68d01235e4c6c08840df804a02d45b8879f01261e4c5b786e305320e6c43983090452150c28b8ee5261900f611e8b7301262ce401280b516e2013c3c98b6f0dc60a641c3879d0f3e1a9453b8b0f007a0fdc1e9915f0846037c5ad8da708de289c40f846881bf164424f840f0dfe1be410387351896037a211c04f047a2dcc2158ca7093e2fd201ecb0f0dc600940498b390c221afc01e842b1e163f9c081828f257a0f342a4909320410b5e0498b39004a02d45b88a351f222dd4027879316de1b8c14c83870f3a1e7c16b861108462c3c01e842b1fce1944326828f257a0f346bf8549212605c49d79063012e076c8cb8a0688572c3c027823d16e629dc5ad90251b4e38cc513857718e632842cf8df906b500f6308823d16e6024c59c83d310c600f451e442385ae024c01280b516e228d47c88b75009e1e4c5b786e305320e1c0f0842322be147c6b844238dc6116c22c82d9072631b48cb92bd0a92424c83142d7946a3e445ba82d707ee07842eb86ca87ef08f45b980931672009405a8b71009e1e4c5b786e305320e1c3ce879f14ee2c3c1fb8b5b204a369c5138c73194233f42348df90aee30340338861131e122c2cf43f79e160ef608186c2870f08f45b98407149a33c43ed8b6c85af024c05a8a3516ea2dc43c98b6f0dc60a648af82cb144e02d45b880931672159c36386d10b922c3c6418468859728d40638b748533013c5b8823d16e629dc5a58e770eca20bc5da87350af22db2134c23b1d05099e1728159838a153c00c40b59172024c59c823d16e626a4592836b02b2184413380b516b6320c13491f1204a38ca134c23d16e628d45ba802513522c94133873b16da1f3c5bb81590c2214bc2b688b90f4e199c43b8c5d113d099e0ac86110ada22e40498b3904d2099c7f383031d2109a651a8b750a5e08f45b98093167226a4592836b0ada00943d392970bae338c3338fd716ed099e5ad823d16e62c3c6418da282b308f45b98093167226a4592836b04ce20bc1348b6d04ce15b445c86d1146a2dd44d48b25004a0a641de81592152076c1674299961e024c59c9025047a2dcc5ad8a2f19e628941f88a2d182e289c67e809316720dac01287a714ee320c3c38baf1b7e18bc318810b0b8a1fa2134c267146a2dd4297823d16e6024c59c89a9164a0dac2b688b9004a1e9c3e789d316ee076c5ef86cc84cf15b445c86d1161e28d45ba852f13522c9401287a701262ce411e8b730e762db43e789d316ee076c3668ea51b4d08be18282ca823f1cec8ff86d50f82389c78681b10b9502860c48364812b013c11e882f16e500960128b710ada00945b888b91f5900964438093167229dc42d8c2307ee2ddc7de80c7144e1d946508cfd16963e3c04a879f0049025602783e11bf22d6c08186bd1a4d0096611885b004a02540498a771f22031c5138a250eca328462b8b4b1f1e1b8c3c4878b052a047c114886307a601541e582c108ea13d423c80190dfe076c25d826904ce115202ac295051e015400c84eb1d420282114ca770f3a0d244bd835110b63e440498b390d4a1844207859104520b44333857308d2080458742298732103429c411f852a0a3c0cf801909d63a840508dd2804b024c51a8b75004a2ddc53b80c70eca2d2c3c98b6f0dc61e243c5853d0a2e0a3c27f915f00ea00640ae8af8818f013c4494025847a2dcc51a8b75012a024c59c88a51a6e031c513802508562d2a063c23d16e6013c3f98bb5023e2a745b682391649025611e8b7301262ce404a814706d60db45ba8b25161e22c471280c70da2157c39740c79162193c32a8ee70ca60ff4613409581262ce411e8b7304522dd404a80c716e21594526820f1695031e04a823d16e6107c5bb822916ea3ef4203809314ee1fcc6788b6d112628943b28c5716963dbc52690b70a7a316a04ac41f04522ddc0638b7111262dd40498a770eca0252063c0c724a908a6114841f16ee08f45b98c491162101c1f58c85086e0adc32986cd0cce33a2114ce251162157c8de411f847a2dcc5b88a9d176a2c947f78b6c818f0b5c063811f0846158400c411f946a2ddc11e8b73018e15b45b882d7080e047c5ba412d8f3a1882063c887018e2dc40498b39047a2dcc09684191696020c643412d847a2dcc0638b7110b60b5c2038b77023f3ef46788b6d0dc2047c11e8b7319e220ec5b6411f847a2dcc5b88b25153a289462b8f6f156242da063c43505ae110420380931672031c333869116ee104c5a582b7023e) (ReplayFast.packedGroup 6 0x140c63988170b2e16641238133228a28b460b8cfd0e6e1c0c53b8353126a0a343de820d08c2118c19b82c100b20f4c1e583c90f4e3c2c051428d86a6262c007848a840b08f45b98025012a2ce40278bb5144e31cc650803916b6216c281813314ee1e743cf82039906078e63989c50b321b6436b87bc830f1ebc2d241339032220c43140398d8a308c09982230e0600e40f1831d0826013c0128b6b047a2dcc7ab8b77030e0d941c38d7482670c7411e8b73009e2ed45168c170e6e02ec5b781331a4d078e2098703004a1e9c3d68b771116061e18e8de5048a44fc771837d0e2d04ce01c8102820f1bbc3c440a380aa1e2204ac28d16ea025405a8b771f7a041c05191a5080e080a083c28d012a02d45bb810716e200945b5823d16e62dd402782ed105e33ac1938a770a063e941dd4107812a02d45bb828d16ea04cc5b78327004a1e840518fa503c5025611e8b73051a2dd4193802516da02545bb8fbd1f4a078c72e8107014502561468b75040a02545138ca1062a04cc5b7802516d617bc20f8cc9030e04245a588df0f3e0a4c3b380a285272dd404a8a2718e600945b5823d16e629dc5ad8a850f3a358c231835a851b0a4c1b98c4316ee04cc5b7906516e200945b58fa50c5a289462b83f1051a2db441c85710b82042466a8c91056e337a146ca2518ae28b460b87ad049a371c43b8407021220546e18362826704cc1468293840a0bb48328b70851b04cc102823d16e600943b6832716d62dd43f5804f1062289462b80b516ee3e9468e81e3080e46940514133851a2ddc0998c4316e904ce1468b771912088c05a8b6d083e0c541b98025012a28b460b924701761e9c5b8808b1d7e04cc856428d909e00945b586730c5a289462b83f122824f9c43b8b7116da1e9c3a286e10ed61cac6418e8c840b2db411e8b73040a1cdc5b84205847a2dcc5b6873b04090a0e1b9831506b90846203823d16e60d9481b8c91063a2c9459c8ecd169505ce0848eee822319640b940398222107c01c4203809e00945b5823d128a2dca088c111082600e2088c28d169500e601c828316da1bc4149811116960844101403380661bea108c23d16e632a47408b7516e2013c041c0831cf9044614982830de2008c1918f8f052e3c2c98d87e1177e06349038111093e1bfc10887b106c90a4e14186f1004600945b5823d16e62ddc1468b4b1f1e0a5c785931b0f4e063400f811125c20b1c039849f053234cc7628b390422200459283f506d63d5c5ba428d85262dd416b828d042e4c4424f906285af00942d88006852708f45b9804f0526289c417873517ad0a4e378800304072ce410b8d0e807300e4785931b037e02a60c6801e807300e43d3866705062db40f28025169602a45b88203177e0a4c6548b74852708f45b98737004a2dac53b804f1062289c5168a251942000c60b83f1098e2ce43c385b3073a170408588a88407153c970869e815300943e4869880731bc47c686f10f1607f4101829305062db40548038850702d4012823d16e62ddc16b840705062dd47de804f10624334512428385ae101c11e8b73004a2ddc37882831062289462b83f10046478c2b890570b7e21f425087a71bed0a0e11e8b73004a008c1b3831f0482478c1b08bd30ae2415c084873505050b5e3788023063e3bbc120810906ba0d9c1f68b7506962d2c7c7829705ad0fb611e8b73004a478c2b890570b410d2e1b3823d16e620c4513800306e62ce2174c1bf0ea102d6012834b08462d2c18e80b50a060ba4587837d227e090420742e9804a0d2c05a850308462d2c18e842905d2046c698871d020502d611e8b7308462d2c6978b7107da2ce401282e906962dd40278831144e31cc387879316de1f642158b0f1b5a02d2215c31d1dbe4792211c23d16e600941a58b75009e20c4513850516720fb618a823d06962dd402782e90cce2dcc20f8c9119ce0424051873f16b50d2e174834b083e2264445901719562dbc5b883ed0e4a1ca475543ed847a2dcc0128899083e20ac0dc8cdd167220c40df8a3316960c2c8b98a271ae633f40e18a7707da40e41be8b25161e1c7c3ca886907a6135c22f440f820634c21a5c2e9004a0d9c1a58b2507ef08ec1f6c41f1132366c1c3c1c310550d2e012823d16e60dac1b78b39161e107c44c882b062a3b7a174ce8516ea107c8f691a920b90b663e7867485af481c8d742cf835e06c483b42cb8dbe417a14cc3ed093e1bfc10b834b0e5909a60818d26841317341bb8712828f037c7f340f38206438c07940df8ec6110a05acc5916b5024e18e8a59007b1efc1e84025804a1e9c01e866701be2ddc133809311622dd47c8804f09a621da049c0b5047a2dcc06f8b77004a00f42a786670f4e024c59c893b059e1fbc0a38877149633ac418823d16e60dac1b68b2504d22c3a0a3c2b721623ef206fc03d016a2dc401286a510e61a443f08b6f0f26222201ec093007a2ddc06f81471d0a2dd206fc23d16e6024c59c80b516e2037c5b68bb5144e00f45bb88a5146a2dd40018ff71695037e01e80e716ed00f605a8b71004a024c51a8b751f22013c3c98b6f0dc60a641c382d7007a037c8af80b503c20df40478c1e81bf037c51a8b751f220b5c01e81e1012602d45b8879316de1b8c14c879f04122d6c165823d16e6024c59c80b516e2289c6508863004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3904127800a163433584a114aa0ac426680d5027a177207bc295084a4b9a032c8510be101762e8847e808f08ec19086e1194500c60d0845c800b0174354875f006203dc032823308220ec49218127027600940238b5f16c63d746e886e3149200140018b3685af000c5248ed4858f053c14c42b7802a009214cc5290c2a17b2133c1f711fd06de1608783218d04762c28a4d142613dc32190dd0c1e457c1478267079e20947b140f7863a04740db85851a4e0dfc08e81b7063a161441482990dce1b8437280f7199e4bbc15b85a906310ade0db831d023a161441486e70dca05b42da86431ba50a66209927b070606dc18e930b21f60d7c62883c7024508fe6288d0100de063417b41b78d7206da06dc0db25a506de1bf81b70eb2094c11f837f19aa094c209811d063a0a347a686e50312133a146c1fd1e320f4490383e9003d08fe08e831d0dc63d3414b8840836f316408ec23f058e0adc146837f04a6335408e8fc30dde3bd411f82c7056e0dfc66a811d1f860c74377882909023b7c14c411d9eda04ec023837f19aa094c209823f058e0adc35c80311eaa320c012884b051a0c741cd812315f224f41e883d3048a2ffc71780cf04f239ac0db845d116e140c08e8a3710c50b1e7b6813b008e10447ae42b78b1e28ea14cd1af0f110a4e5bc905316bd0a367b6813b008e245a142c06516a908f60188b9e845b137c26c8622840b0c5470141ed86a2436a063c22d03da003c27040b586ee0c544cc8e1b1d3d025637386e10d5a3f0c1bb87f6809f1d341cc4039861e0e92012c03916da031c5ba80b5050a2dbc0128b7714ae40aa012c0c716ea0a147bf823d004a2dcc0278831144a315c43980951f4a0b4204ac02516d608f40638b7516e6013c4188a271942025459c82851efe3d1453b8b6f0f321e6c03389ab10e608141a88a2f13ba289462b828d010a19e401a911c851b080c33b8398850b0094063828d0a0600e4142428d80722db405a80951672031c5ba823d16e6013c4188a2700062d2c108820516e21f1c6508fbd0dd2218c1e9824d8f121e2c14b805515f108160128fa5018e2dd411e802516e6013c01c8b6d10623ef45b58b77040a1d4c62c8502840b08f401280c716ea2dcc7de804f1062289462b8b7705a2025459c8a2719421e7c5b58f45145e277453b820507860d4431586aa842310648f64205818e2dd411e802516e6013c4188a2518ae2dac5bb8fbd2262173a101ca27144a328462b82d310ed02d60128039016a2db2063c02500722db406380b5816a1a62063c0c700722db411e8b73012a2ce40128b6b00c22ddc101836b164a412c7d38205149633ac4168735042224b411d8ce7206e2f0408487a4842308f45b98205149633ac4168735121e00e45b6823b080e084467381091e4a2f02102c03916da412c8478be0840708f45b9809500722db44188a2518ae01845bb80c704062dc47028b6f0dd208141f58413063a412c51983c91e163d2411080550f121e9c6e3810906ca1c94670420598ae2dc47028b6f07e200e45b68095004a2dac7d38e7717c2347411d87a7080e1ccc73a90368407080c6ca8b5a840708f45b9803916da20c45128c5700c22ddc06384b50942080c62688770f4e02b2101c03916da018404a80250dd21e843e38789000e37dc3c58b4b00aa28ca0c3c45908aa22bc13c40c780722db401286671f4a018644c909f1a361a8201cc03916ea01847b38025047a2dcc5b88ba9144a315c030803916ea031c8898b771f4a0932063c03916ea01841f580c7180a2dda063c18716b600945b5823d16e62ea45168c170e6e28941f882cf00c20e6c177867110e6031c40a80590e35061e01c8b75047a2dcc6ca8b710e6e27ac0c3881500722dd40308d9516e2444c5bb87ad047a2dcc39b839b004a1c6c7d29339105a235c5128c570cae09320c3c03916ea01846ca8b712226031e5bb8025047a2dcc7d28e5c80c3031c0308b4b00722dd40f18b6f0fda061a0f1c89910d23214618849b0d11061e11e8b73030e025459c830b0daa320c657418780722dd444c823d16e61cd439b873b16e22c941828df102673c3c64240c780c200e45ba809516722d2c1858703047a2dcc0128b77056e001c3b1907d16de031c39b8b71115e0c144c18f2f1da63c3c1728c8500ea0eac43840c78f6e1b544168caf1236289462b85b91e1901865a5803916ea08f45b98095004a01846128b77056e3e9472e8d9516e10186774809f07fa459201cc095167200e45a58003144e031a02cc2cd0b9500e601c8b7100b22d6c03080c7144a315c5bb80250eb612747628b6f1f4a3c32030c03916e2228c01285ef0a6a3fdc3b6882080b300e442d80591f7a21242f7405980b208f45b9802516d6025459c804f1062289c6398627194204cc2c88a7710c60f7c1014059847a2dcc027802516d620c45138c730c4e144c70440398f3a08f45b9802516d6025459c873700722d6c3cf804f176a289c6398ca110b6140c0998a2f13ba28b460b8a77040a2c9402c914506920d4442f818703c640ec238405994ee08f45b9802516d61cdc3cf804f176a289c8a2835118e632840998bfb145e27745168c1719fa1c0c0308ca7066e061c2e2846300b1081611e8b73012a2ce40278025176a289c6508b6b00722d6c3c98b6f040a1b8c42d8fbd0832) (ReplayFast.packedGroup 6 0xb442dd40a9968a185c59d40979f5615ec05e90e713c227242f5409383da1aaa03fc76901fd00f654a8b80802b001400a80250af6186401b8b9d1f4617a2019c5670999005e214831d002e0d940198f1911f2304c16d8267007a091437088290dfe11dc069403d802e3872019c31d0852005c1b2803303fa0b6c1e08c508067005c01e8033063a10a41af83650e4a11247384033802e00cc18e8429007a251c1e8835f06ca00540de8097048a026c03f403d802e3874019831d08520f4400b835f06ca024c01e81bd00fd00f618e8429002e0d7c77786e1007a1bea049c429063a005404c809b012e09143f186e1267e301a03fc449213500ce00b8e1d006500f61a2877c8067095c18e842906ca00cc01e82e30e1e301a019c31d08520f441b280150dce07d404b81bf006500f612287cf015a1d14603854b23c243c200bc429063a005400b803d0791005e00a831d0852005c03f82df180e1c3c00b8015063a10a403f82df114a39c203fcc51053601bc680401788520c7400a807f0522005a03fd207012d005e13a80170d221bda03bc0050ff1005e00b8077180e0c7400a8429051a44fc1b381e5021200dc03f8831144e289465089f907e21e9c0848015004a3eac54a8b7b012617843bf86d50f262de43e78a1e8127042400a88630f260f4c50f8c130faa06ec00c407f800a00540128a8b17223e8c30c8b7f0af63eac4dd890f138617ac2f4879b0eea271476380c1045901de18e801508520a3489f81c30085005e214831d002a005c03b809703fa0d94021913e80ef10a418e809306ca133c18e842901260d941af80771ce201fc16d80a880ff0c74214809306be01dc738807f015311241e4407f802e0c742148093002a0a6c037807f02e2034c698409388520c7400a823f000a042403b8c070cce005c5ce8429063a005404d809305b60a1c89f8367015237cc0c48d01031e39ac39f81390b122d9a054c31d00ee39c400a84290136024c16d8ee280ef005c214831d00ee02a407b8ddb18a103de00a8d0100de063477588f8815300143d38b9d08520c741b2835f04462bf41b387d50fc62e645c58cc308f501de00b8429063a005404b81fd00ee0d9204bc3c901520f4203bc31d002a10a4146913f002e010e1be8118802f10a418e80150132025c00b81c30376301c9c6834707960a34771401788520c741b28017180e47840df89d4802f001418e842906be0d9c1b28223173a2e4c3d380171cc608d47778b3117161cec2729246802f0c7421483650dca005c3928efe802f026418e802305d24e3404b8016806f00dc3f58015246500de01b8fbd00ee010c5df87e10fb210b408e8023063a03dc1b2835f06f6091207bc0371f7a01dc0218bbf085a047418e81bb0796124401b8fbd00ee010c5df842d01ee1bfc01b8fbd00ee010c5df87d9085a03dc08e812700460aec11086f904c23532093c31d004610b474487e508ee1bfc10e8ef5227e0d1438b411d806e3ef402187d900ee2efc21680f70fc2047498d812705820d941af824504ca0972093c03700ee3ef40218bbf085a047498d8044823b00dc03b82c11f7a010c5df81bb02ce00dc7de80430fbe01dc5df842d01ee2794849914881ef208c37886ef02ce06da057c2c10ff5028e002882d17390276051878a80ff0d9470e8244808700dc03b8fbd0dc61e2c021878900aa301c7388dc91a86230a02dc3751415010e01b8f8f00ed00de00a805b006e010c0b682970de21e2c01b801500b6010c0b682c102d6059404e89e50c0a1bc49a181a500ea00647168f92808703dc01bc043015e211c2c584f9006e1832021c01500b60b0409380431b621634607811d002a016c16080431b62163409d8c0e808701fc42380428277211c01b4043802a010a03fc127002a016c8af84f1185601fa093c01500b60b0409384f70f021e141e88c9f18c9049e00a805b024e183c4f2858c824f005402d82c10276153c1ab858d0cde18448b190dd157203540938847008504ee147892705ca1e3c41181590c1d027600a805b0bfa04ec0b686ef0f12005402d813b02da1bbc2fe816b262a005402d813b02da1bbc2fe81650a9a027209dc5fd002a279402d411d815e005402d811d02da17f4615411d802a016c7c7807e815f005402d80af004601fa07bc01500b602be0b581650b1613e4377912525d601d42738018813b295429092bd00e901fe00a805b00fe02bc08e809c815f1634509860d149a13c427c82c1269d02765b3801500b602742098005002a016c1608819173a2f0c1e58b4507a611bc7e18b1a813b1bbc27c8c7f013a070c98a407f802a016c07b811d015e01fa08ed0dd023a190c09f40af8c2204ea03fc01500b60c7400280f70b1a2d9c00a805b102e2e7406a86ef09f231fc333809d149a0f2c5e182b5015e12144e084a1145e12d403f882c813b31fc377809c82770054093c00516ce2e7406b8dfd18e6289c02d88171c6620b49b2807f800a016c5ce8b451ff2017c825807f17161cdc5cc40f78b1a005402d860d09e213e4160915f181d02be2c686670bea16fc2508a55091a035203fc81500b63ef403f87cb01ee49a400c407f800a1e845c5831d173a109c057816b08662d9c1e5931b124e199c34781c30b1a1a0c511807f00ea148428f8127096a2b141b389bf06c63fec60b82230f12)) (q (ReplayFast.packedGroup 6 0x1d6c1c2c56918010b0e1b982c286f30dcc0d086170c4e049c21582c39f3610bc24f82758b6a404c7234267830e04ec03b881d061220640d08159023a0c2c1428017082608f413382c30c2e189c093842b065a374c01283d10932136c26a82750cce03dc00286bb1e190b0e1338187023a0c2c1428017047a04ec03b80ff103e06840ac8379058636ac093842b065a2be46e9849907a6136c33380050f210cb62158fc10b6a125c789816c858720640d0818d135a31cc74d8c5713b228f46d982d3046621da133c187023a0c2c1428017047a104c09d807701fe207c1848819034205640c68611070a049c4a589ad136631cc74d8c57197a276451e907f1b6625046fc82d307a60ca419686371d722be41e4838b031e36a415f82cd0586199499182670a420694380873504a10e16308811d06160a1407f830903420de4159c413091a12148af8dd300ea0f24159828b175a05b21bcc23d061e0c34185813b0f36207c40c818d0cda0de411685e9138627645248db320fe0e1443d43798276207c40c8f4307c228dc0fa89850ee1061e0c3828506160474621823d06e60fec18488190342419443785a70c2210042018127085e4eb423489ad0cda32b20c3c0ff061206841f58413146621bc43483c9029a063c6d48611113222bc11e85a709f20de42348be7030d0de61f58869113208f44378a33031e0534184841307920dcc08e8379051613da27cc81f103219b4776887689ef05b423f8c1486f3184440f88191dd201d409384691b5619b41bc89ac89bf11a403a4069915e01a2263c8af08ef21a4433846919090ede1b480fe8533270c4fc82990bce17941214299938625c41db877905020a62236c291258e0092235c5d119d90ee6628870f09310b1e40f85e70771090e3bf85e905021604163408190aa270c04084df0bd102064e189c5075a0c440a74013883e02a404088990025086654a8b1080271b846048013111a222c37c8725259502060548081083e3e5c446888b0fc62ae46644081883e1b8405482830482090c18a82b71812040c2358691110208642678cc9019e2ae484889b917e215040408bfc88d70a0c1208c0911221f8c3928afd0df211dc0228cc884333af46a18cc883ff0e0410c846c81b318742ba88dc816f1be437f8763148d02a606c80a91682047405b883103fe0364054938f168102de15b80d901522d049c08b3f016e2d1459d8a6b00ae13d206ccdc9200e28d490640a9967629ac15b80570af603645138a25145e33ac05b8ca113860fc44ee8037168a02a42f48fcb1d8e1e4c431855508d614242b784e31b32131a06cc11d0fe620b427b87350e7a0ad41b38047808e2c7a05bca2f13ba289c4e18c73056e28d46128ca91676184459b8e850aea199c2cb92610b32078c59f885501b217a42f580b709be05340178a3306222cd20f1d11303c5036615b885519522cdc2ba8c250c22289c6398597144a0fc44e1892f13e62cf4030866701b113de418811c83ff0d9c451870f083e13dc34d8ab903720d8c1af845d03fe0c14655824489ef107c45187d5111513d62bd8799107913ce3ea8ebe89e30c9c1b682ef00062c6a276c30b27b913ae3768241194513a64168a2718e61432179c50f0ffd00ee334803a82bf057c1794425806e109212cc37304b104ae339812a8847104c211409d9f1e02721c1c85507050256372809489cf177c35144e58bbe198226cc5df0cc5134e2ef865c803f177c00f41718bbe05c2267c5df0cb513262ef858e897f177c27d40258c1a009224cc609004905b60b68024892713cc012448d8c860092242c6470049120e3258024890317f4012416582ca00920b5c16b004911fe2fd802488f71914012447589da0092234c6490049118e347802488bf1a2c01244498c820092221c63d0049110631d8024887713dc012443789d2009221ac4f9004910ce2788024885b1634012442b8b0a0092214c85b006e3d12180c85b006e218a01dc613060100ae015803a884f1874298418190960602212c9650275096618a825888470df460f441187b62012207c41f105505f60be813a87eb212c83543ed86fa29021e3c41f1e650f0e42985c6876317246b043ab8eba1a9a1c3c50b0ab50e0e2ba875486ff00ac3de42c598b211fa137c0f504dd043616284c88003000408642b9914a0ae21bbc53b01ed06d637481b4805b00b42e2435b8ec627ba1abc851178d0d2e2418284805f00bc2d6431b8836378204ac31b012908a67128228868f1d5c2bc43358b460cd21a2c3731b3d0cde3e8893e86471d8c9fb431f8e92147218cc5c9182105be3b4816e85ef01cc8a64055852e0152088c32302210ab61568772839f073c0d042efa6ee0a12176c4bf03190ba68ef81a085b72e8c09342b5974a047202fc05f03490ac662b84a50daa3c3471386870b72215c2e542918c0e0092146c60b004909964e9883a84c3183c012425d8e6e1c6a12bc85310f508fe01b8b99027639745c54005800a43fa119c0050c31060e00281828013001400440cd800a03320fac00511ed07b60029336837b001492841bb800a4ac20dbc005251506960028b2e834300145bf418d800a2a2a0b3c0050bb905660028b90827f00145cb413d800a22ea09dc005173904e60028f74824f00145b2411d800a2d0a07fc005163103de0028b888183) (ReplayFast.packedGroup 6 0x76c6c98a0681271b741bf40818e8a1f5a013c09300ee04ec013823d1952056406080f7012604fc3ca87970daa009c11e82b710aa02040d081270c2615d407b818d046641d48238333138e24bc1d689ad0b32122c0bc853e8127009c11e809302b2020406082b70fe603dc36a885501f507de28c8e6d230507ce140822703e5031e45188250dca1b9c2078a79048a031a049c233004e08f415b857b004e08f4654813b02b21e643cd808101820adc0d0813b0c2e1fcc07b86d510aa063449789e1146e275c4e48941002a17ac0bd84dd012503ee0d081270c2615d407b823320ea411c19989db148a408c252838681831b84013823d018203ec3a2905f05b21f3c37c80ad09661224406825b1d5903ee06086e1004e08f403b813b01f607dc37f822b03f2088415d8c0484571b8437f80fb056e20a465484c900da088403782bb09a621ba0fbc7490dc222641df40fb8dc21d2c6ae883b04762ecc37c87e308e630b413580f5018f01141b240c1804e08f41938012804f02040ac80c7024e07dc013811d018208cc87985731c120a644d640c1834218443138d670275009e063812702b2213c4398027050a03ec03b813f018204ea07dc1590102031c01382850fe6049c42781a1031a08cc2b980fb0532275c115826706821aac49482d10a550a664278c57125e1dbc43b4027804e04140fb427d89224e1c13dc1dd10c9099e0d0818d0466197a11cc74b0dc21f4c11c82fb0e62203425986f884871d744098ed310160b9416f83cd079205944128d8d075508c61ba800913422342115c6110c4e01a409d42158dca3d420fbc1590102031c09380f703531b544279075149611320a9c49b092245fc01f842e818f05640a9813b00ee031c1428c591c8e03dc09d81a9011604740018496835321cc0038825104602541f782c2818f31640634155a0be1d1410a81f71b1601d40ae83cc818f054c09d8077010206840ac80f7000a05542158233018e0de418b82c2818f4f9c52489f91942292c71b87990f361e4c427818d023a10a46b98ae10c6e09ec49c8d990b66277c0d487430daa213c6f393390456031a0d4c57f27ce293c4ee8a4b1c6e292436a818d005a089c4778cef070209f4252859301fd055607b813b03422b44524857b1f7d054e0ac80810342054c1f5886f08f619b462c80f70af62b820a9c15302aa03dc370886f10ce0fec1fe8c85093e1be437f874b04423ab40fc8ee282ab054c1428873035210ac23b886f07f632141ff8439000e127c2da846d08ea055423580fe82ab10ac08d8155226e032486a88288353068433681590f6e1b543818153050a213c040818d1b2a21bc09f92d307a61e5c3ca8ae1053229220a9c28502b202047748401023a06a407b876b0462054c0d242318dc21d2c7a941a9834211ec3368ee90542100408e8611109e063436a87b71b2a04fc3ca8e05149225c44e189f9048627143bc84dd05320b1c1eb8414830f120c26f410f906e02d207dc50f0a2a144c6a09058818308cc0d0823d21d2381430885da8103207c40e8819034205640c68187023603ec0938267050a0c4c185811d021e04ec3cd87990c4e03041198081137627645248a9502123324118823c818304ec09382b7047a0684313830b023a0df4189811b103e207440c89bd061226ec4ec8c6120fe207c40c823301821702087c285061604741be83110626049c08d81a1031a0fec92c8249016a035c10b82a308c20ecc4838233021e10b423a846908d9043e40f88190c2637f44d683f1130a41dc2f581a9021d099e07d8127030e06840ac823304ce0adc11e82b3027601dc313837d06124f9c07b82290dc20cda184c81f103a20645258a491d3632844de859912820cbc08e42b3856e08f440c83eb10d221bc457861108d204fc05a8e050bb60472133c18701f6049c18481a10c26099c1f58a3310d20f1c0a688af047a169c27c4267834203ec0938613030e08cc08d881f103a20640ac818d0276005c3c9823d001a26ec4ec8a49012e41dc118c2d120fe3a1c2dd40fb830e08c407d886f09c903ee0c3823101f608cc13381a107a60fac8af813b002e01dc30b823d09b600140fa40fb86120a14185837d023a28c407d917f22d6127c39642678462061c184842b04ce0a14185837d023a28c407d870884cf08c40c384cf21d204ea118c1870612099c24682b3050a08c4185811c84cf061c133828506160df408e833509ef02543588e8884cf061c1338a3309cb04ec267c38100ed099e1198611103e20640ac814d0bd6270c5248267195208f47f58d95027d099e0c7814d0c22068409d801709ca01dc11e84db04cd0de6246848500ea087c992828b25362eb40484267800a13e2102c66d0775061e40f881d061220640ac8187027601dc133837306f218441f784cf024e081415b8c09047a03dc4de8497949211361198f0c87df0dcc7cd8335085e147c26d86b11d120296052805306e61b9480986f301861134266854d09610de61b9813b06120de41f78823040a3e6c0818af1085d08164118327027603fc0d0818d024e08cc0b3820500261d1411e8803077627643a74205989e208c4638053040a033c248875b13fd0fbe184837906e6207440c818d0116014c1618127189e125c217917f02ea0fbc06193ad0c6e0a1407889ad062211842d5449782ce))) (q (q (ReplayFast.packedGroup 6 0x4af4526848126410de631285130b3d0bfe2908689031106f609d811d050a0f6415b81bd075e07640d042bd85fe0f9c14782bc86ef1b8c0f08361149a03ac1f3939e81d707840ab83750866457c075807486eb4bac4f28019085a118c1484361887644944f282e486b740c43748f8f0f1210ec21a8433149a006419ad15f015d0ac637487db05610c4e189878886371e247248313886601d2184c8771b9e1aaa075c1651b62067421680eb086a009217dc42d09310b960ab842d05bf10ec16cc45f05210b1e1f383e91ac10b165128c570cda185c0bf42c388660a4215dc3ff270d0ace39b8573195d0ac621d878883a30144248827b06b5068e93086ab0d66122c31481a303a10a9662c836706de228458942678e721cdc0d241c1864e316404f818904d6099c0038831145a28945178c1718ae0fc467989dd24fa0a940e081831b761a3491441c1856249c45c18b3317362e3458e81c121d21cec3cb8e530f2a1b543c3847b094a2a5480f86690bed0ac695f884f1d724b4c91387cd03621b5439b80bb0f820162152c831144a315c5ca8b7b053a4afc7ce86731eae08fc14cc47b21d1099e04f818904d6014c62c849d0b9228d41628735105e289462b8267172a4afc7ce8281888210ac361426784d620bc5128c57145a305c01b805321461b5413387190942132c2a9828104d620bc5168c170daa1c645088a250f261ffc5988ba105d60ac2140cb9b165a013408f400185d60002135c32706d6017a133c7b70381027e04f843c84bf0db458e8b13162e2c440a3c6731cb9027e0a3809f09fa16c437292ef10ce21bc21c90d484570ad459e8b3f168e2cec6c08834828f316402e85b11aee02fc11581470d8613f40c18fc1087a209437292ef04be06240c192bf006e20c45128c5725a6199c7ce849884bf00dc1b381bd045e28941af8c57080e354a0a3c7631756097c0a38c59017e08ac0de849d1062037c133425f86ce16c43728d7704d644b497788250ec60b141b0825f18e109ae05f822b18b2017424e85c9037a037c133822f1061099e0c18a2518ae07346dd422f905a0ad412d837684570adc62c805d015208ac133857b045d099e62c86b6845f06241338c590152017411582b7002e020c117826a81072e3c0418b5084d727cc643426798b202a402e822b037a114c054425b86da2ea458b405d8ec63164028805c845f0c2c8ed422b856e00dc09d8b9317162c6c5cc857b06da434c18581fd802e2d5a0e0d0b31735066e52683ca8313007c013c02700ee28d409d409782da1262040c07300de1362034c7b10dfd007e0e08069004e22e404089af0312009c45c808110e204ec0ed81e1003e0a1412d8097083e106c21f875b1da5025e0f081df0b22025c08e8373062a0d342178217018643149778ffb0a31025e0ac80f70daa078407f88b910e204ec1ec89a9034a15cc0cd4081804e28d43088189004e22e401b813b012e08ac37087450102357c712823d03b6116c22c830306ce0df41b9815701fe0474071867d1b5a21143dc89ad050a12844c28df5075a053442641578886112403a409781ee01a401388b902b215b43ad80a710260bf404b90070fe1025e94b80ff0f4e26a42b686d502761e643cd80370c22063429284f30a9a08f4086822f090e05d42248e090c6e0d4433e89ad1232315c1f8898510fe407c04b83ad0862055a0cdc0e306d213b20c4c069004e06242b281fd004e06240cd875b045f159445c8d2d10120c14181854d00ea1484086422b804e159445c87d110210626034802702b2062436986d501ee08ac0cd874520be12dc82a422b8e8a22e40fe856b0e5e04ec1528d5e831307042b981888383049c0ff80268313009c8038069004e062408e85d522fe07040fec8b90d9a112c74841c1917214845f4875b1b26202417e87f083130f4c034802703120a148af8227034a4a5c07f801f01c60da430885211b5a26dc3ad89672099062619383d31c4a01a401388b902b20e6c1858857135a25740c481c101fe07841be8ffd1e2a0c0c00c8405022a23cc0e341c1a7ea340c3ae81a483130f4c45c8c850ad6194c36681e1135203fc68181a480d3009c51a875b004e22e4074813b00d206244738018831322e434988a7014d01a645c86e11abe174c0ed81c319223bbc034824f0df501a611d9036803f009c45c831d0826007c034817915f20f240b2818900ea0c0c143828b09720064216854f0a920a420c4c413063a01a41e48af9117201cc2b5822b031101a6034801708260c748af81c107a2048c2b588b906be0d94222844704ce07f43664227917208ba00fc027003e01a400b831d1172089c7d9875d060a0c6c769426785fa0b8c4074227a2be22e411382fd0eb6364a113d15f0ad601a400b813b1172099c36681db0896089a133d15f08260c7445c81fd088a335454881c304b71d146af41fd8ad6364c407931f0e8a1fc20e0d15f0ad60f9c209831d117208ac14d81fd03820d94223811903861b32115c2fd05be203a00fc02708260c7457c83c9003e0c0c17e818985363c6444d401f882622e422d81df03b6007c20988b908b6076c0ef822703121d6c405418981360c7457e82df06ca0f340b88188844f22e400c875b1a5907e62b2845f0d9905e60b584630796209c24c40938db6024a07dc56d1d2103063ae88b9060a) (ReplayFast.packedGroup 6 0x1a5c1a08876831f28d40708b7d00f62d8c3098b41004a1db437182251ff2040459640e180f6009451a80e1000e063c0f5837d0f460fac18e84230a3a077452390e90dfe126c269418f81c22144115866d031e39741158b29092e1cf428b422b946a001c59d82e90a2a2d320c7c6e30e923f9472f8ce10fb6126c2488a47097e1e3a070c07b10a228d40c7869701c219b443b8a4b149e3a6c48789dd020a19b44288e5d16be15d405540e18d2e04140e780e0831f0094371810186461d8c0288d5d0df209f42488fc280f728d403d8b7d16820f1c135829918b24afc7e6407b946a0f1c080818f00f609ac02f9003167d063e7d48b3b05d23e741358e1e820300941be83c70f4613442988735148e1e2c3d380e19aae3e7203dc02518b212742e892bf00f62fd41b2402581c20fec124821f09be009458b80e102ee2cb41b78249042e496406b8373062a28d45be917d16c60a6462c8a6d257e0d5a070c02501c2040408cc215053d040601280e1146a2c5c5a08da7144a315c0ca8b8f0d2e213c3e6887681c328d40128b7d162e2d046d38a2518ae289c639836d12b62d8c14c8c590511009651a822b023205dc92c824906e6040410b821f01c210b40c38c09004a12642a38ab90e1e389499a40e18456046492c81011466092410f821701ae0dcc0bb8315146a21440a380e10cda063c72d88770e7a292c5918e9b1b6d063e3d58cb116561cf40ad40e190a229ec5bd8b111f522d7459382e9169a15d41b791051c663f5c512861b18ae1e5c0708e4e828f0fec371886f1e82100c28d84d2823328d40c781190a06001c4188a2518ae051c10a905b05390856519831d0a3a05ac8748187090211fc143828b003205b42548214828f28d411581190a0620c45128007031e07ac1f5831d028e0ba439e801d164507ae14e8b4d20062c820a3c22b0232140c4188a25031e0fac18e81471cb600746584147946a08ac08c8503000e14ba08cc18f146a08ac1238697020a04643f6835d028e0ad459b8b3f167a2cd441686d51cba28b451282b30cf219dc60b8c5706220e3c92341478fda1004185814705760db46d3846f0926289c51283d507ae0e7c205840919fa27e462b8e3b0e1a44c4228841503d60acc8368b8485772c5415d8b12828f051c5af44018fda2d445a48b4f06961cdc36a8a2d144a305c62b84d9248d0d763f68b7b16222cec5ae8b7926a60db436a911a85771b5415941198ec60dec1f5841314660c7428e8da90d2a4e7c78b829b270e08d40ae8119206d063e51a822b0dc6063c16181950a06001c9518831166a2d345858b2101c6289c39e8c7319fa30e41bc82bb10de18442cf8bfb1b46119c01742bb87a6321424d835c832b1b8c3b18ce10436061c294418f946a08ac428818f0a06001c418852f144a19b462b887705a221ec72e87a7107e184c63c418f8dc61d8c67086f90436126c24882bb270e21bc0c7819514661a549e586df080111365888b3b18662d72115c343089a28d429a8503045514d604f844d8dc618fc1a18531148e11341e6847b24791136371863f068614c4523878b0f4e134439a850306ca1132298c49d20c511361a1863f0a0628d459d804d1f9a2d343d3844c853318fc26883430e6a2d0414f8299089a1e9c1b243af8dc60ebc21d91248a5f28d45888b3b16ba2d3407185751cf243a2115cc59038208aa294c2bb10dd147e7128ee48a3b104c64744d98f5a136443b451787360b0c4288e5b0cda20b43da87b3242a28942e583f1035e2a5228aca35078a0c74161882d0cfa15ec5128e5d18ae0fc460584fb16f10b0e1f5841314660c747858f49191e0a5402a82c28a1b0db458a42c382d605940b6842d003201d437787890a9e0b0a285cb0d06da2cda284c37b08d500762ba86130039141680f85ca8a0709dc02f422f9062023c11744ff8a6e2cf227dc8510cfa3a1c63b82d1080e172c673804c85eb15cc59b40b381660d1c8e28f8905e913ce6d28895138902ae30985550b2e19a47e58995011202aa277c995005d119630982258cda15d44288a27144a28bc3a98c731386315c2ab89dd0112165c2f482d10c6a1194112401b944e006c5124239894e08e436f44e58f8e19d2044c625011111a6234886e89bf061c437427f894612f41d2827f0f76267427044dd96f63c345bc42c388d20b0a26cc6790cee21e415982cd0616172a267cb7d17522de2144c85105110efe3a286e1077e2fa21abc10906ad132e23a852289731e9c05344b782d6118c24c4497969e013459e4493a57e2e9a247c2f904b90a9e28682a68907159c24d848280b306c402c446b8dd21d5c2ae42f385e611aa244c57310f23a1c02c44838866148a23ec667179111ce0b2807488d70a9c3ff405b80b61f12070c5750d02105430f80e088b72d847f58b62812f10b404b4453863a44f2226c6e31f1e39240818ee90dc621bc1e99157093e16d406b835c80730c3401c444b89423cda223d3810311111637784ee87970f2c0b587ca887f1b84758441b891e2d1a200ce41097d0b6624982d887df10cc01243d1904e08d46c4436590a219b47eb435d8df21bfc39a820708f9010e21d82908047008c160841304820d740218364879b10cc3c743cb820e3e3c0b64107886a041a03cc9ad18e63a6c1f889d900f10f1e31f809e876710cc98643af851e)) (q (ReplayFast.packedGroup 6 0xaee00e89ce806b007401a414b803a052a159c01d07590ac600e907a855700744bf429d803a41fa14cc01d06810a4e00e89a4851700744974289803a2712143c01d1d8d09f600e8d1c84df0074678426580362a3a12ec01d10ed095600e8878849300742f4423b803a17c2115c01b1725089600e887a827b006c09e413b803604ea10fc01b1689085600d8b1a83fb006c5b341f180362e620f7c01b171507ae00d8b8083cf006c5d041e3803610120eec01d0efd075600d8b308373006c5ab41418cda05020d1c01d0c2e06aa0cac0190dde2f3a0c7c66704c1061e43081f0830b00741f88c571d0e17e20bbc01d144a315c41f861107de374a0b9c4a3007104ce45c87cb1012202c2b2813282b7141463b414980362e4c512885703f9051e00e814882270ac408941438f4e0d6a0a0c01d145e27745128c570c2e0c22057c0af003104ce17e8018810f007404389cf05e5046600e8c92822300744188a2d1422289c6398a250ae60c9415390010139043e00d836704d60db48258347064208ec23586ed0dd6339c137840716362c742788b1719f64a42080c01d0c4e0cac1948d091d95039600e83e10c6203944e640e194ba379c71382cd0979033600e83e1194e06140f8407b80f620b205dc01d0ae6462c2f19046813b00744188a2507e2315c743886a80f70034513406d91720c141bd802504c900de8808156803b00dc00dca350036419400d801d0176007a00ec01b115e32dc03d801d015237b200ec01b019a02ec4578cb7098e01ec135806d19521dac00e8b951666045c5c6857b1cd101b600d88af077e033405d88af196e131c03d809d083e30946f880c7190a148403684c91839033605d88af196e131c03d8b2716764d4c5bd836b0af639a41df8b78817722bc03d886910ce050c642409d84d600745ca8b33022e2da45c685751cd100769d98b2112122d3c39d8e5a8037006c00e8188808715ec0d0901b024d007600d8043188608f4124821f042e496406b8373062a0fec0d0886f068618440c38127028e15d400e8dfe808702746128c05190a14847428899083e222c2a7807b00862ae43708eef00d9027600d81890036047403d80bb036e006c11e885104661b8c0d0818d07d6104c519831d1e9221bc04e814d0c223ba43d384f9024e0d047ce40bb803601ec16181b68143292427d407b80f61d7405040b58ce612d441884a1144a390c39540a1860a22bc0998d2280f7006c03d823d184a301464283eb0a360bfa03dc01b0312006c03d810501ed01ee0f7807b003608cc0d08127027e05dc08e819510a2184c2ed8dd080f7006c31f818880c3119441640498a1a2cfa012c1db083a117200dc01b1886006c0128043946a226420f840f1116078c7604025803628d465480a9113221cc84f806119a6107c012840f037200c41be816700a609ac4188a2507e2199c2df874909420122012ce851132107c44580251d4e22641bd841f1d0a222c2a78c1b177e219c55c81b906be435422c877b0f1e146c642402586f60fdc742401b946a006c5cd8b83004a0fec0218b6900f62ccc39e92590492035c10f815b09bd01ee0bb802480870d0c012c01b146a00949388215004a006c51a9271063a14745238b9b168e09ac5998a9d144e31cc39e8b8300862da42ba861312b639bc58e848706fa1e8c37f4043804a006c51a9271063a14745238b9b168e09ac5998a9d144a0fc45168c171466104c1f5873d170614c45ca8043171a02ec111886f175a044405040438dc23ac408181731529009600d8b47146a2e6c0828b8d004a0f1c5d48a25042a2d6403d8323030e334c0218639172901ee00d8a35004a2d1c5cd8b83020a2e3439b83c716d22ea45138c7319fa28b460b8215022e2d645498b1d032a0db40718e3b08de2e543f6907321a60de415580bb0692079c238402580362e6c51a8b83168e04145c687370ec60f1c5b485750c262ea46d18b1d00a2286200dca35004a006c1fd810f012a496412480b501ae085c10f80ed092a1be439a882d144a315c03d8469105a289462b845b1f3a056c7d4407b90de11140c387a71f39006e0128a35003603841be807b16fa03340808b8f023204145c38255248a2b82080c6e30586040414f407b803628d40c78a4b19d6085403d8007166a3fe4590407b946a009400d80e100f6063c5258ceb03aa243c10a87ed149e277474d8a4906fa046c1918763020a01440f5882d17520d2c15a8b85061641ec91382930ae62b1408489c509421b4c9c381dd0282035c2cd84871c1a068a0f5cceb17522d7a0eac6e30586075408080070695063e03d80e10036009451a8215031e001c9518b35164209ac54e8a2d144a305c1f884c31c0a07ac14e81d5092d07ae3d6837d10ee21f440a840704ba088c891836283ab0df41588e5f1c4a0754772418f946a006c10a807b004a0c8c0c380430d2e1fb46f5404388ee041416186e310de32141fe83ff087210cc1898f41261a4b8475183d1008501ee03d8a35078a038400d818f16f6041410a8b7926a61b545d48a271a2e271203dc01b146a085403d418f804a1b8c080822a80c741fc35586af0a56018c1f940e180360094215847b1e6901ee59d804d1699006e0128a3510a201ec0708b7d16822d8c33685750c26063c1be80cd03d62cb414f8ff907d60c7400d41eb950e) (ReplayFast.packedGroup 6 0x1c0c3f980d5004620c4513805b18e62da4549831b168d008e00681ab0406086c06a8831144e32840118b6908062d1c5ca8cd31c660c043cc832f055e024c1444023906207ec4188a2507e2315c5138ca10e8a1b8418e8413035e0c041e98af9079205ac69289d30046006405684af02d906be313931714e63d5c339827d0f4e0b4c05681af1e4908c6209831d0e8a1b8421f842d09d63bbc1be81230a32374a101c0d50356001c93882211061016e30b8a2f13ba33cc5128c5719d619b4162825d05a212f414e910b00b6080c1dd421b894e291c82f41ab801a03544188a27194206ac20187fc8357412c41881ab03f704ac59b41ab944e000c110419b8f8e0d6c11c905e81ab3164006c0d503f6001c006811d047a049c00f81a10276189c142818d0356292c5248a4f1d3632848a289dd06020f4c1ef819a83570a140d0813b0c4e03dc0c7c477058215d433681ab044a0b444eb85cb006a1aba006c1fb01aa1fcc0068b8d16d2079c5c18a9308062d1c599927110621cec23f8a27145a28bc21c8c73197a305c4ee82af07a6220c0cd8b950f323efc8ff863706a211c4210895905e100360fd800701aa1fcc118818f16f22cec0f58a7b169a2c9c39d882f144e28b45128c1718ae0ee4160861d0aea368c006418f81aa07ec0038231106228b45128c1718ae0c841df81ef03aa11dc39d821b031e20c2190c0d503f6001c118812b1061092e5128c57145a305c071824b023e2c1a118c1fd16ba2d7c5a48b230e7620bc5168a25182e315c08f8b61144a315c0a082c083f703540fd823d024e0474118801f034603da158c7f30562292c5248e9b0637256c00642b18cda189c12e80810f4e03644ec41a38dc60c140d0813b0c4e06343ae82330ae6041c5258a4f05323a6c48789dd061a0c3c542808909dd041e1cd81070102068c4eb4231834204ec31380f7023a1d7414281bb06160f640018bb7147a28fc2008a49040e27ec06e8c6108ee33840ac80050daa2b4471382b1081208c20fdc0d503f62e345b481e717062a4c2018b470a4e20c45ac8a27145e31cc650914513ba0c0415783d31106066c5ca8cd31f7d066e3f9876d0bfe143c28986ab0b2e199c2b88575033509860fe8003169107ee06a87f303f60e6c48b8831144e28b45128c731942305c62b83f1199a09845bc8b3b03d6345c1f58fbb064a0a541608c4516f61e6c7df848906a64f3401c42c18dc6041a14acc730c3a36b400641078826041a130c0d503f6245c4188a2518ae063c0958160831f104c5128c570fe61db43718465020f02bc1e587a71ba64c6c12e8433085a063a057c3cb26361e2c3c4831b020e0a5421d83e9015d066e1e58261086a10ec160819a83f703540fd883104420c8459b812b043d0c864188a2507e2315c185820f03de0f440fe8ac504ba1c4417f4221969204ac0dc41fb967607ac1078b4c81ab0354682801e830308f40c08321003d060607b81a102760a140018a4927ce18fc0ac40d581aa20c40fd8b8d03ce2e0c54992711a0a2e5436a8799030208820fdc0d5000e20c40fd829087732de45bd811f164d08863ad849d08563c4c37c88250dca1c040b68a4704420f9c1e741fb8eb6127418e84130e022eac0fd877c8523289462b84c304ba3414484421b80b208aa0e6c82f145a289460b8c57023d05065128c57028105860f783d11e1a08aa0a0cc970cda185c168849681ab03545a3821f16763d5c6828e3081ab03540f381ef07a220c45128c571e1a341411540d5860a1d741bd820f0522104c18e832101aa12746bb85b110621c04517821b19e6073493e814117062e5427a80ef97561b94686816d18a1035618e84130eba35748e881031f8603bc86a80d50df2058424f83aa86431d743718ec51aba474424f83ab02c2374a0a0ca2518ae0c7411282d109ba125c0a08611065a0ee2148c20f0eba2d345ac849d1d8a24247ab40599c4e3c3402c8de6816b0c84673405588561ba4209831d15f23c2c1e4816b00aa05b414a8c7b0522006423c8f86803b007405a4063803a018a26cc01d09fd0c2600e84f284ff007413f4079803a01e212fc01d04bd020600e83088037006c0404231803a08c2162c01d0589134e00e89428913007424441bd803606f2268c01d1e85036600e80d8898f006c278423f803608fa25fc01d2429005600d8014802f006c00b403d803600f206dc01d01b5080e00e8202897b00743a9417f803a05fa24bc01d107d06ae00e81aa892b00745fc411f803a047a249c01d1cad06ce00e81b28307006c0c1415f803a057a015c01d0055120600e92a682fb006c0be447f803a272a23dc01d0bb511de00e911888df0074743446b8036429a234c01d1949119e00d8ac8864b0074192442580361092228c01d1bb107d600d81f4888b00746574439803a329a168c01d05a1103e00e8e5c880b006c9594403803635b2200c01d13990cce00e833287ff00746a943fd803649921fdc01d13790fde00e85aa87e7007483a43ef803a13821f5c01d1bf10f8600e92d287a3006c91443c5803618021dfc01b24990eb600d92668147006c051439f80364a121c7c01d1fad0de600d8eb286c7007437a435f80364b8a1aec01b25050d5e00e918a868f006c9014343803a344a1a0c01d21a506b600e81ac8627007489842ff803a446a161c01d1815)))) (q (q (q (ReplayFast.packedGroup 6 0x36006938103120034451803d0f9e1b843a280ad0df212cc404403d801a0adc2bd841f2702005c45180a900fe07bc0dc822b06161b541448e6913760754182837b200e115c22e803d068e064c0848ffb075501fe803807e819f0e7c5a48b0b0aea38d203fd381002e0adc418805b944e33f4001870d169a2d4433484f4809f187471a402384c22cda006c00d009e22e40be81db00da008c10d841d01321d143708519140e457c181807502ba05544264023801a15b4027806d0176014c18f80f500b605f420e81db004603540cc81750ada014c18f87450dc21fcc41484c9019e034c05886f9038e121c33381ab00fe065c14241ab8af6099410f81b903fa08ac0ea821506be0c2c92489ad05160f544c286db0dba08b4260407f80fe2cdc30e82d48333003402788b90dc203ec18181ae832f047407f8845024d05f63a286e104e502ee45c81e106fa3c5405d8099083a0454012845901720c0c0cb822903c502ee3a289d3143501fe107883114de06ac5a4404f80fe013c011800d00b604ec093861d047a19f445c811d0eb602ec07f8dad031226b409989851352076c159814d033102ee45c929703c205f405d81bf0312066620b875b2636093c380849b09220cd2060c20b067d01fe0278023001a01fc5c68b4703320304599873b0af6079c2b6875b03fe2da430e929f1b4620cc2438b1d144a043494b83f108f906665c6857b03ce22e40ff8b690c3a066458e8da30e762ccc113830522be104c956419983ce07fc5b4861d0eb615b494b817d09ce152c599810d0e76121c94f41179062317412e407f801a01fc01140e98f4e0e3a03fc8b91062289462b84b91f39013e03f804f004600340ed88b9050a04ec08e83d9061607fc093861d186a03fc70892970036070c0e2837d017211640cc81e280ff013c011800d01d2079c5a38b59022e000c1ec8a2703ce2e3404c856d03fe2da430e8c3510662c7439d85d700fe2cca074c023001a03a4535821f167a2cd40ff8b37039b15d430e8fbb1062421c1558a2708224d9a074c04f001a008c07481ff041e07f42ba81ef03b619f40e686111352075439d8baf1b46035c10a811506fa02e20e6c30b03ba0f541eb81ef066607f41328e11039a08543b680e31352075439d8baf1066186c5138a25069233f44e183f11b3230e42608c5f09c507760ed81fd03ba18448408c3501ae08542eb929703860df40a241dd8eb607f470881cd042a1b8c4a740e98fe606e453781ff169206ac418404f809e003405dc75b02660622027c1dd0c22008c006856d0eb607fc027821f026606e418581e70cfa07f40f781cd0456175c36a80ba809f008c00681ff0af6077430880e9168e2cf459a8b370cfa3eec84382d5096a102420582ab0946013a074c00d004607fc3ad88b90266073494b80e909cd077600681ff0eb6008c0998e11039a2d1c6658fcc839b07340f38b59163a21145b441cd8af60734185820f04ca07bc10a81fd075a08ac33e80e30daa0d5c276829308a212941eb83d5138e0e0c20a41cd92123f320d7c51900e905f645c822722be14ca01bc42b087d008e006802311721d14370856d066e32ec00c81db08c600dc36640d58e8a129c51082ca8047003406a802303120c7437183cb06c22fb40f68019124e4c6c0ab842d096d02be24d849122be374c9898165263a05b2011c0d500b600340be8b4703ce2e340578b9500461b54599873b19a620cc5138a2d144a28bc6398fbf182e0fc4679830d061e47fc6348cd303ce2da435281cd163a31d40718cc10c5e069c01785bd132905f606a800d02fa20c45168a25182e315c59e839b015e2cfc011811f163d05f606a805b001a02bc0be8a7f03de2e145af85731f7620c45138a2518e632844fc8c5707e20c941f5879b08de0d24033886b0b06263c7b782c9039a2c4c6608c2f09161b6c0ee417d80b603541cd800d015e008c0d781cd03f6085420281d5075a08ac071873b0daa05f44198a27145a31cc67e8289182e0d7c61c830f0f0e144401741fb801a03540578023039a016c2b6839b035e22e46438c7319fa27e44188a2d144a28bc1258c1718ae0fc467981fb0e7630e408f8b150ae63eec6fe8cc10c2236fc085802f09721e1a0fdc831144a315c0d7839125ae410459586870d0a3dbc2cd86d50b9630bc16481dc839b22e494b81e11c22117c231815705ee00620d7cb2316c21cec0e640af8dc60f2c1b08a4d015e4c6c3e5842d096e110c0cdc3af02ad035606a81e7047a2d1c1078b5881ab003406a8139003d035602d800d01aa087c0f78405037204e411586d510ae2894419873b1352075206ac8b90eb615b46438c73194203545358b37167a2cd417a88310902289462b83f108de36bc43582a10f36055c59f813303b6118c36640d5906204e44d480d4827322e43ad856d0dc604cc37d81db08c610745e681570d9903565138a2d144a000c60b8c57169e2c8408f8b5080b707fc0064023860a089c45c915f04850036011800d0272008c06a812700b6068411e811d031a04ec00687450dc20c14158801e80b7008c006805b0273086c00f405b8336007a011c7f300462cec0f58a7b00b603545ae813903570a54513405b804607ac59d800d1062289c00182311699008e011800d01aa016a049c46f0b95016e0f3874503fa1b8400e4023801a) (ReplayFast.packedGroup 6 0x43ec0288017063a34348c38edf1f862efc0ca4051800a01440f581ef037207c41858737175215ec2228a27144a28bc63983f113ba00ec02e81fc80a300140288b79169a2df400183a680a3185c002876300a20174669806b105a0b6c1a580031cf602b653289bb13b228f474d803a80d7289c50c8022801b00140c1800d006b2cf45a08057081d00360568005030601ac1cd800d14f641145bc8b7d039e2ea42078a2d144a1a1c3428a1118ae01743cf8363122e172c23f8086801b02b4035800d000a060c1cd800500ba245c3138101025620b405d8a7f170e489c14c87f506c60c4c1688dfd0b960cc401a84928177189c0028ba9150e1f3414c8ed50e161c141ab40ad800a02360c183d1047d01ae00281830236017407a84cf01ea20b416d834b0c4e000c77e89bb13b2292451e829d18c20d8c74d840917f616ec829400d800a060c006806a81133f340a0904481031b8c3c5828f00da123424f84331456148a036c4731ba5003600688310ec603e448b812b000a20c45138c73199a32841f58a2518ae28b4508904516fa073c68b879f010e0272035c0050093060c23581ef03e21cdc00dc3d1071d00363b180f901ea20c2002c01b000a0034036805f0092018e13b83b70239012600280bb0037006c0c48005020a086a00dc005001a041413580a9001a0014082826b0a060d9c0038b350452094c8c387d104823f0c25780ac800b006c80380048037003400293810152006c1358188803700341b388a3083e0c147f4845d0326006c7ca888c80370c14451938f01a24c7c34d4005801a0014024811d003603fc1b489a90349006e0068367000a02343d1804903121d6c2eb8e1103fe07840998139022a006c0a2851926810126002800d009226a428140498236012410f8b3d14d6001400687f3011a017c39d81ff166e20b403d8a2518ae018c333929680c701245a3800504ba04e47184049800a00344d4826a805f104c3014005801a00bc09d811d047a03dc0d0800501fe0da40d28181024e038c3138dfd11b226b41428c5703464f9c0ac4005805e08cc0d080f7047a047409d800d0092001c1428381024e189c0318159000a06a4194879080c7189c3ad87f302ea063c0cb8a488093046c11981a1047a04ec3f9824700ba03141b88127044625b431389e30e8638e40ac81a3050a0f6403187c303e900be0068367005e2cf40358b470a060c14069875d16122cec779821f14d6020424e8ec500924f9c525890f01120c7420980bd152a03ba05ec4130eba042486a8baa81130034281875d093a3b1402482ef011215ec05e8485091a037c03a40bd9aee00341b3830501a613f47e08e470dca11b424c92ef0a8e389486a4089a7ce293c4ee8a4913f2292c48786d505562b842e085bf1c8a02f418881251a0e09fa040cb3b1de6087c53582f502ce142c0958627105a0eec1ca890f1daa1c2c2df406b968e2cec1c08ef3043e29ac00683670fe60bd459b82ab0256189c41683bb0e763a6c4878b1f150a37f42e085bf132a0e1c06b81090e1634a41a1402f801a0db40178b11163a2c4c339800d06ce09ac18280d306da298c10a875d00d601249f38a4b149225844878ca1098e10a43cd879906b20d4c48180810af602242b9850a8113207c2c8849d0e02081c9b48bab067a1b941e9816d15f1020657081730b7d01ae339800d06da298c10a826b0eba0c143f986e31c8e142c2b981010c4e0a64168810700c60bba017c00d070201ac01781e7171a2e0c5b4846719a62e5408086d505260a2c51e89ad06020cc42cc402f801a01ac13580c504460e0404083d103d607bc0fe8161075a08ac2028a4b149e1b545708e9b1c6e2774390830d06560c3c04484a3005e166a040c00d04d605bc0628235064601ac14d805107021d7418287f301020c7420989170262065c4ec8a4902ba31147ce4131879231448af816b026205b2040c00d06da1fcc0408a7f16f22d7c9138b4f06f2040414c82d100c50206006836d0fe60204524814914f62d345bd8d1716ba0aac36a8e2710ae28dc1f5879b0f3210520a4c1491b5e19cc9f3931700c505269f38b508103008c0018b4d09862d4491b810115c101ae13580c5046a1d741828b0500a20c8c1b683810fe61b8c03581e7171a2e0c5b4846719a602040ba81970cd226ec4ec9077158a381c08484a10aa6074426640819526079c11a88d316b205540018a6500f619a44dd8707158901ae371826b0eba0c145828051018a0c8c1c0814904ca0f440f581ef03fa1014040839b02ea184c0c78a4b00d60a62040c1fd04ca1db411a83050fe6234c0dc81550616184c03082991f3a02043828fc913b105263b6826b07021d74182836b0fe6052453f8b7916be489c08086270a5a0a643a08ed501020b444f889d713da0c943e2414984d61d743f981490736245c0ba81971376292431a8f9d18ee1f0c16785ca832f31cc666829482eb02bc76241498dc609ac06282350eba0c1458280510646234c07a882d02920c2c00189d9149205547ce815d18ee1c143858b5d10ea0d5a0aec6690c2e02020aac3cd279601d421a8fc304f50526371826b0eba29bc5a684c316920e7c08082991006276404040f5944e000c06ac2211699034e11a826c80c7000c52489d91f3e00d4031407f856e08ac0f7857b0daa052201ec61716b9)) (q (ReplayFast.packedGroup 6 0x305c67e8247019e1e1c01c830900160034068c08f1639033e00287a71f061764371867f01b20f1c48b40cd976a289462b8dd0813f0adc0668a93013e2ccc05d8bb5144e32843cf8a2d182e1cdc0118001019e2da41f5879d00b60d4c068903b0f0e00e41d2837f030e420a068c2b70f4e3e0c2ec8f8f17ca1b8c0cf878b00320a3c17240cd813e02ec5da8023000209bc3d68a2d182e289c67e8ca10e6e0e6c352828101a20bb45128c570f5a09740d88a2d182e1cdc08080cd103a0c3c0a58787091d04065128c570f3e28b450887dd01f31eb412e81b112fa021c20640d18f3e1cdc5918a6707d61e743c380f8813f0adc00080bb0046027c5498247176a289c650879f145a305c67e8c730e6e033c5b4879d01a21e1c24080f986aa0d4c49b803905fe1b641bf820d0675034615b87a71f063e3c5f280bd085a03bc3088c74813f2ed4041ca2518ae1eb412e8247144e32843cf8a2d142231cc39b86a50502245c666805b12b2057c342848105e5013e2ba804e80b71e7c3ce83eb06a1008e05d8001000a008c53580a9056a2cf45a38b35105e42bc1378507144e28941c7840b1942315c342823705022cda011c0bb0002008c06d8a2700062d3c35280050106016a011c0d101f202ec00086a5000a2ed402d8a271b9232846e5809f0c3a008a07cc0bb00020adc35280d100b71cdc5da8a27145a289467e80031422305c62b879f0e1a2d6424a87ad04de016c1c740db953a2ed459440839b921e4c04140d1841e2d3a05dc001000a2e1c5a080d104d6394459680bb144e28b4512839b18e6305c62b83f101b62c5c0698b9b023e052c5c780f902b61f0c7ce40f9800a2e1c00080d31736052c5a080cf16c649146d68e450c2203ac077842d1f1e0a5c72540ef896e0b7c00c40eb87360afc5f285cb0f4e095206dc005170e2d04068826b1ca2289462b8a2d182e02ec1cd8a27165a2a1c00081e101b62d8c14a82b71736047c5c786e308460f9c1b080ea81b700145c38b4104d639445128c570002037c2e681e10846034c1638b9b020619f406d40df8b9a078421582c7084503460028b41000203441b6808f162d03461238005150e2d045c380010d4a20c45138a25145e31cc650800318ae0fc46798b5300a22c5c068891701c60a541f582b7173649146d68fbb1982184406f848b11c6263c097892b0231037e23084a3132a35ac3338109012e08d49b540d1800a2d044188a2700062d4c00080d11736034e6e4801681a300140288b17106228941f88c571682289c0018b870296033c0ad87c31f99033e1408000817b0e4c1bb4051811e000201ac005078d006e343840b04ad00361aa8353126e00d2000c01b043e003410a836d000a07bc0f88ba9144a0fc45168c17197a289c639873703d6099405e81d500a20adc4ad81fd00fe2a547e58c5f203e1b8c08584a3093a02dc17c86ff0f16081c3d3825120760002062ce3f002d02f6002801b03de07c40068ba9144e31cc10f821503d6014415b895b03fa18fc03f4051803600140f881ef03060f442074035841a261c1d2401b801a001400d82b70152107c01a850300a229ec5bc8b7d039e2c9c5888bb50f3a084c5138a2d144a2d346508cfd182e0fc400b831d09a21e7c1a883490112349c081901f03ca3c2c2ec83d30f0e135c1ce408996ba187422640518a060adc00286171062289c5128a2f1942270c00183f119e627741fa8429060249f41e980510f3a01ae1a4891909a62a547e38d4a80a30adc30b80bb182605342694035803602a415b800d000a00d41b68b1716262c44531861704b619a45128a2f19d60a1c1f889dd0f3e2b0410c4035848e006c05482b7001a00d40288a7b16f22c445da879d144e28945178ca100060fc4679879f09a22d341a88e1d124a042480f81d30be5014601a801b01520adc00686171062289c65080030f260c041e9806b00a22d3a035ce1d0246304a028c005019e18fc04140358036107c1bd90fb01520adc0028b7d150e185c4188a2719420a5496f8917002e0c74134401b800a060c01a8005001a097c0028183001a006c1078831145a28945178a11182e315c679879f06c649f4028904516f2073c1c7868500b71a1c2e582cd010e1c6c40e80cc80a300144188a2518ae083c0448051244e2d3c7ab812b07c21e9c0409134803700340028b7d162e369c1078141144a2d4c62b87cd06c60f8406d82d104ba04ac24b842d02ee44d4308832c801b0014006805b043e09ac0f78e51144a0fc40f5837d00360adc20f80bd00fd006e006800500b607c40f78267043e09ac0c1846b0035016e006800500d602a4062805b169a073c1098b26818b0df400b831d227e379476f8245177e3e3a02dc00d00d602a4135841f056e0df44188a2500b60fc405ecde518a902ee5c38b53165a1cec109406b801a00140c1806b04d600d2035c00503060034003806b167629ec8228b7916fa073c593838f1ca209bc3438a2d144a1a142e58a11182e315c3cf878705ce0334043406b800a060c0358831023602ec05e805102562d7a05eca2518ae00141e287cd02fd02ee0028831144a315c08d82c5001a02f402892271eae02ec1f040bd800a20c45128c57170e2cb43e6873b07c20e3c05dc7a7010101ae0028183001a0a7c9c880518f5a3d5a006c393001a21cc15b80a9083e) (ReplayFast.packedGroup 6 0x410423f809d054e051a018c005106228bc679927d144a315c5138cfd18e6000400386a5162e2cb49228b631c6a33040718fbb1fa218442098031013a0d4403382d1124a263c333811902520424777848b08c2025a018c3df0181007602380010dc2001400e803116822d1c58f867d153a1cf41c78a270f4e42ac06c806b166d00c600e8047000a00c45cd8a93166615ec54e873d0426289c3ce8c731942270c3cf84d100ce0d644d0891f00fe2da430e8f3d1f5e1e4c16a81ad065e06cc271867b084d01fe01880051736011c599873d04262d64000800700b317340f0837d0846094c86882c6806301640028047003a001c0f0800106fa01ac4188a27144a328462b879f00620c7466a84231dbe0f4c8af8faf198a116a018c0051062289c65084d1144a315c0268a6f0cfa0b44018406b98b2000202cc01d000e07840238001000a4e0c33e837d19aa08a421182530212457c120873f1f862d8c2578262803b011c002801d16822d1c58f8a9d144e28946508c5700af00145a0849514d6001c000800d166a006c11b809f166d015662c8b3709021e7c088401d800e011c0008005003a2e6c599873d042600345ac4031800a4a8c91b809c803b00140238001000e1a940068017800a0a7c0268b210f3e1cf45378c59254611fc088400d86fa078466a82290846094c8af824108863f0c21682d8800f00340f5821f0002005c10a8da7144e31cc00382b712b631640fe4007800a00340f5821f002e08546d38a2507e2315c00081f103060c4c1e8914104fa0b44115850906ba001c2e5815b08de00dc2024017801a087c0008005002e043c436826a802f0004002800d03e207ac38186e118b21d2441881fd080a289c5128a2f003a31cc1f889dd03ce02ac15b400d801a107c0548001002e02d41354017802e003405482b7000a0004418810518b2289c5128a2f006231cc65089c300060fc44ee805505d2022200bc00d01520adc002800110da09ac62c87491062289c5128a2f18e632844e1800307e227740188055169a1c8c00b8229013203f202ac4d10c2e0fd43ce806b00a323ec5394031832e2d8a006c00d0062140c023c105000100c60028031168200341b3800100a220b439a873d008d014608d803100ae2cec5358005030600045128ceb058a04ac62b83bb166e3b5411282d10c22174421587a7215602cc37480071bda1e2c0bb83c100a900c60068023800a043c000400d800a060c0008831001a2cec0958c59166d00661f88c57000200142bd84fa801b000400281831062289c001800d00620ba400c8c590112008a018c001000a060c4188a2700060504011c6e118b21d2407a80af0df100660028001030604f4418801906fa31643a480f5063a104c66a8229261213ac7e18031092204dc09a8bc5126500660028831144e000c0008183001b412c41d8b4d0f4e3d5a005c31302590006000802301a6008c005800503e207bc10f8019001a0852011c00b004600140f881ef043e006410a836d176a0004028835c8047000401180d30016006410a8023000a07c40f7821f001b0db45da8a2518ae1cdc000846b03ce10941c78dd1092a06c40f3839b144a315c5168c1703e207bc39b800c8047001400581f103de087c00c821506da2ed4000802300a3372403f40238016087c00c821506da00140f881ef176a06e41238a2518ae28b4508873700021a9423581e7071e09546d781b1092a0e2c4ab89a7078e02140fe84e90ab10066000801901a600641cd8005001607c410f805104d6036c5128c57145a305c0f78737000211ac0f3838f04aa06c433e8495001b01640064019800a002c028800105720d72006c00d0455002e00c800100162cf4135836d011e2c4a00cc023000202ec0548005168e1e4c59f80831752103c26c86870031020e0008023015202ec5a3800b166a024c281808309b2027a041ca6b0e6e020c59b409f8856110479a409394d61cdc002808f078e142c041c2f5105a0aac2078a27144a1a1c6508c57046d008e005800104d60db4011808301a60342041c083017619f420740858552057c3ff408380160db41358001056e0344005802304d602ec39b8001010620b2011c00b01761cdc000882d04d6289c04784c68017001400580a9056a20bc5128c570836002c59e80bb000202a45a3826f000a0ad4857838f036220bc3c98b3f00460066342800d8dc6289462b80eb0031002e0118001001600340698b8c801b003433e8117001a002c2bd80bb0f6a021406d8a27144a32843ce879f09a20612042c0bb001a008c1cd87b30f6a15ec0008005045e289462b83f1012631da006c00b110a008c15b839b01760004002800d010a036c5948a250e7a315c1c784951ede1a1c2e582bf0f262e14371801986c24c3400c843302d6374a042c0050002008c00580bb056e1e4c5c286e306c20af4986843300d900363d392bf1f1e2f94371842d0f1603bc14781568017008c05d8001013e1a940668bb5144e328426887370f3a1e7c51283f1145a305c50889c301a62a4c2bd835106920d4c6cc800b166600343c3903b00720e941a0808515261cdc62f839905d60bca042c57b010a19fc0a884e3047500363d38f830bb23e3c371867f0f1603641478b691fce1724079400b976a289c65084d10f3e1cdc3ce80d315260d4c1a8857b145a))) (q (q (ReplayFast.packedGroup 6 0x8845a68a2518ae28b460b8b4f01162c8408f813916a1005e5a78a2518ae005c1408dd103fe2d4a00bcb4f0986103c1488b52802b00045a7873b0e6e2c840458b52801f0004006ccd9018500267448000800f18c41ee8300800b185c1024003864e0006004800301ce000c0038001000a018c08281a4800b00040028003001204140db805900460032001c009000a000409d80031b9201da001c001001e03fc08e8009000e018c0d28035024e03dc002813f047a1eb40018285008e013c010400381ee15cc15587ad031a04ec185800311b226ec524862f08de095411b8431147a262474d83f319ca3302007c00903c2000407b8005027e08f43d6813b011e06dc211802907a6457c0938d4500120004002813b005e01da004c00700020024082801500020474002813f002e0adc004811b18b2049c11981a10276185c0c68079001d005603181a4801300040d08005000e04fc08e818d0276006415b861704660024093800f135a31cc03c83f113b24292007c1270af6068409d800f000629944dd89d900750026000801900721b8c003800900c610f40d240099bca1b8c20f805d07da297c8ce4007800204ec0028009000e00540ec8076802b0014000813b00ee002400387d90dc20adc000813b002a049c00e82110cce03644dd874908961caa00ec009056e000400a81270aea001c09d81a1000a047414281bd000602b200acc59000f0004002813b00ee00246e4800100120adc002813f023a063409d81a10c2e00540938007073608cc00789ad00f2261401884d307a6474a007c233024e15d409d81a10c2e0634542804324ae2fec3ce879f00ce263c245800f132a1d1c015400780120adc0008015024e15d409d81a10c2e001407b813f023a0a141858bb7000e299407280dd0dae00740d2879d00590076000818d01ee1b6436b83b5126e091c1564015800204ec00280770012005424e84190dc610f40628de502063e3c14b8bbf00d2114a00ac009056e000409d81a10c2e03dc08e828503760c2c51e8a37130a00542bd84d505261b5424e868902b100260008009004e007401b8023824e000411e8005027604fc3c981590cfa15ec370811d063a008c3d387b301b226ec050403798b20022013c001000a009c0048017003a01348af8361022629340cd8178803b00040048005020a06da004c005000208f409f811d01ee1eb400e812700120a1401b804f8cfa008a01bc001023a001409f823d003a049c0048285002e04ec03b8037009b110c371843306c20dd2023c001007300140134037a2be01b41479312805f110c2414021817a0af40ab848322be01d40ef8165033a36c4065802101920b74077400981ee063409d830b00060f64524801b13a2125411b8a3d12c20fcc19c86d70db2037400440238276187411e825d03ea29241e989c315f20534159401d800208f400280170276007401a802900ee000400e823d050219f40008005093a1724371823d027e03dc3d684130046184436185b702063f0498d4029800a000409f80f70276037c6e8857b0cfa29244e180770dc6127405b878f1c821bfc26a8a4d00ca053498d84ba803b00141e381b6802f0064002813d0002068411e813b0052049c00e81b70466009c00b802f1da9005e09d8005047a04fc00b811c805f000409d86270dc2001409f811d0f4e1e2c13c802f01fe1ea46d6402f863a0df48c38edf198a00ba018c0e30c4e0c042008a3d103e3a6c4a5402998b2006200ec0010342006411e811d0276412c41d82850f4e0b5a00cc0010342001411e813f023a063409d80f70f5a00640d28267036e08cc76a8a4b1492005c71b8ca1024e40ec3c384290f3e1e7424e834906a616cc01c8fbf0526056436980230c22185c00e832d085602047bd8498804700040fa83d3016e4c4a00ec6110c2e10ac79a4019800208f4002813f01ee1eb40d0811d027608cc76a8017024e017431f81c0802f189c23d400786160f6420040018002005c0738006802f000400b821f003204141354019800a005c0f881e7008e075454e8a2518ae12541f88a2d197a289c639821f009a0d740008007063a0074202801908de00341af83fd0a221844243873d0e92008c3da82bb04aa0b34795825080470e642e58989044a393c12a848b0cce08ac3d384611f1e025a00ec005002e011c1ae831d03e2079c0ea8a9d144a315c24a8001043e006401b4017800a000400b801d021e2d1a00ec017000a00745358b41008e140c02f873d00d62cdc4168a27144a31cc6508c570f3a015c7d7850702c500760118017800a001c3528001008e007400b8b4717362c745498b3310621cf41098a27144a28bc5ac8c7319420fc4679879f00d6334c5b48c75009e016c66080e308fe1e743088925034e019c0e9898f0252122c0848461132a104c7778667012d005e0238001000a001c352801714d62d0458f88310e7a289c6398ca100a9005e0238001000e1a9400b80290af620c451282c3063a0062014c001000e1a94023801d002e01ac0028831144e00c45178cf3144a315c5168a11009a000400386a519421e7c93e8c730dc21d24057808700fe1cf45838b2300b63eec492802902323c1a03fc07f01060212043cf2b1cb1021624a8111010a1ed404340858b96393c12a814316c1020e0cf868701d2466203fc4951646) (ReplayFast.packedGroup 6 0x3c00b406595262e348598b9520761e1c36a83f6802b0004037806d000a025418a803f004e00341b3806500f220b45138a2518e6328462b891500e6141c00a40738ace005c22183e10cce0802032c00100de01b40028567012a046c0138b87150e2d8c00e807b105a005c2218a25257e080462b806480df000418a842f00de4caa036c001012a001401f8027030604f400c842f00e614040368079105a289c5128c7318ae245403a80d50072141c1d94075807e009c04d8525060e01d203cc01d233d01d6013813d030600140068367105a289c5128c731942315c48a8363080e115c1e991dd0f3e0e7c2058415046e237c5ae406d970e2d8c5be801d025620b2029cb1706de2cb2002c001007e00341b3803100a60c547cd842f000a000432685c918b2159c18c83bd0b123e0410b844f03910016000800d004e00fc62c8005105a3de41528b28800b0004006803f0062018c0308367062a3e6c217806b000a00da01fc00127ae00fc8bf402982420002013c033004e00cc082802900020c54019800d06ce3e6c26d842e80d707541b7821480cf35ec59540658cce0972031cb3306de2c72002cceb058a00141b78a668047008c0004061964e0dbc588405f880e4a3202cc42d0dc2002202aca2718e60154629805880bb060c02c82c514f501565398054807b187401e405b80021d2437080571a9210b202bc8390001004e001801280ab2da402a8b48801b0004006837300ad01666758183000a2d342838b7c80af1d240a98e5e80ab141c5b1404f80021b84736402780020dcc370817d0a3209c200ac001169218747d790ef1bf9003602a804f001a009c00a80258002229418a8373083e3224664801904b237bc2178cff004a08743d8849b1cd6026c17184b126b2223a02ac00d002a00040f08389114a107c12c8cfe809f00340138015007700044528cc90412006421780730c9a159c2e483b121221b1a006c027002a00340f781f10e6e00ec41a4043998e0002006c001002a0adc0218831144e28946398ca107e201240068b5c809300d40004043804e005424e8831145a305c0218b7d039e000418a8c8904464bec3588d268087005400082b7199204244188a2507e22a5201dca2507e200040f58035856e33240848a948063000424e84f6805b2a1c03d8b62804f00548038021002a0004451808b06e632242b182450eb64f5200ec0010e6a1cec39b81ca802b00540f3801d004e07bc06681f0804f000400a81ef003a1fcc04581d50e7600c401a81fd03ce07ac03087b706c9007600a81e7037207bc016846b03e21cdc00e882f071e09bc5168a250cce102460b8c5707a2101416183c30f0e266c01d8027045500ee39b882f144e27e436a834107520fba013c001005e45fc217923b018611240c5821705f500761408015005a012200ac015171a00740138b9b176a289c6398ca100762da4007cfaf07a6003a01dc04d0305009e000801500622e340458b330fe62d6401a803a803b005400e802716d2060c5c68b9b16b22ed45138ca1000e2a4c3cf879d06a6262c6398043002e49ba021c00122fe10bc91d80c3042e035c078899308c2122a013c28103050076000801501162ccc3f98b59171a0074013803b80022da41b983150e762a4c233882f0872289c5168a2507a60f741ed8c7301860d349d680d7040e167c71985130366206c1a485ff03e60fda00ac043007600cc00a804d1062289c63989150a0e2e1c0e68b62809b00041b983151f3610bc000849f00e61ac41d8403f893600fa00bc44300e2005a021c001007600cc1b982810086077c1fc84491c36030c9eb8c4f01e220c42168a2518ae011e023843508d9011e000806f06e60ffc2038db923120a0a021c001002a00cc01d8043085d005e371801708664c3404c845f15ba0a32021c0010ace126c0178443050242d4291843708ea12c401f810d0e6a268c05892bf07c20ffc2058831144e28b46398ca1182e24543428043170e2cb45c7903b01c1010e3c9823716c100fe0b48000807700cc4188a25145e33ac62b8cf300763e7482282c52216001201dc0011062289462b8a2718e600cc09e801506e600642178037122a00e4371801708661e2485a916b25c23dec290924f051900e61f092270f9a1e4c2a88b7a806f000424f842b091a16d480985af175642d426284cb012100ce0198035800217541b9808b0eb60084029803500e20fe401f8d3b0922389425484cc806b0004045802100a61d6c2ea88b9085e029c07d849b05fa1334762901c806700c4000808b005100c6000831506e63e6c217849f0042391c2b480a4805b00b4013c027000222e41b9807103be112469d81f91c49009e000808b0042014c013875b0baa22e421780fb014e110c24d82fd0066148c2a287f0805b0004045801d005100ae0008017085d00a63ad802102ce014c1c280010eb60dcc8bf842f1e2200fa013c0010eb64f54011c42d1fb5008600083730eb60c5404a81f6803b00041b9831508563e6c217849f091a09d2006cfaf07a6003200cc00106e60c5403783f903224f5c74b401780e61b8c2198f40800b000c0024015800600544178a2718e6328400b8b491f7600640b18fae803300544178a2518ae005c5a48a27194231cc2408fbb044228b45088a6f169e00645a9826f0f3e0d4407c40198002)) (q (ReplayFast.packedGroup 5 0x9e422a40078002001418b83e5071a1f9c0008021000a0c5c1f2838d027a00041c483e50826115c13c9312800b00140058007200e039c01d8024800f003c000800d06ce0014003800b056e01ac0308617007215ec00a89bb138231cc1fd8a2f0b2e1b4c416848717e9003e006800b000e0d9c002800f00a6316400a89c1145e006a00ac001001a001c0058061006a0012007c0011912228c2b1800f189e34d4122400f8002322420f83151f3610bc26d849f018e01a2005c001000e001415b800b199201f408481eb152a270451781d5004207c439e80a2801700040378095000a0c5476f8cc9001a0d9c24d800b232646448ae400b8002008404a80070016007403c8b8680170004003800500fa008403782b7006200f46448223012a046c0068367005a20b42348a2d144a0f4c37f90b5182e0fc4151804100924bea003c001000a00341b38315199200a41cb80bf000100160008027001a0d9c01f8005001e018c0358053189e005401c80070dc2002c416873500b219f430e87f522a5002e0358a2718e62454283842d00ae1e4c0334007801a009c01f800f00a6001c39b919e800f00040078005001a00fc01c801500160d9c627802700a601ac031882d144e28946398ca118ae24543cf80070f3a141c015801707fe125420a403996460dbc586402b800210b4217917f03be1124061804701e100560068b0b06de2c82005c001001a009c01f800f00a601ac0318005027a018400c842f002a1b84005882d0e6a3c02005ca27144a03546398ca118ae014446f879f18c227440054015801e0034013803f00a6005400dc82d1752467a00ac001001a0d9c013803f000a003c627813d003201840358063144e289402a80d518e6315c01580510071003e0008005007e009c0068367062a01bc038800f0372079c0ea81fd03e21cf400a851f1dbe006c0f0804b01460174512867d07e212fc02f90768037000418a83670a3e149438181f103aa1cf40fe81e70236028c51283d118ae0fc4168801b0b850056013800f03e200fc0ea873d03ce01bc04680a3047e289433e8c5700e5003e000806f062a00fc0068367001e147c00a855f0e9212b424d810c80bb110c22f84370519012e9278d91017100560008315001a0d9c007851f0a4a026c76f811b000a00fc0138183002a012c39a873d036a46aa025c027030600144168a27144a017406a8c731942315c48a805b0096006c11b404b96ba32c476a4015800201bc04a8b6316fa012c095882d0e6a3634256922c801f00040378095000a00fc013806d002a2e345498b5916662da45cd801d105a289c5168a2518e6328460b82e100ca) (q (ReplayFast.packedGroup 4 0x82000c015000e001403b8003056e372401286e3001600246f2824509921274000400b800a001c31f801d0056005c09380d707a6121c2ba861d0b3a3eba001c007002a001403b8005000e007c005800301ee08f43d686e3009a010c09381a504ce187433e8f9d0f22292c524879f0f3a38dc4e1903b0031002e00a8007000a000c1408077005e0032001c015003e001c002800b01ee08f43d681a1000619b430b825d00ee1e4c3cf879d1496292452786e3121e38dc4e189dd00860694133879120760064093803101fe15ec62f878709a6217412490e70021006600f800b0f5a15d4159817b00360e840a783a30dae1142001c01f002a0014003800b027a068407b823d0f5a00640148037024e189c11981f500060f4c74d935b004d007e00a8005027d005600280150e8a013c00f84a70f8e139401688d2802b00142238032801b0034011806f002900d60028188801700140c6400782760016002800b000e003485d402d8dd2002c12640018d620002015d3d70001000e00183ba805310bc000402781860002012cc89000100861a28000803b4aa4000401b80060f8a00bcebb000100566278000801f4f54000400d86e60002005c3e50001001e0008005062e0f941c48e130c660e341a7807101da001c15b81e9193210640b8877703ae) (ReplayFast.packedGroup 1 0x6a00040098005000e000411e86e90e92316402d81270aea187400780030f4e3e12001c0010e56466425684ab008a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h54 h58 h59 h64 h91 h96 h100 h107 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u36 := (R u100 Z1799 100)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2890,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3816,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2315⟩,⟨⟨(R u7 Z294 7),Z3245,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z3928,Z1022,Z1022⟩,(R u65 Z1684 65),Z2396⟩,⟨⟨Z469,Z3415,Z469,Z469⟩,⟨Z1202,Z4012,Z1202,Z1202⟩,Z1905,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3611,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1409 91),Z4145,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u57 Z2081 57),Z2738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3841,Z892,Z892⟩,(R u96 Z1569 96),Z2337⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3298,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3944,Z1057,Z1057⟩,Z1746,(R Z2433 u107 107)⟩,⟨⟨Z530,Z3463,Z530,Z530⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4034,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1949 70),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1431,Z4167,Z1431,Z1431⟩,Z2145,(R u54 (R Z2775 u50 50) 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z939 91),Z3878,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1622 96),Z2359⟩,⟨⟨(R u1 Z385 1),Z3319,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z3970,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1840 100),Z2474⟩,⟨⟨Z574,Z3506,Z574,Z574⟩,⟨Z1300,Z4059,Z1300,Z1300⟩,(R u71 Z1993 71),(R (R Z2670 u36 36) u50 50)⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u54 Z3178 54),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3902,Z981,Z981⟩,Z1640,Z2379⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,⟨(R u71 Z1153 71),Z3988,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z612,Z3566,Z612,Z612⟩,⟨(R (R u91 Z1372 91) u123 123),Z4118,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u100 Z2042 100),(R u114 Z2688 114)⟩,⟨⟨(R u96 Z784 96),Z3765,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1500,Z2278,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2906 u118 118),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3824,Z847,Z847⟩,Z1549,(R Z2325 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3932,Z1034,Z1034⟩,Z1698,Z2406⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨Z1216,Z4016,Z1216,Z1216⟩,(R u54 (R u6 Z1915 6) 54),Z2598⟩,⟨⟨(R u70 Z661 70),Z3633,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1413 96),Z4155,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2100 121),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3860,Z905,Z905⟩,(R u91 Z1573 91),Z2342⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3302,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3948,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u100 Z1773 100),Z2439⟩,⟨⟨(R Z550 u44 44),Z3473,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1270,Z4042,Z1270,Z1270⟩,(R u7 Z1965 7),Z2633⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1439,Z2154,Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3110 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z3882,Z958,Z958⟩,(R u96 Z1626 96),Z2363⟩,⟨⟨(R u65 Z402 65),Z3323,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1124 7),Z3974,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1846 100),Z2483⟩,⟨⟨Z578,Z3512,Z578,Z578⟩,⟨Z1309,Z4079,Z1309,Z1309⟩,(R u71 Z2000 71),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,(R Z1476 u125 125),(R u100 Z2260 100),Z2834⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3906,Z992,Z992⟩,(R u1 Z1650 1),(R u43 Z2383 43)⟩,⟨⟨Z443,Z3375,Z443,Z443⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,Z1880,(R u121 Z2525 121)⟩,⟨⟨Z619,Z3582,Z619,Z619⟩,⟨Z1389,Z4122,Z1389,Z1389⟩,(R u100 Z2049 100),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z798 1),Z3773,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1510 96),Z2297,Z2854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z875 114),Z3829,(R u114 Z875 114),(R u114 Z875 114)⟩,(R (R Z1559 u27 27) u32 32),Z2329⟩,⟨⟨(R u71 Z308 71),(R (R Z3263 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3936,Z1041,Z1041⟩,(R u114 (R u100 Z1722 100) 114),Z2416⟩,⟨⟨Z501,Z3433,Z501,Z501⟩,⟨(R u57 Z1234 57),Z4024,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2606⟩,⟨⟨(R u70 Z670 70),Z3642,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4159,Z1417,Z1417⟩,Z2117,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z924 u27 27),Z3864,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1579 91),Z2348⟩,⟨⟨Z368,(R u96 Z3306 96),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3958,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u107 107),(R Z2459 u64 64)⟩,⟨⟨Z554,Z3488,Z554,Z554⟩,⟨Z1281,Z4046,Z1281,Z1281⟩,(R u7 Z1973 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3710,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1448,(R Z2166 u122 122),Z2813⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z3117 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z973,Z3886,Z973,Z973⟩,(R u96 Z1632 96),Z2368⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z3978,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1850 100),Z2487⟩,⟨⟨Z593,Z3521,Z593,Z593⟩,⟨(R Z1319 u122 122),Z4085,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2005,Z2680⟩,⟨⟨(R Z760 u32 32),Z3749,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1480 u125 125),(R u100 Z2264 100),Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3210 u118 118) u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3912,Z1002,Z1002⟩,(R u1 Z1659 1),(R u43 Z2387 43)⟩,⟨⟨Z453,Z3382,Z453,Z453⟩,⟨(R Z1187 u32 32),Z4004,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨(R Z628 u69 69),Z3591,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4136,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2064,(R u54 Z2703 54)⟩,⟨⟨(R u1 Z811 1),Z3793,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2302,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2925 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3833,Z882,Z882⟩,(R u96 Z1564 96),Z2333⟩,⟨⟨(R u71 Z312 71),(R u96 Z3294 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3940,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1730 100),(R Z2429 u107 107)⟩,⟨⟨(R Z522 u107 107),Z3441,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1251 121),Z4029,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1938 70),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,Z4163,Z1421,Z1421⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z88,Z3097,Z88,Z88⟩,⟨Z931,Z3874,Z931,Z931⟩,(R u96 Z1617 96),Z2354⟩,⟨⟨(R u1 Z377 1),(R u96 Z3310 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z3964,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1836 100),Z2464⟩,⟨⟨Z563,Z3498,Z563,Z563⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2654⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1454,(R u43 Z2181 43),Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3124 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3898,Z977,Z977⟩,(R u96 Z1636 96),Z2374⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨(R u71 Z1146 71),Z3982,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R u57 Z2503 57)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1365 91),Z4089,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R Z2033 u36 36),(R u114 Z2684 114)⟩,⟨⟨Z772,Z3759,Z772,Z772⟩,Z1488,Z2268,Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3233 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,Z3922,Z1009,Z1009⟩,(R u65 Z1676 65),Z2392⟩,⟨⟨Z460,Z3388,Z460,Z460⟩,⟨(R u96 Z1194 96),Z4008,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1895,(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1405 91),Z4141,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u57 Z2074 57),(R u54 Z2710 54)⟩,⟨⟨(R u65 Z826 65),Z3803,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1519 96),Z2307,(R u54 Z2863 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2894,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3817,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2317⟩,⟨⟨(R u7 Z295 7),Z3246,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3929,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),Z2398⟩,⟨⟨Z471,Z3417,Z471,Z471⟩,⟨(R u96 Z1204 96),Z4013,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1410 91),Z4146,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2083 57),Z2739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2942 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3854,Z898,Z898⟩,(R u96 Z1570 96),Z2339⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z3299 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3945,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u43 Z1760 43),(R Z2434 u107 107)⟩,⟨⟨Z532,Z3469,Z532,Z532⟩,⟨(R u121 Z1260 121),Z4037,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1952 u118 118),Z2624⟩,⟨⟨(R u7 Z691 7),Z3680,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,Z2148,(R u54 (R Z2776 u50 50) 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z942 91),Z3879,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1623 96),Z2360⟩,⟨⟨(R u1 Z386 1),Z3320,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z3971,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1841 100),Z2475⟩,⟨⟨Z575,Z3508,Z575,Z575⟩,⟨Z1303,Z4060,Z1303,Z1303⟩,(R u71 Z1994 71),(R (R Z2673 u36 36) u50 50)⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3181 u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3903,Z984,Z984⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z437,Z3359,Z437,Z437⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z613,Z3568,Z613,Z613⟩,⟨(R (R u91 Z1373 91) u123 123),Z4119,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u100 Z2043 100),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z787,Z3767,Z787,Z787⟩,(R Z1502 u32 32),Z2280,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2907 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3825,Z856,Z856⟩,Z1550,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z301 71),(R (R Z3259 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3933,Z1035,Z1035⟩,(R (R Z1716 u36 36) u50 50),Z2410⟩,⟨⟨(R u43 Z478 43),Z3427,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u57 Z1223 57),Z4018,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2600⟩,⟨⟨(R u70 Z664 70),Z3635,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1414 96),Z4156,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2107 121),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3861,Z911,Z911⟩,Z1575,Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3303 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3951,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1775 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3475,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1272,Z4043,Z1272,Z1272⟩,(R u7 Z1967 7),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3696,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2156,Z2808⟩⟩,⟨⟨⟨Z141,(R u57 Z3111 57),Z141,Z141⟩,⟨Z962,Z3883,Z962,Z962⟩,(R u96 Z1627 96),Z2365⟩,⟨⟨(R u65 Z403 65),Z3324,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1126 7),Z3975,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1847 100),Z2484⟩,⟨⟨Z579,Z3515,Z579,Z579⟩,⟨Z1312,Z4081,Z1312,Z1312⟩,(R u71 Z2002 71),(R u114 Z2677 114)⟩,⟨⟨Z743,Z3741,Z743,Z743⟩,(R Z1477 u125 125),Z2261,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3207 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3907,Z998,Z998⟩,(R u1 Z1653 1),Z2384⟩,⟨⟨Z448,Z3376,Z448,Z448⟩,⟨Z1170,Z3999,Z1170,Z1170⟩,Z1881,(R u121 Z2528 121)⟩,⟨⟨Z622,Z3583,Z622,Z622⟩,⟨Z1390,Z4132,Z1390,Z1390⟩,Z2051,(R u100 Z2693 100)⟩,⟨⟨(R u1 Z802 1),Z3784,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1511 96),Z2299,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2911 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3830,Z876,Z876⟩,(R u96 (R u91 Z1561 91) 96),Z2330⟩,⟨⟨(R u71 Z309 71),Z3291,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3937,Z1043,Z1043⟩,Z1724,Z2418⟩,⟨⟨(R u91 Z503 91),Z3434,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1235 57),Z4026,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u54 (R u6 Z1924 6) 54),Z2607⟩,⟨⟨(R u70 Z673 70),Z3644,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1418 96),Z4160,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2122,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3866,Z925,Z925⟩,(R u96 Z1614 96),Z2351⟩,⟨⟨(R u1 Z370 1),Z3307,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1826 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z557,Z3489,Z557,Z557⟩,⟨Z1286,Z4047,Z1286,Z1286⟩,(R u7 Z1974 7),(R Z2646 u123 123)⟩,⟨⟨Z709,Z3712,Z709,Z709⟩,Z1450,(R Z2167 u122 122),Z2814⟩⟩,⟨⟨⟨Z188,(R u57 Z3118 57),Z188,Z188⟩,⟨Z974,Z3895,Z974,Z974⟩,(R u96 Z1633 96),Z2369⟩,⟨⟨(R u65 Z412 65),Z3331,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1851 100),Z2488⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4086,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2011,(R u100 Z2681 100)⟩,⟨⟨(R Z763 u32 32),Z3756,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1481,Z2265,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3917,Z1003,Z1003⟩,(R u65 Z1670 65),(R u43 Z2388 43)⟩,⟨⟨Z454,Z3384,Z454,Z454⟩,⟨(R Z1189 u32 32),Z4005,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1889,(R u114 Z2570 114)⟩,⟨⟨(R Z631 u69 69),Z3593,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4137,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u57 (R u43 Z2067 43) 57),(R u54 Z2704 54)⟩,⟨⟨Z814,Z3795,Z814,Z814⟩,Z1516,Z2303,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z884 114),Z3835,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u96 (R u91 Z1565 91) 96),Z2334⟩,⟨⟨(R u71 Z313 71),Z3295,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3941,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 (R u100 Z1731 100) 114),(R Z2430 u107 107)⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,⟨(R u121 Z1252 121),Z4030,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1940 70),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1428,Z4164,Z1428,Z1428⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z933 91),Z3875,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1618 96),Z2356⟩,⟨⟨(R u1 Z379 1),Z3311,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3967,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1837 100),Z2468⟩,⟨⟨Z567,Z3500,Z567,Z567⟩,⟨(R Z1293 u58 58),Z4055,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1979,Z2656⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R u43 Z2183 43),Z2819⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3158,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z978,Z3899,Z978,Z978⟩,(R u96 Z1637 96),Z2376⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨(R u71 Z1148 71),Z3983,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1863,(R u57 Z2505 57)⟩,⟨⟨Z607,Z3550,Z607,Z607⟩,⟨(R u91 Z1369 91),Z4114,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2034 u36 36),(R u114 (R u100 Z2685 100) 114)⟩,⟨⟨(R u96 Z775 96),Z3760,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1490,(R u100 Z2269 100),Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3234 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z3923,Z1013,Z1013⟩,(R u65 Z1679 65),(R u43 Z2393 43)⟩,⟨⟨Z463,Z3390,Z463,Z463⟩,⟨Z1196,Z4009,Z1196,Z1196⟩,(R Z1900 u69 69),(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3606,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4142,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u57 (R u43 Z2076 43) 57),Z2712⟩,⟨⟨(R u65 Z828 65),Z3806,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1520 96),Z2309,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2895,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3818,Z840,Z840⟩,Z1532,Z2320⟩,⟨⟨(R u7 Z296 7),Z3247,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z3930,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,(R u43 Z2399 43)⟩,⟨⟨Z472,Z3422,Z472,Z472⟩,⟨(R u96 Z1207 96),Z4014,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1912 6),Z2595⟩,⟨⟨(R u6 Z651 6),Z3620,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1411 91),Z4153,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u121 Z2096 121),Z2742⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2943 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z3858,Z899,Z899⟩,(R u91 Z1571 91),Z2340⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3300 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3946,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u43 Z1763 43),Z2435⟩,⟨⟨Z533,Z3470,Z533,Z533⟩,⟨(R u121 Z1261 121),Z4039,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,Z2627⟩,⟨⟨(R u7 Z694 7),Z3684,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1436,Z2150,(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z3880,Z947,Z947⟩,(R u96 Z1624 96),Z2361⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z3972,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1842 100),Z2476⟩,⟨⟨Z576,Z3509,Z576,Z576⟩,⟨Z1306,Z4061,Z1306,Z1306⟩,(R u71 Z1997 71),(R u114 Z2674 114)⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2829⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3200,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3904,Z986,Z986⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z440,Z3372,Z440,Z440⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1877 u5 5),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z616,Z3569,Z616,Z616⟩,⟨(R (R u91 Z1374 91) u123 123),Z4120,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2045,(R u100 Z2690 100)⟩,⟨⟨Z792,Z3769,Z792,Z792⟩,(R u96 Z1508 96),Z2283,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2908 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z868 u50 50),Z3826,(R Z868 u50 50),(R Z868 u50 50)⟩,(R (R Z1555 u27 27) u32 32),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z302 71),(R (R Z3260 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3934,Z1037,Z1037⟩,(R u100 Z1720 100),Z2411⟩,⟨⟨(R u43 Z481 43),Z3428,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2601⟩,⟨⟨(R u70 Z667 70),Z3637,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4157,Z1415,Z1415⟩,(R u121 Z2109 121),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u27 27),Z3862,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1576,Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3304,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3952,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u100 Z1778 100),(R Z2457 u44 44)⟩,⟨⟨(R Z552 u44 44),Z3479,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1274,Z4044,Z1274,Z1274⟩,(R u7 Z1968 7),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3707,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,Z2161,Z2811⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3112 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z966,Z3884,Z966,Z966⟩,(R u96 Z1628 96),Z2366⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z3976,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1848 100),Z2485⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4082,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2003 71),Z2678⟩,⟨⟨Z746,Z3742,Z746,Z746⟩,(R Z1478 u125 125),Z2262,Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3208 u118 118) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z3908,Z999,Z999⟩,(R u1 Z1655 1),Z2385⟩,⟨⟨Z450,Z3378,Z450,Z450⟩,⟨Z1176,Z4000,Z1176,Z1176⟩,Z1883,(R u121 Z2529 121)⟩,⟨⟨Z625,Z3585,Z625,Z625⟩,⟨Z1391,Z4134,Z1391,Z1391⟩,(R u100 Z2054 100),Z2700⟩,⟨⟨(R u1 Z804 1),Z3787,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,Z2300,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2923 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z878 114),Z3831,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1562 96),Z2331⟩,⟨⟨(R u71 Z310 71),Z3292,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3938,Z1045,Z1045⟩,(R u114 Z1725 114),Z2422⟩,⟨⟨(R u91 Z506 91),Z3436,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4027,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u54 (R u6 Z1925 6) 54),Z2610⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1419 96),Z4161,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2124,(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z926 91),Z3868,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1615 96),Z2352⟩,⟨⟨(R u1 Z373 1),(R u96 Z3308 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1828 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z558,Z3491,Z558,Z558⟩,⟨Z1290,Z4049,Z1290,Z1290⟩,(R u7 Z1976 7),Z2647⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1451,(R Z2168 u122 122),Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3122 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z3896,Z975,Z975⟩,(R u96 Z1634 96),Z2371⟩,⟨⟨Z417,Z3333,Z417,Z417⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R u57 Z2499 57)⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4087,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2019,Z2682⟩,⟨⟨(R u96 Z768 96),Z3757,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1486,(R u100 Z2266 100),Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,(R u65 Z1673 65),(R u43 Z2389 43)⟩,⟨⟨Z457,Z3385,Z457,Z457⟩,⟨(R u96 Z1191 96),Z4006,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1890,(R u114 Z2571 114)⟩,⟨⟨Z633,Z3595,Z633,Z633⟩,⟨(R u91 Z1403 91),Z4138,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u57 Z2070 57),(R u54 Z2706 54)⟩,⟨⟨(R u65 Z821 65),Z3797,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2304,(R u54 Z2860 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z886 114),Z3837,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u96 (R u91 Z1566 91) 96),Z2335⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3296,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z3942,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u114 (R u100 Z1733 100) 114),(R Z2431 u107 107)⟩,⟨⟨Z528,Z3445,Z528,Z528⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4031,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨Z682,Z3665,Z682,Z682⟩,⟨Z1429,Z4165,Z1429,Z1429⟩,(R Z2142 u58 58),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z935 91),Z3876,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1620 96),Z2357⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1105 u118 118),Z3968,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u100 Z1838 100),Z2470⟩,⟨⟨Z568,Z3501,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),Z2665⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R u43 Z2188 43),Z2820⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u54 Z3166 54),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z3900,Z979,Z979⟩,(R u96 Z1638 96),Z2377⟩,⟨⟨Z431,Z3341,Z431,Z431⟩,⟨(R u71 Z1150 71),Z3984,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨Z609,Z3563,Z609,Z609⟩,⟨(R (R u91 Z1370 91) u123 123),Z4115,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u100 Z2038 100),(R u114 Z2686 114)⟩,⟨⟨(R u96 Z777 96),Z3762,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1491,(R Z2272 u107 107),Z2845⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3236 u59 59) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1017,Z3924,Z1017,Z1017⟩,(R u65 Z1681 65),(R u43 Z2394 43)⟩,⟨⟨Z466,Z3412,Z466,Z466⟩,⟨(R u96 Z1198 96),Z4010,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1901 u69 69),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3608,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4143,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u57 (R u43 Z2078 43) 57),Z2713⟩,⟨⟨(R u65 Z830 65),Z3810,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1522 96),Z2311,(R u54 Z2871 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2903,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3823,Z845,Z845⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3257,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3931,Z1032,Z1032⟩,Z1693,(R u43 Z2401 43)⟩,⟨⟨Z473,Z3424,Z473,Z473⟩,⟨Z1212,Z4015,Z1212,Z1212⟩,(R u6 Z1914 6),Z2597⟩,⟨⟨(R u6 Z653 6),Z3632,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1412 96),Z4154,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u121 Z2098 121),Z2745⟩⟩,⟨⟨⟨Z35,(R u121 Z2944 121),Z35,Z35⟩,⟨Z902,Z3859,Z902,Z902⟩,(R u91 Z1572 91),Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3301,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3947,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u36 36),Z2437⟩,⟨⟨Z538,Z3472,Z538,Z538⟩,⟨Z1269,Z4040,Z1269,Z1269⟩,(R u7 Z1962 7),Z2630⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1438,Z2152,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3881,Z951,Z951⟩,(R u96 Z1625 96),Z2362⟩,⟨⟨(R u65 Z399 65),Z3322,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z3973,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1845 100),Z2482⟩,⟨⟨Z577,Z3510,Z577,Z577⟩,⟨Z1307,Z4062,Z1307,Z1307⟩,(R u71 Z1999 71),(R u114 Z2675 114)⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,Z1471,(R (R u43 Z2196 43) u59 59),Z2833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z3905,Z990,Z990⟩,(R u1 Z1649 1),Z2382⟩,⟨⟨Z442,Z3373,Z442,Z442⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,Z1879,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z618,Z3570,Z618,Z618⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u100 Z2048 100),Z2691⟩,⟨⟨(R u1 Z795 1),Z3771,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1509 96),Z2294,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2909 u118 118),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3828,Z873,Z873⟩,(R Z1558 u32 32),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z303 71),(R Z3262 u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3935,Z1039,Z1039⟩,(R u100 Z1721 100),Z2412⟩,⟨⟨(R Z495 u27 27),Z3432,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1226 57),Z4023,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u54 (R u6 Z1921 6) 54),Z2604⟩,⟨⟨(R u70 Z668 70),Z3641,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,Z4158,Z1416,Z1416⟩,(R Z2112 u107 107),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z922 u27 27),Z3863,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u91 Z1578 91),Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z3305 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3957,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1784,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3483,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1275,Z4045,Z1275,Z1275⟩,(R u7 Z1971 7),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3708,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1445,(R Z2164 u122 122),Z2812⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3116 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z972,Z3885,Z972,Z972⟩,(R u96 Z1629 96),Z2367⟩,⟨⟨(R u65 Z409 65),Z3327,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z3977,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1849 100),Z2486⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨(R Z1318 u122 122),Z4084,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2004 71),(R u100 Z2679 100)⟩,⟨⟨Z752,Z3746,Z752,Z752⟩,(R Z1479 u125 125),(R u100 Z2263 100),Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3911,Z1001,Z1001⟩,(R u1 Z1656 1),Z2386⟩,⟨⟨Z451,Z3380,Z451,Z451⟩,⟨(R Z1184 u32 32),Z4003,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨(R Z627 u69 69),Z3589,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,Z4135,Z1395,Z1395⟩,Z2061,(R u54 Z2701 54)⟩,⟨⟨(R u1 Z808 1),Z3789,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1513,Z2301,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2924 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z880 114),Z3832,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1563 96),Z2332⟩,⟨⟨(R u71 Z311 71),Z3293,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3939,Z1048,Z1048⟩,(R u114 Z1727 114),Z2424⟩,⟨⟨(R u91 Z512 91),Z3437,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1249 121),Z4028,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1420 96),Z4162,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R (R Z2138 u44 44) u58 58),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3095,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z929 91),Z3873,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1616 96),Z2353⟩,⟨⟨(R u1 Z376 1),(R u96 Z3309 96),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z3963,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1830 100),Z2462⟩,⟨⟨Z560,Z3495,Z560,Z560⟩,⟨(R Z1291 u58 58),Z4052,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),Z2652⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1453,(R Z2169 u122 122),Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3123 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3897,Z976,Z976⟩,(R u96 Z1635 96),Z2372⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u71 Z1144 71),Z3981,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,(R u57 Z2502 57)⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1359 91),Z4088,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2025,(R u100 Z2683 100)⟩,⟨⟨(R u96 Z771 96),Z3758,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,(R u100 Z2267 100),Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3232 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1006,Z3921,Z1006,Z1006⟩,(R u65 Z1675 65),Z2390⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨Z1193,Z4007,Z1193,Z1193⟩,Z1892,(R u114 Z2583 114)⟩,⟨⟨(R u6 Z635 6),Z3596,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1404 91),Z4139,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u57 Z2072 57),(R u54 Z2707 54)⟩,⟨⟨(R u65 Z824 65),Z3799,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1518 96),Z2306,(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z889 114),Z3840,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 (R u91 Z1567 91) 96),Z2336⟩,⟨⟨Z315,(R u96 Z3297 96),Z315,Z315⟩,⟨(R Z1056 u69 69),Z3943,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u114 Z1736 114),Z2432⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4032,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨Z686,Z3666,Z686,Z686⟩,⟨Z1430,Z4166,Z1430,Z1430⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3877,Z937,Z937⟩,(R u96 Z1621 96),Z2358⟩,⟨⟨(R u1 Z383 1),Z3318,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z3969,Z1110,Z1110⟩,(R u100 Z1839 100),Z2473⟩,⟨⟨Z569,Z3505,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4058,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),(R (R Z2668 u36 36) u50 50)⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u54 Z3167 54),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z980,Z3901,Z980,Z980⟩,(R u96 Z1639 96),Z2378⟩,⟨⟨Z433,Z3351,Z433,Z433⟩,⟨(R u71 Z1152 71),Z3987,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,(R Z2511 u50 50)⟩,⟨⟨Z610,Z3564,Z610,Z610⟩,⟨(R (R u91 Z1371 91) u123 123),Z4117,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2039,(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨(R u96 Z781 96),Z3763,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1499,Z2276,Z2846⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3237 u59 59),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1019,Z3927,Z1019,Z1019⟩,(R u65 Z1682 65),(R u43 Z2395 43)⟩,⟨⟨Z468,Z3413,Z468,Z468⟩,⟨(R u96 Z1200 96),Z4011,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1902 u69 69),(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3610,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4144,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u57 (R u43 Z2080 43) 57),Z2726⟩,⟨⟨(R u65 Z832 65),Z3813,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1523 96),Z2313,(R Z2884 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
