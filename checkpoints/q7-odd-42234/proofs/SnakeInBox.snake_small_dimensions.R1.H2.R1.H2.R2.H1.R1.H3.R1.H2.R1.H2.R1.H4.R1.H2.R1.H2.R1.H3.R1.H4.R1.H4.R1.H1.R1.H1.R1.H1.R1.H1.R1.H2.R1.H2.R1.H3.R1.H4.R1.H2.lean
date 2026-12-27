import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2314630 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224686273) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 1187847) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568176) (lf 6510338135)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 7315693637)) (node (node (lf 972865490509791368) (lf 3244363) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3825508373) (lf 138553095848026) (lf 3825508373) (lf 3825508373)) (lf 14027432133) (lf 130857723322570)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 22817685524) (lf 1080995317913796782))) (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 14630838362) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 122610245099727)) (node (node (lf 663569) (lf 3457327) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 128655075131446) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 131957099724906) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731143) (lf 68727060930637)) (node (node (lf 15101075617) (lf 3416479) (lf 15101075617) (lf 15101075617)) (lf 8389107757) (lf 122060287959190) (lf 141303419347153))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 141302345490653)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 117660629778496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50032947060803) (lf 8121016361)) (node (node (lf 4093878293) (lf 3342691) (lf 4093878293) (lf 4093878293)) (lf 4362543145) (lf 62127843434569) (lf 132507057823917)) (node (node (lf 1351717) (lf 1187845) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 52232909905995) (lf 2072805))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 9445746396616225063072)) (node (node (lf 12282224791) (lf 3408193) (lf 12282224791) (lf 12282224791)) (node (lf 8855301943827363070096) (lf 136352864600136) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314800843) (lf 1925227)) (node (node (lf 4228128799) (lf 3457387) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 132506252353741) (lf 7584210991)) (node (node (lf 56627600613411) (lf 14630821978) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 123709890977997) (lf 17249050813)))) (node (node (node (node (lf 548883) (lf 141303956119745) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 11275395112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 6376087639)) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 13134568224772871192612)) (node (node (lf 972878685320413320) (lf 3490127) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1387139474911428628) (lf 131956428636256) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 15906480325) (lf 130857655943338)) (node (node (lf 53328528793629) (lf 3252619) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026781) (lf 1761367) (lf 1974385))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 828759099802173604) (lf 15301927012) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602264933595480224) (lf 1008928926708908190)) (node (node (lf 1712273) (lf 3260721) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 15973802150)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 2885984291) (lf 3539325) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 123709622509769) (lf 1153054011731837136))) (node (node (node (lf 9740205138888510980100) (lf 3260687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 111063963566275) (lf 123709890961617)) (node (node (lf 172051) (lf 3277113) (lf 172051) (lf 172051)) (node (lf 132503030849709) (lf 126456722931776) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 7584129065)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (lf 11511308769138242404392) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 6778331173) (lf 11275378728) (lf 6778331173) (lf 6778331173)) (lf 4362592311) (lf 1558297154224209946) (lf 17249018073))) (node (node (node (lf 1679493) (lf 3391773) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 1026932878649892996) (lf 6778806307)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 417811) (lf 125358687682646) (lf 417811) (lf 417811)) (lf 1679437) (lf 59930565173323)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 8855446076609906966672) (lf 7449960495)) (node (node (lf 30239724199971) (lf 15301910628) (lf 30239724199971) (lf 30239724199971)) (lf 105015911309487) (lf 139103053766813) (lf 16980353213)))) (node (node (node (node (lf 1335429) (lf 1157563659344150720) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 12483354682) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 6376054863)) (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 102266795671606) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 15369543845)) (node (node (lf 50031738724379) (lf 3375445) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930791) (lf 128658162139236) (lf 34638441930791) (lf 34638441930791)) (lf 5436465227) (lf 68726792478821)) (node (node (lf 10625756950164884652048) (lf 3449251) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8389107771) (lf 1540282755446358038) (lf 7584194641))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 828759099802157192) (lf 15704580202) (lf 828759099802157192) (lf 828759099802157192)) (lf 4765294659) (lf 53332689952801)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614601) (lf 7584145509)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 14966972619) (lf 132507057873069)) (node (node (lf 6644097059) (lf 3441023) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 14564384969) (lf 1153054011731607728))) (node (node (node (lf 368657) (lf 3490067) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 13422960712) (lf 102816082649251) (lf 102816082649251)) (lf 6778560579) (lf 123709890896033)) (node (node (lf 1237015) (lf 3473723) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 8121098313)) (node (node (lf 14832378013) (lf 3539303) (lf 14832378013) (lf 14832378013)) (lf 12416639145) (lf 114912858317001) (lf 9298240007368015970476)) (node (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 122610379350171) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 16644186232) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 7181459523)) (node (node (lf 10805764233) (lf 3227973) (lf 10805764233) (lf 10805764233)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 58830516477995)) (node (node (lf 10805829787) (lf 3309935) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 680003) (lf 132507192090855)) (node (node (lf 88859811084653856798556166) (lf 15704563818) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144030826654) (lf 1135028616763637916) (lf 25636487230)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 13422878792) (lf 3288670245) (lf 3288670245)) (lf 106115557171377) (lf 123710025195727)) (node (node (lf 1187857) (lf 3195179) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (lf 8486466154191170060422) (lf 6913024071)) (node (node (lf 10404368998033204142098) (lf 3539285) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307680279) (lf 128658296356966) (lf 34638307680279) (lf 34638307680279)) (lf 5302214727) (lf 68726792478765)) (node (node (lf 123708011454623) (lf 3187075) (lf 123708011454623) (lf 123708011454623)) (lf 4362575901) (lf 122610110881991) (lf 132507192107217))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 1585320401457250336)) (node (node (lf 3422773267) (lf 3359031) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605737) (lf 131953878499386) (lf 35737416605737) (lf 35737416605737)) (lf 972891882211819656) (lf 8121098343)) (node (node (lf 1946378261) (lf 3490145) (lf 1946378261) (lf 1946378261)) (lf 3825655849) (lf 16040845519) (lf 139104127639757)) (node (node (lf 11208532131) (lf 57349) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 16711950553) (lf 679987))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 14630920282) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 8302034753247350751392)) (node (node (lf 10256777031044682629126) (lf 3277119) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7084346957107568115856) (lf 125357748158536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206375243971) (lf 13282196226605658701896)) (node (node (lf 8117414157133615939732) (lf 3342697) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 1026915284114751620) (lf 13422862408) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228309039) (lf 999920078253801626) (lf 208915598770236))) (node (node (node (lf 253959) (lf 3424547) (lf 253959) (lf 253959)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 6778806341)) (node (node (lf 12416360585) (lf 3227975) (lf 12416360585) (lf 12416360585)) (node (lf 4094058517) (lf 126458467762266) (lf 4094058517) (lf 4094058517)) (lf 14027432139) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 5839151123) (lf 132507192058031)) (node (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 35738356228129) (lf 53332690034767) (lf 141304224751857))))) (node (node (node (node (node (lf 286727) (lf 141304224555201) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 53332690001951)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 7315693605)) (node (node (lf 972878685320429716) (lf 3260747) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4093943829) (lf 125359358771296) (lf 4093943829) (lf 4093943829)) (lf 14832771277) (lf 130857723322538)) (node (node (lf 14966841503) (lf 3473779) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 186922480205844) (lf 1080995317913600174))) (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 15033171975) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 122610245099679)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 131953610063926) (lf 16040468655) (lf 16040468655)) (lf 4899528773) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 136355146301546) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 8265006124671624773776) (lf 3441021) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8389107741) (lf 118761685827734) (lf 141303419347121))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 12214255633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 141302345490649)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 119859653066816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979623499) (lf 6912811049)) (node (node (lf 10478020867438799962132) (lf 3375461) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8120705081) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 2751766563) (lf 1089553) (lf 2751766563) (lf 2751766563)) (lf 4362592315) (lf 52232909905947) (lf 16913465572))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 15435874321) (lf 4094009387) (lf 4094009387)) (lf 918844288368394372) (lf 6913040483)) (node (node (lf 14429708439) (lf 3440961) (lf 14429708439) (lf 14429708439)) (node (lf 450611) (lf 138551887888456) (lf 450611) (lf 450611)) (lf 129207314768067) (lf 61030211084387)) (node (node (lf 6375612447) (lf 3506539) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 132506252353737) (lf 7449960551)) (node (node (lf 30239724216359) (lf 15033171973) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 139103322218715) (lf 141304224653533)))) (node (node (node (node (lf 548899) (lf 141303419248833) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 12214255623) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 15906676933)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 1387141673934684180) (lf 136354475212896) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 15906611405) (lf 1941613)) (node (node (lf 53330676293663) (lf 3375481) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 52232641470535) (lf 7584211053))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 792726454291169416) (lf 15435874311) (lf 792726454291169416) (lf 792726454291169416)) (lf 9445602264933327044768) (lf 1008928926440472734)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168998) (lf 138555109113976) (lf 104465954168998) (lf 104465954168998)) (lf 14966989007) (lf 132507057873125)) (node (node (lf 6644080675) (lf 3359103) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 136904298930391) (lf 1153054011731837104))) (node (node (node (lf 13490266249) (lf 3293455) (lf 13490266249) (lf 13490266249)) (node (lf 102815948431523) (lf 12885426193) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 141302345474265)) (node (node (lf 237589) (lf 3359035) (lf 237589) (lf 237589)) (node (lf 106114751783081) (lf 128655746220096) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 8121000009)) (node (node (lf 14832345243) (lf 3408231) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 62128917192777) (lf 9298240007368016167116)) (node (node (lf 6778363941) (lf 12214255621) (lf 6778363941) (lf 6778363941)) (lf 4362592303) (lf 1558295504352788506) (lf 17249018041))) (node (node (node (lf 1417373) (lf 3440925) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 7181492323)) (node (node (lf 118209782145171) (lf 3391811) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (lf 5436448843) (lf 59930565173291)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051482) (lf 8855446076609906933904) (lf 7449927759)) (node (node (lf 56628540137507) (lf 15435874309) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 139103322218701) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 1157563658807279808) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 12885426183) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 6376054815)) (node (node (lf 1695903) (lf 3424553) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 105565330604086) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 129757741613220)) (node (node (lf 50031738740763) (lf 3391829) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 131956697071716) (lf 34638441930775) (lf 34638441930775)) (lf 5436465223) (lf 59930565189709)) (node (node (lf 10805829789) (lf 3473785) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 1540278906820018198) (lf 7584194609))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 193520556818512)) (node (node (lf 1812127763) (lf 3473717) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (lf 972891882211819716) (lf 8121016421)) (node (node (lf 981871590655615122) (lf 3375457) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 16040714443) (lf 139104127639781)) (node (node (lf 3422904355) (lf 3473791) (lf 3422904355) (lf 3422904355)) (lf 864795044787617948) (lf 16711885015) (lf 1153054011597390000))) (node (node (node (lf 630801) (lf 3522835) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 14362001425) (lf 129204361715875) (lf 129204361715875)) (lf 5167980613) (lf 141302345474209)) (node (node (lf 47832446984211) (lf 3506491) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 117661166649416) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 8121098281)) (node (node (lf 12684861589) (lf 3178857) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 123709085573325) (lf 9298226494919463764140)) (node (node (lf 125905692598437) (lf 12885426181) (lf 125905692598437) (lf 125905692598437)) (lf 4228341815) (lf 121510733373595) (lf 25502392428))) (node (node (node (lf 253969) (lf 3293473) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 7181459491)) (node (node (lf 12416458903) (lf 3342661) (lf 12416458903) (lf 12416458903)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (lf 7315529805) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 3342703) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 679955) (lf 132507192090831)) (node (node (lf 88859811120685952352403462) (lf 16107044869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 860289795624386718) (lf 1135030266232406172) (lf 25636356158)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 14362001415) (lf 3825541157) (lf 3825541157)) (lf 141300197728441) (lf 123710025195679)) (node (node (lf 139273) (lf 3244331) (lf 139273) (lf 139273)) (node (lf 91277957943850287122169894) (lf 123157516910646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8486466157489772093574) (lf 7449927751)) (node (node (lf 10404369013426501156891) (lf 3359063) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11437260579666835947558) (lf 131956831289446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 68727060930661)) (node (node (lf 12953329821) (lf 3219847) (lf 12953329821) (lf 12953329821)) (lf 8389140541) (lf 122610110881943) (lf 132507192107185))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 58827026554915) (lf 16912449543) (lf 58827026554915) (lf 58827026554915)) (lf 5570617411) (lf 193520556703776)) (node (node (lf 5570256915) (lf 3408183) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (lf 972891882211803272) (lf 7584145481)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (lf 8120639543) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 1135012671898615964) (lf 16711885001) (lf 203416228479026))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 15033171985) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 9445746397716005191840)) (node (node (lf 10671546515) (lf 3309887) (lf 10671546515) (lf 10671546515)) (node (lf 8855234388183685070992) (lf 126457259802696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 13282160192310947151912)) (node (node (lf 1302559) (lf 3359083) (lf 1302559) (lf 1302559)) (lf 16711688377) (lf 132506252353743) (lf 7584211051)) (node (node (lf 1026915284316102788) (lf 14362001413) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228309023) (lf 122060556427418) (lf 208915598770236))) (node (node (node (lf 647175) (lf 3457315) (lf 647175) (lf 647175)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 98530627489893313900199942) (lf 6778806309)) (node (node (lf 14564139157) (lf 3342663) (lf 14564139157) (lf 14564139157)) (node (lf 3422855189) (lf 128657491050586) (lf 3422855189) (lf 3422855189)) (lf 13758980293) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 6107586627) (lf 131407411994831)) (node (node (lf 100617059377319) (lf 16912449541) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 6510338139) (lf 141304224751841))))) (node (node (node (node (node (lf 548871) (lf 141303956250849) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 1187975) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238511067168) (lf 6510338127)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 6778560549)) (node (node (lf 972878684649324680) (lf 3342667) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1387141674337452068) (lf 126458870415456) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575931) (lf 186922480205844) (lf 1080995317645164718))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 15033491552) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545776) (lf 1008928926708973774)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (lf 5436416071) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3539287) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 138554169589866) (lf 105015777091751) (lf 105015777091751)) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 1335331) (lf 3473789) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 999917878962077846) (lf 132507057660081))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 10994736881380318609451) (lf 12215001142) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 84672462880915) (lf 3178809) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494649641645356941328) (lf 123158187999296) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829174300739) (lf 8121098341)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (lf 8120639529) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 6778298403) (lf 1187973) (lf 6778298403) (lf 6778298403)) (lf 35738356211759) (lf 1558297154224275530) (lf 2039929))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 1026930679425286276) (lf 7181475939)) (node (node (lf 14429905047) (lf 3473729) (lf 14429905047) (lf 14429905047)) (node (lf 483379) (lf 119861129461846) (lf 483379) (lf 483379)) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 2080595991) (lf 3539307) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 8265082710607389065360) (lf 61030076833871)) (node (node (lf 56628003282983) (lf 15033475168) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 123709890977949) (lf 16980484317)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157563659344281824) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 12214919222) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197744829) (lf 6376087631)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 15906676901)) (node (node (lf 32437673631771) (lf 3211601) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141674337337364) (lf 138553498501216) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 53330676293661) (lf 3408249) (lf 53330676293661) (lf 53330676293661)) (lf 4094124077) (lf 52232641470487) (lf 7584211025))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 828755251310133384) (lf 15436144742) (lf 828755251310133384) (lf 828755251310133384)) (lf 9445602263833815416992) (lf 1004422578034032798)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 15503769766)) (node (node (lf 120409073901723) (lf 3490139) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168982) (lf 16040730831) (lf 139104396091627)) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 15101272279) (lf 1085498367919390896))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 12886089792) (lf 129204227498147) (lf 129204227498147)) (lf 4899512387) (lf 123709890961569)) (node (node (lf 10537312403) (lf 3391803) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849705) (lf 131954281152576) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 8120999977)) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (lf 12953526455) (lf 101553310987325458780586000) (lf 9298240007368016167084)) (node (node (lf 88255274378863047984037892) (lf 12214902838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592287) (lf 12765570287405265141786) (lf 16711884985))) (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 16107315312) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 6913024067)) (node (node (lf 118209782210711) (lf 3490115) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 128657222615126) (lf 3691405347) (lf 3691405347)) (lf 5167996997) (lf 61030076801099)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 11584834534455803985946) (lf 712787) (lf 7449927727)) (node (node (lf 56628540203047) (lf 15436128358) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327662) (lf 139103322218653) (lf 7449862207)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 12886007872) (lf 3288670247) (lf 3288670247)) (lf 141300197744817) (lf 105784551419033653416149022)) (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 109963377180726) (lf 4228243495) (lf 4228243495)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 136354743648356) (lf 31339772698647) (lf 31339772698647)) (lf 6376005711) (lf 59930565189677)) (node (node (lf 12953329823) (lf 3506553) (lf 12953329823) (lf 12953329823)) (lf 68723570860061) (lf 1540282755446259734) (lf 13577312605488510795824))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 58827026571307) (lf 16107233392) (lf 58827026571307) (lf 58827026571307)) (lf 5570601027) (lf 193520556818464)) (node (node (lf 3422740499) (lf 3506485) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622121) (lf 126456320278586) (lf 35737416622121) (lf 35737416622121)) (lf 936859236700815496) (lf 6913040457)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 14966972615) (lf 130307900350669)) (node (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 1135012671898730668) (lf 136904298930377) (lf 811091))) (node (node (node (lf 368645) (lf 3162391) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 14362484822) (lf 129205167055019) (lf 129205167055019)) (lf 6778593349) (lf 141302345375905)) (node (node (lf 47832447049751) (lf 3522875) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 119860189937736) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 7583899689)) (node (node (lf 14832345237) (lf 3228009) (lf 14832345237) (lf 14832345237)) (lf 16711622839) (lf 132505178595533) (lf 9298240007367613317292)) (node (node (lf 774711505958748292) (lf 12885991488) (lf 774711505958748292) (lf 774711505958748292)) (lf 4228341807) (lf 122610245001371) (lf 208915598770236))) (node (node (node (lf 385041) (lf 3359011) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 16912621692) (lf 15906218155) (lf 15906218155)) (lf 47834057990211) (lf 106993846205060452603936802)) (node (node (lf 14563942551) (lf 3162439) (lf 14563942551) (lf 14563942551)) (node (lf 4094107699) (lf 123159932829786) (lf 4094107699) (lf 4094107699)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 3408241) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 6107619411) (lf 132507192090799)) (node (node (lf 96218610196643) (lf 16107217008) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 1826911) (lf 210014103650366)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 14362402902) (lf 3825606697) (lf 3825606697)) (lf 106115557105825) (lf 123710025162959)) (node (node (lf 270353) (lf 3260715) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 7449927719)) (node (node (lf 10404369013426501148690) (lf 3408215) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11437260579666835947542) (lf 136354877866086) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731147) (lf 62129722662989)) (node (node (lf 15100813469) (lf 3375485) (lf 15100813469) (lf 15100813469)) (lf 68723839311917) (lf 122609976533143) (lf 141303419363537))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 123710025212121)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 7584145449)) (node (node (lf 2214830101) (lf 3195235) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 1712209) (lf 139104396091621)) (node (node (lf 11476983971) (lf 1089543) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 1117015867454570696) (lf 2072825))) (node (node (node (lf 9887797121271134814212) (lf 3293463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 9445746397716005126304)) (node (node (lf 12282159251) (lf 3350935) (lf 12282159251) (lf 12282159251)) (node (lf 8855301943827497320592) (lf 128656283091016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416439491) (lf 13282196226605658472488)) (node (node (lf 2214846491) (lf 3391851) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 123709085556937) (lf 7584211047)) (node (node (lf 1368103) (lf 14362386518) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 120960977551514) (lf 17249050861))) (node (node (node (lf 385055) (lf 3522851) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 12416458889) (lf 3162443) (lf 12416458889) (lf 12416458889)) (node (lf 4094107685) (lf 131956025983066) (lf 4094107685) (lf 4094107685)) (lf 14832738507) (lf 130307900137643)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 6107586579) (lf 131407411994799)) (node (node (lf 127005338443943) (lf 16912523388) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 53332690034719) (lf 141304224751809))))) (node (node (node (node (node (lf 286739) (lf 141303956250817) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 11806208974138999439392) (lf 6510338079)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 972878685320429704) (lf 3391821) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1387141674337452052) (lf 128657893703776) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 14832738501) (lf 129758144315562)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 22817570836) (lf 1076488969238724782))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 15301640199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 1008928926708973726)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 138550679928886) (lf 12819226795) (lf 12819226795)) (lf 5436416069) (lf 15973802182)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (lf 14027448523) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3506557) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 122060220711062) (lf 141303419117745))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 7584129097)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 3020234789) (lf 11274616837) (lf 3020234789) (lf 3020234789)) (lf 35738356211743) (lf 1558297154224275482) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3326235) (lf 1417349) (lf 1417349)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 1026932878448541828) (lf 6778806339)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 4228112411) (lf 3195245) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 8855378520966094717072) (lf 7449960527)) (node (node (lf 56628540153895) (lf 15301640197) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 139103053766861) (lf 16980484285)))) (node (node (node (node (lf 1204357) (lf 1157563659344281792) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 12482723847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691389105) (lf 6376087583)) (node (node (lf 1695879) (lf 3375401) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 32437539397651) (lf 3342673) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 68727060930667)) (node (node (lf 10625612834976808796176) (lf 3424633) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 4094124061) (lf 1540282755446358086) (lf 7584210993))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 828759099802173576) (lf 15704342535) (lf 828759099802173576) (lf 828759099802173576)) (lf 1597507) (lf 1843297)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (lf 119311039013063) (lf 130857387475110)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 101167352037526) (lf 13893198023) (lf 132507057873101)) (node (node (lf 3422871587) (lf 3408255) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 136903762043081) (lf 9445818464107209818288))) (node (node (node (lf 237585) (lf 3358995) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 13422362641) (lf 129205167038635) (lf 129205167038635)) (lf 5167947843) (lf 141302345474257)) (node (node (lf 85771907383428) (lf 3440955) (lf 85771907383428) (lf 85771907383428)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (lf 12175328519692063703115) (lf 6778593321)) (node (node (lf 12684894365) (lf 3457383) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 101553901283135817486237712) (lf 8855504637150434525356)) (node (node (lf 95119098552483) (lf 12482723845) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148527) (lf 122610379350219) (lf 140754200232120))) (node (node (node (lf 1679533) (lf 3211553) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 16643981329) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 3178821) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 131955757547606) (lf 3691405331) (lf 3691405331)) (lf 7315497035) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 745555) (lf 110620845065368920025317422)) (node (node (lf 88858040197222780681601030) (lf 15704342533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864796144299327646) (lf 1008927827197264028) (lf 25636487262)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 13422362631) (lf 3825541159) (lf 3825541159)) (lf 141300197744801) (lf 123710025195735)) (node (node (lf 927837191354318982) (lf 3162411) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 117659958689846) (lf 7449468967) (lf 7449468967)) (lf 8486430125394151096454) (lf 7449927779)) (node (node (lf 10404224882845128286226) (lf 3490133) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680295) (lf 138553766936676) (lf 34638307680295) (lf 34638307680295)) (lf 7449747535) (lf 68726792478797)) (node (node (lf 15100813471) (lf 3539321) (lf 15100813471) (lf 15100813471)) (lf 4362575917) (lf 12617996332616565440534) (lf 141303419363565))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 16643981319) (lf 32438613270563) (lf 32438613270563)) (lf 6644342851) (lf 1585320401457250336)) (node (node (lf 5570224147) (lf 3522869) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 128655343566906) (lf 62126769446959) (lf 62126769446959)) (lf 972888033719779464) (lf 6913040425)) (node (node (lf 2214830107) (lf 3440993) (lf 2214830107) (lf 2214830107)) (lf 4362543159) (lf 16040714439) (lf 130307900350637)) (node (node (lf 87650737709102135901454371) (lf 3539327) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135012671898730652) (lf 15101272265) (lf 811059))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 14630469649) (lf 129205167022243) (lf 129205167022243)) (lf 6778626117) (lf 9445746397716005191888)) (node (node (lf 10256632915856606773254) (lf 3162431) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607913) (lf 123158724870216) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221763) (lf 8120770601)) (node (node (lf 14832607389) (lf 3260777) (lf 14832607389) (lf 14832607389)) (lf 12953526441) (lf 123709085573321) (lf 1957999)) (node (node (lf 1026913085091496068) (lf 13422362629) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 4228341791) (lf 122060556427466) (lf 25502392380))) (node (node (node (lf 647185) (lf 3391779) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 1876069)) (node (node (lf 12416376969) (lf 3211591) (lf 12416376969) (lf 12416376969)) (node (lf 3825623061) (lf 125358956118106) (lf 3825623061) (lf 3825623061)) (lf 12249124497688531386436) (lf 13355929156955920744490)) (node (node (lf 14966595743) (lf 3441009) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 5839151171) (lf 132507192058063)) (node (node (lf 100616656707747) (lf 16643981317) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260897) (lf 53332690034775) (lf 210014103650366)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 14630469639) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728433) (lf 123710025162911)) (node (node (lf 401425) (lf 3309867) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 61029808365639)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 138553901154406) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989319) (lf 62129722662957)) (node (node (lf 123708011454621) (lf 3391869) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 122060287959238) (lf 132507191877809))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 123710025212113)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 109964048269376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 43435877294147) (lf 8121016393)) (node (node (lf 4093911069) (lf 3309923) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 53331750412361) (lf 132507057823949)) (node (node (lf 93469629776035) (lf 1106053) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 1794139) (lf 2040037))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 14429642899) (lf 3375425) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 131954818023496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206509461699) (lf 13282196226605524254760)) (node (node (lf 2214846487) (lf 3441003) (lf 2214846487) (lf 2214846487)) (lf 1116998273120780456) (lf 132505178579145) (lf 7584211023)) (node (node (lf 30239321546787) (lf 14630469637) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 122060489179290) (lf 17249050845))) (node (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 98531217821735768226848774) (lf 55531981545509)) (node (node (lf 828750302433935496) (lf 3195211) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4094107669) (lf 136354072559706) (lf 4094107669) (lf 4094107669)) (lf 15906480331) (lf 131407411765419)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 22817685572) (lf 1080995317913796814)) (node (node (lf 127005875314855) (lf 139271) (lf 127005875314855) (lf 127005875314855)) (lf 96716463925156082222497824) (lf 53332690001999) (lf 141304224686305))))))
set_option maxRecDepth 524288 in
private def p2314630 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c266ec239047e171c2e28111022a13242618b5c91fb266447e43b7888a13ec23343b5876e01ac1da4cdb8cc6199458e8771164533663eb899d106226ac5ab4c538ac2314a66bc34b19ab07fc1174bd787622f5a669c77919a3080c3544ccf86960caa666c19f0bda196a665c6d50d7a2b842458b1c9933124c64c4cc98a1601c42f68752998f141c2314cc58922331435385a70ef21ddc0768096998b007c24886a70d5a1de41044cc38a0e119a65dccbb198629f43648ad899871b543638a8499831de43d84cbf814a02a452a8a5d0b56197a65ec06100c602a43a987b299772c4c56f86cf151532e665b8adb0d9e2a1a65bc6b50d6e29f265ac5fb15fd32ce2d084af0b4d32c60b9817f08512db62f48b6c995f14cc29387b08b831f644ce883112b625f437985c10f7532b61ab81a1020d32ae2db865e995312243534c85990a0c22653c7570fdd329616b842499470d0c3e34ca18f660a8c3d44c9f890e168a64ec1f7065d326e30e84870b4932663bb86a6992f122c2d14c95906226ac6404c9383ba1aba648c3d31891323e4f7871113cd3236146840499172f3c4c64c658eae304e1e487f0980b07743544bbf93ee2efc6028c1298b7300c4ed4c519062246c2c74c13866a1f3c3de89fb0b66276c62d89d3066a03446288391139e31344e58313182530165df89f7180a3192641cc410fa5301619a8337139630144ed87bd13f6316e1cd8c5098832f2c4ce4c0581a227044dd85b318812efe4fb8c5b1906276c6028bbf13a6034401480270f7a300c4fd8917105a22d41848b9d05c6273c62689ca980b0d544e582e31809320e2d98c830f9d316e4fb8c65177f316c5df4c89906226ac643c6011901316e1cd8c5a990b0b8c4e54c5b8052009c62d4c838b660344014802706aa0d6c4e589d305c60c244568831135616842fa8c8187921fca63fcc4918fb2ed42c74c7b9322247a63ccb770b1d31de4d6891a98eb2dbc3f74c138b72304c4f14c73830e041a46cc08307ba21244b788d897bf00a401382e317bd31c642a899910d930ce28a8c32909b24c4412c083104a2132637c39106d530166028bb698db20c44d5832d18d70ef46244c699226268449a4c678f960cb2632c9d30ffa201c4fd89f30056009c2c389151052268c3e9871b1761318e41389130b0d3186097838098bf1cfc0384c5d8e561eb23b5c76b0fdd224e4c8889298b70c3462ccb430fad315e30287f498ab1d0c3d94c538e7e1eca616c74318592d0e5a188b098a330ec6014c4f96862452626c3df0659312e0ff86a8989318043f94c4789161a9a622c7ef18872f2c4994c418b42168c197832d030614d461fc2ab012d30f641489369877245c3eb882d134d2dbe5b789aa987318343b387f6986f22bc4704c358c7230ce28b87ee915f26844574c318b521682617c6170b4125164d08944985b1d140384c2b97661fc2614c75d0fe1309e1c1837a984b1d8c35148b9917226b446f4c239052263a610c69d0fe1307e451885f9332217a60ec98f1322238a60dc18307e130663f985230fe1305e0418119108a30564cd8860982718043f989ab106224445fe4c11974622b2607c3a906f530365d587c698171d7c3f74c0985ae10aa603c3530659301645a882d122e300e01580270ada160a44ac38b0fad20ae415889498031eec45689ad12f92ffe31084e10bbd1d263a4807097fb00ac013858697f70d2c1964bf99342267a5fbc1ff065d2e96015802717491e2e3c587d297eb2d644564bf38bf61fca5f8c5f50b412fbe31185a697db2f0c45c4beb8eae1fc25f4c38506d12f9e1a9832e97cb138c2ef48b7905e22da5f1c35917c30b5c1174bdb97b6244a5efc30917bb22bc5edc82717b326343e34bd7875e01c25eac82d122d2f4e48b8bd1927622d25e7c9a112252f364c58bcb935a26aa5e4c3c308012f1e3f88bc593562f0e4188bc193161f1a445c98911152efe3de89fa977b0da4465c83111952eee2c785210fdd2ee61728bb78052009c1844bb5923e2ece4c889b097631efc4f34baf908e23e64c488f8975b19ac3dd4bab9746262a5d4c98b174f20c44d587f0974b15bc2c14b87970e22ba5d1c83113561fca5d0c48b0d592e7e432889d92de22725cec2e507220c125cdc28704812e3629b8b8c9733095c3844b9783f21ab25cac7710e112e4e33287110de52e46332871116a61bcc4ce8b8f935a256a5c6c2af012d2e2e33286f8971313fc2ee4b87934226325c2c0d501a62e0a4a7c97b129d2e0e0f581ed16932d240064b81823e0dea5bfc12f0bb52df61f1837a929320ac4a44b7b83ce0c6a5bcc5910b022dde5b7891a96eb209c457830696e7206c0648b71903200325b7c83112212d6e00681cb16b52db62f3807096d71c0c384828109fe01c25b4c5b10b452d9e15581be96cb21145b1c05d103620e240ac81500192d86271870696bf032c5aec00d16b7017440a8999106d2d664d688b88e771cec39c807096af0f4c3f84b558e362d4e1cd87d496a3122c2cf4b4f88aa2b5a5a6c481169713742244b49810620644cd8844968f21140414b458fa62d0e41489a2968326b44c54b3f888a1c0259ec351020d2cee07285a29673122c59bc1ff0d592cd619f87c696670cec1a18a92965b2cb4598cb15163a2cbe3588b26965b2cb458786b916252cb635986c51635) (ReplayFast.packedGroup 6 0x358e05480a30d72358c25c497992f625e265fc7fb0cbd322e645857e86cf18f402f80631b2a18bc325836714aa32fc2d48a710be229443658bd18f82298248bc91717a20c1a5c2c3c30fe10d9e02f806306ce29c43de85f092371d74239891398fa1fba1b3ca590c120d9a430c31d170a0c6a423c84701050d9e52c8575140202646cb87c7131a263c4c589a1132226b4489892912fe26c448d85c50b8e1fbc3f9858f0b220a64290816b087202cc04188451336218447f8d3d0afe04e42768117099a0d9c37687ba9b2f36543258a590b6e294419a8575014e02946cb899113621fcc1de842b068629326cbc915123e15fc251858e9b2b017c03185ee9b270ef42114d91926e18ea6c7c6bf14c9363631d8939927624e26c5c70f0fa5362600e812f1a6d361e6c186349b0b0e443eb4d8398ee24ca6c0ca6503ce0c7a6bfc39b1aed35f63eb81c91af726a445b83049af31e143804d7798821f5a6bac7d31ae731043f74d4f8152028c3658d4e9ae318d46b7c7d71adb2fe449a4d6b814a028c0728d6186aa041a413c2e3060918f64138d610c7935a605480a70f621f8c3d64d619ab61f0453086cb0d662944532848b1ac1359e3ae87ee9acb26c43f74d63891629925d7cbaf0105358605480a30b6212e26afc0a90146122c2d784b89abb152c3194d5b8f7a29c26acc3c919020c6c6a4c9b1117b264445e4bdb936225364c8894c96f32f6c2c0483181ca0d34083482d81ca041a413c63d00c6017c2f986170be118f62fa8089010a18ac316863d0bc617445bc882d1a9229d45388a4d1aa61f1c4c5898d1062209c4d5899f0fe61f5c1de83c30706355e1bd8a489aab24744d0897e96ef15b423984550b1e2ddc2bf4d53814a028c6a8c335020d352652a882d14e22de42fa856d01520294051810702020d5c0638a411a7a2444418891b0b1e11ac36b8d48987b30f44c7482d81462de4052882d020d34761c187d6905b2de452a80a501460cd4080835d06b6031c5208a4d1a3a22d441689171a7931e663c8d3c9a3b1ef43df8a7514c20e6c0e4830c96f3034452a856d0bea02940518d1d14e216445bc891b018e20c44c58d27021134762fa80a50146017c4e28d1d01ba0d5406781089a3b034452a856d014a028c0428a05148a03bc17180bf02120cd41ad8a4d1a3a230441689230b21353e25d8a5096f315b45bc4d4d96ee16426a5cc771315352625c8a509a8f11542bf4d458ada15fa6a1c0a701460d4c66a4d418eb61fba67bccf70b1d34fe30086329a7b15b42c04d3b840a1aba69cc2050d5934de27385de9a6b0f0c5f948e7814e028c3668231148120be41788e69a67139c2ee4d318eb634b2697c7571a5b18043f74d2b87920c6a694c0a701460d4c1184d27866a1f1a692c3bf0639348e1e484029a4315c42b98b5c9a3f1c443ea4d1d87920c7268dc31b185730ac45e4d198fde345e3ab86a69a2b0b8c18f4b71877a0cca40cc99b1031206e40d845116e12d965b280829a270b8c18e4d118df21bd427784ca9a1f1d8c6094d0d83160f1c202495b870a100a40bc0d10b4d1f861a182e5070a0c12208c8170f7a29c42088a4d0f8229843f0895b17871acc532495b8f7a29c41a187c114c229a436586cd0d8a29445208a6d17861f0453086650152029c4d5895b0fba1ffc3d68a5d0eae1fbc3f886010792295459c8a4492b726ac4ad80a9014e1ecc3d8870b0eae1bd43f88233077a0f0c1bc8a488fc3205c3de8a710f821f845304cfb83fe0cca208c8170f8229843de8a7108221f863f087e719e120de41b805c99e302a405386c519e110465348411102d2d062fa865c882333ec3e08a610f7a29c46868b410821343605380a30d9a1acc5208a6519ae2914685c33b0f8d104605380a51a16104421688010eb629b2208c7570152029c208875b0f6229b2685c9ab1a0b0ef43f84cfb8f82298433287bd14e2029c052842908461f7c4018801066a2974536870d0eb61f1c4c5883112b626ac37987ef097a17d42fd8cfa99cb029c05283350676108c1ef8a44902f205c52e8ce514ea02a405380a30112021c68287bf14e2340c5268d0b0f8e0cd419d8345148a29041188cd70d1a29943c386b90f5a29b2685ca690152029c044808700c601844c5898d1062209c4d5899f0fa61f5c385870f07060e445368a490f5a1d5c3f887ef077a17d42fd837914b2096c2eb801f09cd342667487d69a0f1d5c3d64d058152029c031806114c21d4c6828a710f921ecc5368ce18b763382682c7c50f85205e40b87c914e229d42db8a510da229b44058a4d1a070d0c680c7c719ff263467ec827133e339a67dc5d714b133e64c68ce3904e267c3e94cbd877a0de240bc0a7102e29c43df8ce2902f32f467280a9014a19742fa881719e533de235844b0969205e05480a701461b4436b8a6d14821ec43d987570d1a1fbc11889ab066a2f0a40ac817102933d61de8383085133ae239858e99cb29d4031805f0be6192c6728a7119d633ce2db8a50968b2d1448a4cf18f6629b265ec0a714c232f4677c6c514d933b64d38bd50b0133ae05480a701461b4436b86cb14da290453087b30e161a3411887d3066a33a64d188299052263c3e34ce580c6017c6724ce787361f5a672c0a70f7a1efc3e485f319c7298465e85b514da33863638a5099bf020c3b7884b125e)) (q (ReplayFast.packedGroup 6 0x381a666c34d1ba5332e3698cca97bf200c666454d86762f7a06cc03901b10b0e04f82c28583027c16042c5813e0b120c7c09d031d064604e8190857f027c15f41cd8052073206bc03901ad07c601d81f083df00ec0f741f3807607ca23dc03d08f511fe01e847e88fb00f423e445980561162024c0a10a99009601280488a9f02842a74e1184e23842731c0a71cc5373e0548dce9ad716cc6b54cc78066331a661c033198515ae054856a893b011424e4495808a125224cc0450931126e022849a892f011424b446580661192026c03f0099159605485648ad302a42b445678152159a067c02f019d0b6e05382da85b3029c16c42df814e0b7a170c0a705c12e6e12f8b9a971b01145c6420d80860832104c043041103be02080ee88c700cc23142dd814e0b720edc03103b5068e05281a2841f010c107420b8086082a233c03308cd11a6019846883b300c40ec41d78062075a0eac03103a9384e0178e129aab13ec6aa43b780660eda731c26f05b939860ab85f31cbf01bc1dd4e5d8096041a5d6c1a10cb925fe4d0897f1759396e0cd842c9cb314e429587b09caf1eac29687b29cab13843bd87009ca7012c25c4c439a5a310c31c496192f625824cfc99f0f8d394615483789c9f0f643f84e4d80960422725c7350d2539265e28d2c9c8f04b41bd4e45860a22c64c888b092bb26844ae4e43828a109a422c5290d4d20e67198767010621144cd88390fa61c6438b805c933f267c4c64e4182e20dea71fc17d06f538f62b0865c9c771cbc39880709c73093c1bc48439086020a71bc27504b538d613583049c670e8c3eb4e3185320a5c18d4e2f87b638b630387f2907f0174497883e9c5718242ba858e9c53055432c4e278e1e1f52712c7ab0a0a1ec2711c7d71c432fe448e4e1f9a8231046c54e1d81a20c7a70dc19f0851206640c800c91e326244784e1984aa0de270bc38306f1247e4c8891f0b2138562dd87ce9c2703040a380ce9c2306ec0ec4e0f809603fa706c1bd06f1382e3ab8e0988d61a9a703c04b0b76041a702c04b0975380e62087d4933f26844cf87d49c0316bc3e74dff8bf637f63b187ee9bf7095c1bc4df9828a0dea6fbc72b0e5a1f0a6fac80b0ac61ec26f9c4811be3117425b4c5f87020de40a48b6a8e9b1d0462f474b8e9601bc3a648f5933223d26f7c1ff065537b60ff8cce9bd70bac1e9836a9bd32d5c3f88de787862a4a1f7c20506650fb61f7809107d937964d189370fae378e09f86349bc30f6c6efc6130fe52f265418b0915620af45e44ddd892a14a46edc5370f5937661f58b8c9baf17ac2f680709bab17fc31c85130b1d0ece036806f0765374e1f380e10659374655b838b1595373e28285649b9b0cf46e5c2eb077e0c6a6e4c97f0f75371e22a8ad4987f010c61f4dc595562abc6a3c56f1a8d370e17282e3152136c651c80969ad3198c3328b18908726644214d55888a139a6a7c02f02a630b267bc7bb1aaa163a48aca6519ee29d44d58a7114c21f7c6b48a5d0ada1b143658a6d14a236643e989a3132224542bf844b0b6e353a6b4ccf71b6125b64cc896c99ef26ac5388a610fbe0d9c05480a30bc629742b686c50d9629b45288d690eae18043f789b11322245448f8cf70afd36ee2358dba9b83020c06b884912de216a6dfc2e5060936ee06885929b6b320c6964c5d8e221f4a4d5c9ab14ca18f402f80630f7a1efc2f98a6118ba20143588a6c98bb1efc53080a9014a197c2da86b514a126ae02f806313561ef42f94a058152029c3b88c5c935702a405189c500c626ac52885b5097212ec24287bf08cd26ae3ef89ab06ce178c53a856d0b1202a40538061140a0224031849f1b761dc45368db5168b1c6c5a24dbd932224526ddc6a7092a138c38087bf0eaa20143d84db98e3615b45a2c455168a15fa6d8c06300be18bc2f949ab8822017c03187bd1b6226ac40285f29b6318f405480a500be018c6d84db78e1e18046418d40935729a43de8a7514da1c3c031805f0be61f4c404899d149a26b43ad89ab0fe20f245228d4314821b246dac7bf14c1251e4c88946931f248c49d89b50fdd1f7e3ef8a710f7a263c3ef8a7114aa017c03185ab0be5263e31e8a550fbe29c42d080d1131e291453a80a9014a017c03185f30cbe20245268daf879236b61718ce7066e36b24c7ca550fbe29c44c785ab1ad5263e02f80630be51f7e52a805f00c61f7c4c785f30c7a02a40528daf0c7a192c6d9c0e50b4132fe65f87d29b63197c2f9498f931e18f405480a500be018c2f98daf8b5a197a65fc70b0f65263e5228a75197e29b405480a700be018c6d785f3101629341e487c7131a263c4d08991133e26c43e987f10e16341a6d7ccbf14da017c031833f0be6202c5264dad934622f418e47df8fbe2952649c7571925230e47488c28fbf32fc53680a9014e1f7c3f287b29b571dc42084da9803a030c69b4da799ea1fc26d2c3d3063932fe65f87df197e1f043f28cf199e2298265fccbf00be018c2f985a91b471b445284da18e361f4a6cac7570e05358e1ab8422997f1b446b18a5086cf18f405480a500be018c1b38d9514c217bc2f8865f0ffe32fc5368d9f8d8a29c26cecbcd0fdd366e331875d17671eec3f78bb31301366605480a70e161c443d6877114d1365e0fc86a89b2b017c03187c10be1355e1de83c31aad) (ReplayFast.packedGroup 6 0x247449a858f0b2218cc31a8513177e057c74a8339068231c42e3892b1b7a3a6443e4c7182be044408a818f18e2035a74ac0a10a2600f40e4856f1d46199c3348e991222246447488b70b8e17146df8111022a13ac74a4e998cd2199c331803d0afe34f422a80c91d313a8e05081c90ade0b9443e87bb125622dc2e385c5135a36fc08884eb071a3a860c78e9f904621c274ec56f05ca2f3c457890712122e942bf8d3d135a171c2e286630cce19a4332845508ae032c06481131d36163c63b89330c6618d42888903831e133448188709d3700f428c8e9988fa003447d4e978f7a2bca748c7bd16013a0e1728bcf115e24241848dbf0cce19a406580c9071a205441b8e7988ae15fa1b2ce771d223a2c73b83651cf20d347414e95871a2d72741ce831d2327dc5858a8d146e29bc58a8aff15762bc42b782e51d1a3a444d889af136a36f443e89071272160433386690b8e18d40578139102a044c749c86d031d3a4674682e50ade1fcc3f783d707aa3a3c49b89351b7a31ec43e89070b02163c33386690b8e02bc2908b489d1f15bc3198635186620f4438818f026e04f42e385811b7a24aa746c3c3182226b2741ce831d1729e43668ab29d1330545a34e8386ca3a0c1a28a83151e2a1453f8a8105ca15d47438e8913613a1e4e48a410fde1d5c3628a8b1d0e24dc744cdbd10fa19e42bf4e878c6618d429e81870f52109c1d88c2c9d0b26344ca8bcf120e242449c85810b8e171433386690c6602bc2888b489d071f1c4c6898b179e22bc4838c7717961fcc3f783d707aa0b945dc8e83150a28fc5038a7f150215d42c785c50b222424290857f0b0210cc056866916913a0e3e3898b17961fcc1ea83d70fde265449c8c77131a241c17286cd144e297c5818ae915ee15d42c789090b8a1484319843f0dda13ac5a38e8191fe133273fc56f0b210d961b28e7d86860d1453d43658f8e26344c588af120e2f2c3f983c314f62b1c5608ac30ada0b940e483649cf339e44d88c230f8e39ee1a2833b14ed39e651287f3152e29dc54e8a990ada0d1417281c90f8e2634457890706cb0c141b285c6935b0e144d64e779cee2bd43048ae69cef17ec3008ae49ceb0bac18d4e738a5614d425c4e7194f61b245664e6f84ae317a736c5490a862d92735caa10e222a72734c2a9055a06fa733c2030d5d398e5528a251575384612b8e3b0e05379e71d87009b930254298870913320962607c5350a62112251ec0450082168a51cc535093928a65188a28946b0f0c1e98a9294631fcc5128de6945b28945518d4115411d663ac86f294532aa46408a90943328645908711162528961e987f28c4f024431546258c4e024c3124a21811e022c3154a1d8d921b4c58a48bf814600da0dbc1b7117d2866387871b162128564fc8a7100e128464df8a9c941b03ac1964a0984de1c0a501c3910e3626fc4f8cb430fa9278602280430d5d271638089990ea926460dd8990937f07245ce49bb86aa2a724d6c2e50682072418249a1877e0cf4200499b89c611224ccc70104ea1c224c8c27103a9262645c8400804327d4010498393ba260a4c0c9d5130125f64e6897c92f727f44bd496f93ca25ba4b3c9f912cd255e4f8895692ab27644aa494193da250249fc9e9127d24f64e4893c9277274449d492f93c224ba4c3c3df181d025e4e28096925b270c496403f805a00fa01ac9bd0069237601188dc930b00c4708404d853a398a01bc02d0099009604d80370049025e4df80968033006404b4017802e025a00ac015012d008651a8020930728740104981942a00824beca0d004125ee51e802092df28940104967947200824abca310041255650c8020928328b4010493f9452008249eca09004124ee5088020925f2884010492d94060082046c08d0041022e0458020808b011401040438086008201fc03f004100d601a802091bb26ec010408f811e0082020c0410041017646e805c801b2374006486791ba219a041c92f01052086497882090e724bc439485d925e217241ec96f1079208e4b78822903f25bc40f492992de255a481c96f120522a64b788a8903b262440e492793122552463c989118d220e4c4888290b3262442c4835931220d233ac99b0ce9248e4cd896691ff266c47f489993362262440c99b1101235e4cc88d6912f266444b48879332221a42ac99910a921f64c8887c90a7264442949099342372227bc9a109ed11064d0844090d3268443441439342050a483c9a1125123364d088cc90f726b443d484f935a213a420c9ad108123a64d6892690a323a442840bd91d202f246ac8e911a9149649d852490d724ec435484992762122476c93b125923ae49d8922853725ec14d41b792f606da3ddc9870f7522864c287ba90fb26043dd487b92fa1eea43cc9830f7519d649e867490ef250433a4875927e19d2292c9090a4913de48384f6888323ac220486b91da110214dc8a1053506de43d81b690d321dc0db485390f206da428c87d036d213e43a81b6828721a40a1484b90d6050a05ec8530179212642880bc9083213c05e40839096020a41ec84901050176420805c907720ec02e4823907a0172006c82300192086410800c903f207c006481d903a0032662c01919892e0e01d8b829ccb1f1c5854ddd808a3772612c66b1849381e1ae8e149bb301146ec4dd386ba))) (q (q (ReplayFast.packedGroup 6 0x3cf436689ad0d6e2bc479d8aa5115a22bc58e80e5119623842d3836b1db21244249810b0e5a1d0c69b4f3d8f821f942ed8b1502160dac3e38c23119d3ca617283c3070a16fc3de84bf1e5e1fc43ab8f370c02181430385f51e5236fc45688b7115e232c4cb88e106d60da42018401021604dc149809d05660af415c87c7164e27dc51b8af11e761ebc4218aa5106e177c07284e90a4e32cc2b24f298b7e1ef425f8f2f07861fc41c28f370c0a181c17281c90f822c545138a5f0f8e3ca44c64f3b85ca28dc5378f3b115a2d64465831d1d4e02cc1b54f3b85ca3c5c18380c9146e29bc7538f3b11753a9e18e8e311d4e036279dc8cd1e730dac60b83689e6f3cbc3f983d707aa0f0c5678a4b14261f1c4c68995115e24e478b8f358c6a063c43688431e6730cc3194f318f822b1a797c9b118463cbc3e38ace9e5f26c445889b7105e0f0c1c284011e5b08646df4f2b9e36090a25fc2e50b7e28fc5038a8d14f60f0c1c284bf0f8e1fc43f9898d0c0e1814794c8af119a3c5c183836b06d2032460b4d6b948a35ac52a4f278eba2b225cfc119173e090a792cb130eb62c42791c66515d93c860b2831c9e3f08643ca4f1d98e23a8431a4f1b8ae219c443e44bf936e20bc4d888b1070a0f0c50389c7147e16fc6df871d09ee12fa454c56d0b211c761c2818b080513de0e58e86897f26c44588f17136e20bc4d788cd05ca0f0c1c28e8908020dac1b48dbf060e020405781a90232218c4328883103a22a441181cd08a20b0425f871d0a9213da78cc56d10f93c5e172838f1e2b032c1834e89936e20bc4d788cd136222c417283c3070a0dac1b48307080202bc08c82871d113c4e0bb84289e23006400a80429e1f1bd427786f89e1b305444c824306de3c2e05781189d2b2ca43ae8b1e982f0a4c60b436586ca2c3474a8f0996162a0c36687c116053c1e2458f018ee21a9a74ac3651d293bee3ad8b569de323544db4e8583923a0a1b2c3651d0a3bc477d85fb1e013c163e08af69e070d14768c2e51da13bee74283450f8e26344c58995179624e477d8f018d9a2bdc77fc7c116013bee3f983c307aa0f5c63887ef120e2f3c172856f1d1e24242e2857f0b0218d4002807b0dda13b406589029de33bc45808b2b0bf63bec3f98a25077a0f0c5538ad11dfb0d3c7694efb8bf615bc4fd8a3b05ca26c44d789b510fa241c49c85c50b8e044408a81131dde3bce3df8b169de33bc477985fb1de93be63ae8b569def070c0e38d2097eb2fd44d64ef58f7a2bfa779c7f307860ef41b087bd1cc63b545674ef185ca26c44d789b5120e24e43e087bd162a27dc51b8aff0ade17ec43e85c70b8a044408a81131ddf10fc74686650cd22064006886f120a063c31b84eb0a221332776c5710ae62052742c2e5151e2a042b785fb0f7a2a347768e851d0f1f045424e858bf61fcc1e18a7b07aa0f5c1de856f140e271c51f8e851a4e3a1a776c9b1136a36f461189390b0215fc3e386330c6a031c25383351cf6061c53e85b11dd70394081457d8afa2072774c3d70fe53b9e5318a2b16c93b9636b8ad89dc712843194ee18af6242276fc18f0c7507960f281e116913b762a286329db71f8410c84009db32a347628b269daf0af42004ed5869a3b4e072832c9da30e340e383049d9f15f42bd811316910d9673b83650cee1f045808b0d147629cc4fd8af3151e0b9475a87f307ae0f541e187bf16560d143e3899512723a3a75ac56d136226d46de8c7b1d6a21f2766cc690afd3146628898a9d97233c4958cdd06d13b2651a8e749d8f20bc4db4b7b87a62dea762c2bd068210025d9c66b0ec62eca761c9af0fdd3b06294856486cb0d841b24ebf87ae0f545b24ebd81a20cb275dc11516b93ae640c885701ad2ebe01e83d50fde14845d7847c98e3028404e863886cb0d941de8c709d6f2c0c57485f715ed296652c8019002a005c4974eb59272163c6e286329d57116400688f29b8b10f428985810afe032425084f11d5531c673b8dc518e21fcc4d889af1b7a31ec6118ead1d6e3ae42ba858f0b22241c5d285810b8a15fc056843908aa3ad275ccaf11d2229fa75bcb151d222a1275aceaf1d630b944844ead95022bfc748c3450f8d371673b89cf141e2acc5578aad0fe63ac42b789b1179e241c63d8dc51a8a34f42e385c5093e114406580c91d6931c673b8e971d2215b463889e7144e2c0c17287f3136226bc4da8dbd18f621f448389390afe34f42c7843d0b8a18cc27684a101923ab2638c7f305ca15b44d889af1b7a31ec43e8907174a163c2e285191d310d966388364971f23a45c78cdd0de931c673b8c711562273c5078a4715662abc556856f1d622f3c4838dc50afe34f42e385c5093e114406580c91d6a23ac63b89b512661fcc3f7863502c2147414c8e89022d3ad62c785911d5e0594484811705ce3ace40e88629d632ac4557856f148e283c48e8935135e163c2c886330c6a1fcc3f7851302be0a64412883d11f6243c4328eb30b8e24ac6de8dc50afe3ac424f84570eba153a759c15f016604dc08b4eb1955e15bc6e2857f093e114423e4eaf8cc619a474d4c7198e21ef458b4ead8a323aae22c88ef11ea2054337847c9d530f546e04ea790b2211a638ce9118e23a963de8a8e9d47289474ec909135d31c673b87c51d2e31c474ac7bd161931c62b782e51d3a) (ReplayFast.packedGroup 6 0x245a61ac5710ae62062227c843108e2074227883693fb06f412c4917951e27ec51d82e50b7e245c19a8339068a0d045538b2b15a230d43df8f55199a2c5c57981c90c0215b44fe8c49136226bc4588c7b10fa233418585910cd2199c1b580cb019220740b28863023127f62b68a7513f627f45398a3b05ca0ef41eb83d506560cb40688591123a22bc484830b0cd2198c33380c910322c7c79c8b469d530f5c7544c35951e245c1a28b2b06722a9c1a08ad1066a27ec5398a3b07060e3c1c682ff0f7e3d5458b8af3186a3d5e62489b11b7a34f279cc2071e6f08142878f10986b15b430083bd07ae0f54213832d030e03442c8891d11d631dc5e789b5126630d479b4917951e0b942df891716563ce456883c31ea626b47794f53915a22bc5e58c490fe62bcc2fa85b30b423d640728aa69e7316fc547891716560d6c4fd8a7314761efc58b8f531e723d5c7aa8af29eb322ec4d7831d0fe603445f84f5798923a144d74f5586b63d3279cc9fb14e628ec1de83d31e722a9c579832d0c020344742891d0b213d4e2df8a8f122e2cac1ad856d15e63d362d987ce9e730ef41e98ed3154d245e5398a3b0f8e2634457891715a20f0c798cf390fc1245e3e3898d115e27ec5398a3b07ea37246df89fb14e61f1c4c688af1da20fd451d8dc91a9a0f541eb898b1796265449c8f171e6a18144218837106634dc1e98aa7069a0ef44c9882b179e0b941c18917121210940d882b3043e15fc22980249b931f1c4c688af1da23c5c4ca893913162f2c0e18f391e620f5c1ea87ed1e69245e2b68af30f6a0fd43e3898d115e3b4478b89951272262c5e589fb14e628ec1728d4d077a0f5c1e983d506c63cd45538605069a039469b833103ba213a181c30306c913de48b8d3c86070b943de830309ee2a3473d87c1150a37247a387f3136226bc63d86b30d961b145438a7d15163d2c53f856d0b1e242423586650d4e1dc45444f4b81ca325a7a3ca850bea180453f80e50b4216c43658a7c9b931f04542833505ca0ef4196832b01a2039406e8a7f0c0215b42c8891d11d624244da86630fde2a1c3658757040a1a9c53e8485127913de18183350f7a0ce41a28341159e37245528f4709ee3d2c57845459e8a08142d386211e2113de3f989b118f636f474189f705ca15b42c8887d0b1e151427b807f1d3115162b680811d3113de74189b110fa199c3318dbd14de28dc5388aa50a8a13dc1f283e70a1e36c27a5ce8301ca3d2c64b86b71639325e2d88c969e8f3a0c2fa86011e9a2bc27a2c20509263c426e4ce8314e227e455282e506c20ef425f85450fde1d5c666832d0656034407280dd15e215b42c8891d121219943318b23163a081410380411e22138c6e487010fca175a2a2c9b118f62a9425f8ed515e215b475e859089ef209442388fb10b2035c064847d08aa160a25fc6011da62bc2181c7bd05ca16fc25f83f506063d1c27b87c7131a264c4c58995115e20ac5e58939176e3c5c768830901921b347a18f451a9a0f5c1ea8f350c0a180469b8843001620cc43688a3106e063c31d85450a920094161821f03ba07943e08ae9161e3d265d08ad89a9b0b943e3898d115e0c240648ed11e2e2edc4ca893913162f2c4c9882b119a1fc43f986070c0a353469b8843168e20cc43688a3106e30540c781190c760dc42a28549035a0094161821e9a9b0a341498297043e0dc408c86d710c620d401244f79e920ef41eb83d307aa2a9453889f909ee3d4c3f787571a9a1d7c3b38b2716461cb438084db17ae1fac5b682d51ea30d342124d4d9e8e3d4c7418a6f146e27dc1728843108e21646a688ad116a2f547a8856d10f619a4333881d01923d527a8cf5115493d562c1867910f535365528e8314de27dc1728f171da20c2476a883701922bc422b80d70ada35346a24f53954a18047a8ced515e13d2627b87f118923d227a7c10b0bb53d2657887571e913d3607285a10b623d2e3678ae09e933a0c36786b715c2311c58e44f79d0629bc51b8a7113f227dc4d78e850ada2bc436486cf0d6e2c9c57084f716393d1e2df80290392070c0e38e830f8e26344c58995115e2f2c49c8f171e863d147988f390fda0f5c1ea8f331a6f1f1c4c68bcf1a6d3d163e08a269e731f1c4c58bcb0fe6181430387f1131a22bc78b88cd179e070c01482e51e713d0e3e08a5e9e733b6479c85710afe3cfe21b89089e73207c40e8865108e046479c4e838f822c52181ca3f1482271c4e48a07151a1f0454287c7131a0c0c741856d14fe1acc36586c5150e29f454584f78b62122c35386ad0b3e32643bc8623002e3c42181c7c1150a281c4e38a3f0b7e13dc0e28f311e7e181c30287ed06053ce61498370860707143e3898d115e3c5c46682e51db23d0c1818f389e871f1c4c68bcf16f2161c7768457106d3d061c1810b06d53cfe51f8a070f8e26344578f17132a24e44c58bcb07ea1fcc79ec3d707aa3cd279bc843106e115c2c34f318f8e26344578f1713162f2c5e787ef0fe2181c30283d51a6f210c4238837089e3b6440e44bf8f7a12fc69b8acf0d9a3cc2794c7c7131a22bc7688f17132a24e44e98a1314961fc46f483d5108621b441b818f01ca18ec2d085450b622afa76cc57301922de2227c571089e15fa69bc7bd097e3cdc30086050c0e17d42df8f2f05ca0f0c1c287f11e52)) (q (ReplayFast.packedGroup 6 0x1f442758d85134626744d388e9179624e47e285fb0fde17ec6de83d705ca15bc43e85c50b8e1474376843f022215fc31a863309e2240a7e2ca1f14ae2a6456185171f8717d47c68e7689d70f541eb82e515fe28dc537856f0bf636144d1899d134e21f44748bcb127217142e387ef0a3a1bb421f8111104a20f44828871099a063c27586369ef33d84172830307223de45418a3f138e281c54085fb1f9636141eb83d51346267445888e9179636fc18387ef035715bc064887d0b8a06ac7e14f7986063f147bc8fcf9b0a268c6118e649f8b3d847e283029f9b31c479986351d27210c09e8e929f8b0b941c88fc51f96287c52b8d85133a232c5e583690fe21fcc60c82930c0e3e4a7e5c5fb1f413f2662087f2996b36144d1899d18462f2c3e38cb50fe53f167af83c307aa0f5c17283911b0a268c4ce89a7116223a45e58939176e36fc78b8ed1060e26fc0e180c91f8a17ec2b787ef0b8a21f428e86ed087e3f244ffc4cd120a01744ff800c9f93014c2758637031e21b44218fc78f7e289a7e2c7bf15ed3f0e28e843f16913f060b280b302313e5e0b38f969f7f305408c4fbd9162233a7ddc017127936c676986230c420f946d84fb9802e259a7dbc54d13953ed64d389390c693ece2ca858f016e035a2bcc0ad0af216427d8cb631e662d1a7d7c2d50f653eb63b18b1c9f5703940824fa9869a12fa7c8c3c307aa0f5c7c84fa79b7e3b447d2c1c316b93e7e2bc80b30b213e463e3898d115e3b445b18b470c0a3e427cbc2e51da20c1c41180af10ca04627c8c9b1126e21bc7c88b4697bb2f747814f919866063c31c4f6d82c218d26eac18f1ba93d861818f611eda2a0c7c88f971f3e0d045628f5515ce184c7d0cf950fe53e7e7d087f31f3e26c27d0c2e5072205a47d0836a9f2f3e445418f971f4e0ce41a08a9b158a3e941428a5d13ca0b941c887570ec21db41498b09160a0da435386a911aa08144d487d5199a1c2c78885290f513e9e7d18fa59f2a1fc27d1c2e507220a4c1b48fa1919e3e7e45889bf1ef53e5e7c88a8314b6288c2df8f9706822b147aa8ae70ada3e545118a5b07221fc460c883d0106219444f8d851f3b0b944d1899d116221f4465836b06d206d4377824300ae071c7cdc1191f3303241854f979f2630647cacf63135d3e4e1c8883d10ca3e4c6c24bbd977a22b27c9c2e51346267445888cb1f0e0daa7c8ca8305ca0e4458583451cca26344c58bf9119a2f2c3ea83690fe21c2c37382330eae1c0c5834f6d85ca0e446c2899d11962f2c1b583690fe21fcc1498f6d1e8d3e3e7c68ac09f0b1bbc1214f6d9b0a26745e587f30c0a181c3f8839105ca232c1b4829306d6269c49c89a3116236f45fc85bf17fa3dbc7b68a3f140e20f45a388650232032c1858581035230d27b6cdbd0fe6181430385f50fe20a4c62488b105ca3db419c83411ede16fc7c28a931416290c41e88651ed604640e48f8b81960c2a7c2cf6f0b7e3e2c7c68a53107a2d1c4328f849f1b16cc6d94f8b94263d5450d4f6d9b7a3dbc3f986070bea1fc41498c49116216fc1728dbf1e2e3b447c381c310c621947b6889d0b66090c7ac85a11e360394505881c9e8f18143038d851346308c4588dbd0b7e0b941c88f5d147e281c5468843168e1f1c43f8c151ede39ec08c8f4700ae032c33b830b1f1306a40e64f5d8b7e3d727c3c2e51e2e3c2c1834f5d9b0a268c4588dbd05ca0e445fe8f5d068a28dc5378b47182a3dbc7c2c1191f07032c7c0c30b0b023df60e18c349edf15cc06485809ebb36144d18dbd17fa269c49c899d1796308c45882e507221f1c6df8f171da20c1c51b8a6f038603247ae4f6186060f4c1e18f611ede2a0c5628a9b069e1efc7be8b029eff18442c84f7d8d9e385456b4f7b8f7e2c0a7bcc7bf160626fc7bbc8b7135236125ddc61117753dd6290858e9ee3184463e876a9edf0f0c1ea83d307ae0e446c289a3133a269c6de88b118f62f2c49c8f6f1ee2281c51f87c51e66210c46283489ee71efc5424f71878629ec50389c7147e0f541eb82e51b7e3c5c18380c917963dcc0e281cb1eb93dbe1e18f6f066a3dd47b886cf1c2a2afa7bacf6f066a36144d18dbd07222ff44ce8bcb134e24e479989a318f622c46de83d305ca3dcc0e486cf061603247ba86010ada164463880391d513dd67a68e1515a53dce7b586010ada1644319858f10f600e46e24f6f9b0a269c49c899d1796268c63d88b11b7a0f0c1ea83d705ca0e445db8dbf1e2e3b4418381c301923dba7b8c7bf158d3dae1ad8f6a9edf3dc47b78a4b14263d727b8c6010ada164463880391eb93dbe7aa8f6d9436294c7ae4f6b8f7e1f3c2d98ae89ec30f0c1ea83d307ae0ef43e883611ec22a0c51f8a07151a29dc53d8d85134626744d38c23179624e43e383350a2e18047698a7e9ec33d845858f69868a3d9e3e38f65931a3d8e5fc8d849ec30f0c1ea83d307ae0ef43e883611b0a26744d38bcb12723d7c19a8345146e29bc5678aa5097e145e31a87ef0c66061c28b84270856210c13c886d077204d40c744bf877a12fa7afcd85134e24e44ce8bcb1346308c4588dbd07aa0f5c17283911b7e3c5c7688bb7060e070c06487c7146e29bc7aec44f1e6718147994f5b89161aba79cc6690cce206248bc60111510c0e1818b0d0f7a3c221b2cb050ec62c1a181c3650606) (ReplayFast.packedGroup 6 0x26744d388b111962f2c49c8d4d0bf62a0461e87f106d60da46d2c2931e8d35363f983d507ae0b9479986330c6a3f347e2884306162204436890b031e015c02c81370a9e0dbc3658f8898e73d9c02ace8f00aa0c0c7c88a8d1656369419a833906822a94567880118e618046a68af11b623a12639cb271d0a28dc4fb8a8d136a24e44d7890705ca31cc57f856f12123cd47774c738d2a2b3c2df8db115e226c46de8c731bab032c69e4db194e236c47e94c7394de28dc4fb8a8d136a24e44d788cd136231ec45882e515e215b42c788a9121210f40688c731baa30547e08e9f071a071c1b7830b046e2dca639c49f0a9622fc2de8c730c713bbe2e285c7022a044c7778e829b4b0c0c02a8f91151a2cac4d88f2f100236943008af10bea29bc51b89f71f522a947428fd381ca0d3453889f91da6169c666832f07ca3d127d4c6050c0e22c478b8ed1117a36f417283d30636077c0f18f6f089d36965468f2f10023694742cb27151a1af458e4da5951a3cbc4008b27151a26d449c8da51aba2b826d2c9b114de28dc4fb88bd135e0b946d28af10ada3a1475a4dd590de23dc6ea847c9f2326c46118f911d222a3a7c8c9b118463a443e38e7d10023a1e54586c51d0d369664b8f4b1b493e1e5918665162937564da8939136231ec03f8dd49d3f18d4319815f031e152474f4da581a236945524f3b8a6a18a276dc3851db53cd608885c69e6305f42ee4f2d831e3ca641e88709e1312f43804edf9dbe1f1a02ac0551d1f3c245864c1787a636cc54d47e385ca0c1c1b58369019205a460b44ed9da62b9a02ac2e5060601546a687f30fde0f5c1ea83c30fc62a3c51f8a07150229ec40084ed15151f8e3f983c307aa0f5c3f782e50fc62cac57f8a3714de2b3c4008b2709db35043af8fc511fe15bc7478937126a36f443e89070afe171421b84ed09991f8e74887e31dbf265449c8c709a9b17ec303860513be287c52b8a8116022bfc5ee8e91170e35344ca83d5078624e441e8ac310e220040c78afd1cda18ea61ec3d3187a29da731c8990485364620b8ed280ab0c0c1b080551b2228947318a7714861f8a6c8c2e50c0e18143008d91147e281c5468a771cf61f1c1e98b571db2262c5ac8ea69b23364430086050c0e16fc1728edf165627dc51b8aa507a60ce45ab8f3b070a0e3c1c68acf10022c9c3b088431cda21b40c7863b126e36f445e8f6f1d4d3b7e1728b871d22262c5ac8edf1a9a00e401d8323141535361a28e91131a22bc5dc8f311a993b7e1a28e91131a22bc5dc89951272308c302860707a60f541e18a35154e282c40088431f222a8c43685491dbd0156187830300aa2a3c51f8a411392281c5468f2d0fe61fbc1de83d707aa0f0c3ab8a7b069a20045458d410ebe2a24421886d1da63ca453f8dbd18f615b47b78ea90b213cb650389c7147e0b942fa86070c0a180453f80e50b4216c453e8c3d0fe21b44545880114f639f41c28ed90f8e26345e788af119a1f8478b836903520984149844e987b180453f83bd07863b5453d4055860601547968a6f187a31c2796c7ef0eae1fcc1e183d507ae0ef418787e3165627e45388a37159e0d344008b271a821d7c591884310da3ca46de8c7b1ede3aa476988a915e13ca617288cf126e18d40c78135071e04dc39d836f1b9308cc38147e38fe60f0c1ea83d7068a2f745c38e91131a2654457893917723cd431a86331476284c0c7880110de28cc2a48b6280ab0c0c02a87f10fc63646050809d14de18ec61ecc3d1d2101561e180551f52028404e8d909997086c18547e38fc6308c7488b2b1162332c4d68e8299971f8c6118e910c022bc42fa80e50b4e2cac567880119962c9a3f1c7570c0217d417288cf1b920e3c5c3836906d62cac5788233021603942ed85df0b4e1f8c2f384470a5e1c0c2734dc9926e238c46786050c0e16fc1728dc9070a0d04200836b056a3ca451b8b47182a04647c38bd31edd3ca6748898d115e3cb26e4c6010b7e372457889db143635326e4c6050c0e17d42df80e50b4216c46e48b2b146e2b3c5708801164e1d842a588431fa537261a28e91131a22bc5dc8d4d0dae285a6a6c3451b92353202ac3c31f523ca402a4fa998463a447d48ace9e5318045c38f2915e12e1e1a287c7170e3c5a02ac9370c023f5402a805b1fb22bc450d83451f213f661e185f517ba28dc56780e50b420d342d88fd897bb0d145ee4fd9926e0f0c1ea86050c0e210c436818f0c763f641a28b2b15c2152c5938801159d3f6602d80551f2212fa7eac3c307aa180430286071e522bcc4ed8a1b158220044218fd515dd3f5e7368ede9e533f4419a834d1e513f567368fd390da3b7a794c7ed0786181430385f51e522b3a7e8c3bd1da53f161eb83d5168d3f0e1758da49ef31fcc1ea83d70fae1f4c3198f33072613cc5b24f6186d20db41798118920713e42b2451789821712181cf6106c20c0c3e88f7912062a0c51f8a0715023f2c6c283bd07ae0f541e1899d134e29ec5e589390bf60cd428b49039ef23d841818339068a240c7e28a9b1f862c2a7e2cfcb15322bfc7e1cfc31f41240e7bc834506723d84172830307ae0f544818a2313c6296c57a8a9b16163f0c2b78d851346267443e88e9179617142e387ef0a3a04545a38f391ef5240e7bc8341068a0ce419a8f6106060f541eb83bd06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x13047ffcaf103423a927fecf69164d2ebe2b682e50fde35043ae875f1dd6031c06481091d5200dc24f8d85134631ec43e8597087a2eba775cfc507220b9418581c3039236144d18dbd10fa161421b867489833ffc7fe85751dd63e543f7875f173a070c76882e507220c1c5db8fc51e2e032475f88191b0a1304800c99d11d217127fecf951ffe3bac7fe4fff8da628da7fec7ef0ebe35041ea83d7173a070c76882e507220c1c7e28f171e1a3614798c8d513513bae3698a6e9d4b0d347754e879d0e3cc47524ffb97aa22827fcc66510f93fde5d388de9feb20241ad87ce9fe73fcc5a3484d909a18527f9cf3910f53fc674e87f09fdf111c29784949daf0d0476b4f319d0e1ef47984fed8ade2eca7f5c7bd16513ea63688a7c9d0f3ea45478e8715193fa63628a849fcf187c30e8f109fcb0f543a4c7610fe11d1e3a387489fc706847f0c34d084d3f762f1865c8c7b3f7405280a90c7a19827efc1a10b5a20c276dcfd31db62c9c76b8ace9db71b4c7e98acd07861fcc4d889b711623b6a7eec0a50152197a7e6c03d0072164a7dac75b0fe13ea67da8fcd1f513f6e02e890e9f170b941c78f8a9f6b2c9c7da8b289fb316b46d94fd78daa2b8276bc3c31dae3b1c3f94fd58dae2b7a7e9c34506822b3a7e7cdb315813b5e1c28ed69f9b1f0450e4fb58d9a1f045894edb905e3b6a5a8c5a916a13b6e5938edb15993ea659586d316513e8e39087d29f3b0e543eb439387263e6639187d49f2f18cc7c8cd6d0fa53e3e3ab8bc69f1309ac3ea4f818e321f527bdc2eb063a3a9c2b980ad16f13d7e2d88db29e5f35b431b4f299f6a3612746c9390c6d2f262b7857e89db11b47a9430390aa20542368fb2835702b406c405585ca0c0c02a81ab1446296c5418bc9161a0e442768807158a0f0c1a08f950fe630643f88fa31b0a268c4ce89a91162232c4178f1706d6100c0b48c179e520642276c1ab060601545e48b0d07222a0c52d89e314460b9458484ed182e1fcc60c87f10ec23cbc4d1899d1162232c1b58169168e08dc2b78f5e982f0e444d78bf91d1913b6181805503562f244098b09161a2a0c1e98a9b069e13b42fa8d8513463e0460b88b11ef62b9a60bc5b3182d3dee51189e314b63f141c882e51ef53e062fa8f8d0c222b9a276c1ab00aa0f4c54d83bd06062f2458683911506296c51182e51eee3cbc4d1899d17961fbc3af8fc509da278c5118f7b8ada3d7e43e87bf16063cf60e48f991e713cbe1c88e8d8faa1c6c7bd4e63907e227c1c882e51d192f265418a5b14460b941b087fd0ff22b1458483c3070a0d045e488e311c2237c45888cd17963b446df836b06d21fcc60c87f1038605a41498c3d968e1d6c73141ab80aa0b941818c3d0fa20e440d58a3f140e36144d1899d134e36f463d88cb179624e47978fcb06d60da43f98c190fe205a414985f5168e3054540810b0bb6177c27e85f3026a3dbc08c4f2f87a60f0c53b8a7b100e2a2c79785f50c023e3453f4f2f8fde35743ab875d14fa2d0e5438c4714fe3cbc35341ab987a015418181ab1f960e441728fa10bea181c30286011b0a268c4ce8bf9117a2f2c3f88f3d046e294c5a185b306723d6279ec0390076286c1918f8d141508de172899d11960da4149836b134622c47a38083107a2d1c44f88651f3a15cc61a811903863e2a0d5c39105ca0f5c1ea83c3035628d44e98a4b142636144d1899d134e36f44588bcb12723ccc7e28f811f9a17d43008f8e83570f4c40381ab0bea18045a1823714163e3450d4b4394863e34529423787a617d42fd86011e7a0b941c88d85134622c47a3899d119636f430283d507ae3f144238c1516860324065811906de3d7c11b8c35103a21f47bec4370afd3d7e1728d8507220f5c065860507aa20f443889a311623d1c4d3893907863f5a79ecaa31f1a2bba5a1cf471f0126fe5a18306835706ac4df8a3319971b247e349bf9b0a269c49c8c71133a2f2c1728391134622c44df80cb199526fe1e18f3c835736144d3893918e226745e587ef05ca0e444d188b11e8e23a446583d507ae26fc5ce83071da2070c7e381ab07220b94458830701961fbc172839111623d1c1ea83d701923d7c7e28f0d1e3620627afc75f1ebb1efc5894e8d973a3e5c7464f538aee163a7a3c02700520c2a5d7c7f307ae28945d78ea90b2d3bce6c28d6d0c6539b60508e6c9d1b0dbc0e182429d130414083814d034530f602a8ea500aa0b9418187bd147629cc7a38ad107860e141a08e8d0bf6181c302860115e63d4c61e85b31e2e2a9c7448b571eb223343f14e8d9d1a3bca7a3c8071e632ca43df86c9162d3cbe2358eef8ada163a762c6b1163d358607285b31ac13a3e21e847c9d0b16bc5a84db191d224ca6d2c3851d8935361e187f2996b14a42b44c3d8bea18047c68af289d714bc27344bf9e62175a02ac30300aa1f4440883f5187a2a345858cb5066a0ce455284bf15fe13ac7e544bf961636144d38939133a2f2c46589a3116236f41c882e5097e1fcc3f8836b06d2306430382931eb912fe5378a3713ee2c2c17283d707aa12fc7e68f33061616047be8fc4996b2c2c546839105ca3d7c65a8d85133a232c5e5836b06d21fc46d287f298e720647e24c3d80aa30f454183451f9d30f618180550fa220343c4881107ea0e441728c73068a28fc5038d851346) (ReplayFast.packedGroup 6 0xf4c1de8675006e2a925eec1a102112ec6306876a970f112c349493187860f4c1de851700aa19d4567880b187919d61a28f6704390c0e3b886a8843b0f0c1e9851700aa08743de8aa715a216e44028674843b0f0c1e9851705ca01545d889310706087451d8a7313f62a9c5688b2b068a3a444c6898b115e31dc18283070386031c06485b70b5a06841a688bf15c62bcc07f856d01a222a42c9861108da31ca10ec38307860f541e983d7077a0b943ff830313ee27e45388a3714de2a945678bd70bd615843e08b150b5a06841a68ccd15e22eb4215832d065615b42fa82cf01a222a448e88af12121adc10e8f3716390c0e3ff838307860f4c1eb82e5068a3a445ee86cd131a262c4578c77176e0c1418381c3170e03243e08ac7144e27a452f8a61075e2f5c2db85ad0342375c274856115b22ba432e88370bea0c0a5d7c60d0fdd24c61e183d3077a24c41e183d3077a1ffc5d78aa51fc62b3a5d7c7ff07860f4c1de86cd175d332e3048ae897630f0c1e983bd0a2e01545d889f914e22cac56787ff19962f5c2f5856103421982665c7ff187b3f8c5524bb187860f4c1de8361176230f453a8aa715a2202c01bc1a1069a10ac13c83b902ae054c33081090ac600da61ec6cd07860f4c3e087ff0c7a2b1c4f483af187a06846eb85610cc130f65eb802d005e27340d0834d02112ec61e183d3077a1b3449887ff175f1f045638fe315392e9e221846296e715bc2e34931954e2b444058fe28c2b0b543d7451780aa3a1c0da8a8b0a2e24c430a85b915192d0e50183689263281c4e38a3f07220b944988a8d16e61fcc7f287f118321d6c5a189a3133a22c4465836906d605a441e8083168e219444f8a0306163e2c06481190ade21f479c8f7296870e445a14b73872226bc5fc8b438faa1c6c7b94931940e28fc1c882e51f4236144d1899d1162232c5e5836906d63f943f88c1902d21d6c5a38c15110222644988a031cfa39ec1858f8b018e03240d08ea50232182453f4a038352098412149318d8a0c140d482610399145e1e983c314ee29ec28b85b916e5244e3af8471122519d61a787ce8a2f2a2c54685170c2a17d41e98a7707aa0f5c5458a07147e0b946d98a7f0c22209447d856d1b0a268c6de8c7b10fa3ea424f86b91ede3514754843708fa164a30ac5b71f51145e5468a8b1b0a268c4ce8c7b17963ea43f787570eba2d0a260c0d1043715b42c88d4b0f8d06d674380550982145c61e821b036908de5d3899c836b2ebc36481b4843b3cf45a341b587220b947e38d85134626746de88cb17960da41b58fe50fe230640b4875b0eba08dc5a3856f10fa06d47be8674843716e428b8c3d0d9218bc5018d85134626944bc899d11962f2c7e38eeb043a1c8c39082e5072222c47a385f50c2a184410d4615878618547e78a348c2b20247b5421d9b7a1fb41ea83d7043a30cc421890b0c2a15bc66584f10afd18561eb83d5104a24c442382e5072222c47a38fc51b7a18542b6887d1cc613c45d885851e3619cc064881c9cc70f541eb88431216332e36a80489763016c7ff4a038fda0f541c882e514062ec47e38eeb1b0a268c4d2899d116225e44658bcb1e2e2e741838ed1038603246658f1f0e421c3c75f860d1cc5332e6de83d507ae30cc2274c3d8a2e30f42dc8a6b13e628cc66583411fea2b32665c39105ca36144d1899d1162232c5e58b9d060e3b441b4836b0fe230640e180c902d20a4c4238083103a227c7954c3d8b7230f228bc5b91f423b6c28b8baf8d923baa28bcedb19961b246c2899d1796268c4588517066a0f4c76b87bf158e298440481a1175e3daa28bc3d507ae0e441728a031f8e2ec47758d851346267445888cb11d22f2c5ce83071da21fbc6a081c30ebe2d1c44c824306de04e40578b631e1a206476785169dd71efc52f4edb9f4230f61e983c315462b345b9c34f10121f3a50ac27905b51306743805509823ff450a86d30b6e3f5a50acffd0da617d450a8b7306722a9461e86091dd530f67fe86d306722a945378a370bea0e446d98af10c2618446c2899d179608dc3f84b73942a3ff43698a6f146e0e441728b730c1a183c6c289a3133a22c44658bcb173a3b441b48fe50fe2070c61e4b739ffa1b4c5378a371b0a26741c882e511962f2c1b58fe5183205a47c94a159ffa1b4c2fa83d3154a3b6c6c289a31b6622c457886091ffa1b4c6c2899d119626944bc89a307862b3c0d083d3154a1fb45378a3713ee17d41c882e51b662bc4308856d10f6285410e87210e46086e75f821b1f1528562b68a3714de3f1457f8dbd07aa0f5c4fb82e50a7a19642f285e1142a09747c184f11ffe161478d867316e53e0e7e282e51f063afa7ffcc1505ca0164278858501923c3408c81b506dd087610e87949dd736cc5784edb9ffa3ddc36983c3159e0f4c552839105ca2e7418381c3018e36144ce8edb0c123ffa76dc8cb05ca0c1c0638ed107862b3c1e98aa507aa0f5c5378a3713ee3c5c06481a11d4a2bc4308856d1f8a21ec78686711031130674380551db613047fe8fa10da629bc51b85ad15e23e547bb856d07a61fbc6a0875d0ebe3bac6c280c913463aa448f44c19d0e01547fe8fa1077a0f4c2608335068a29c451b8a6f154a0cb40d080d101ca2bc47bb8baf200726c463d88a889830f4c1c882e51eee0c1c06386d3154a)) (q (ReplayFast.packedGroup 6 0xbc01683c920f20c740688101030e100c47188df11622f2c18387f1183241840568ea6a03f003c009801113da260c84185f500d227544e683c90b5a0b8c19b802f005a32044d889b7117a20bc18e831b01a204040c3901f0809421e6148940a10701a44ea89cd0792003c009801105c60cdc84180d1063a230c4cb87bd0f8e259a842c2a50e05420e0078013002227b44c190818b5a168283fc37b127541f60d8907b911607c2837c2550e1127d615783f093db004c008800f13ea16e44e682e300d2275419b83c920de25ec83c89ed063541e61cd88bb20d72fe43eb49ed80260044007858920d60d7449e89cd03ce27b40ee806913aa0f2483a87f120ef1d5c354507587360f241718337136226dc839c8b1117a20bc182831b0426410a838c6091f92339a837c7bd13e941b63048d58a0870e6c20043c785c60cdc1e380d506393e960e38fa49e2b0e6478a501f856607740168031042a08ac4e4500f8f8e307420149f593ea16dc4ec80130022003c4b389cd00d2275419b87c7001e0044009898d17f2403c4bd87c120b511c630884710b1d403e0348d2399ce27524adc337077e256a4fac0130022003c4b389cd0b120b8c03489d5066e019c032802f005a27d44f487c112f60eec1cd8b351316265c5ac882f1a46040406880ef02f20c740bf837b203d348e03489d5139a0cdc0c38d2293eb004c008800f12ce19dc3e180130022003c82186cb13ea2554019802d201d41ae017802d001e0414084817301dd41a6228881ca0cf1fcc60c884ca0cb22c4826c9a319cd412e2d585a080d3412c4f480690f7e27e2825c011001e004c03489f906b63f3c4ec86cf1392402c36380209f9f0d6c2dd904b1f9e406e40387ce97bb1b3449e409784121aa2034cbdd139a019c01980130022003c018833b203624f436689e9209a25ec36986d70d821a4c4fa895513da1c2c39580690ef21ddc12d809707c6385c4cf4069806200cc349872b17ba0194009801100d2003c35386a9188e1224104829f09ce02441f082a51bea18ac1c085f30bae04ca831c767108541360098011001e24f4366904c906720cc012506187b60c740b687f2a0bb02bc08b5059825a176a7ccc3a11f31411e35c89409a971f1c6a58592a037411c4e68033005a004c008800f0062418416b901b13ca41744aa8563045637d425a82ad0d4a083a80dc33b05c6270c4de80230f8e26344c5899517f22f2c5ac89390fae1f4c7198e2f1e660e84385905913d21c9480d50618676004c008800f00421b144f4905f806600c4349870b2041417619d87c7131a2fe43e9870b20b2416e36589e8a0b300cc0188692a08f004c008800f208e25ea342c8a10f762f5445b85830d0a0c2282bc5fb0fe6171c1de905382160dea826c7c113d1411e0098011001e0d5c805802120871f048214f7b891212d2652c80119492f764e680130022003c4e8904712f6414c4b3833b1ef627943e089e920ae27241ab8bdd0b6e413282bc00f0022004c4bd87c113d21b344b34f7b87a6270c4de87c713162f2c5ac8c491c5a1fc460c8f7aa0ab265c3e35053801e0044009904720a31ef44bd504f8cc633da825c35b17b9411e4e889cd2096411a826c6cb13b1412e0098011001e412c7fa8f6712cd3fd62dc8ff497bb00bc0168bdca09700bc0168335067627e4824c5b917b9411e4e889cd001e004c00883d313ca3f2c49783910fa236141e982eb00ca01a44ce8bcb119628941b585f5021617cc2ed504586763d9a821c6c513d13db63018f6ca08303542c8503f825a177c37f8380a07b21ec4c5471d87821c72716c3d71c5940ee30488a8a07315bc2c04c578ebe315a81bc6010c6940d6202813f080140ce2788d44a06340bc201813d1a7940be0a08d3ca05b16c42d0502b8ebe18143f74c95992a262a489c611122540a60fe902785960ac2812c391133d408e0fd83e50661408667c87c6a03f0efc4e8501d83960e5c182501b96c62d1c80cc3d91c621fc280bc2550e0540565fc87d320272f3c484867d0afd40463438586a01700b4018900aa01f158c25d500d81a2061c07f500b85ae08c2804c6a70d5a1de410450078cce19a440a500580ce00b4018822d04620a7c16e4fab805e00b47d54ffd9ffa00827ffc6670cd22d724f8c9f1060d268615e89a09ffb1ac44a04d838ada33ac6c18d5c9faf1cb43804fcf806600b40348cb5896e32d425d4fc78d6200827d4c0cb1f27115c2288b5c9f0721ec4ce4f7d82ee068a7b9c7370e6a01c27b5c1e70cda0c7c069881c8ea701b403587529ed311dc23c8b489e8f0efc78f831c9e7b158c25c4f3788861272795c5630cc13c7e48488ba9e1b1d5c3d54b75863a2dd445d4edb86f609cc1c04ed7851e06b41204ed18f6e0c124b7ca5d002e00544b74ecf8bb6177c0ab84fd00e13aa633482e710f92d6e0e28b5a9d4b0e8439387d49d0f19a4173890898e700f45b18c729cc70c1c5e9858098e7147c0b78b4692630c7414a831e88db15dc23685928ceb07fc1a9822c843b012c25b4037843a145c02a8931006e0d843e883b510160f4c1de8f69154a16dc2d681a1069a22fc21582790772055c0a980ff01a219d44ce8d84987b005c00c80408ceb2bc42b68ae1101631dc2c885930bea11ac2398bad163a1e7c35340378a2e01541b0821d0fa224c41da880b0c7a) (ReplayFast.packedGroup 6 0x30f23a3c00f0e8d3dce0078f729e8b003c7a24f11801e3c422a2c00f0a8938460078e109cdf003c737408d801e0232510c00f1441379e0078de68117003c0454041801e0102047c00f011d010e0078042947b003c51e4045801e01124f0c00f13c11d36007874c9baf003c6eb4c5f801e317a71dc00f1c7533260078cc8985b003c6164bd7801e2f5a5b6c00f16d901c6007807096d7003c5b5473b801e1cea84cc15702960df284bc6090fdd425627d84e4a1271d5c357509184e20962847c14d08513dde5e28a24973b06b40f84b5b8c260f343fa49e988ae11445ad4515830e1972019c34b07be37ba016c1c505ce0c22011c34b0661004e076832c80233ddc5ce400f806627a401180130022003c016835506a2145280bc77d202d4236393839d0fa9422e63b903aa10f18246a050858f321972841c9a316a541fe3ab8c04a0b70e5c0e5830c9ffb11cc7e7c5750bee163a691c6230b4127e624b85a693cb15d43048cea93b3034419940318ade21ea017c6110ed500b6017802d0061259e63d89168063004c008800f006224f233ac9d9041500c633a802f002600440078fcf1a46259a016c03313d2008c01680130022003c0188ffc93b30ab4842467593b200bc01989e90026004400789e513f219d4367893c8ceb00cc4f480130022003c33a49e593ca27627fec22d03fe3ff2806c7630fe1401615984009683121c25a49c98f4e08c2017c011001e004c01989e9005e259c011802d00621b344e4822d03fe2d027d5c55b0f512796019905a805f00bc4f28011001e004c01989e91f56201401090050d9224f27d5c02f13ca27562dc87ce805f0044007801320a20044007801313aa339c4d189a718f624e40178fab130500be017802d0c02245c8068634a0bf0f345b250478c121fca805c5750bee16427d5cfab004519d633a8ffda0163ff27d5c5b31f553df627087730e0119d6011802d006219d2691c0330d9a27a25a0c6b31281277607285ad0b45256e2b685928067008c0098011001e1efc4b3895b004200cc4ee8345139207fc82349dd8026004400787bf12ce1f0482f897a82c7175c29c8700806700cc0098011001e1efc4b387c112f6008c19583350f8e26345fc834d1a45019e0b081630fe500ce0098011001e1efc4b3895b004200cc03386d31279019e03389d1004600b40189005064a08aa4e8c2a105b900ce01880330d261c2c1de80130022003c3e0897b12b60084011802d07be27441c885170faa0d2c4ce822d179607fc843495b8026004400787bf12ce00cc0188f7d0f8e26345fc895b168227524adc013001e00444ee89410f7e259c4ad86c112793df60098011001e1efc4b38343068a26044ad89c8991b0d345eec0e518992d06349800f0022004c3e0897b0e162d4a4eec0130022003c3df89670f8225ec01980310d261c2c4ee89d5068633a45a949dd8022003c00987bf12ce256c49e83450f8225ec01880330d261c2c01189dd07be40944e849dd8022003c00987bf12ce256c49e83450f8225ec01880330d261cac385806716821de44ee4b41801e004400987c112f600c401986930e161efc4b3802300ce1aa410389dd84b6267c007801100261f044bd838307220de449d49cd8556082a4e1c7d5137b2fe4470495b80460d2c80545bd852a16f2460c1af034e0c122dec289080114565ee8966815b0bbc2b9890880d318ec28a854e80cb061c5a0402380d227544e683c90046019484789b7105e41fa032cf7d13ba02b44f2806913aa420c4e640239efa277405689e50c0201a44ea89cd07920b8c19b89c3137a00bc01680232116423465189f90b7627642b680651176230445e8bcf115e23ac49c88e3136240c445484711dba09943fa80d101aa2d8c07f8b47030e3232032c9cd05c602b403489d5211616f41e4833700ca00bc016831d01a203fc0c381a302e2423c4db882f12b5423e03480ad139a3df44ee89d5190e2792846c06913aa273405689e51efa42244ee508b9efa277405689e500d227544e683370026004400787cd2115420e45e90559362321a2dec06913aa27341e482e3066e00bc01680130022003c841809102fe05d407f85bd03ba082418d835d118641544b345bda10605d4016802f02fe03fc048806913aa02b47be89dd139a279419b80670026004400785bd05b20d74845c9670f8e4226644898a8b7b420c0ba802d005e05fc08085bd01fd420e03480ad1efa0194017802d001e068c07783f1020203fc15082ab0b7b420c3e68f7d015a16f2841c069005a00c42dd822b06bd41fe4e680ad05c601a44ea833700ca00bc016831d01a241fc0804265872e0c141328400817b032405e507f830e068c0ba817112b53df68418f7c92b701a44ea89cd066e004c008800f0806256c1c1907e9efb01a4056908901c60194016802f02023df42d0508980d227544e683c9015a01940d182e3066e00bc01680130022003c84489670f8e262c5ac831d01a20404841c06913aa27341e480ad13ca0cdc841508980d227544e683c9015a01940d182e3066e00bc01680130022003c2d987bd020225ec06890790639420e2c482e3138626f40098011001e16cc4b387c71db2262c5e58b591c5e1fc480fcc191d4d27b612a8380815b01a44ea800f0022004c80f897b073627b44c185ad139a0b8c19b89c3137a))) (q (q (ReplayFast.packedGroup 6 0x29b460987571aa629c43d887ad0ff21c2c53a83c919c2420a82ac0a7014608c40dc822e9b4708c411781b903b1354e31e8a6d18261d5c3e28d529b3f17ec6404d8f888e125a6a9c3f500be02a405387b10f5a1f744084c13948a354c538833f178a304a6a9ca4507921fc452283c91362338645e80a7014642740ee835d045d18f66cf863d06ba16cc87e47df98f6415231ec35d19c24322043c2e3060d0216099837a80c7006c098405f80be02a40528087010a02242b6856f14aa1f7c52c85ad0c2e196202fc05f149a18f42dc85b714e229441b3898d179e018a67ac7f302d61642677c613168d190e8788f9916c90d9e05380a30f8e1afc36b8a651482335c19d8a4480c718f42dc8a710b6e29442d68a5500be29346778a750152029c05280a3010e021404480631a7a15fc063845514c2190c1b3860914b2354c536880b1b1e33d43e34d8f8152029c052898d13162fe45e587d30fae1c2c1c187af21e610a26a9c5b914e216dc6d143678afe190c31e85b714a2115453085ad14aa34f406385b914e20d9c4d5c6d114d90d9e2dc8a710b6e29442d6805f149a33bc53a80a9014e02940518087010a0224031880b13562eb43e3836719eb1afc36b83350f662994520842b01fe1cac66b83f31b1203ba321c63d0b7229c42db8a510b5a29546778a750152029c2fa86430da2128c53687b30b1e1c2c679cce3123926ae05380a5131a262c5fc8bcb0fae33d43f9463d80be29346778a7501520294051863d1012202c5388a6d122a1f7c32c85f504d21604063810906ae1b4c5204269922236f45e589a30f161fba02fccef14ea017c2d685b714aa29442b68d8f131a2fe41a38bcf1aae09a21a3c39f0fad09a66c78997105e017c2d68a550ada33bc53a89ab14e2262c5dd8bcb19e618bc5008099138209a46a9882316c6210c43890ef21da06443f88a65051a10141a3833f21ed363e02f85b714a226ac53890f91b1d354e1ce8a01013226344c58bf917962eec3ea88430e4e1c6439183cb14c229a453687f1140a1db4532426980be16dc52889ab14e233cc6778a750c5e02644e0886d106e06441348347067e290452286bf1aa62992134c39d0f8e267c4cb8269105e101a6abc4530afd017e4d58a7119de0fd405480a50146018402f891514aa1f7c32c85f521b632043f98a4501ca04041dd8e131aad436e6778d7f14e94336225858499e70f346778a7507ea02a405390fb135629c486d87f3136226bc63d8c2317f243e45328cf314aa16b431e90cd101d26ae05285b919de29d44d580a90cb217d487e835506ba29145209075190143f605280a300be042408380bf019d43ee3ab83cd19de29d4863cd7f0fe133ce2b690c719d633ca87cc7c7166a0d1c87bca451aa6290286dc087010a0224309860f14aa1f7c52c85ad21b50c8619f83209ea70adc7a950f58b8a1f4c873c4bd21cd43ce1de8beaa1e31d847274f758a463dd25ddcc7717962eea877ca0101320f2c1e68b46a1db280404c802f168e43ae1e590e98eda1fc2873c70b0e0143966738c4f989e40e2870c38b0fa933be67787fb21c229c26adc4e30bad33c65e28d4099df1ef45388cf10c7a1f042088a610e5a33ba678cd5b0f8233c2870c7ff21c1304e6098a44a1c721b40c850e199de2f4286dc0a9014a436c32c50df9896290286dc61721b543761348400a1b7245452a50d9825e0dfa86bcbf91c653f6e7ed854ea1ab24342a749bd937a100a868c12f0bb9433e2ba8e9d208d432605280a3010a434a6cec46b1e01354e05380a303fe0d441174d5187b21d843fa4915922a03446a987c7131a2f3c05280a31a7a031c08049159aa229448638a650b12029c05280a3010a24543e386d7066a29041178109020e07fc8684915a19e15b46a88a51218e299450080a7014602640438085138202244c6898b1b3a2f3c5fc8bcb18ee184430486012192164c52c8a5d122a178c2bf8a750896114c3e987d70fe21c2c1c1826d205e0ef463983d90d263afc1e58a45149229341bc8cd71321433e6a88a51218e29942c480a5014602143ab90cf0f8e1b5c19a8a411896434e084810721a302fc07750cf8eae15b4532898b18ee38242c950cd8fa61c2c3d650cb9a2e3672864c0a9014a17d4300865914b9354605480a5014612e425d846b089615b46a8891d11d62f3c4ca85830f8e031c19a81089aa315b405280a30b2603442bf8bcf131a35443e350c78b121a5405480a301121afc5288f3789723cdc25d50c58e6a117c38085370891430e16b87aaa1830ec439d50bf8e1a1bca85ec82f0801273619789cd065942ee12b870696cf1bec13f8b6718bd1d261458748a1731f4c3eb8721072a20da85bc8ed136915f6285815700e115ee2bd857ca16b051409950b3891616a46238c990ef242b430f80e30b4942c648385c516e61fcc28e8167015e04e414c883d108e2d1c432881d1e72045c1788908a15f07f435448d787220e841ee88d7106d04fe76e86330c6a14fc09f8b64a15b291400b8015003225f2855c80121530b5c3d950a78fe23064033828d168d42962b1880b0cc1428e2428044a14301744b5872899270f4c5ab8c930635427e065909b18d234f2827c2e3209d42761718337063515262a48d3ea137063431a4f5385762d92767c4311ea5003e0078ece9fcf003c7f34c3d801e) (ReplayFast.packedGroup 6 0x3a404551359b7a3512899c17f01893f6e3008b770ada26c44d789b51b7a31ec5fc89391a8a34f42c787d30fae34fc22b814108f21c9c7ed4f978f621eac29e870b1f2d44c61ae8e4c9207149c481512f87a60bac191512d81b6022a895c34f225306040c1832ca24f09bc16c4ccf83f6333a892c0b9022d448e2d78a00a2432e1462090e0a23f07e4116511d8b56167a88dc2070d5144661e99117921244564d787f6a22735cc62e51118a6a0262887c1b9204e076a886c27d06f1442e30987f302d6165a884c05f09c6136c093812f00e22d9c0465107859e1eaa882cc411a99440e5e588e90fe61fbc2e282990a3a337a880c203037d43fe2da90fd86b6406a87dc4bb0972110c66150f98b6a12ca87bc4fd09cd43ce2fb86329a4b0cdc69250ef8ada43b67c187d2a1bf2ae455986b11569436e55981c914f128465088a76a19301ac2f950c595721c6c55950bf818604c2848c6b50d622b7a841c05f002a30f282ac0df019e0422256c4ad09621432811c25106f13da679685df0bae052c28185f29e5b149c27c85689e230edc2ef85d702963bde28385f29dcf038c2d04eaf83f60caa74fc1a3029a012c0824e9b80be095462f4e9982a60eea430c56d19ee1eec23c847711862182749c4870b3d387602f8017003200544bd4dc5896e12e428084669b3305fc5c64d8f889612da6c0c04b04613476025822e99cb0ab40444c9381da1682044c05f0111318e3648a86987f0bac6494bd18f6a371246bc56d1d311e061cd88d6836b08440da477f8efe02543c04a758ade1712538cc711d3d235e1d188d6806f084401b49e9805227a2536c03d1ed129960148ef683cb00ec0f24a6189a2431252ec09d1e5929564f58ee694a3199485f4a4d88723a6a524c43f1d5d29163bc90ae94830d2c81149fd854a27f2500c52f1b1d27060dd90909357112c2594981896e14a425d47db80be005c00a80191281104602f8017002a00644c040a99952029e02f80150032005c4f040a5954e1ef455240a3951a07fc58e409980be30fa044c0171e21018648b8af280bf0184530805f0f821efc53a8a7106863664826405f80c229844d58a4d00c229842088a412106026452880a7014a028c02f898d13162fe44578b590152022452282e306ae08c411781c103ba0c240638e1d1c1d02266c28a491a3a0222054c05f131a2fe46c28a491a3a339202fc7db0e16017c52e80610132294450080a9014e028c4e087c7066a0cec1178a4503fe43f453285b10d722954536856d0f5a1d5c696860113623ad46de82f70b011046526834517a229d474887db0e16084404c8a5100c2298405480a5014626344c58bcf16b21044349844b18c635142bf80c714aa1ee42d884b9106204042458a4501a23602208c7db0e1636644d8805f14ba0264528806114c202a40518691132212ec20887030eae3a4c82a50838f8229d282acd2d14a935ee1e98e7494d327642c9409980c2298404c89ab8f7e29c2413c337104d02665e889ab2106026402f80a9014e1f1440887b2935729b40308a610f7e1b44538409980c229843df809886cf17ec3194099a0aa29c44d58a7106ce26345fc8e3313162f2c04c4a05888a118a04cc7db0e16017c52e806114c2280405480a70132270436b86bf0f5a29045328757140a35ec3f887ef14d229141ec86050c0e1c6438b8b64a1070184530870b0e7a1f6c53a505594ea2f460308bd09d2702a40518dab8b6212ea3edc06114c21efc53887db204136660308a610f7e20a453847db866a02a405280a314e20d0c52690fd0fb6268c6de8c7b18460d9c52885b114aa15b469e8d45018e112c07f8dbb09691f6e1a18a4d1b0a1f6c524838319c935ee05380a319ad27c61c889f093430e2c4d04d5f8c0a1daa6a9c3910fa933ce1e4909c99c3095c381491583ee0caa473c01b019d0a2e201840705160b0231ec01f0929022605380a506960f7c21140618c7a29c40448a4d0cee01843668a4106ae354c47347f98e4a2d9231ec089149a017c52e8a01013218f453287bd14ea1fe43e989a3133a269c4a38dbd179624e448a8a511abe29543008c491a5a34f431a8f331eda0a647494915814e028c22a857f0f6a1a240e086cf14820d64118463d922a18f40448a4d0d6229b44038ce106b21adc5204ce1814e0294215842d077a0e0c5e1cd770fe118f60448a4d0152029c3ab875d14da201c3d840898c7a02246708a54922b1ef453a4089922a1d5c02f8a5d011229945e18a750ff238246094bc38f7a2f0a609c6010ada33cc2c740899786017c52e86010b1202a405180890d2a2ddc52885bb1e6d2f0e5388c13178535ae279863a982729c448a8757182618f2133c2670581350e3038d29879a1fca609c6cd21bd245631e8ce114aa304c53886cd0d661b1448a8a4114ca29b46d58c4a99c319dc0308ce114e2350c53286b714820d4c6948d53a0aa07626a1cce114e2350c6af8a410d9e2942670c6cd0d661b2c5208a6516722942609c63d061e017c52e8c13133a2f2c6968d6a98271ef46738a748ff31c6c6cc8a6c8c7b1fe43de863d14821b3453847f98c7a290405480a714ea3384609871b0e2229b453487f90f59304e5228a750c7a304c5204ce194ea291431e8a410e16304e19e81c905c60e6c6bd8b528ff31dc435b8a648c7b291405480a70c7a)) (q (ReplayFast.packedGroup 6 0x2a42778cef106d14a961c8836ea547464438152a1958234b4562529f95e62c7c6758ae2a53b2bb4583928b18914a6e196832b008208048415299840e0cca61ec015187a0224199529787a62a9294acabd07a62a9a949cab307862b1a948cc49201a2c1a947cabd07862b42946c76317094a2e55b83c3159504c600a8130a51349943eb8c5d1ba14a1e943875d0eb62c62943cb1b0ec62c8283ac9b5127241d46ae8abea50b186429d52838e1e2b32940cbcf1a8949fe19d8a9ca4fb093c383527b95da18045834f239e462ba293cc017249949de913824f0e061c1c2708784a4eb05fc84152738b9e1c0429c8784a4e32ac46968aaca4df361455d526d8bca01c2935c56d15e5498e0499262a4d32b8c58f86bb1651499e0df808ca4cb2acc44a8ac6a38b0abc8e25263812a0fca90fc2d5243d48b6543922d161d41d65518a8b20ea2b325edcbdb2019084e4608212a3bb2aec5918b2b23ba2c9a8f0c2e523c149862d9859ea4bf1e0c0534a0589f6281292ecabb05ca0daa92dc5171579496655f8ac90d762b3292bc2e5070a0daa92acabb16462bc458e82e50ada494e3358e9d20192ee65dc89cea4a32b2c8068ac8a49f1d8c3fb524d8c42006400a8a3ca4971234022524988861252923cb250ec62c7a922c6c51571288651e8a20a4870054010524196662a9419b8acea47f11cc8ce521f90021eba060c0c1243d48f646a87baa477030c90f8108a47328643ea523787362b1a91ac2bd158d48be50c922f162d48ce155923184a206fa917cb250e1a2ca2916c6c9163548ae3668a7ea4531fcc3f892090eba482a913c2af054e1c0a912ca8d036a2aea911c80b0f5d488602a90dea43f051c098521d80aa2af2637c2e518dd05360828107029a033a90dc56d15e2411454b52198ada2bba90bc56d155948564d887f29f5b3eb4591521396221d8c5875211962e2c7c907c6b7151d48365798601161948069008ae8a4172c143008aeaa4132bbc3008b089ad335a4588866b161d481e5788601161548165458b130d9a2c9a901c6b1160948063008b02a3ff140423151fd866a0cec19790aca3f7049c0a9837e97072e0c18d4fc79f8e24fa8fcc50b0e0147de03884db1bcd47d60bf8179070147ce15583f0a3e305e406180eea27f01b403783b887a3202c89f43cf879e0f445a351ef859647b61f2842a9ea32db41d783df1ea147ae3b98775210547a66a2857f0ade2b92655c5631955479e02585b702114796063810881d303a42d34ebb82223aea8f1c3b7096947861c88d5323bf3cc41b551dd8722389a8edc1fb066547668d986aea3af038419851d5892201128e9c39b080547462498dd907d20fac05351cf99ca1ab28dec49307ce0f948de51cd86962fda8e5c3df06f5471e0ff834b238d47265eb87eaa38f36646f651c585421eba8e1c4bd0b89470629c8183055e005a8dfd083065d46f600b91b2a3771df43bd9082a3731ddc3bc9082a36f1ec43d4827b05b146d6271915ea17b42f44d451b38922124c8d8c015008946be00c8015002e260a268c4d10a76140422451ad8da62a1a8d5c22f045a09dc16e456780da05342b38658a3531aa410380a8a34f14a424a51a585b237728d1c8bf020d455630d9154a3431dd416687ac90ff069c147826110fd467e1ab81a1020531166228636a33b15b467b519b853e0b6a8ccc359084a109c168815100e1418e3b49062a32f0d3462651958bb6175c09384db00e1084e1cd85bd08020c14132821310ff07c443f81cc8d430f2435090c6986f100461b8304a3270eac71c4ecd88aa3b348794c01935a198c600519184a6005a8c7c3a7074a01c28c6c3ad075601c28c5c4c316c946261ef832aa30f1fc460c8cdea1bb09b486e5185867a0bb40ef8d2aa183430454286c1161d430635986cd150d017e02f90c096cf017c5b3457d80be15f2007c05f001d3f9e02f8fe6987b017c61e474780be1d1a7b9c05f1ee53d1602f8f448a8b017c2a24e1180be3842737c05f1cdd379e02f8de6802f017c00b401580be005200cc05f00311d3602f874c9bb3017c6ec4dd780be375a62fc05f18bd38ee02f8e3a9a9f017c6a74cc580be3312664c05f199130b602f8c2c97af017c5eb4b6d80be2db25c6c05f171901c602f807096d7017c5b5473b80be1cea8c1c7bd16522b8c5688a8f0b76456a8c0d17f162e1ef458a517f8f821efc595517d8ada40f681e87c6a2f715c42b98b82a2f3017c1bc837b049e049c03851778eee1224355482d86a220b28bac27d03b145ce1a88ed29f73017c00c8fb8a2e30f24566516f978a411a8b6c5bb096545ae02f873b0e0545a62d8859ea10b1e5c8424fbb80be00647dd4d9980be0cbc3568d990d51459e0a590bea2cb2a7c55286b9154538fe0c18e3ea2c70ab41045161803a006c233806f03b1457e3838701055209628aec05f002e005400c893aa2b70d6480d51598a5e111c2725157803e137c12d515580be136c03885e50242176a8a9c0eb066545460e88e68a29f196c32e85a90acd42fe0bc90bea29b049c1bf514b849e1c0a8a4c2a10f59327e0728c9ea28f1874749514585ae37d28a1c18302f6176a63fc56d18fd450640590c290ff221c43f513f8342197a82ec5cb0b8a05a482e513d85aa10b289dc05f0fca18546eb513980be1eac3d482d50ac2375c5eb87eaa26f) (ReplayFast.packedGroup 6 0x37a49538aa8a86b0d0c564543387860e1417293baa8632614113542f8676344aa16c257037d50ae13e8e18a5f72ca456892fb157950a64fa89c4a84f17842ae8656a84b1ac457752cd87520f849665423915e209aa10c5f50c2e067c57884290ada0ef488b4f1383063c4a8a6d14d024e507e153837aa3930b9443d43758e5a3df48e487eb0bba12fc1ba92c7076204c28e4c72d09b64722a0ec745075e1faa4b7c01912dd506e8c783e10851506644b8ed6a82f3b5c6885415a31a1faaa09c38506861002a08c2e51559503e1728ab0a81b2b4c3008ad6a817028404e863aa8130f7c9f2540785f6160a690c5870afe032c69054059efa501400b51b5803e46d2a02c775254509366c28ab0839f073c1268282a8070d5c0d0842ca803138c4cc53ffa6d2037c2d053fd82d221329fdcab5112a2b229fcc4db21754fde26d815500e144ce9ce913300294fd62718f7d271a4dea9f9c1270bbd3d465b682d51ea14f9e48693e6a7e304bc9ce8bff0702188c12a8014a7df42ec6fd84db231d40be1e5902ea7db153c31953eb87c20f8c7dc53e987d60fa47dc53e7968e153c0c58636a743138c9d053e5a31e45e29f1c09d013e10129f0c05515653eee00a8fbaa7bf242c2a753dda3262db29edc24f00e14f664c68bf9068d417e27a87d2a05f0d1c82f458ba05e1f5a21dc51f0b1610ec23d53d790164f560d08caaa7a70ea43f553d18732100a9e7c5630b52195a9e6c2e312114f2e76b86f8a7930f7c1bc53c781d6120c02253c5956a1d8c55b53c38c36176a9e0c60115814efe06e8040a77b0cec54a53bb919e26c41b487f11b2b08cc6ca53b987220b941b44f6b8cde3daa9dbc6130fed33661c88cd8a76b463c8e553b38fe61fbc8b8875d26414ec694387f084eb0e9413a8378a4d326bc5fc926924b32d4c92c534b97964d2a9d7c127077538867108ce6a75b22f484e53ab897a1be293dc3eb07d2005a5d1cbcb1746482c806927aa7530e04158812d002d4e9e27184490e0214dc98553a5a176095c0df84e10e060ab43c253a399061fc29d0c48308914e7e2ed85d7024e135c038539d825e2dfc76d837b0bbe49b40ab84fd0be54e6e09693979db64e5a9ccc3a51c1a4caa9cbc00f06f54e565a6808ea6fb26449be81d49f7300547dc53938eae2ea29c8d26d232938669138e18a4db1784936538f8b5a0f429c6d2272711443688681d4a71728042d353898eea3a6a4fcc019210627e29abc3e126ad3e061d08f80a70f0e843eb484f83860b9c0f0884ea70b137400c50c980de43229c1cb1f151e1b04595538184fa0eea9bfc5df025e092c1238045091a4dea9bec27d06f94dee00c812d0bbd4de60658a5ca6ef48049a353758b5a167a9b9c39b159d4dc655d92fd159d4dbe3288428a5071f5c3e9936d07364a0a9b6cce715954dae3888ac6a6d3011402085a4a6cf463c1be5365955629f456d8a951b9a2afa9b1cb0d15624414562535ba6b62ca29b0c6210c4600629afc6190c3600629aec6cf162d4d6e57186c7162d4d661bc829d08494b968c792e500e14d5e1678428a47f2b64574923f161d4d563f7876326794d4e16b834b08454d462b68af0a5174a2c3f7534f84b60a9415486aea68b4d1456e534d874a4b929a5c7f3267a35048b852e5848e4b929a4caa507922b3a9a3cac719022a729a2cb1915da33ae2b68ceaa68709bc1bc5341848e0de299fc52b0a721eba99ecacb19022a820b1c4bf02c64b1c00c533b9bfa2a2299cd0bb0baa4c721bac5dd06ea1c1a99bc56d17654cd694387eea6672a841e48acaa6630104021833506760cc44be532f825a0e02996d2310406005a995c24b037d4ca69438d72a64f07245475325811a023c045925ea6471fc48b8d17115454c8656483c9153d4c7e1cd8e26a63b095c1c0531b958e1c44565531983ea48c298bc7631fb634b298ac017040248c2989cb2326231b34544530f825a186c2ec5231a462005a986d0bb011e4c2e38092c70f094c2648b8aea8c4f02543135307811a023c0458fc6a60b1ac45595303840e0caa980c51721bd35e696381631af14bfe5878a87135a2b22882d10511294bf644a8c4117094bee3ae8b849b9b079c6e652f98fae0e446738aa8a5a70e4496952f781c2420a97ac6170bad4a866a68f270fdd4a365828ab1251a2b12945c7f325161d8c9764a2d945a4a8455b52f38a2e2ae2978c0c300814bbe02a8ab0a5db2ad41e18ac8a5d72a6c974c601152d4b9e1e48aa8a5874b0c3f752a19a822ae2938d2a1170a49c2953d2a70fe1058e2708162a5cb0b1c1415191a32206fa971c0410086008a970cab10c022ab2793cf2715994b7e2088d4d22b94b7613c83b8a5b72f2c51452d989c218642eb52678e0633949338784a5af3514560424386de0dac1488242a5ab361455652d387362aa2721c1491c85423e0a9908ea5a301ac092808d04b14b3e6388a5aa59b0d5c2125235a46a2a12965c2eb1549399e0538e6713c14b260698a6c817f02fc02052c78e020aa438352c595662d5c54e52c3a5821d745518a2515714b0655a8a25153d3f1e00a87db002e3f1a95fc249011a4af60fa81bea577073c0df52b981221e1295bcd8515714ad6095808aa5671c6c6a94c3d987a4ac60fd92af86a20caa956ca9d0d622a8a955c6b11599480e581920316114aa655492a78792))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268638d90e1135220bc2da8a9f23be26840858a8706ba012c3e785db21f7193c87d54378f9e0d4c97f53659b06198c9b286b124314d961c882e510fa268c91c8d530e161c6ca1b506588d614f42594d839b060d6c6c180c320ca16aca6c948ea0cb360c1aa80c31b06419455985b906ba536453c86cf155541966c1936506ba41929b2cd8326ca2b1c54e835d150a41e46e653658186360ca4b936506ba5364a4e8ad2a9b71ad456953658cc615b41ae8dc3121222eca6c86b526c9536640285631956195c07e90faa92f16e406154938d6a2a52a25c6b51555360e061880513a9030e06192031b06030c58f8b0f16361c6ca3589a31b7a31ec4ce8bcb134e24e455a82e511ae512ca6048d793d62bac905856d21de163c79988d6a91b2c5ca21c6b116514886579920d2885360e06192211b06512e2d987f92919360e6c187f98b7609360258f111ed212ea061c7f901860934a715271958e423635b8a7a8ff3030c12687f929b136b643e904c8ff30d74a6d40c3849a030c5868ab1158a1fe4a078f8d0b662a6c2d080d11a4b413445e8d248ff3030c5828b030cc609345628b0d1562296c51189e315ce15b4a078eb110fa26bc4d19271005e35343e98347211a1db430987f8818709346d680c3156a2c7c56492ed27f60b945fc8f8d0b662a7c3d3c3371eb1030e6d687a70b661f3c2d0859f0bb63c442eb948d1c26030c85f8179088e14bc9b4806d028a139ca0294e50f422acc35b84bb009629e26d6c24d29b209346d68abd162e2bcc9068ad10cc650362b693639a9a4a9675889ae9b5b09343d3878926c61f3c97c8dad133a2f2c46592712926176c78885d729c21d5c6ad810b09c20b94952849d046612cc3d08702a6c716ec6d650db8d6a2afa6d6d40d29a909361ad87a721b636b45868b03049a2c126d6c7a721b6201c6d68ab5163e2c3ca608aeb24160b942b682d7202a3e5c4d78d2ea1b7201c3e785af296136b63d385db0bae201c3e788070f8a16ec6d694df230136b6a6a810b00aa0b941c88d8505ae267465788cb06d637ac1de9491199a30f23d3d497100e16fc6d687a7161a288c52d8b0315622b149b1944b0cc60e2c1e192fd0a46268c4ce876d1196503c1b5887d02d215b44264dad963e2b2497694d90f9216847c680d11b5a2a7a3d3d497100e1e9c3e487cb291a16848b384fd0be605540a894e5157a2aa497c839b134622c47c68e4d1522436c41354e59c9a01523d3d497100e43243c487c90f963c443d394e1939e291c5568abd242e2acc55486011fb64be43f78c4913461db41e68dbd18f63aa47b794dd94da163a3d3c80700aa503402584bb096e15643d3849d0462007c0ec5497a9ba53843e7949706ba5302a4bc7cf292e538e19a94e3157a2aa497c839b134622c47c6835d1b86436c18254e386ba0152a70d4e10b665362a70c5b3292f525ca6d424d95ce503c12686630ada3e0aa4bd4e11566381ca4b54e19c0e5036a70940d162d5386a0694df95e648345bb8ae2a9bb53741ac94c2a9bb533c16b94c2a9b70154a4ccab30d6e29e2a06d40d0d6a5262a6ccab5163e482c8828ac8a9af3f6c64354d5a92e2acaa48ca95152e524454e54d39606534635b8a82a99f5334a6785f2a99b142ca6654cf82ae054421654cd8a061ecaa65c055196e2acaa64ce1301fd531e56c86c31509531657486c914fd530e9f0805514f21adca60c055156952fe7fd857ea97b2bb448b8b06a9770af461b54b99b722c7a7ffc0c91ffd26264c4909ca96f420c00a814ca96b07145cf54b3933a1f62a58c5d7295f280493054ada1222c4ca55c6bb15b152a6155820ea94f1d7459454a58eba2c4a95cc0932571528e2858754a487005c92154a189b617842eb5459802a5162982d3051571360ea508ad916262c0c9008d8315d15286a1286b115be48245bb4db796262c445818db715d1419655a8ac920ca4bfaa4fc8ad135952763678a7ea93706e40215499958e4804882540d957e50348825497955a2aaca488ab0a92b15b453f548da91a1682a49d29d0ec649c2a48c60116ed523e2d58c2f291b167c5009166a9171d8c57654898ec62b72a43c27704fa10a2a42c5610bc22eb28b3c5d722ce177aa41c1d305055126065944896eb034c0648b74a903233c1b551df85d60e2c87083bf23bd3c6678c8af0a8ff14cc273547d829201c25cfc40108060a1c0ae8b9ea8f714dc2998449011d51de7b986fb0bca51daa3cd26d22aa175aa3bc1210bb151d633684589b53030c6d485df09fa176a3acc66b0eb151ce2708998a8e313844e2546f82ea05fc083546da4ca1f4c3eb90c50e360e2c566546b9636368458751f989b647e2a34c2d10845519e28585d6a8bb517458e413182e20514098545595922ad454f838b28a9519627e85dea8c70e448ae54618ba23b6aa2fce3b1ef951766e68aa4a8b70bac4845459802e006449f545795b22c3c6758ae8a8ab0bac1b55453958e43845595451833e1972a27c3570855307e08c8c1f0581058e2718162912b2bcc56088951559513606f8040a8972b1444a8ab094e329c44545449819227a2a23c15f032151163dc8f14a88715b47615437a86e2b322b4cf2d0ad214b43805441849e4362a1fc2a5037a083aa1ec9b10fe93b0e7588ec2a87704bc04754398f721602a1bd43315714a9e5e593b29bd3) (ReplayFast.packedGroup 6 0x1efca6a550386b616ec80d54f586b6201c02a94e185ae396431581832a0552862dd804b1ce618ac0c081771ba5521695292a0a777005400c801712a92d7e1218b5f277650363de8abca777090c5af85f50f7a3ae6568940d15e52d7e75c8b5f25471efc9824eb98fa21e245af8ab10f7e53825afc5f5165e2d7a637cd4d15892d7e8828ac0965f15b47c148c78aee11dc67b424381862c74a7a8243165e2d7c5938abb0cc62c5433587c116560e44591866f0cda0fd41728af1146e29bc4fb92250eba06d4a1b8c6f0e16354c4d1899d11622f2c0178fe50fe20f5c7e288471032231c0648349060d31be1c88c6f286e2a9475c86bb15c13ae66ad81a1069616dc02586591c9a32b42ab80e1017e420c8a892a298df15b42f2926d0fae3dcc0e989a30d2636f4225857e96bf198c58a87c116562d7c45894a096bf198c58a866b16461cac4058abb0f822cac1c8866f0cda0b94578856d146e29bc4fb950727aa2b84a428d571ee22d7c6ad85db08c6042c34981c10616032440c8fc518de4eec4668eb9135e1a5c5ab4b5fa4da16047b7825d16bd541e6de94a1934649ba597c0c3165e2c543e080c315760b94578856d29422caaa82c2d103a63602a50c87b133a49baa19c27d0d252cbe12194f501862cba92ac96110f13a0e20e87b2965f19dc58e8b3110161ad49ea8ae08487090c0618e8329ea090c0618b1d24aa2cba968c5b7032e196a92ac5e30ffe1ad457091b58ac643862db86568487030c92a8b2b04862b3a676c46100e1090e0618b1d0cd62c8c337866315762bc42b68a3713ee16fc8da8b270486032c6768346848719bc336866b04861c8c8704243870a0b942b68ce7134626746de8c7b11963dbc40e88631136090c7e0811902d216428dac0c3162a2aec578856d163a28dc53789f70e563dc4a198dbd236a53fc97e8f6f220a1db4309844ea36b1cac0618abb29ea097493691b525fa52842ed94790eae01c4a0292d10e0553f62db85631ca553ee41b883b102a220c064830706160d040e6525581862b3c061925516550f061e09256a4ab030c55d838515e215b4172887b133a1f54385887d07864eec92a54f581862aec58e8af10b7e53f43318b1529f60fd4a8287c111df2c9c3358b230cc62c54337866d161628dc53789f716560e443eb853f1346269c7b98dbd127204d46a28f6f102a21b447794f509e2152c22c550587ea198c58a87c10cc62c543358b230e562c2c51b8a6f13ee16fc595853f872219bc336866305ca15b43eb89a3133a269c6de8c7b119624e46a294ff1ede112c40a881d10321a4c43688ef10c60704a7a84f117a211642c98eb90a7e3f041e78c6ea9fb030ca7e8aba98ab157c62a5503832a10aaa7ed4fd163954063ae8ec2a9ff032c2c054fd95e215b417292071d861a6c8ce54fb81863ace7598abaa16315bc85848398ed220e285cc393217147f684191fca21f443c0ec524d8c464932a7cc62f00a902f617480bc97070c7406a80d317053de66388f78a163009c85847e38a461f8aa6ec09d29b904fe638813ea26704bc8994ecd8ada3b32853c09f214d2f4601e8bd093130cdc4c452cd85964b328fec08923f9443e4c2910e9ee311e47b854f789224dd29acc3e126b148ee0bc923a9f8f00647e3456782aa159a884c6fd221144ee405913a96cf095c5b354778c3651da89cc80b227127c617289f0817b15cc05e4545840e15121bac80106e9213e337884ea5a3049c968521f8e8a487a8f7c34b23dd327e2d88c9ea1f3158c87c4f45840e3d12a0ec8012839455e04a9156a16b05c485a5095888a42522bec2810af93e0e1728f831b0936061ab8d80a9eb18cc31d8603031d53ce04e809f080d3ace2df8eb2a9bb062c31894dca9e3062c31a54ef87961db43fa54ed8fde1a7c8be4eb393ee28dc58e8b0b15e22b3c903856d05ca0e141e18d4d136226bc4da8c7b10fa233449c89170cda19bc92e909b1f823e7c75954eb8c0237f2a74c72b1ef9539e7c192f881871ef406151238b42448c2d354e589fe1d3a9e3c5af0b424f1c2cf54e38d8e2afaa6fd4d3160953663d98e570ac9527618391c91159525e42f811881871efc061548fa91e1b0c35d8a8aa91f2b7c35e8a7ca8ab08fc68849ab88d626aaa1bc75d19b144c62dd9130a7fb16e497d530188ee3092870c75d22413c361e1838b11c6268c4d8840121c21fc4159870b1e194bee1ae87cea1f725fc4d74eb988e615b44588c7b10fa0c2c67585930cda19bc064816d1d71268696389c10e0d030e06189a121f616ac58b8b1f2886523c692c8051a4943ee4d08b17163e030c87d90df162e43fca2150fb93422bcc2b68b1f162e198c55e80c321f64a9497d50fb962e2c7c6c190df8d6a2b8a6c1c8050b6a3496a6c87ce9343030c6c189a10b56349440493009a4b360c86f8d25161e43ec5634d259342030c2c48d830c5e16fc6928b1b15921c6c870899d1796232c7c692ed1636298c51593b328aa3f9460c93fc9a4b268406185ab0b4203446c18f8d0d622b3455182eb1a494d9640485b50f9e0d6428b49a181863fd44d053018f9e0d6498049a193422c3c5598ac71b0643eea5292fc9343360c86f8d8313424d947a7cb1b0d8e2b6a4d0cd83018616d49b28b1b15921c6c1c590e11346267445888cb134250dc97f82e525da012c1b590fb1e9d)) (q (ReplayFast.packedGroup 6 0x339a430c86115d62c6ca5c8adb1c0e318a430c6b110c250924b3d0c9294521864308dad13a6292c7ed8c491eda05ac4b389369d6738fc76d8e99018936b62b688611ee2274c5098a4b1fb631246968299169a2362635c2e307920cdc5c88e2f063a1fc460c80b71d4d2e8e3f987ef077a1d5c7374b9185c636b25a6c6010ada1a6c82748618c0215b467389a3133a269c6de8c7b1d522f2c49c8bfd1ede53bc31994dd0c69206e3e282430f7a31ac04a88610bea14e440d8aeb15822ba45798ce7133a2f2c64087f31bfa2a5c1de8aed06aa0cac737820b2942536a40dc7bd10c231ac29885f50a1e1e243e282430b7e206ca2f8f7d024e1c2c2ee8e6106f60ef44c18b1f23021ad457194a1241d260e7e487d2903735a440d8b0d163e2b444fd8a3b14e646049238b25213e15b43f78bb3136226bc17382e91b7a31ec4ae8e790b1e11dc40e89011076132c38a86f2903735a44c18b0515922c3c58c856d1035260e96a8eb907362d3458389831bf92d366738b77133a3c345e594ee9307310468f486198d61ef43e282431e2221846fa8ba315d62b045748af315da339ca45899d17221ad45e584bd15a61adc80685df169a29fc1de812f1d66260a5d1c7bd18d61f141218f111bea21843c48ba3163e4834592856d1bfa26c463d929f0b1e1564235916c974735a4287856d1746482c5828ac9161e2c6440dd11319ce1c443b489a3134e43bc6098ea912720ba469f84a510352e8e96a8ba31d734a8c5624ba3a5aa15b46b48ce71d72268c4ce8dbd174615fc1e584551e1a2b5a75cc7bd0f8a090c7888ce7133a2f2c94883bd07964e7475c93951d670d7448a4df589c24fcca2f486198d6025404987bd0f121f1412183f1272e049ca2f886098d71ef43e2824318d618ac3138e3f02fa06040c18e6107023b6c2ee83bb00da054c0628df498d71ef43c487c504863a8c7598c6b050a0fa48a68c3d1d724b2658f920f23013ae69648aeb1d722ba2964cd690ada4b249058b0515922c3c58c8a8719ce444c38889a30ece43bc75482e90d9e206a964cd6925aa1ad496452d5958e48045888d7f1bf94b26a688f0d8ada18047b88f0d05ce0ba440d92a393a6292c98b8aca903718042b68ce71346269c6de8c7b127239e46a28c031f9a31c440d93e69e1b21ec5d9899d26d931ae70e80150fb602248418019002e25bc8d78333127e23744968fdb18d53ace3e282430f7a3a8c3c48eb3229a21866b48f0d15e62c7c5688aa713f628ec539920d07920cdc17188609e1b3c345758ac1152e339ca4583c9046d3c362b68f0d05c62a7c54d89cb14862a7498b8aa0a29b4e343988e3b232a39848a64f0d9ad221ec484899d135e1f4c9bb871126d93ace70e80150fb6006400b841112de46bc856893f11ba24b4a6b41a38346053c8a64ea3812204b42ed85df09fa398486485f306fe05548998df59bea139c00f825a9beb138c12b808a97f7035496449bba5562b1a48fc2eb1d4523be118822d053e083a29fc9671361090e12185f508822bc458e8abb0ada14fc30d86191f7223bc4dd86630cd62c5459187c116562cbc593875d286e145c3f78aa5148226c4068891e965f202c167872b0eea1eaa4ddc2e515e215b458e85f51d623c6448e89a319d62b844dd87c1165a200c30d86191f720b3c2b18df50f661d5c61687e7284126ee30d86191f7215b42fa8b2b1376540459349bb872215b4758891d19d62b8440582cf0ac61ecc38587d891df11041218abb15e215b458e85f511de198c58a87c1159e441459548efa6c62b3a29fc44115762c7457885bf165e198c58a89bb07ea1f043358b230cc62c545858a3714de27dc59588ef0e5614fa597c44116162aec1728af10ada2c7412185f513763ac48ce891d135e245c59787d101a2460434d86b70fee2a341de83d317f62a92597cf83165526ee759844184862cbc22089bb156a198c74b49bb9fea26ea711c6630f6a2ba4589891b15b12ed61ac87ce93771ef42fa89bb1592441458f49bb8bea198c4dd87bf25262ba456c87f3176a33aa4ddc5f513764a844d78bf90f7e198c6c28b16937716d440287cf0f7e0cd433187b7162e2b1c78689bb117a1a863508d2a8883110471187bd163d388e575856d1f062ad2267c87b133a1f5a220c243165e186430d85f51c462ab490b915d1fea16fc3de8aa9050a291c4e78a0f25462aac2398ceb233a3dc448e8c7b05ce0ba45e789b11aae1fcc6fe83cd104a2d1c4828819099e113422052a3a54616d45548abd100a328438587cf16a6268c4ce887d1796370c94583530e565262711c7bd1c453cae2da8f2a9c47090c597861b0c3217d47fa8e229d731adc53f4e239c462b048828af29c4715b41728eb9114221ec48488eb133a26bc6758d5325be1c2c7119485194320142b18ca09c47353455f4b2f84862cbc3de8e2315d62c1455a87b50bea2c7ca608ef31b0a52844d18adb1b7a31ec6a284a10b1d388e33187bd1d2e198c02a85f529421efc58b94570722388a7bcc80706b2538274bc7bf1565373e3d88b5f9b9e1eaa597c2430bea2cbc5158b0513d62bac55a856d05ca3ac443e88a1126a26bc4d18bd529fe1ef47bc8b1e965f090c2fa8b5f29aa2cbc577875d0fde26bc5fc92d51d2d2cbea6a8b2f2545529e35b8a8a965f53543de8b2f294e4882a6ad4f52a06) (ReplayFast.packedGroup 6 0x167c2d0835d1d46120c06f9083147a0b340fa8d1ca29b453474985a11d46420a925c5af06a649e49258eaf1d2653460769082a95b2f2c9aa4fdb9fb61efc3de881b0f8a524e2d9949315922a7ca558b1ea927437ca4990db29570b8c1cd83c9066e41ac7ac5493a9262a72635c99d1796268c45e8a2714be31ac54e5499935e2fe4a48d36d18ba339c563548d95924a6c58f49838e16260a94dcce7133a2f2c64087f3215a0ef49c450dfa1be46027edcfdb1035492e93c835317ce169c891832d03ee177c1f58099025e492a93cc3531d5e49e41a98eaf2535436e86d8ac69fb70d4c64e8fdaa6ab4d5499087f281d3523407487bf298537365638a9d1b9a2a12973c31d1f864b9aa47ce070f7a204aa46c7bd291a206aa35d46b163d523640985b325f550ae5818b090d8e2b5a38ec38511c624dc38e84011dba426c7a953f386aa1f3a926c089235503a640d80e90b5e30ae3df8f4e85c3523c58d8a870daa2b6a074c7bd01d2206c17087bf245e4fcc908924d185543de2ef90f70bb530ae61592a2a7e71ef43df8f4f254f204c70342e181d21ef4409877f10361efc7a792a705c217d49179287254635d49b1cb2925ab1b2454742e18b3e16849e3848701da49ec00b825104020de417082b0a54f0d4c7004f4fa5aa52b47a7529b8c42188c2cd808917cd0b8613c82e0a4f3188431192789d5f0fa47574c2ba53630ac738529b95461b2453b4c2b879216840688d13250e30aa91fd4e3158d344e19b8d129f2f074c34948d787d20fac7e340e991ae1efc66f87d1103603a42d7936329564c1c7cb929b0bea1884311923f002e1c2ca4c529b8b423a4c071908324e6259c2eb91090bb549ce9d28e1923d709f40ed4f97903616bc7cb896729a2168474985d70bb603b4884908281d3235c3df8cdf0fa2206c8f5927301d24c1c3e693f30c42188c00b94990e16259c953927b25354fce40d9075274a076c86494b0a0eb259c2ed85d7025a138488489f881d3206c3df8cdf23d649cc46b87d124064fc40978bff0f9a125ca1580e90bea52349d9839b20e903a640d812f17fe52c42d380e9292147ae3df88d719be1f4440d94ab27e647ac3858967254e52e4a68c6210c464c5413f81daa973167c50085d6a9571efc66f92731035235e66f87d11026381c46b5499a44e4ce29b1d3f1025e2ffca4c862326c60052a4cc12f17fe16845bf8ea3292339844b38e19210552366bb93b2a90b0a8c117542b81d650961f483eb01120cba939c7d109c649cc4b38d5b0bba4d8409382550e120abca10c37927f30a041dd53f3a60e4fc40978bff092e167c2d1862321064d8e12a922721b240fe1408b8891af337c3e887bf103616cc1ae903f11ae32748f5870b12ce4a9ea58924d8bea48fe3e992a7133947ae12b90bb0e0613845008785055e4ce42cf4c9d81ca327281fc4e324e6259c6ad85dd097e4d8470981a3020616744cd850908d1235e46b93069fb716cc7c68ed307d249327cbc81b24e63e5c12b93a521761c0c0ed84e128561e127cbc5af260e4f1c92683e927e13dae7c680e506aa3b4c310927b1399337e3df8cde9d7302641974cdf8f7a3ae246bc0df025e168c5ff84969037235c40d8cdf15d61efc57486b52a062b4a66fc8d70f7e2d36574942515d5275e4df87d6924b10ec61248d78f7e206c3de87c50486275c6b488d7160a2c3c58c8b1f0e2243bc1718a9f1ed60d6c1ef8ebc91af206c46b87bd0f7e2d344928b030d6a540c56b4b4d9036235ca8187bf169a2c0c35a8ad6969b1f14121881b07be0d3c19680d1061e275c3df8cdf169a3dae2b68917284224745e78e78969b2d345884cdf9036235c3de87890f7e0fd458b86b50d6e460a5a6c6012005275e3e282431036235c3df87890f7a1b847ed8b4d19be534c40d88d70f7e1e243de86e11fb62d34492d03f124a1e243008b772a06275a66fc7bd100e0b5c1ac8f79299e37d48ca85db00de1cc4096938d0f66022468e8564924b201c4f38a27153a2494171860105ae3ad46978f96969b28ac5318b05161e2c7c54f856d05c6405445d891d126a26bc48b8f331a5a38bc62483131c62337a4ebd491149e275c5a649258ada279c5138a5f153a2a14171860106723dc475a8d2d1bc21db4423950328ae48fc49288c31ed540fe58b950321bd3f6e40d87c504860f7c1a7832b065a4f94036806f0e5e4fe48fb867523d63de481f48d78f7e235c3de922f24064fcc3e993631339235e3df881b0f7a480c9f987c5048652142b68fdb161e2c6c54f82e30e3640543e9891d126a26bc4d18dbd11ad3f6e956948d162629ac4f98b4d9fb62d34696548d8c021d743588d2d13ce289c1718eb4a90b480c18783df069e31349f280d109d250863008917123a31ec5e78bf9126e26c460187d7259e18d46968c4900ce0a643c053f38f7e3ae29bbd4a10ff14d8e5e5860126694c5e27085dca007400c6fe50699b7a21f42bf82ef05da41a296ad2d516254b7e177881ca5ab52ac58752a3961e2c4c35e8a8498f315b463c51f9a3f201c25c4c75529462e22939c4e31af24e9c96392731e214a7e1738eaaa5233b6c12d4fc9878a0adc2024f0d824e0e02350c2e3066e1a845c8486185c621f240dc7bf0f7a206c3e2824306c2218475cd48d163d36b6271937a90c3480c4098861161e2b1c90094a51ae6))) (q (q (ReplayFast.packedGroup 6 0x4b2446b8b67273a4fe49c092c124cd4b26936824f0bca178496484e116ce4fe438353a9a7520de41c08279275d4a0e7a7914d24d24a0a8a6d14d15c54f0e4c2807127324d3498394e11f8d4c3e3a99420a61b27d49e183f0854f178426d930f13ea0fc41538708a1a343440b1930ca8f319ac37a5091a6c62c5a82cc3f10c3604b482c909128f15406913927707e249b430d9194a5074ec44d78bf9250553d69179287242253be3f889af17f21f5491b839b25574aac56454e385c63a72a70c55709024e1494254dfa72a117404754dd8c3636a2a6dd39d012a4b0404694d7a46253564c88f0d9e1a4e02a65c75d1a35531e70d874ca98720149fe536b8706380e70187f2a66739ac99983c926d552c63678a8ea95f1eaca4cc7571785523616c826f28e309e41bc546b84fe07629fad26d273d4f0e15087b0a7431cac9c6538996fe0944123939f01190b1e163941aa6d3093c7b987069c473d3c9d98b4d136226bc2b68bf905c621f47118ac9161e2d5458d4be786a62f9c04c832ca6c322b44135259a66a26bc5fc9258a67315b454b532997963782964c3bd24ee51c4385875727452d9e93694411bf649ca4aacb7f0bae4b648ca9273002e2d9c70c827d274925064aa80210d762502960c4e31ab649b42be927ca4d34c848b883c924d149ce98384e31ab6178423489c5133651ec24d49bb93762b22934c6b1158d46fe94392690fe1437e0338402a12349dc127857d06fd41d658f9091162d3d3e9568a9e9b5b0b8c19b89d69b5330ac096939d263a022a615c091012636b240dc12d07d63b6c93693c2841b024c75140e9903603a410680c30c42188c3df8c2b0b5e36a48ad94c29b531efc3de85f50f8a3ae46d4946b18824b026d4d2c3135e2fe499c8d85260930ae3df881b041a03a4615921d299653025b2c089237d28861568708841b03a43e28f4f0f7a28841068b650bea1efca81922f25924ca43e94b65903608342d787bd14423d3c07487c50b3e1684a8180e30f7e11ac24384831b52420c6b4922f260e0f84128837907060e940ed923103ba4b243ea928713462534351922c841b1ef47a780e9103608342fa86210c460b8440387bf2422437c5b2936107c20b3c6e7875705523bf41bc4b65a0ea2d9286fc2e1002e0f84167825106f20e940ed8e691b9d41d6403812f002a0f8416783810552373a77ec383196f35dc3f74b6592aa24f43618940841b1ef47a78cb701d2206ca5890c90f7e076c77e8b6507c208340df8377295e177a5b2cefd003e1ef40748c2b100e206ca589397024e49842f984970a6e14a428587a893df27bc5178a6716c941be4f38a2714be2d9277ec7bd103652c48648a2101d23bf41f183e113f2096c8378b61091a4982837c12f001e436277eca210f7a03a46158807103652c4864939d22464e5c5b0812724c217cc2468019059e533265cc50b0ea12d8602280410b4d28860748b612a06206c5b085af0f7a3d3c0748cb90c42188c77e87bf1f8e0f8412a8e9b27ca339403784db03b61c1c91885092742288265cc5af0b3e168424384831972095c8fa87bf1f8e0f849398e9b04ea076c7344cb9a6d202fc9f883e122652d863de8f4f01d2206c3df8b6119721884311906f1dfa37d400b83e127113bf6311862127e20f8400a4df5927a2554367893e9973206c77e8cb9003e37d424b92609973206c65c872f24c24fd40224b618f7a1efc074881b16c21ef483a4cb9903632e4a584f4f903603a41ac87bf21be18843118f4f0b5e406c7e383e10596012c6c0822f130a06e49f74f4fa43a3d3a9f7d17506f14ce6a219180a43b16cc8ad4b618c4618842fa8fc716c20f8474d948d2671437e3df881b01d21ef41ac90df243a52c286fc7bf103603a43de83590b5e406c3fc50758f7e03a440d90df20ea095c85d93ef0e0613841f0878496c33f1c1f0825527e24c1c2718b610e12523638587571aea4d6a9d3cb2925371b1c571521d9e9e201c16b94cea247024c048812d01164dec12d84fd26cd437e40d8f1101d252c44b393a7260e3bf69f8812f07c60f845ff89f8997317cc09385df2246138c0204cb781d20f7c77e881a8347068c65c8b0e834732dca6340e99036068c3de948d0b6603a490e8055155252ac54840e99036068c06185f50f7a52346e187bf0c46188407487c506ba526496d928921be4a6a96dd2db1339437e9478ad1248e2a9c70e90df066e346c16694d4a933370c2df86e11ed6526458f54d583ba3472a4cd181251e2af45688aa71452198c1c28337123e26c44d789b70ae622c4466882f1e2e36fc1329493a4ae52d41b4548d9036068c06186230c423ae607283551d714fee16681fb045d3ae675c8ed2a5374fec58f514d963e1ad458b4f6b945226bc635cbf925f1068e074881b03461ef43df8f6b18d617d48a6921124e352649aa514d8c4618842fa948d24224a6c9384c6b9ed61ef43df881b292616bc0d180e9229a167c90894df08d652444d1894d18d62b245498a7b1596079c6124c6b9ad21624a558c6b153e534e35b8a76a83f507c1bf506f89c64d843ba906ea927206c3e287bd0f7e524c7b5c1a31ed6206aa5bd0db159149e63d987a905460b627edc6cf15c5068e40d80e91fb649e431086230b5e0d7402594b7059a068c68e8dd302120a9406f91fb019d49e63de85af1d26) (ReplayFast.packedGroup 6 0x2b5c50b8a4f152a20747178d750c0a211a7e3cb03144e2c4c54e8e2315b238bc2a58d5d061618ec302937891af2c8446b8b109b07030c3de87f9273a1efc82c8955a73a030c86889670bae356c37d8e6f16c11fe60618b670f7a4e743fc89550f7e360c5a58441003e330c70681f9231e140c7c6ccbb1cd312248b64b4b81864c94788848f169525563fc8f8d1f8e007c06187bd21921efc6dd89f9092a1a943c182a31cd225540ed4fc79f1a030c5b387bd273a1fe486487bf264a448c00c8dbb090a076465d835903fa0b2c1144f8d8ff2030c5b387bd1f1a259c5f34f8d8f7a2f9c39a93e48ff3030c7c687f89b6b2c1c5768db516491fe65b387bd16fe030c2eb85db025a3f1c92f9023264a139c996806f0f7e076c3fc82a6a0474e249cf83a506f13f1e5b38b7f0186356c8ca83a51bf63a8e02180450d592d9e0618b6720ea030c5b387bd273a1efc7888fc712ce434484c8ea31cc2408c92f5099a1924c948ea844909fa17cc9a79098a1a34e746d490172147006400b8b609f8f3f1c83ac49324c13f1e5bf85db0f7a049c0968fc724be4e241bc9381265a41668ea8dba9f8f176c093812d0bae2dfc6ad84db16c245e45cbd38126592d9e5b3809501261efc0618b97091202a42968fc70f7a4e7482c801f198645b282ccf1127293f1e5b380c31f1b126c2eb4b9796ce02543df80c30f7a2e5c6c190c91cc20de412d81bd08812e5e3de8b969b0739549ee8966972f1efc0618b671b061d2c749846516fe023c5cb91a70a5e14342ec812700e2092c1bc9381265607e465d4b9781862e5c65d4e93812a024c9c285d69c470b8c54e4d8396fe1dec6ad8e6f011d2d9e3df80c30f7a4e747518b671b06259c7308be706f2497c6dd82512145360e0618b67272e049c3de8ea3273a360c92f8dbb271212140228379270244025b3c7bd1d461efc0618e2312ce39845b3837924be399e15282a90d51388e3de8ea3272e049c9ce80c31b06175c92f938906f24e049969325088e36ea5f3d39d1b52405c00c8017008a2f9a5b3d39d0f7e030c6d4901700322d9a6ddc6ad0d4e0ab43c14d83a73a030c6d48d5b17ce0114692ce6f0efa005a5f3d1cf1ccd2d9e24a8e670efa005c9dd91af1c3a51646dc802093f31aa410181bd265e029a4a0c6652339235e3638adc8eff2ba49008eee8b571ab467286a6854f12545cb82a6893714cc29786a688831aa429b86ac854f125402186ac818703a43e282a70882185c06142a78f7e1ef407482a70c2e16ac88e85a117ce1dfc40488d71d2643fca13908307c2126a46bc6170b422f9ca5c8a010bc249b48c7937f06f20f844fc81a10a52197a3bfc0e9054e185c2d587bf11ae349415380e90b56185c46b8e930b422f9c8418b67223a120c3df87bd0efe0ef48f989f505422504a7a895586ba34724a0c4d1272249dc4e2806b27f225523bfcf4f0c2e16845f39083273a25045b0877f04a24ea40fa92a3242252ac9554be7825a05fc9cb4b678f7a4f1c92580ed24f64c544c894d506f1235e15380e90c2e44742d587bf0f7a52e450085e116ce235c2ef812d250650a44a04b6781d20a9c30b8f8c91af530c0d1449ba31e4e5c9ce849b06f204b4093877f0e964f0a24dc4d127c90a9e0748ff501d20a9c40288d70c32186c5b3849b0b6a158c3e78f37261a03f4795946124d9126e3df849a96cf03a4153880516ce16d49f94b6781d2235c30c861b05c2266e3df81a285c3126417048d781d21efc1538d830937126c0d1481ba9122b6a24dc0e929860a9a170d08317cd0a9e3df87bd01d20b842fa86190c363f1c153849b0932206a24dd22f24224cd44d78bf924722d4c955923689330d4c75742a78f7e186c3de86191f8e126412a849b054e54044fa899a89370de41c081270ba217549fc90d085c31efc24d82e110373d3c1718f4f1ad22d342b6887d24d226c49d842e189361dfc17087bd0f7e03a440d8b67077a0fa446b94e129ea03a43df88d70aae16d46dd812f06ee388c983852f03ee175c95d926c9b77176c2ef8cc30a5e12ca5b3c0e90f7a206c3df849b0efe0b849ce8b671b75388e2ab85b50f7e4a141db84b29b771efc66fd2a3245a1ac4a534b6786a630f4958891529c24c1a24dc7bf0f7a03a424d84d112824164a8082af13371d5414089c512ab4424a0f494189a24e5c9ce812722f24b049fc9381274a4c1a268c06f0bc246520a6c04b06ba053224dc0e90f7a1efc66f849b077a235c96c84e10bc249b44e292770eae1c2ca77449b81d21ef440d82e10f7e4e5c0938e130936134496c84e10bc249b48bc93f924f913467e382551d360de467294da893716d41a98c3d0f9e4b64329913085c31ef43df80e920ea0b842fa86190c363f1c7118499245e496224cc3e91d3633941aa832a85c31ef43df907509321dfc9178b4d237e15b4a5b83bd07922d4c9cb939d1e9e268c0968c7b05c20d4c24d8dbb0659126e3df8353187a245498384dd09a211a4224449981d21ef43df907516ce250424c849b2592356a4a0d26712aa0a9c82c950108d209543aa827f0502266c91990d9128125569ce94dd24e625546fd8e6f25923394a6b5267a4ce0a9c82c950108d209543aa827f0502266c86c92bea4cf4e74a6e927312aa095c737926d2592339495d4b6781d21ef43df9075103625542f2926d049e)) (q (ReplayFast.packedGroup 6 0x1ef402380c3054e02945b385ab0c5612442cc93f1147a1efc7348016854f030c30c8b670b56349430c84d106e5080e3de80c3008e02945b3925f1cce318416f85ab029a189c00f932d04060e041bc87bf0ba217548c7874b23d60d6411784ad054e119430b856b0a19189e0618047014a2d9c92f8e6718c2189c7fa814d808e030c0a687bd014a2e5c00f8cd3002e186c09681831c7e4c747308e5f1a652e5e0618047029a02943de8b970ee23c0461591f7024e32ec30d8ddc9e1b2b441e48aa69d672a5c99c858e99772d9c26880a6972f030c023814d172e024465d4b97814a1ef45b38b971d460054738ce6718c12e5e0528b67003a006431387791cce0b7c40287bf261e1eaa0a6c7bd0299075e57792190b1d05360a680470186075c3df8b97012204b40c1931d13f31e0c4fc4b9796ce005c99682511cd23c345cb4e69a02e1df412a87090baa40fca0f46278c5647542d541d783ae053402380c30c4e39a431585ab16ce4fc48ea4e698c4e075c0618047025a37760c18ddd1d46138c25f8e179cc20dea6eec18103063aca6c4c7d30fae1c6c91b4d838c5646cc2d5462783ae053402380c31b76360c04886271cce2d9c63091d49b07030c0a6804724be32ee09681830ff34a441c041d781860534023861b0b562d9c1b984d10f7e075a268c77d04aa1c2463084e300890dce30d935f041b005475141d781860534023861b16ce497c73381d7041a0d54981420d808e17d410690911c2e48e216fc2a3053e1aa2106d34b1339075e02380c30c36053492f8b6703fa1aa415493ef1b0505360618047014b14e429a86a6808f083406180a5008e20143bb855b09361ec43d4827b0ff1011e061820d014a011c3df801f0882126c0fc85d7198632ec2ab8e68808f08347fa820d0f7a030c0528f8d0a1e025404987c50882126c0ee85d70bbe1784936810b025e023c6ee842f091e1124353844b0eae14b41b9814d05be08243df84d1245e1d2c23481d70fa60a0c2da84b9134626a41bb804706aa0cb473880d1073636220a6c1ff01de1efc23485b502990dce35387570896042c0ee87c507060dcc3df922f08d216d425c80470096082426883550fae0cb44d189a901a2362605e8bc31ce236f46c48585079a3f1a738ce71158d3f1e013889307963f1c5138a5f16262a1491a88470682087c0e1881c9f8f009c75482fb0cca28bc5338b4885f7251c34482fb10f93e36270877b28e61fe693685d6814b083406180a51f1a1fe400f8cd3002e278609690f68ff3083406180a51f1a1fe475193f513c2408c9bd84471f8d408e048824716ce0de27e3c9e10186029410686a70b561ab43bc812d1f8e0dea4f0c0c3014a08347c687f913c23a8c9fa880504f215f43d5877900324dec0968447272e1ab47e3c3eb298608227c6c771272230ae12787310e052e5e0dc81bb0d52235c1bc40a59856083405280c3003e43dc096801704a21ef45b383791fea007c72f84e70bae177c2f2812d172d37768ea911c9857029410687bd018636ec3fc804513c2111c24285e124da4dec0488b6718561efc3a58ddd10124d348c7919903ad377610687bd24da091c2f2837901861aa49c08cbb1b070a8c1ae8228985707f45f3c7bf1975259e56f875b15b913469b19180814b134412b820d0f7a030c3e2939100d6259c1de8b6707d60f8c096837f07062dac13e8757037e07e405249679b522f9c13f932c89a308343de80c309a24e4461594dd02fe0f8c4b385b3185d30ae5b3939d17ce3a8c39b84e300321df44e24967818608343de84d1272201ac4b3824f012230aca6e808b22660ef4a2080c707062dac3ab8d82814b2f0c8c08b29014a2a3c568932705c60cdca5d4d838f8a2f0c57980a515a20b8c19b84f692cf259c5b38be727f245e24b3c3eb29b91fe60978d8316fd083606189670ff2377400d801f19a6083404987771932110405486a703f208140de91a7117e0fc407788070f62104c207840929920dfa7b4c6a50f59397e0368e5e9e232b1484e8a9a9bbb030c4b3820d0eee126c35385df091e50ea6c4d2190ada53124b3c7bd12ce08343df8f111ed2030c22081f91f192d2e125837e92cf0834061849b041a030c3de89670bae177c8648127025e01c40478b4b08be123c224496781861efc72a84e112ce175a6c1d4651b1108363fc80c3041a0f8c5b3420d8f7a1fe4061820d16cf16ac04c8b8d0d5125560aa941f2265235e15787828ff3030c3fc89551932235a4aac7f90f7a4e740618955012602543bb8441093602a4353848f0a52023c0fc81bd1c1a0e040938b67100e463ca3387a896cf52349fc8ddc8fbf48345868af315a22a9c3ef858e92ab030c46bc8d716ce201c3de939d0186255475189e12192448c2d58019090a0b3c3bc8dce91af030c46b8b6799a64e6c00b48d78f7a4e7406189551d46278446b844726f6177c3bc81270d5217cc14f850b0a061eb24f0c5d70bb604b42d58447008925569ce8be70ee238ec4f0812717c9235e3de90c901861ab4353877919ca096c0968e6106f91fe606187f920ea030c5b387bd0ff20fd43df8955245e360c0d29397021604b492f932d050a094410181c106f20e0c1d281db221e37b45d0875726b616cc3eb85a1134626744d389a901a2251c4588bcb127202f446b8fc70cca1a24015845508a2) (ReplayFast.packedGroup 6 0x8bc11682d103b1036ea8283f300964f741118357273a235c053819502fe0f8c0c1817b011603fc11080db018e01c423086931ee643dc51648d7aa0a0fcc02593dd04460d5c9ce88d7096a112c2308071008608b411087c107c638744b791af2486351430082688087022406d804291af0fcc1ab804b0d4a2e34117822d07c60b4411043f398962cdc1f38b8c8443335c02593dd077a088c1ab939d07e606540bf80ff018e022c06680710f820ee421682210d1a1aa43ab88d722be136c9d7ce7722c34ebc88a4cd78446012c1ab939d082a105c66b822f1b020224a37817f07c6060c0bd85bb0b6e16c407f89c1101a45843e081d8a7bb12149e3c45d09694586063806f00d6074c067801d22c212d4352916b09ce177c516ce77275e26bc5165385a4fe0cec7b4c6c51545088e0258357273a0b5c5f08d81011206547b4806b04fe09c413e81d3044610b4a37817f01fe033c8b093850d4a12bc6fa5385a70a12d27b4c04b05ae0d5c5f08d8103f23da40ca807103b2036ca4d848508ba12d49c29325085a05fc0a980fea70b1e7435340db86ae033406d4f6980da01bc2af81d908c21d347b484b488b7116c00c848127094aae1ab804b255608ba9e1c6b115f94ec60cd8e4ca75f2f3c9d4c581274b15bc2b68ae4a73f2c243628b02a73b07f49cbc2cb045d4e2624493858aa212d29bfc09501220b2c11780990845036e06d81951c1d4dee6f781ff1b314de629685390cbd4d8e2d080e3214541ce1cd83c919ce413483989a8a69f0fd497c41619aa62a420afc16102be0c72504c9b1067e20a2398c73114121eaa9a6c5571c09490e00c9242a06740cc0244c1782ba04dc60b534b8e2e1c6441d49578032005400b8956a65f226c4809416a657301418d532785ce07341865325832a513a98ac8b1104d4c3e7098102a4972b2c5548ac70cca492a97fc66521d94b2622384948e831d043d652c197f223349448d32a57f361458f502d81c640b290ed21d1571428e00a90a2a04b50d481252bb818e383a958c1bd04114aae6c081b9041d4a8e2239166a5230cec54b528586762a8a939c6651eff0cec939438d907620dc40e8f7f01a624c21b7c815103a20dc4318239071a04641b75283960a1acc581527784e2096a2ffc4790bfd49ce171917c92b700f401c895b14353dfe421881501a63dfa2ffc5ff1ddd49a636886d314f9499e0fc8440a4bf3fa49025059a0b22c4a7f4ca1d1fd22a3292cc28322022c9a6dcc6cb15bd0a0e6dc828315c14936570845516292d3e5a78b02a4972b4454982eb21de2b0291ccab1161a2a6c5838ac516061c448ef5235955648ce3658ab2a45b1b1c5554db98d8a36e290ecaab0d8e2aca8b4c48322d147ce58286b9161141060e980708c07180c82051e39e5a478a1c3c38716c547ae3328cf6a33300e46e04fcd95721ae455a45138ada262c4ca8c2318ee24e46f28eef11523f3431986350a2646625fdc56d131a262c4848c770cde3bbc5fd88a8a37f057c6e0414f884a10ac8c78281029e0ee28ccc15f14b945b68e48aa8a2672c1435f8ad6a257389456d91238d962c3a88ec6cb1555443e15e8a8ea21319948e4510195be1b2c58950ff9cd22b6c3688b1aa1b322a4573452f8a5e177a868c04b0455426673e87c6a1230d4402593fa9b9b3734559507580963cda82cc6cd1515409658f9025156914be297844721ed39761ab8e5ca07f2ca41c88ab89bbb377455a502386762a7a7e3c4f10c653e365928665162d39c62428448918f19b44634e698d721afc56f4d078a7a341a712c6b30d7e2b626fac2d3046209fc3d64ddd87222c7a6e8c6d115b504ae09590f69b731b4456c42838d8e2c52111c2d10846088c1414b93a45e2fe44ae8a51247237445c9945294a32ca45928a51162d360e6a98ab09ac72fe44668d3316a647845544d33957a495c5684d25832a358a669cb23162a1c445954cbb8d961b3453e4c61890a12ca5cbd16709ce43dc03690be971307f43554a3d831a100a4fcc39b1b5926fe1cd8b5305c60cdc4df4627a49a3394a4245d5a5fe2ad22b5c0a50936177a256c77d215d0dce0ff83531b3237ba101c75b15da36e456e414d8efa1c2204bc8bd1a25011e02383730c36030c101814d0c463de40c1812d012244ac2568771263a025a256c0c3029a080c1b98091008e186c311812d03063de489584ad014a13441c081bd0d5a540c24a44d181221fe2256c01f04121aa43b887f886e7030c0238203014a0dcc234ccd3002d0dce0a680c30406201c02380a50b560dcc31587bf091648742488b671b0639c46fa4373814a11a400b837288d31de41678cc11c4a191ca0d42038f7e011c1018623095a1ef430d80930bea1344234846b092a111c25f90c929461c043ab856a88d3011c101861b0c4613440c1812d095a4c7406187bd030217d4353875708d2022c0628e3f018e0e0c65b8b2915e62b8c5868d3d18d23572234c4e3089211a425f44d1808e080c311814d030604b4256931d0f7a06042fa84d10116031471f93e51db6031c1c184db171212fc3808cc30a061d5c8b6846b196e31e4579456ba6b61fbc4d889af18f62fe40eb8da10efd11a6283846889a312b427180470406030c0a68183097e1214224850727c912b60238203030604b404880c30ff2024404989f8854f09bc12d42038406)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce684b8a968063198c0184375917a21f43318dcc85bb02541f8402180423572113cbcb11d2415a010cc691a8d006638b87d2802b005400c801700423a8c3ed41479f8e15fa010c0211f7624fc3608fb8814f006400b80151eca24ea022c27b05b900fe2ba86090b8a163c21c84cc804300d42089051184600848268e1c8043420c00c801701120054053897d16e2005c00a8019007e0084828898b1796011404481470d5e30a43ed4147a726414201fc0a720a2262c5e590830032005c0448015028e2fac113896f20a2265c417898b179624fc7dc803508220dd43ed900d12ae1cb41a1873914b2411c3f9803f235d029e828898b16b22f2c01a84110792029c3ed88dd9842427239cc7ff0bc61fac3d583832009029e01a905113162f2c0538c6508210dd6828898b1796005c00c8015008a02245f586aa844f24fc7dc8be1006a089c4c58bcb0822006400b80152106022464087f3028f2dc44be4035927e3ee400c8017002a00d449e833b131625f45e5814684e3136c39c85e706ea35e2113c5f50c02428c8d7403f8bea428a01ac93f1f721f1c4c58bcb028e42b41718015002e00644c688af007e420c044803506ae0e0c18283070382031c113841d01fd051e106896f0032005c00a814725c500d600b8019002a00d44bd8357007e02243e081d8806b08344b7893f1f721f1c4c58bcb006a051e1de8b60806b08344b7893f1f721f1c4c58b591796263446688af0032005c00a892d006a4b8c85682e320c2051c49d94631c9e2d5c1e98c91060e02bc80f414786ae006400b8015007e02241bc814704b60b441388226828f005c00c801525c642b4106896f127e3ee40a3892f22f213a426d88dc9c9f006400b80151276518c6f548dd85c61f1c4c58bcb16b241844c68bf91c66265449c892d11ba00d481087d70e160e843808fb10eae393a0a3c20d12de24fc7dc87c713162d645e583f50032005c00a803f006a420c2df85fb17e61fbc1de829925c642b41719061144a24ec1ab930712f60ea41bd90b50266051c07f53078bf6265449c898b179626345fc8e3324873ccc115ca5d0c69083649f8fb904564eec10686bf0fb508ae00b8019002a011401f808904561ab4983422b85ae202c2b1822b096a1ecc3489242a60f1f6c00c8017002a008449f86b91f71490e2848466a0a324fc5f08fb898031fc4763904297c70b94600493f802e005400c893f1d461efc983498fa07618244c74b658ade490a49fd45914b2006400b80150f7e24fc10687db0cc62d94856856f17c610445c89050a8b3005c00c8015008a022435680c2a48715fca20891097c7022400c8017002a00fc5f195031f764eec36792429e7b16d479e4b6586aa2d92921c7bf28b1083600b801904192f863e3893d1946104249ec3350032005c00a803f011224f43ed86b90d822f84921493d866a006400b801521063a4449e833b17ee25f28b5c06b049e45aa8a5c737229515de2bb867112112d8600c8017002a1fcc62485f516c246ba849d0930fdd2f865f0893ca90b055c2f854678a02141c32e4bc9a8422f2458051b99b9e519c8db40df81c6037c234804096bf330416f877916bd458e2ce81810b5545862d79153891645462cf80a50b5606042d150b1a1621fba749d1630d592ed664b8c4701c646e24b5cb37092207fc2208c4b22a63a8c1f7915129a11d9626387650de523ce40485b5176914ae2958e9288b32fe45e7856f0fae1f4c2bf826d028213d441b805d11e625aca44845905f252148b0890888b30024058901508b152265e7856f0afe1134a42cbcf0afe13d47b79473a2be205248dc6090aea246aa33c56500de0b621c4c23d06d10e1e1c48386a8cb17ec5805461a2b21c02a29d1772105513e24786a6a8832f2c6cf4cd795da1c4466b500988864022a1dcc81152d50a62b68ae698ff180463f53f186fe0de40bd89f4a5530ef41bc8a34a34f12548d3809527e128d651a92a89a3f2acc55e8d1f156d39ae7358aa6a84f2bdc580871115f550865718455162d505e2b09278a7e72a641e48ac2a7e31ddc8db4cc185be33029f7c6a70eee16aa825c61f20953a6676d8e9906f5025e64083c9012e26c26c8cac515360f246894d619b2235829d7c43108f5485658986b31635477e6d9832f065a187c30e8098a36320541cc8836a2c3401c3388728a2bf3a1c1738729228719cc484504f8bee2c6c5bb8adf0b76012c8a18aa316ee2b7c331857505c6413ca5f8d8f88d6363a8a1c5f706ba457c3de832d165203448a1515f86aa17dc31787bd16520dcc58d8b7722862b7c0688e070b76374c0ba84171d3d450e2ba8663115224745e78bf9121240e487bc2f90fad335e54b8aad23be2b02516cf252589288622389418936139a46bc9fd1441088641288fb0ada22a42c78dc1001211f206dd50519d9010e0258357273a036c2d885b70085036e25c946f090a46c2021ccd700960d5c9ce80db03b202240ca804305a2360413e842c8087036c0258357273a076404483e304b205fc0ca80ff018e05ec0c18cd71c0e07fc11182210086055424286a723c61d5c2ec8e77077a4582110c0c71b8605ec0c183bd019e007411086a708d61f0c8b5894111ae39dc5b6914292832c54578920712822c8a46bd21518f6075c362877e84431d5c35291e3096a330c2ec93ae83b3) (ReplayFast.packedGroup 6 0x44f47698a7f02c62a04543853b0416095c0de852a841739f473d83df02c60374204833504164cc229dc2a504aa14ae1988a8901a21d8c4c7420b950e2a047698a7f04160cc406880e10c4a1afc00a8a7d0ab212044c787570ec614ec26f8a8882c7102473e8e7b066a015453c83df227a102473d8e7d00aa29e41ef833501ba303c63491cb06f2049c09689912336058c8d19303216a0b5412580151b9a4cc429587aca3472a1c86086bf0d2629f422e832b1c1a022a8cdc3df04ea38ec3a68a85216a1acc54350b5a6060cac102825a98d310245418e7b1cfa015453c83df066a3b4c19d8383075231a45474f518f5a107c3d4487395121c4454245218c0234b4624829900ce0f7446d885d10e6020c0c785211bca31ec7d94c6994fe180451f8a071ea1303e2048a831cf639f402a8a7907be0cd47698a7f0c02037419d8a3f140e303c5478c6907063d463eb89a3133a269ca4a8dbd18f62f2c5dd89391ede22a414c91bf0c6931a673e840900aa29e473d83df18d2037460787c506f226447a885070d261f0a7a8ce7d1cf6102402a8a792396049c06e8c0f0be531a6285857d29b9303e4008f5082c737ec0b1933081bb102419a8e7b1cfa303c634805514f22a2c35c8a87260633348cb832b002a037410286d10d8a29f4a6f8a84981f303c07291971c4f015453c4c0f95062a0453f85f718d2303c7138a8f00aa29e41d489871ff242d489ec0dd0659389e4d189370c6a1f5c6c2818707063fe453c4c0f98f63af480544099cfa0cd473d833b0812200c547880b1516145c53c8c6903423fe41c183a5231e0e9c6669197065603746078133227a2a24713899d179635042fa93f50116081435c8a86a27b49b496c832b002a339474d4c0f870206f4152820b0ff24cc400a91bb091e13542a9949b0a7614246074ff988464d0c8cd832a881306842048c690856109c13c919b065631a61ef851714f110260d08c690812370689e8dd6881306848f68ff9002a156c6348a8f0812109c21683bd07be0b5453c926d1b0a2a044ce8bcb208e1fcc53f85f5271d102654781a123da3fe400a855b18d20e0c2be8dc1077a1024a4c92229b830e0c54781a1147e281c215827924da2a042b787d71da6267453f8bcb1b82182449690469ff331a40d08a3f140e056c1f39529084e10ac547838304f249b45408ed31b8229fa634c1a123da31a47fc801507ce0384213842b04f2468c2db88bf01fe054c8cb83b8a347068485291a29b8318242ba87d7134626746de8c7b17962eec7b788a9053237027fcca8f0342271c51f855b2a4e198432e8a7d0b5a17d430c8a7f292a2a047fc892b134626c42e385c50fae1f4c823829909de059c3c04ff99b7a31ec2bf84a31c5531a60d091ed2a5200542ad86610cba16b429c94951ff231a43a191389ff317d41de83df2a561fcc53c873d0e5a26c41728a851ff22a2289ec3af227954ae3f58409267d54a60d083e718d217ac2b091290cb947b616791ecaa4f06848d8c5b70cc1416e016905b23620c32749ce930d4d234e1b888d30b95258e4768962aa4b261c552552390061faa29fc53f1a61548685b85c6aa3f09dc16c51ff895247faa8ec5390c55234e47688d2a3af0d448eb551b8ee61dd400a551982ea05cc19955178cc619a40f842dd81260b7278fc2eb1e3e39d2a8ac7f11882354aa89c3bd274554462b793ccaa1f1c0c2998706aa1b1c0c38484ff09c9542ea718c80aa13060c00a49ed87d227b2a2cc5fb28b251eaa83cadf15b21ac456d550196362b6c0108b0ea9eb2b7c6a38b1287e30dfc1bc817b07e153be3ae9096a9c317ec6ba54dd86f609d40a58070a9b7463c1bd54d787520de25bfcd5b16fe022a042c805266a1efc06187f30fde2e8c1de8757065a3a6c06e80e1002a022c26f89c500da397c0424e999c263a62627cc4f0fa5535612b837ea9a31db41ea87f0a00340043e954c995362894558545190165142770c66d1dc146ae8d580910c4d4dc69b88b2aa9771244a5bc59f0c3a458e2d191630b3d529e0b98658a93746ec380901709aa0052851d0a315ed407e27f9159203d52262fd8ad6a8f72c0c2fd8af6a8c715bc57b945995fa4eee3638ad4a76f0604869539387c60de2983c77b0efa0052971c3e300294b76580860915e54b568ea86a728f636ea8d7c0710bde0b44a0150ad8d5211043c150a38d8a2bf2828c75b164d255e2ba8956811b0b5c114408b81160232047c28322010236047808d0029407e37d86a6a00b1dc439787ad09f21c027ddc1210bb93ee639785610f513a8e8c783e308513a7e74f8b9513fa463c1f18b809d3f45548ac4e4f834216dc72e4e1d83fe0c0a6e6c7790eee00526bccfe70b4d34161a68d05065931f67e293b7168d31a64018bd7084d31965ff84e10c42175c0a5877b1caa2664a2f873b294530a60498c218ef602a2604c6cd14f12fae65b8b2a97c3109c2158e4325b92dc657b86c915012d8696a8b1685b709bc16d4a59955a0bac54b497d8bf638bc14c813e92f71d5c995496f8ade43b24abc60918fa411a218c819186a10c42c1493f91d22672416c04b1b66039441681771d3d24f6625896b03fe2cdc5c6817f065d24ee3da8bf9120e1f4c37485c4925f00e401d8d1514150a663f782990fe524b61de8167084e171c1c188ed134e1f5a3edc3571811)) (q (ReplayFast.packedGroup 6 0x22542b787d71612268c4ce887d17960b9498280850bea18246d98aee85171efc2968b1b1626198c7f58b5d15fa24641088acd146627cc1cd82e3066e339c6d68c59134626a406381cb038a21f441791310af6061c453828a96bb14b406149d5a0f2427219ec33d1ac12466545852d16361efc35b8b128ffb030c57e47fb8b8e171409c843316b914b648c87fb24122c242968bcf126a24446de8aef146648647f58c77122e268c5e58de518920a645dd8ce70c6a05ac52e47fb8a5a36f44ea88090ff62ca432ad04d159914b64ea86550ffa2ca448c880924122c241ad8aef1a8a34f422580c70f7e2c4c22a8adf0b7614b448e8bf919ae011c95b452d922e3bbc068846b02061a9c25981950a5a16aa32acf5d159a275448c8aef0d2a29ac5198c690896115456f85bb0f7a2ca44098e4515fa011c979835d06e638140258aa30caa47944fc4e45873615b430490710fae0f241e683cb1346267463d8bbb044131a648c8d4515dd275663489f314d62464577830f06aa385456f87bf162611543de8b291afa27545844d7d8c0235144888bcf1b7a2f2c49a89a30fe60a6476e87d71eda1e02634caa31afa2b343df8b131c8a0cd41ae8a8b05c631a2722c919154635f43df8b131c2a2b7c22a8acd15de1f3c2dc8b09190e2dbc6a24d7d92322bbc1fa835b0f7e486458987bd1c2a2b7c22a8ff5165228cc5848d45045718044888bcf1b7a2f2c5dd89351bca378414c822a9ac70b8c0e4887b26c135861cd82e31af9335e57e8b2914d628cc4f98bcf08b24ea248cd16118ca2a8c66b8d6315160ce43df87bd25e635841de891898b33164182491996522a8c5458339117e2c4c1ad82e315be011c57e8919161220240d09049084e031c1c189d6923315bc22a89190cd252fa6b1cb971fea2c226b0c5b30f7e2c4c3de8b2918ca2a8c1718adf1eb241ac1d1903f17f23a945e78a6b146627cc023845515fa15bc3e9858512121c947ff4cd798ca2a8c2d98acd0f7a52ac5944c6983923fac826839b1c8931961aa85b31b662cec6348a0d18c931a62d98b3b092636cc0c18eb898cb47542ce83ee98bb060c5b34b978c5e0d743df8b1317262bf42fd856f172e523c700804b1ac245845518b1b05c6198c5d98909123e228459089af157223b45d1905722ea23ba5cbcb9315fa15bc2d987bf162618bca7a89111b7a2f544d18b971636198c43d926505c62ae45519173167636cc1f58f3a972f2f2c2b785fb0f7e2c4c5358a330d2a0dcc3de8aa3165238bc62e910297271efc0618d23018231942568014912b18bc1b9882d08cb413c577412b9b9a1aaa060c0c3018211943ab90af0255119606180c122c20dcc7038465008e1ef490e94c3172504ae8b080a90d521a9c0fc8485011604ac30d94a08183030c6b190af1896011c061835d08ca225400a80c1172e358c3de8c990d4e15ac235810b19ad03061ae85b927fa186424d856b0bae459c0608653020522561ae80c3012622542dc94c3032e186c6dd852f02f24c3a44ac0c31a46358c23280470f7a28d435486a703ba11ac63489b1135e22f45fc8f1118fe2252634cdc3146a4a746348a290cca483494494e70e22268c99c93ad2495335e51a9239258224744d7877f1452312466b920c9ac7119406180470f7a1d5c6b194c31b9a3de490e8d238b66038c691521d9bd226bc5fc928924413de61ae8f4d81c22fda6b1c0c306e611941ae8047172e4ff45c9ca350f7a48bc6f489af1726358c25e810b0bbe19042ee4b97808e1ef44098f4d293d119606180470f7a3de42d9915b06e648bc8b0935b08ca1d5c6ba85f50b3e168490e8491172d11960618f7922c216cc8ad897d0d5211940fc81fd24c24b527bccff50f7a3de49bb87bd1ef23fd406187bd008e0dcca4fd35b1b6e48bca4f86651642080c6da549fa9ba43bca6f4f7981863fd41ae8047100e0b5ca678f790bae176c5228caf026200540bd87daa43b1ef4a4f935b245e030c02384930d4e1d5c9d183d32439498600d9529002a46cc0529260aa53188c095c01d012604aa910cf8d24422af2a6fcad315d21b1c57754dda93e0bac90e549f953a2a8ca2cc6c7152925f624886a6923318bca2c949f165227cc5198aa3151653d458982e30672244448c8bcf1b7a07245e588b7126a268c1828ea512f9527e6ae8937126a24cc6de8bf9120e2f2c5d2857f29fe3dbc5e48d8b1f463e642e287ef089a1d7c4ff549985c641ce1a09072986f0b8c1e48c36a83b0f4c7e5493f927e171a9fac2d504e63c4a9a1c11f07014cc60fc8ba0a317131c8c5526585ca2282326c64d1b81493e2f58bd69a9f353c21651bf877e3c7a8d1c56f15ed466e037806b0bde507289ecaf715aa1b3c54050bda392527a85ac09301221e1a713c2e514f1332e56183c3155d31a65818c4915d1303e5418c4914fd263e062808a81cf052c1bd404181ce01022eac3d3249d14ee575860915f114ae6658af686eb370c45883750ba91486156829f0f5510265638ab3252649941c590bc82c70684405842c81bb1024713816315021024541833b068639f473d8335147e281c1b083df1da629fc2fb857501ba535c547820b126a26bc290863484172fe448387d70b8e0e0c085837c81bb39ec73e83df066a037489e820b2606333419580151b9a0814a27933084170cd473d8e7d07be) (ReplayFast.packedGroup 6 0x3604848804b0d1a1a448fe85591bb612d22a2d37b156910de53c8345181210dc5484459979e116481c44378f8e262c5e5898d17f229e49a78aa9086e15bc90b87d3155e1c2c1a68ccd01ca341419787570a8a27349e281bd0e0510de3e3898d17f23b645e78b790afe1f4c27a86d3179e15fca7f8bf9139e291c50787d70fa60e8417c8837107e24244b4843728e530265488abd0f821ef45598abb18122af43de8abb0f822acc636834319ae2aa2636cabd18da1f0455987bd1576335e8e38cd18d662ad2636cabd156233445568351157a1ef455d87c7131631dc48b80d118d933463de8abb0f822acc3658aab19370d442d8882c99171f043628ab298d30ba4064830898c322340f84c579ed22a72628cd53079f3cc49dc438985d6207440c8847079e0e2261bc5a9296d3086250857e8ff7009c3fd47e39e2e1f8a047c7c5011d2f461878ec896eb007c804476585c62dd2268c66b0ec904be09484d082471dc46f3408b8246022a094c129011503ae075808a819b033404540cf825e022a055c0ab0115007600e80ce82670074099401b803604ca077c01b01dd2d760c38658967b1ae43608a8a9667012c59e460b8c1603544544a6196022c342fb8af2941b145c557498384aa0ac24aac01f0939203e3048a970f1b0f2456046fd8d722c7a37dc3f312d50e4e25687fc84a7304c69f8bd121dd031662581ff009611048d5401784a61efc00b87330e5603147b9870b07261bec5948b2716362ae4577921925e6354c1a182e513462b3463d887d033e1a6473485930b6e034472e46fb84a6005c062824307260cd412980170e6603147b9870b0d722ad458f8aeb0ada1b443698adb150e40946a9819f134636f463d85b71cba393406880c70b26160c235844b04390e4e12987bf002e1ccc395870b0df60e4c57885318d722baa1c9c70b0e561ccc7b98135018a1efc00b82530a621bec12187c7131a2f3c601898b17962fe42b6803b17761ae455a8b1f14c63f947d1839314aa3afc6ef46fb9652408459345318f7e1ccc39580c50e1614c45948b2719d240fc3ea42538e6e49b47b992f50c2e094c2ed84e3024b04940454531802e1efc2988b1d19d2005c3998b1f018a1c2c6ee87d48a631efc06285310e161ccc3df86fd0eba54543df80170e161ccc2df80c50c5e1bf43ae91210df60ef41eb83d50d7228dc5378acf1aa626745e587ef0f1a21342c482428f1b1cdc936875d0f7e1fbc2fa8d5b005e1af45788a8d04a60d2c506808a8dfb1ae459546fb8a621ae455282eb07a6532a298c6b91575094e3df80170e6e49b40628f730e6a1ccc395861725b2176c0a2914f04a6203a1cbc1d12579094e30b85db003e05342d694b90b3e1964258923b06ae489497985170da629e20a6c5a10b4e16a424b4017872e053427086fb04a6334400b4253829a1cdc8aa414d872e1cdc062814d04a61c244fe86a884a70e5c3bd9477002d0536129814c872f1cdc93683970116356c9af84e31cce05321cbc7330f7e1cdc93680c51ee61c2c00e81250bb64b642ee85f50c2e186c37d80150b56446c2358495072e2cac5798aa70676069a1cbc531072e069c19a8b331cf6012c9ce439795760e5c5524531952e2ab41cbc3d30722380a0d3c56d18a21f1a062c7bf12aa069c30d86191ee6049c39b926d002a177427182550df6317c04c8735283e463c1c191fb13da185c399872b0bea0e5c5948b2b154e2b449208531018a022c91881c103a2443c61b453189822bca0d3c9550bea3dcc39a870b034e14c43e9899d17961bf42fa81270fe60ef4530917902ae4c5a37ec7f3077a4f949a44531834e255429885f5130514c67b98127077a309c0d3870b0faa268c611872b0e6a3dcc4aa85f5034e04d438585310faa26745e587ef20420d0c19d8f2728124592298c5f50faa268c4ce89a718f62f2c49c87ef0eae1fbc14c853114662c2468186351e66019c52e4531a59e1b443af85310f1a18ca298c69514462b5c6238e6515ce436419d816b04410e5e38586fd07020dfc1de936a834f1ccc39589551ee61cd45948b0d165628ec4fd85f5026a069c2988aa706761f1c4c5899517962d6449c8d5105c618d4319815f0a8639b41cb8a5c8a63049c0d3838329aa17d45ae41a78bea049c29881a7154e2d769da8a6115a22ffc98b834315e6055410d89190da203442258ae3018a4e520d3ca73147627ec09a82e30676069c3e3898b132a2f2c5ac89391aa218d4319815f0a862972530c12713da005471f83eb02ae0e0437e8fba834f0d0c3e38997105e262c5ac8bcb131a22bc1e482e3104e354484e8c57080609940d3818b1a6d14c698e94d504ae47040c1918f0e122b4429883430f8e49ec04c9231131a2a9c0e0942292ab3dcc093895529aa055c2ed49559ee6049c5f287370e662dfc530808b0afa2552530cb7f09c2177c0a5812f00e229840454adf8ada2eea48cc56d19161f1a453c45d18c122560d085b70cb11ff6610801484f716a464d41518a16109c212815104f601c22bdc2ff0fad144e4c5851317960a62232c26d1d410216296808515be2c6c3df86b516250a2e07291de810b14b43fe852d0f7e02145458b130d6e2c6a042c7bf1626021429688f316122e5c23240858b7614b458d8acd1fd61f4448c835d1c0e0a2c55187bf1626030c1cd866315fa))) (q (q (ReplayFast.packedGroup 6 0x19cc55a8ab715be133482e8aaf1caa2f64981915c9bef0e8471a87d49bbf1afc5554545831e2aec0078aab1bbe1f1c35f8a79066a15126c3c18f1576003c55586cb0d7e1b5c5598ab514f21f0455e90d7131a063c55d87c71a060cec55491c71521358619d82e320c135463b88d2986061cc44fe4c8b85ae430c3d6880b12052f661f283e722b924b63078d28806b1f9c01a400f925a2ad40c78abb001e358455e400f831e1f443e1892d156a2f646458d870fa22ab490b8d511552202c6fb899d001e17d49ea4df7925a2ad46458d511e4e2aa2007cc771796063c55d87f30fde163c007869f1efd35460c78d511575361e0c78ea51575322e5ec8aad125a2ad40538c8b031e2aec55887c713162f2c0538c871b0e3b225ecc92d156a063c55d858917b2029c6458df707ea1a34053830f031e2aec55889cf148e283c3e08dc3157a1f1c8108ed9131a262c4ca8bf917962d6449c8e330fae38bc79983a11e220f647d88a5d1ad53c4675387f09bef063c55d8aa91aa23c425ecc92d156a063c55d85a91bee2f643468aa90f8252ac55e4bd99bee24b455a8f110f822af45ec8bf91e4f063c55d86b90d822ae453c8cbf9016158c16b8cbe97b3322c0c78bd915753c4e0d0880b0fb53c464968ab51d93063c3468aba9bef37dc5484ea58d722ae2734c34d051537de2d4892d156a063c55d86c114f230de1a8828a925b24b48a985b112592f862458c36925b2f84645818f157624b43e34c8b831e0cec55d492d9d4a2f846458aad031e2aec4e78a47141e26344c58bf91796378449687c1157a2b7c19d8e331b5a190c55c8df71cd124b6559898d031e2aec49692449d7334f42bf8f6f1f5124b67528be119160c3c5568e69125a37de55e880b0f12273c5238a0f27aa186c22c8aae925b063c55d892d1b8645f43328ab71bee1dc489c4ea597c22ab455886011d4a262c5e58c771dde34662358d189d4b063c6858aba9b0f18040c78abb0f822af419d85130f8d322e0c78abb15520cfc3e3898b16b22f2c1878dc3031e2aec554833f061e28d44bd8de897c32ab46c38abd0f822f843e08ab3014e063c55d8c8b0d8a1ffc55c4e9f87ca4c0a6c3cd8715523a5e0c78abb0686063c6808aba9b0f2a4405387d1155a361c8e38a791bbe262c5e58e970ac6202c734800f03321fcc2fa865e9d2f063c55d8a91238e29e43698ab89cd3158c4058cc11b9a02a26efc18f1d222aea6c3c5b7014d2f8654891c714f22f840c7ce97031e2a446048ab91b0e0dcc3648a7896ab077469549bf9a8a2f3c6ef418fa81a0b8c6048ab9148e283c3df8ab3218a063c55492d3066e2d544df8c5913462fe4a248e69242e19ec17d4e6995520cdc171830f0b6628d47ac418f98121efc8628ab31572361c7fa818f22c248b20c7cab10fa6269c49c89a318f636f41fa82e3139e283c556921721de180ca7f8f6f200e21b40c790369bbf24d469f4c098f7e39a46c38c0915662aa43de8abd148e283c1cd82e3066e0cf467389f918b229e44d194491b7a35146ef9161155939a687e85bb155616e42d98aad242e3a5c55887bd157a283c22a8d451b7a268c73483f504563022734c7bd25f22af2722c1b903a9302e3088c0a9b0f1efc72245f78bee361c7fe4e45956a030c7228aa9155e15bc55986630f7a30245c88abc9c8b2acca2595032609377e55589a30d962aec45e86771c8a377c5574e45818238741818a911b86077419b8d2a9bbf268c6de8d469bb706841a6842a9993148c146884297c32acc3668aba806b0b5c2b191450f661cb439e8745185a3324a28819f0a723c4c21482af006924b619d8a90841b0d5c8f3400f98122aec2b68c8b014e2a441de800f0a1e18447b88adf0fde2ad44c587570ebe1d9c3e38ab9156e0cd43988f011f720cac98180711d3e4572007c00f19160fd45238a0f1bb62362007cc09157615b4645816b0c26086c19a815b077a2af40538a91068a068453c892d084e10ac5f091ef041a2abc13c8619001d376e1de8c8b014e0a642fa8609155e376c19a81a1084e10ac5f08279001d376e6048abb157a1f1c4c68bf91916029c54887d707063f8a6d6c7c7131a2fe482f89189917302455d8aa91aa236b455a8a9118122aec5548c8b0686029c74581ff148a1ab4220915d08d654645598abb034e1b2c3e185f50c122aac55785631fb935463e08d509b5b302455d8aa91aa235863e0868c9aa3340c55e4c8b98122aa455d8ab9068634046458abc9a0b0f346ef4cd78ec20f2c3f84c09814e2a441aa85b9181220143e74c098f7e2acc55c93050d922ad41b98a78814f2a4460480a715761efc5598cd7136226bc6de8bf9269e2aa46748aad1a8a11545559503218a1f4a66bcc09014e2aec5588a9119ae2ab4674c35518ca16cc0728ed30186168c6d98535030618a266bc7bf1566273c5238a0f0ada180462483bd06aa0cb40688917123a31ec5e78bf91d0e3dbc6a28ea51bca3e4a64fc5f50b3a424a636c0eb0b4d2736033818e8d23181c21bc0670c69029e6048ab11522029c21b468d8d662aca053c7c50fa21f0c346898d17f24d3c55491c7156a1f443e287c30d1a262c4c68bf9269e2aa466687d30e162f2c4e78a47141e1ae435f8ab908b22aac5579091014e327c7be8aad278a34b2346c7c706862aa466691c7156a3f3435f82d71556) (ReplayFast.packedGroup 6 0x1fec70a8a190f963d147dd83328f9738543fd80ed066607fc196809109261024095849f143235e41a7904b0f9646e26bcc7d119a61fec076833303fe35e23fdce15237a1f442499049002a0fac204812b093e286482781ff10e6417c76491b90ff6204282fc0ed0fa2412c654504f88121aa2824c40922351fee3fd8c089a77187430f801486a734ec4be80eb06a5385620486a68d5707fc3554d799fb604aa68fc2991eb132a636b8cd28813102468f931a881304ac3e88ca919a628646e684091d4a03b48e68fda9a3f1f448278ca9881231947524409995210243ab8ec91e4e34b44d889af136a36f463d8939259e162450c87890fa23ff4601895b08b2509a654ca190812373409583730963127c45f80e10b720d540cb810688131f4450c85891b9a1d5c0958cd30d9641221a9c6ab040e35e2095ca191cd204ac192c777195104ae73484b11e963a941a98a190256121435385ab0eae0c9470a8ec900aa34b40c789af07d62fe4196834f29210c963e884850d4e1d5c7a58ea506a6361c6698e491d921f4450c84851e963a941a98d870ac616dc82f84b2825739a42048a19096204ac3e88325065a0d341aa8cd32636328c4c68bf925110c967a58ea506a61f441de8d9921524b4c7648c4900aa26bc5fc8d1e825704aca12832c825734e40958333040e04bc00a412b864a0fac09544099cd212c43e883531b0e21cc50c870b08d641dc2b18e1519a6424c1a690a907de0ccc10386a5002a1eb415982d904de09e4204812906f942a63e88a191c2a334c2b183530e1643141f590a8a18b37348a48014a1530ef498d839b10e64be45e1899d0d9a232c5888ab30dce4ee2849c7d1143211ac83b8e1519a6158c25883531b0e21cc385832d065e366435280990f5a0fac15984098d9a102270ac80506aa385283bc4b11e963a943e883531b0e3b2483b8355065a1fec5b383eb031d41de3e88cd31e4e069a710c5751c42163a258ca19096212242429076a0f315b46a5507781c211a49df44b181c212c282fc44b123112c69f78a1886a728643e8870b09620d2c98d8353209f340c66944b183fe45dc6f78bf702fe00546e682a127f62e2425887aca0931f4482487c71b0e07fc8eb83e706864c6a824ca1913162f2c3f887ef077a17d42959201209e4a4c824880b03321f6c542504f825a3b6c93685daa0931f1401b8ab2a07f39a481bce25224540963d58e570f0d3956587871116311feea7c87d11caa3a943fd80c1284d3ffe4038f549cab18bc7938a1907221c2c65b91050eae4c6c40390c28ff728643e887fb283a39aa71ac35b0345308685490c083471f4473580b116221c5c38c8a5f13ce289c71181a30b7216cc2dd8ec91d4a39a43008e350ada3b2450c8a5f13ce289c3c487d11ffa509c22c891d126a3bbc319822b184138d62b6833719ce427c4d188bd18f63c6c43e83c70ce60e320d1ca190f9e201c91b8e352666077483b8bc281631f1450c87d11ad202c40d18e6b1ffe456c56380c323462e420d1c0b10186068c563839b1ca9068e0588a1922b6068a72ad213196e17d46d9852a9c6b2b1c3e88e6b266627523fdd4c319d102c65878d6916221c5c38c8a5f144e1f442dc85b30b763b2475280c31cd218042b68473284e395471a8c79123a24840588bcf120e253c6a285c50ff61b940d786a2a0131b942e24fff8fa2334c50c81a310e61f447359499158d3ff602380c11fd701540c74f118fa21c2c50c8ff519a6202c8618a190ac63c427edc6d710e53eae4058dcd1f563f6a7f1c80b0c3a187c7ed4fdd8eee3eaa7edcdcd220e00527ddc491092603b423480ea9f530bb48a14f5d86a23d727bec5030ac93de6522801481bf124424980de9ed337343d64f5d81ca2fda764cec916053d6679d8b110e4e27ba79dc7190e2241ba793c5890c023c9a798c205289e4efa793cec924013c4643986d71cd13b263888b069d6f16dc8524cf58c2633d2752caed0e222ba271ad3a5297e228422a88eb1ca9361e71a88731b0e48bc3858339068a39ac66988071d4a33346e687a922361a9c29480149d4b38d46c3922f10e60d1466981a3aa06068a734cadd0e222b6272aceb728ad38d66c3922f162e2a3c1a28cd32a063f6a6ccc3e507ce00526c3cd87151e0d045684d8790e6361c1a08ac69b0f21cc3888341159530be16a807097b315643d449698bf63dda321c64302f2006a321d2f102f204ca2a2c2d30f65029e6cc832a801f003c555818f1576029c3e09232814f2af46c3818f1576003c55589cf148e283c0538a911b860cec76c87c7131a262c5e78bf916b21f5c3e983a10a8a355c2bf8909107620fc2268859103a25a48af81b106360c7c0b580d917962b7c3214545957a063c0538a9115760cec3e3898d17f21f4c38587d70742265449c898b16b22f2c76c8dc31a06361c507856f0ae2485c55790612032151439084f300322ae455b8bd9156218ec7998a5c97b3185c2d68c2f0b3e038c8b38447280a51322a2cd87139e291c507883b1f62207455881a50c2e16b4617859f25465132053c30f014e063c55d8abd1a062aa42a28aad0b5a39a22a2c18f1576003c5558abd1a062aa41a68ccd0a8a26345fc87d30e161f5c1d08bcf1ede241c4c58d87139e291c507856d1a7a35146ab82ff05f2113441d883722fa207442f88fd0cde)) (q (ReplayFast.packedGroup 6 0x422c48842038eb6080c6548a8884074a1c3ab8203188e1efc4b386c71e49080e3ad87bd164a4a1c3ab8aed06e61efc9178f2501821a9c3e98c9708d626743048c131796080c58388f3267932a636487bf1e49325e57e875b15f50cf6564833d153d324e4d18dbd28c61602647c7710e0531c604a931898030e847c48ed0856b0d0415a83cb0ed23002631c92d1086418c5d74c2188e62afa5f7ce67224e1eb250ccc970b62122c62380e30b3e14e48e749bd96be46e2486c6b118c5221e1c1839106f2063a3e5c2af24e915360728fdf192e22fa1e7c517031d068e1e78d848257268c4d88e2f107102c680086ed21d901f6095931b0fa201f43e58cd31ad2030ca13856f17221f443e58cd300fa030ca13856f02564c6c0d180b10e22299c2a68e690b7628646b48e6b06aa4db43e789a3133a201463d887d17963b2467494bd05d2350c6af85fb05324662439c2b30f5d20c624384b88f97068c095931b1062262c5e590eb1326253c4c6895d00fa35a464787cb0d662c4452f92130e3240346fe8b85079a21cc41b8f5918e6225c28d93cb184921ce095931b27b220c60958ca32635205e30f8c928a9b01f43e8854d19a6127c81b47fb879a437a3e6c9bd0fad15360d1807d0d6a02c2258d2130fdd04ae2a68ec903461f440958cd300fa030ca1384b11432201c6b48c8f0f121c2c3e687570ec61ea45178a670a7a0d9c22c89348f9b15bc3f78cb7136236f443e82f9207115363e8812b1fea334a258c7d10256334c03e80c3284e17ec7fa8ec88257068c712812b1d921f440d186b3162215344c58bcb1bfa181c6af8b59131a2fe403e90c109623a943e58a19097e49fc7118e6b1c66406479d454d83461acc3fd807d218212c47528a19097f16c40259091106206546d98e7300290c5e18b8908896304ac7938ec9093e068c03e8c8f0f9628643c490c10d660b5c5888a5f24261c646fe8e49136a0cd449c927f09620e0c6f18d3f0c6a2d8c0c3890d0846153c2878d98896304ac0d186b31e4e2c446bb8dfc8813202c16b835b8ac61eca095ca1900fa04ac2b1903e834701f472a412b9432202c03e870b184101f63e8807d19a604ac0d1931b1fea3ff20a0c6870b0904ae3e8812b1cd601f46698a19284e068c98d82e3100e05043ab8f551c6a3a949d29013052f26bc84b41a38fa204ac73581410eae0f2486341418fa201f46698a19028220147648807263604ac7358ffd2922509ca20899c82831f440958e6b143201f4669870b0f561ea4159853d02823b247fe94270d5207740d187cf06b64c6c999839b1311068e3e8807d19a604ac3e685b30b76068c7528ecd1cd1050650c870b0f560acc3e8807d19a604ac7358ff526364ccc354839b03ba262203ec14126361f440958e6b00fa4f6459a407d82824c6c09587d11cd628240a0812b26661f2c60c807d00e601d47ac407d828204ac999931b0fa239ac19f8b3500fa265c41790dc80fb1f2c0a0931b052e323c5b1886f0fa204ac73593330fe20cfc59a8997105e102403e828d03221012204c7d1025639ac0a0931b166a262c5ac8c810bea4ccc60c82971d920cfc34a8c8f0f963d64682816d20c23a9419082ed08122d447344409906e221c36b81f0852f050498d87d1025639ac3e58b3513162f2c5ac840909624ccc6438e2f19024f643f88c191d4a17d47ac8285052e00541908493102d10263e8812b1cd6050498d8b3513162f2c317833f081112c63e8812b1cd6050425f8ea501c6024c98d8b3513162f2c2588c81284e17d45f7849113c112fe98d9089166905060a08ec90fa2286425f87570a9a024c0958e6b18e21f1c4398d87044639a2638c15b0f9626344c58bf917961fbc3f8860507b238cc7ac487382561b2c3fdd27f0f8d05063e884bf0a9a04ac7358d0b03322864405875702b61f2c38587d1131a262c5e78bf917962d5c3f787f10ff617d41ec879f0cba1ecc16a87d724da509c81c860d02823d623cfc19910161e7c2b08ea2897f286438584bf1d92202c78887a8897f1f4443994270c5e153425f87c7131a262c5fc8bcb0fae10241c18c6787c6391a25fc54d01261f4450c870b1b0e0b5c3d682231206159428184be90e7153404987d1025639ac50c87890e1612c43e38d8705ae1eb4111853d1cd20d9c3658935144e279c52f8458896317ec4c5899518462f2c49c8de51e6612c22a6c70b14323eac095854d1d4a21cc7348fdb143230266e686a709263de2204c7d1025639ac3fd82eb07a63b2434a87c7131a262c5fc8b5920321022439c12b0e1628647d5854d1d4a3734623454d8fa239ac19d8ec90f963c9c724854d0f8e26344c5899518462fe45e58b59265224e46f28299125e31c441c8b110e4e3ec2258c7cb1c5e347a204cc190fe61f2c50c87890c0e3d640278f9d096210223fdcab709631c445594409945e461a095c7d1025610246258873195212c41a78e9f0962102450c870b100e1ea43538529199a0052258c7d102561fec43984b119511f2e3928717162112c63fd8409025628646bc911b002a1f2c60484b100a91f2e6bc8a19081204ac24f87cb0ff6385488d8015003e1c2c1f5911b291a1fe43d5817918cd385624a86a69af310243538a190ff64c6c3e58ea50fa204ac24f846b091e469c4028f2700aa38840c78047284d1fee2048c4a8f97) (q (ReplayFast.packedGroup 6 0x7ec7f38015091a167c2d48e9f8d7e293a4f7c8db013628fc1de83df1b32291c7b186b9135e29ac80682d71016395c3958a6693c31f0446dc05100a601cc03a8077009e41bc04d8a3f0d6627bc3658a6314d6293c0ff8ded22ee3662415c99512720274050882b0c71076e1ee81db0f8d21763e383dd87ba0d0c52543dd87ba29ac19d89ef14850f7619d8a4307ba29cc04d8a3f05ae0cd403b807500e6014c027805110ba293c0258cd514aa1acc7a1485d8d963d0a415c07700ea01cc029804f00a217d43008a531b661f042d8882b20dd0f7619d8a4313c2296c19a83dd0c02294c5ee8a4707223a7a1eec9e114b6027405086390676290c1fa8335013628fc03b807500e6014c0278051126e24d44998c7b1ec62f2c52387f30fde00cc5ee83dd14aa294c46d885d0d363eca74fc09d01421f5c647cd8d134d2fbe04e80a10bf63cbc3eb49e19d4a0d0c52589e116fb29ac4f7c09b147e1ae474f49e1866a0d0c525809b147e270e16b880b1e263cf46cc482b8d96293a04dc07300ea014403b804f00a6026c52a882b0d8229ba448c39b29e520ae039807500a201dc0278053013629543df86b720dd14bea4381d48137026c4488a6f105629cc3698a6b1d2226344c58f63179631dc52386d7149e14bc35387571b9a1fc43f783bd0bea270c9cd8a56938717d430485fb14a62d4452d452f9ec6291c2358489090a122c5298eef0bea14bc7158a568a5f27842978469019d20ae4488a6f00a201dc0298075009e01cc3e0882a912322443de8a729123270c52d809b00a201dc0298075009e01cc4f7889116f9270e028807700a601d40278073013627bc44889c31fea292a5cacff514b52df67c8940a93870e6c1a089c329e5224603b807500e6014c02787bf1e7520ae366906e8e630f249f141db932a24e4a05409b80ee01d40398053009e014404d8a6b03b61b2483741db8136413c535409b83b62df410887710e622e5404d8a5f0e561a4c3548f011cce1c0459f81bd09f647fc8ac87ad17de17e416a825881372e543988b7d14e608441818e6703ba06f4104809b1122292c1cd882a91232df4539830303ba026c4488f63148e0f7c8e586cd14de011c1a78807189a23967218642905720ac472834129e52e5639881db042201dc03a807300a6013c0288c8f172a41ba647c7710e561a4c7808b3f23fe3d445f74b9596fa29cc1c1830303ba026c83588908e631dc45be8a7300ee01d40398053009e014482f906f172a323c398809a991f0e0c04f809d112220ac7b188e5148e317c5b583bd074e292c1a083fe972b0144029807300ea01dc027905f20de1dc45be8a730606077404d88911ec6291c1bf8b950e0638ec093901e8137072404f809b043e0d041a286cf149629bca818a4e83b7084403b807500e6014c02780511322419483781db04fe1b246478a6aa0cb08444c8904f14d6417e3958c8ea09f1b4c3df8a6e96fb2df47a150498f7a29ba5bec7bd0d9a29ba398c1dd060513e63b8872d0e061c043d587a90e620a7429384f905b200545eb80710fd6052c5be8d50a07f027c04e83bf07fd40de3f887ef02de1d2481b8b4714ae425c5295037943e425c50d47498c22183457242bf8e920afa809cb011c562bca034c0690c693f6e0cc86512a36488a7ddc24f06fd3e7630d83e31b513e2673b8c029eb316b49a84e158696385279fc0ff020616dc45f4f3d8342058c72cc55b1cae1ec472c857d21093cae1a280dd06762a6c7898a929e4f0b5c4058dda9e23546c3814ed18cc62ba25a4ca3713ee2d2231ec7a90f561aa4353855b0ac60b7c31e82089d9b0b5c1a582309a5334a43814ec986e6290a752c33b14853a7e8e38a62886b10d479f4e6b859e202c0d08163085615f48e24e69803a4efc1964e5585f250e22fcd4e9274200541f18e3f1b51150e2a185f90c653926a26898e9c8f10cc26645fd8bfa53c271ac5190a3e1712710c66905e221ea442c885039938560ff82289bc7039419982071b6a00526dbd30325ee0cb26dac5ad102d09263ba8703049247da6c3c5bb180535e6101922f1b6e444c6da480fa5b651b229dc7ef101e1fc2295c52b0a7618249e14cc3a40651ec66185fb1aef1ac457c4d1fa74a26c46de858099872bf42fd8b08901f203c9f94ca18aba118425d48b99172372a601cd45089618cc8328eee96eb26d449c89b118f636f46a28c030a923b3c7b7929f1d69235e071904a8a17066475140f7aa0603da233c609196d0dd6a3086a681fb0de49f883f105561aa207cc37907d60fa400a40f7900a158c07c80f700de142493c40f781f216d440287cf0ac603dc795865701fa065c0ce8e731e7a00542218ca10e9a119a07bc0f90b6a20143e783550ac61ef43df8cc316ea110c0618f3d290a03dc07e85a30cbe0dd404a9379236d03e62da88050f9e158c3de90f9097603f4330865f0a6a1efc28580f9198246dc00a87710c3617c4035875324f103e640285630b6a1f3c25d80fd0cc2142c3df90f90cbe14d407b80f906aa1ef40619159290a17c4035814b24f2076c3a983750906187c4c78015261a4c7446b919086eb17d49d2862d012238fc8db875706e9142e037850b24f10dd651a83752879342e04a80910c5908de1e48237263d32a652685c4992f3bbc940891c968b2b4c5798b4515d1080e101808492cf) (ReplayFast.packedGroup 6 0x6542d08107020617d462e80c703b6518c19b83831c7e063c1c880a0866f31d42c28cb72841076e063815b0eae1d843af86a903f208940558d250706518c0ed8c930fad076e02789fb14762a9c8c09421168e0b8c79c94be81434a6c8c0409d883e08bc11881f922e9026e5cb8b0880ef01dc353877b013616cc8b1409b80ee1a9c3ab86ad03ba0dcc3de8f01010a1efc04f89af17f20cdc0ed85bb1c0e012c25c8dc51026193c3228d5a80ef11ac1b984ad06ba01dc05086a903ba07e404d94c3013a25f48d985b31a46038c2d0817d02ee263c08380cd044a379c8029158813b1ef43df809d07ba2b045638abf158a11543008c9687bb33f445d891d19e60ede9758eb281371efc042809b066e268c45e83b719e648fa1dbd45915390cde3de87bf0f8a076c023818f146a370c19b8f63256622ec563909d15390cde02789fb14762b44553918115c62bcc9358385066e46fc4c487651ab2244c79c82b719dd076e6c48b0115a22a9c57982e3066e41b204dc09b2365028623587bd0f7e1d5c3b8877b010a005404d8495013e26c44d78c7b17f223340508047031e28d47b1809d1a664d7c0858be481433624809409f8a76011c6f4409da4d61f7a04dc7bd0b66038c3e7904b102501de1ae804b090a122403b87710d4a46aa03bc04b06ba16ec25687fd28de381c3de87bf0d5207e48968dd3020a064c0cb8e991026379c71d83b70e0638144e089c880eb2614a35870280e7163c64b891d18f62d3c5fc893700a735746d08ad880a32bcc5309421192d013e039807500a201dc027805303b6295404f8a6f013628fc04e8a5b29860f74535409d8e62294c04f8a6f03b6030c52b860900e601d40288077009e014c52a809b147e027405090f30bee24dc5278dbd18f616ec0258d451b1e3bba398c09b147e027c537835d013e29bc0ed80c314ae20ac52d873114961ef4539839b17dd20ae415809f14de01cc03a805100ee013c02981db14aa201453587bf0d6241ba415c09f14de01cc03a805100ee013c0298e010f7e293c837807300ea014403b804f00a6076c35a8a548e63027c53787311ffe29aa398c09f14de01cc03a805100ee013c02981db14aa0f763588eea83b7026c51f809f14de3b241ee8a4b0e62294c0ed8a73013e29bc4158a57008e291c7b189af19222e52415c73114a60f74525809f14de027405086091fea296c8798c45126e20a63ab8c7b1c1238aa1eec1db14e602741ee478399fa2382398c09f14de16cc04f8a6f013628fc3988a4b00ee01d40398053009e01443df915b20de29ac8a986c7149d1cc60ed8a73013628fc04f8a6f013a0dcc52183dd87920cdc1cd87cc83b7412404fc1db00a2014c039807500ee013c3c1906f0d8a29ac3598a630d96293c1ee809b147e027c539882914960b5c405914508121d5c6e6870b0332297c3e3409f80a2014c039807500ee013c3c1906f0d96293c3628a6b0ac6027c04d8a3f0d66298c0fc81fd10561ffc01a8a4b1d4a1ea439687431c6e217407e805100a601cc03a8077009e1e0c83786c514d61ffc04d8a3f0d96293c01a8a4b013e07744158a4307ba291c6e588bd11c61cc242ec09f03ba20ac52183dd0706463452388b9207d1e0e3c18a6b00e601d40288077009e014c46d878314d621743688a4e90bb20ac521809b147e0b8c04f81dd07ba286452989ef10ba296c4c58b59063e034472788291495297e4c6898b17f22f2c6d387d492ef17d4448cbc50fdd1e0e1ee87830f8d20a604f81dd1056290c39883c9275a238a3c1c1db013628fc04f81dd1056290c1ee898b16b2224452582d71016314c6bd8a47231e500a0edc1db14b5027e3c181db14b6027c527882b14860f743e3898b0d522f2c3ab86d114d620a43f84891932e20bc3984829877a026c51f8f130792292a3c1c07300ea014403b804f00a6295474f809f813e296c4488a63174227bc529409f97ba3b7c04f809301221e0c5ee8a6b0d8a297c04f889114c62e843568a5308d620ac52183dd1052292c3e383c916f920a61ee87c114e61f1c0d3898d0c123d8c52b8f9d148d027e76f889114c6027c533877d0ff9027e5ee8a6b1dbe1d5c04f80a10d8a297c41487950e1e1f04539482987ba20a44bb4ea58eae3a9276fc8910d52298a5eec09b147e2f743ab8ea5183a292a752c82b14860f741e48ff727c52f7604d8a3f1122298c8bb882b1486451452583c917b923760cb866091232244525873111c6237c45e8bcb1056290c1e488dc8e6320ac52183dd0e612246448809b147e307616b8c1c806b00d42044d1d8e862f5a60ec3571a392f7604d8a3f07ba027c04e87c7132e20bc202822314952df660e93e291231ae4535408b811601c2415c3dd013e02744158a4b0f8e265c4178405077a224404d92af147d2246039807500a201dc0278053013628fc0ff8a551056292c1ee87c7132e20bc4488a730f821acc83748db8d722952415c82b14a6236c52d89ef8c020f7476f48db91b6026c51f89e1149e1afc53183f31e4e2df24f0c1a1069616dc727804b1c9a54140708ca100e2054c0aa937f002a155c73988949057026c51f834b105629cc4f78bdd148d20ae4f08a5b07ba20ac3e349ef87ba3d9a4f0c07300ea014403b804f00a6236c04d8a3f069624f452a89e114e627bc04d8a3f122a0cb419580eb01da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8629c87a880f32964830403d86d20dc409d8fc0807715bc5bc40398ac60f447358d3a800b40ec18990468007068475b400180f200f45038003146e0004515803b0072262c5ac8c7712b60c847ae800514250c860008a2b007a281c4c58c7712b6286450b8495144e2d641ab893d0641125600186cb146d0c865058321125d01e601e8a07000628dc0008a2b0f8e01e450991c70642282a232c1ff18960fcc1acd1d71b990c86001833b146d01e60018343146d00f60018a370dae285c3698a3300f200045158039007a2ed483c8a1a80f733346e691a880f3000c1a28a368007000c03c8c7712b501e603d8a131fea288c3de804f1222000c50d856d29fe180403d8933133a01e44dc803d147635146098d3f0fae18d4278846480f72674488800314361efc51387bd147635143408b5280070004515800322c2285c3df8a270b664bec3678a0680071ef42d98a3b000228ac01c80031466201c509807b140e0dcc6d78a0a80f71efc513800114561b3c8a98a16800700045159153142e1efc3638a2680030004001807b144e1ad435b8a171c0e281a03dc7bf000328dc0008a0b067600ec0008a0b00722fb468a40178c3a3f62000c0010d7e285a000c001143603942d8807b04f61b045038b33032e005c00a42ed86a2327203dc001143616c459d84870d82281c1a891731b3220b200bc6b90d8228cc8488a06800b282c1e483208007005c4a7899312a2230c0018a370002286c35c86bf0d821acc5198a17140e289c3e08005101616a45098343186e24ba00bc003146e000450d803b007a309435c801717f21afc36086b3142e281c51387c114763d8c507807b19ce284a03dc04f147638cc5138a33145e26e44058a23000a1f4c4ca87d704da24e41c190a10bf213cc1b38a1e802f263445d8003146e1ae4519803d00763094517800114361afc36086b3142e281c513872b0f8216c4002880b29fa158c509848723420d0c00a8817125d001651b88110f8e12fc19d8a0a80071efc51380030d6228ca001c00114361ef440388051476284c3e494ab19d2282a000c017143e15d401c803d0c12165c48e8bcf17f2000451b86b3144e000c3e08a3a800715d401c803d1a9615ec81c4001807a00ec00b8a1f0aea00e430485971242253c612891d120e2fe403d8005000600044dc87bd147617142e382ed0fa61f5c3938725027627fa176c017143e15d401c803d0c12165c63d89b11242253c6b387bd147600ec612891d120e2fe44dc8271809e1f4c3eb85c50b8e09b4277813b2141005e1388a37002e288c01e80390c02165447589950d66289c01d8921129e30945178c7b1362359c51994e90d7e1b0450b8a070f8e328c19a833b1426282c02582d7183a36647669091037200540ca80e11a4a383c0a98e68802f09c451b8589007600e401e82ed14661afc50b856d12b6352c36086b31242281c513894f184a28bc00b84090686284a176c2710d7228da138c6950185092617692de8487013c63b88a901a62f2c56f87f305320c647f941db84ae093c094811f09b201c20ebc091012603e41f840a18e5a1ef440083dd01422c740ed866303ae1fac121827109fa17ac2838ef50e021c1c585856f0eae1dcca8d85fb0492095c9f5837b021604a45b98449090624ac2358af118f63f3a124cabb05ca445c66692968487200439683dd0142076c0eb87eb04921c04383951b092a2db41ac8c6727ea090c8b38cb2892b200439687bd07ba02840ed81d704921c04a8d87570e0e2c743f586631dea125416a919b27ea3f6c65544958ade375c0388b0b029617ec6668aa505c6445c1de83d306f62aea124c0a10f7a2c74396880107ba076c0eb87eb0cc612f41248ef50ade12546eb80711616052c2fd85c5125623b443e926505c6549455d449590021cb41ee80a103b6075c3f582d523363f6c2b192230852546c0c18caa8493200439683dd0142076c0eb87eb16da17a4a2f824906b2173c16a80151962319c6598242883f1b3c1eec7d12301076e3de81db15c10d664008faf16d9076e3de86b51639075e5eb872d0f7a157c3e08b1501422c7435b90ab151902863b888010e5a430c27c409b9ede034c4b34051895a1efc3de8077013601443fe80a103ae1f240ed87570d4e1aa424281f904990cde8ac89c4849b06548968e5c83b723cc0ed94a10499076e4798e770fde065489880c71a3d075e70380508143014403b83590ee2406c4038f0105ae12bc3d8405180ee01443b888071e020b5ca6180739b9e14a43d8405180ee3fd404d807707ea0dcc3de87bf01421d5c35380510bea480490687ed1cee482438d8047031e47840858be50ad61252028c37300ee0fd404d80a10eae1a9c23587bd0f7e076c028891d03ae3acc512818f008e4e947778b4480a31ef41b9809b00ee0fd405087570d4e11ac0ed87f30f7e01440c78f632529014602393a500a214b40398b4483b7026c1b987bd0f7e26c44d78c7b0efe3acc17181db031e011c9d2901500a1076e7b183d315e631fc58640a18f7a1efc3e280a1008e063c0ed89af1ec64e9c8c041db96ae4bac3f740a1a74a39dc3f789b1135e26d46de8c7b17f224e48f48581179202140158b4f01961f5c1d08a711689026e03b83590f7a0dcc3df84ad0f8a45847aa8ff50b66201c04d915117261244249801501c6) (ReplayFast.packedGroup 6 0x1efc7c694be81832a9c3df942115c62c5c7368e7b151e4bec02880c101ee1b1c594915b100a2b445b28b0c9cf71efc9ae8ae290e321c40c84e6d8f7e4532735c7bf04224842704c7571fed078e3b081e31a35381602880c09c03288c41b4c339866210c9ef4871907a21c26f2c1830131369e15292b0942b285421340e981d2369c73b4dd380a20152074ce77008e03a40288fea9b97226442e4dc78292190a6d7c0c901962e0a6d3c7bf1ff931864108c6080e70b5c03986a694af26344c58ee116b2295a6c7cacd067e2a8a6bec067125d03be0258e4d020a064c0774d7786ae4ec26b9c101028a263a6b3c20f287e1dd43814d5b8912156425c417182e205e40834d49845a09dc1174b7186a23932404c6d715a903de40487bf19122bd45b880f715f9142e911855b0ac2142c00a48e5869e31341ef88e5239503de4048a810f7e2bdc36780f715a934de3af885c99131f1477a8c889a1b350c7638d0c99131efc4048c8916e22bf2644cd3715ca4e945808c8915321efc57b880915025264561822b2a06371c6a24d3790122a043df8af71a6e1adc57c4d3790121efc8b0913c991318bc674830f0f8a2b946448ad51dea1efc57b845513be29b45804c8995ca18bc73b93a50f7e2bdc40487bd160201540c78c89069e31340688917123a2f3c5fc901521ee4ea2644cac319ce16ec4d189a7179336f463d8bc890131efc57b8d491c0e2b5422a880915ea34dc58089df25f616cc57293a523d229b44888c890455352669b8b0110122bd46a48afd100e2b0c6b38af919ce268c4d38dbd18f624e46ad8ad50b7628646b94d5b9a6e2c046a48afd100e2b0c6b38af919ce268c6de87bf15ee11548f485b318ca356a6b3c7bf15ee359c35a8ad49acf352457e8d37100e2b0c580880915ea16ec67389a3134e36f463d89391ace35ce7c48ae49acf2b0c64d8d5ba9562a626a4c7bf15ee35dc3df8af71a922b9450c93ba9a9334dc58087bf15ee1c6c2b6837300a22a6457d82e325fd20263de94c315fa16e43df8af716021ac438d8af925f60dcc404805127e6080c9d14d3f9322443269bc7c51de934ce39587010a4e1ea214dc1af03660a6a691c847111607ba690cbd72a45347e3a187ea99fb08f411c8a7099df05cc1964cdd83c62e52664c8f9108d32ee0c19110996332c42664cb382ce171a649c1e7192532c647f885c993b1d5c6254c939b3e35246954327864e263a63ed44d020131d664c8dcd2236005261bc203186d31ce00a83eb0ff1319e591833b1541318e6b98c5d80fa1f4a61bd051164530d641687f2982f14ec43d4bfb8e321c5c41b4bef9e6a29c25f6ce7b151a0ce45524bdda92e20da5e4c93918052e5e1ec8e3103da346a24ac9370929231e04d85751ee20b8c4638b9704562ff43378663105a20746f08299108d2e5e2ba90cf121221f41ed8935135e12525cac81d108d207e40f8864947b0e6451e4b939da22baa5c7c6c9161d1a8682688bd0d412e0e40a883696fb210c41b433d867a2c3a5bace1907e12d2654386b1150914ae8c78424849314ac5a6400180020922121c0010485013e0278b4896db013c8504b63809e3a825a3c00116e91166000804f08b12d16000804f20cd2cce000804f18c529ce02780011d7104ae000804f02550e26000804f071129c60278001231529be027800119912366000804f11b108ae000822a94db013c6be4431800210c21c3c04f070d29ae027800118f9299e027800120b5299602780011f49298e000804f21610886000804f04412986000804f1f250dbe027800106dd297e000804f182d29760278bfa871b0004027838c94b7013c85c4a59809e4d2a38ec001009e1c7252bc04f1705294e0279198949f000402794fa949700047554a47800241a2521c001009e3d4a51fc04f0002512251dc001009e4f9a426c04f0002213251bc001009e40ba519c04f00023482517c04f0002461a515c001009e3aea513c001200d288e000804f20c5287e027917a943700040279102942f00040278b8e8f03013c3c0413f800204fa509c001214d27a6000804f13d1283e0278a6c9417013c6394a07800230d24ffc0011dd927be0008f389393013c0008fa68fc7013c00087e2937300040278d36931300040278fc492cf00040278a6492b7013c0008ebe92a300040278fb0925f000452e444f8002013c2274921800239b246dc001009e3a9a410c00110410036000800c903f000440f48198002206245cc04f00023b2a40ec00110392056000881490bb00040278b46908f000402788469087013c0008842904b00040278824907b0004027883c8107000402780829047013c411483f809e20fa02ec04f00b920ee027883a9073013c5b14837809e20da416c0011d69079602781e49057013c00088388ffb00040278cdc8fbf4f045624731a98603da393c47318f11a0629c862c8bf329fc5608af329322a5a2fbca9d1c462b1c5429073162d0cf6543833d163d173e3f98a7b079229da2b5ccbb1dca2a1229dd2cb157514b655d8b1d162a2a94331891e807306842d880392149148e3608b1a84c706540718102816f013c00088cd05d62d5c51283d31f86406483085231d4e020c05b80b3113e24246f5837104c63e1216dc29d05b513663e28fe920b112be47d847c892b000414c8de524850f4653f86d315dd)) (q (ReplayFast.packedGroup 6 0x1b240288a7c80a726c44d789b51b7a2fe449c805329e90cf61018c6285f7046460a885c81df0cdc07480ef191204fe023818f0186374c7fe40ef81de15bc2fd934705f6351c4888bcf1b7a23a449a89a30b8e18d43e987d702ba09b43f9829907ee274c09f42fb952a367c55f40ef935e2fe417d80ef01ed0bee3eb804725a503be4d78bf918ba1b843eb87d304da26d449c89070ade17ec2e285c709de04ec07781d995b2279c6ae8b6c81df26bc5fc87d7136236f46a3839b157d03a63df833701de03a40ec80c301ee1f44a81833d0bee198c2b782fb0fae268c43e82e329a50bee1cd908c83b3030c07b85fb0f7e3d3c171808516920ce45c786b10eba079c6498d7513ce32dc3f78d1b0e461c841d189b507b20f6c5b189211d1903a68b087bf03b203bc07484310b5e3fac023849d0912121417d87ef17461d5c354950d04aa082217dc3370f7e10c407489af17f216ec0428da105f62ba224ece930d4e1ab40de87570ef6339477e93928863540c0ecc7bf22c21a54077849f066e1f4407481d9101e011c2fc85f7010a03dc9d28da10e36268c8008c13189e3aa401380c91499076634a87d10f8a17e42fb8f6b0ada011c07b84571c56402c2358bbf1e0201f462e9001189e268c0648ea9149903be19b87d10f7e10c402380f70ade076424e85b30b760d740258e0700a2204c5228c5d1ab6267400a8bcb11d205c4a3790571db61fe474c80ef077516ce24e81d9066e10c402380f70bf61efca8180510b5f1f446bc449d83b20cdc218804701ee17ec2b787bf093a0fd4a818f4f169a0b8c463822b161e16ec22b9015126a300a24ec1d9066e10c402380f70bf61efc2dd835d009649c42b785af003e2e8c12b8dc5135e127416e820a8b5f23bc8ba946b130a2dd20ecc3370862011c07b85fb0ade1efc2d791610b6626c44d78bf9120e339c3e98c5d0fae17143858383097a42ec0ec915b15922a4c563871f8cc621820ecc9bb06ba012c0ec8e19041d16ce8b085af066e10c402380f70bf61efc2d98ba30bf616bc2d987ef0eae0d74025807511dd16ce99a915b26a910c619b818f1ec626bc21885b30bf632248b080c28b6716bc2d9915b145116ce8b092c288630cdc6c289a31b7a3d8c4d78935123a03a45128d87152d0cde3df8431240616cc07b843116122c0c38d833715ce1f4c364899d15062f2c8438051160d0cde8b083368b670cdc8b08431008e2c24581871b01d21c7ca6489af17f2360a218c337086216bc8a980c301ee15bc2d79153160a1efc5819503158a298c3318b90886316cc5628431285203a45738789144d16cea818336886303a419b8047031e3d8c4d7950318dd0cde2188337100e3d5419b87bf169e2c0c2d98ad715ce03a43de8d9d192d16ce3df85b315ae2c0c52887bd8f7a2c12528c5b308622c1c5818b4f15ae1994a1494bf0d9e0b8ca078a8300662a6a2d9c4311ffe0cda218c4310b662944531cce915352946a558ac4886310c45628ae701d250a45138047220a063a513c39b13c603dc872907108b232dc06483cd07920f2c48e8f7514a640ea3decae701d22dda218c789066f1efca1540098f7a0022060c81d1135002606080090e62289c56884310f7e298c58b8a5106e6014419b4b17886203042fa8e852419298e21880c122c249aa528c0c10b76289c5868ad108621a543df8b1714c62bcc02a8abd008e294407b4a63944e2b44004843101821efc7838c65066d294624f845705f6425c14c8cf519023dd41104a278012540c06044318862002439880c088631efc58b8b1f241e08445138af301862c34a3280f70ade1efc58b8b1f0cc603040048789093e115c2188061189203445288aa72a16460a528c3bd180d289e0618b0d28ca03dc2b787bf162e2c7c3318009018216bc528915b15a2542c5134a519cd62a3a513cce9154d002606087bf162e2ca400491611d890026004804724b62d94061471f808e38141e74431818216ec17d400995e649ac59480c10f7e2c5c07b92dd001210c44798b0d0d622c7c22b901308d6345c2dd82fb0fdd115e48e8c7b179e26c46a2858108a2298a218cb290f7e2d8217dc9b1179226d2004d2dd15e6002417d4337954e3e34a8542fb95a203dc06087bf1902353484b87f3154e2af43ab8e9504060ef45d18d172236121419b80a91cbe01de094837a80132bcc59487bf136226bc63d895d202600243af84790a322c7c528807716c100263df8b1715e603dc4d88dbd08ae49ac96e8e9f18f6404c23589b312f22b4459480c1093e27ec51388390e3e0aeca218b1f001211f447a890b1a2e1b243ca8a8f009218bc953400998f6404c6de926b0f7e2c5c4fd80090016114433382fb0861289e3df8b1715e603dc4d88dbd08ae49ac96e8e9f18f6404c59480c1093e23dc513871f288611f4228866705f6160a22bc4571a893a7e4d78907136236f42c081390b8d289e57980f7136231ec81d8ad125ba49ac3df8b1713f620dc74f8aa701a6289ca854e9f96521efc58b9443163e0dcc5b04e7b925a0a6442e4e6d8ade35144888bcb18ee23a449682992076171c0598a5281831efc58b8ae3296203041b98e6c9c0b0dcc06140c18f7e2c5c57180c129612d963df8e048183030457187bf162e16e42d98af3241a2d945bb8b1e96cb03042d987bf284249ac55382e300a2) (ReplayFast.packedGroup 6 0x4e417d4219870a0b941a189b1135e26dc45888cd105e1f84183836924ae100c1328401043204f4143815d015e307a394c6c115f11c7e45182c08e1339dc2c747058e162e1a348c39b158626347b18aaf01ee2bfc76c8c8d086b03dc57f898d17f238cc5e7898b13be2b949d291e91b5a34f441d82f910f610d4337881c8cfb2be44c688af17f20b8c6fb8ac30cfa077407b8aff0d822a0456186b90d7e2bf460e8ad48cfb277c07b8aff0d822a044c58bcb16b20b8c80c8d61131a2fe47198993129e345431e876b1abe147c35986b90d7e2bd46128af715fa2b544058afb05ae1cac1ad463d908620f441b885b1b5a3b6406c461581ee1f1c57f45f98d662bda2fbc0d5063a05bc10d45cf8f8e262c5dd8dad16f916ee1ab80cd01fd16e66e686a88b6b074488f45b38ee21eb22d7c181294d13be4ca893905563ccc46c404598460aac24a4009808a00221c4c6730711127643e88b889331d3430a443197ea51721e7cc1501d10f162b7897e86e707b41e2831a86bb03dc3688afe86ab1cf41a7c6cb15ed0cf62d4848b1a7252ec07585a2866f0b8c498430989861712170c3571cb50aae4ca893913162f2c348428b8ac644ec852424985ae500a11bc4230f46109a101c6b31631076640582d7298e430a061d33b150d027e1e489d4810b2074480407589364b22029cc83208d01460379416808b01143e880530f7e16e40288075100a02147fa80c30f9e0cd41aa809f0c7a1aa435381d90e16077415582a5234e221c22387d50e12268c3a988b1117a4fe41bc92a9031e370c18d8a10813f014c0428075100a16e406187cf06aa1efc7fa87570ee2027c03e8c8283b31aa43538209003e469a0a2c19701c2041a09fc01d2899021604280c3808a01444cd408580a6235c03a8805008a014445f85b90fa232646e68ff50f9e52dc5b380150d520cd406f8cc10a421684323870b0202031c74c89f1031d01d60228be700a3014c3df80452986021403a80510d8e541a028c0532986021403a804500a20dcc1018ff50d8e2b7454a8237157d01d602994c3010a1efc0228ad90d762c3c028837304062c4454e8ff5046e2b1a023c309115a22d443d8bd50cfa1612022c7bf00a61cc4022818f00a64d94022818f0a2e011402980470b6a4b4c3eb8bf9143226ec0ec835d05163d3a023c045008e063c7b183cf135e0b8406182492541011e029804511e60f3a022c0531fea014c0a28731008e03dc2b7813f010a36244ce8bcb11d20d7402582e104924ecc19e8ba30b8a126425e8ca700ea1c04022823085c30dcc0288203013d04fe029873105c204fc04242e180a60514398804701ee02146c4899d17960b84a62835500a61cc402380f70c12411c84b833d077a1d5c74d8c291b6d0b866c4899d17961f442fc85f70c121b242e7414580a61cc402985b5028a23cc8b089bb19ce2fe48a381d91e9e205c17041d985c60f243d3414580a616d48a98cde827f2d2448686bd161d014e09f8053061e0cdc3df8145031e011c07b856f0bf60d3c24e8ac708622f2c47487f303b21fba24ec5fb0ade339c1cd899d196e2f2c4748299125a17142e3851d10ba305407490e4886324444998d4719d22afc56085bb08ae300a1fbc5fb179623a43f982991abe171c0b388d8869f063c02380f70ade0c3c1fa880711ca0e0c3eb8cb7133a2f2c47487f303b30a642e285c702ce147446c4145827e1e2402983371ec636144d7899d028a23a417287bf00aa38b443d83731c0a35a407b86e10bf617142e38a1b053210fc08a8d5f0cc619bc42389e7103904fe029833703b2063c09f81458ade01547028c88827f0cdc0298145010a07640c78391133a23a43df813f1fca015471683731c0a330c07b87ef1a9a3cd43af8303925e35c20ecc33700a605144ce88e90fa21efc09f830f06c2011c07b80850ade17ec2e285c7097a076419e87f30fde0a640b387570ebe271446c83f51cbd0766023905701ed05160428d85031e011c07b85fb0f7e317437087d707420e0c71987d31b1236847d1834f189a0f7c8e588e5110e042c70986430f922dcc0a28907084624d416d8e4d03b104fe4d78bf9120e3d8c3eb818f0706011c07b80850ade17ec2e38d890216472a077c9b5127235745a38ad280a71efc02940e9815e04e408b405381d204fc07b805301de2a5454e86b5153d03be19b85fb0ade03bc4d889af136a36f45fc890712721f4c62e87d70b8a171c27786e1027609b418181d881df0cdc2fd856f0fde1d5c07789111b7a23a44d185c50fa6439c62e40ef866e17ec3f787570ade03bc21883f71256268c87a44318bf654043ae94f487ef0cdc2fd87ef01de1b8471782990ade1e241fb8ad9161e355c6af857f10ba113447f8923099a171480088ed0e52269c13687d687ef15bc181cd470e3e2b6a077c81b1a8e484a029c337027e03dc2fd856f01de03a434a80530f120fdc4d1899d1b7a2f2c47485c5097a0c0c03e84311c5e538450d86ed10c110c654a8d4715390c0e40380510ee23c0418187010e5e3b04660820917323faa1fbc8070fa6317438580510ee20c0c3d48521120608240de870480a71a542fd856f00a60cf43f782990dc20fdc21894f5154624447178a1a88631f5c3e9826d0ebe36847d18a9d1c5e38cc83743f78bf60cf44d189a71b7a24e4a7a8d5d15b2))) (q (q (ReplayFast.packedGroup 6 0x2bec404881306aa10d457c877b116a2a6417187491072190c5e34749826a0e8c0388c5924fa070484a86928c8707643ab8177075e2c0457e834f0e1e2bec40480f715fe1c24409843515f21dec45a8a9907b21df400a815b10ba1b4c3688a8115aa393c50c80d115ca1d2410d443582ee2bf407b86b915fd0d5620783af16020d3c0d081d902ee2bf4384870f15f61d5c40488130e421c8c1fa89df00da220c4c6898b17f22f2c71987d70fe220e41c1843506aa13f496388870cfa2a641a691cb1ff2384c321919e910f1d5c3bd8015116a2a641ec8886886b03dc57f817715fa26345fc87d713162f2c0ec870910261d5c2d68ed9086a40dc57c90f10ef62a6445ac34d1b6d0d5607b8aff02ee2bf40d083550cb1221e773903691070ebc3268b00902703dc57f88070d721dec57c480995fa03dc57f8aaf141a3d8c4d786b916ae2be48e38a98875f06840bb8afd01ee2bfc20983af1006103c0bb8afd01ee2bfc69083550cb91e6e0ff91d6881f1c2c1a78b0102ee103a1a7c17715fa03dc57f89df0e121b4c36886b915022b5457c91c716a22a6457293a505c61f1c0d085b70096393c1ab90d31316267c068815b16b20e8c1d089310b9d05de0ec81770f320d3c58047998f321e6c4058743185a2f5c2f6819f085219743e7c2af030614e400a434f8e1205dc38580f720422bfa0bbc80b069e2b549ea87cf160207641a78ad50ac6202c3ab85f50fde2f340bb47cf81ee2bfc1a78ad508121f2654087a58d9a3c121a7c0f715fe1e941a747bf901638f469047a59016076407b8aff0dae1afc5408af905ae1f046e687b316021e7c38487ce89ab0b5c62942a385c640620ecc2a303b10a862b187a883b30a8426a8afd0f7e1f240ec8a81101603dc57f87a90ac62022151c2a109aa2bf43df87c903b21e94580870b19f20a8a3e4c7c915ed201604587008f93135457e80f715fe1b2c3668ad5228a2a023dfc4d515fa1efc2b18ad5054203dc57f86d71e262a023dfc3830f7e1c2c3d28b010e1203dc4cf8afe8f7f135457e880b0f511e9678282a109aa2bf420e880b0f921efc89c86470f4a10a23dfc7c909aa2bf440582a101ee2bfc89d87eb185a067c21482d70f7d1f2626a8afd17ae15843a18f50883b202c3e48bd70bd615843a1865d083a1eba3e4c80b0f9244e461687a51c351f26405913b0fd6514461644d589aa201458044d58f920a84326898d1eca2fe45578e6f19c6076e38587010e061f5c1c1837b0117095412781db002a13548ab808a8f932bec326898d17f2362a326c7090c2918f657c81fd1501103e3e0864c86ab15743e442a181ee2bfc150870906760d145808a991502200c6cc835515fa0ebc207863c875f200c2f68dd70bd60ebc8d7463d81ee2bfca9387c886ab200c16b855b2446347412442a181ee2bfc1aa8b01054218f457e855b100e1f3a31ec2a101ee2bfc1aa8b010c2a3d945578807081f155c3e442a18c7a0d541508afd081e185231ec0f715fe0d5458083bd0c5e202c57e86b90c2a26344c58f6517962d6455787f10fe630641ef876115320b8c830942f0636211c5a2888b0b1a24240d886d303e1103e58083bd13163d945e58aaf18320f7c31e8a9885430a843d843558542200c1aa840f0f622bf2207c355077a03dc57f881301ee2bfc5e080f715fe1ae457c8803081e1e245e58b591f6a1fcc57d85f51106375c8b58999155e28348ac86af187e07fc54c488390061fac32e819f0e75103e07b8aff00da17ac3f58747081d204e40183bd17ae102c2f5865d0bea30321aac80515fa03dc57f856315aa0d5489c480787c24b8a402c0f715fe10563e0840f8d8a2bda150c8050f8203dc57f840f100e2bf41508b010d722be420a8c4b15321b4456a8557002a0f8c8228aae901f1c845be480781ee2bfc16b856310122a02402c40f01ee2bfc32682d70ac615aa326c0f721462bfa207c0f715fe103c8518eff01ee2bfc2078afd05420ef420a864d07c61f3e7b38aae8c9b03dc57f86b915f2312c54c80150a1e2f1431ec2e301ee2bfc4ef90f10f8e26344c58bf916b23e64719942f20c218f220ac0f715fe2bf4209c6d31501103e20785f505ae0ef43f98bcd0545103e16b8a810826103c20a80f715fe197c32e864d16023a444c68bf90fa61c2c3d447c98da22b523e2cfe51086296a3dfc6cd15011ef63658ad480d3243c03447a3852a348a384c0f715fe0cec54c834515020d0c56187a30e111e9e69d8fd88f4703dc57f8f5d15f21ae435f8afd097e2b52384c0f715fe0cec54c834515020d0c5618ae50ed62bd43848af900662abc7b189af1a5e312a3b5c0f715fe0cec54c834515020d0c561833513862bf435c91c715f115ee2bd8d3c8ea70b5c0b14709a74a2bd4572875318f61cc434c87088ea7268c4d887d705fe0bd469e891110f61a5c69647319b7a21f417b8d3c854703dc75641778f661ea41518539002a05dc0c185f50eae32dc1c1873107362b0a398c0f715fe349c213415d87ea0d84665838501ee2bfc1a182fb132e20bc20182e5131a22bc183813d0e62369413287e1119a0da492b81a902ba02bc08c886311061b140e64731870a0d8407b8aff06860fd46658219170a353417d898d0e5f22bc46687e285f703dc6518afe850f0e1417288e311c222c4466830706d2495c1498169015e) (ReplayFast.packedGroup 6 0x15644c083290972110c11681d1277d220e5548e971579204e1758f469013285421547cf9ec626bc69647c980fe04623dec4730aea33da3d2c6f519fa1bca3cdc9b1025634b20ddc1bb24ed1e166e582408ed750646124729851e29c2384c157077519f6049809118e519369848b048c8b2ec473d462985ca044c43e94808bf3062c1e684028a9f009c014830c8a6712f4225850c831f063c55d44c38992130c5c1435d9c321c1c38183f10a6603e21a7c34320390c9e1c1918d080e13a40c6883682bb20e486a40f781ee0d7458040f781ee2bfc0ae85f915f105de0f781ad001634420aec177064e39dc572834f158605741e483cb01ee2bfc57a854f13162f2c6a1898d179e0d0c10d8adf108e34f442c80c901ad0c9e1a7815d27e60ef407b8aff22e61f220aec17715ea153c4c58bcb02ba2abc62487f315ca17d43148a9901f703946d985a709224744769833307de03ec19381291e8918a607b8aff069e2b0c2a7898b16b2265c4178343131a22bc0bb8af505c609945e582a318921fc460c8a3d1a86277c312c8db000e26e22a7c0f715fe0d3c6518ac282bb0d3c0ae8ac287fb0f0c50983fd182a20e412f8f60816f306417580b7000e236a209c4870029021604284ca86eb0ba440e435d81ee2bfc1a78d0315850d3e3228b0106ea2bec07b817715fe1c241a78af906ba1f1c4c68f63155e262c5ac8bcb08262bf42a7876905320a8c3f88e7715320ef40198c75198a03b41f7812e8a9f05dc57a80f70c8a2c0457f8709069e2be43e3898d17f20dd471989df15f600647c0805d121e104c41c8f63155e265449c898b1796189403f86071c5e019c54c86390066153c36b8a808c4b1d24302885c86eb0dd41a78af90c8a2c0407b817715fe1c243e3898d1ec62abc2098afd0ee22bd45fc8e33132a24e44c58b591796277c15587d30fae3ccc385826d07061c04381883904ae217404591cb05462a621bac34f15f2191458080f715fe1c243e3898d08262bf43b88bf909d21f4c38583748827191458080f715fe1c243e3898d17f23e8c1a78af902ee189457a86070c8a2c0407b8aff0e121f1c4c68bf91f32262c5e5902b1c663d8c55789df107221748788a990066104a312c645160203dc0bb8aff0e121f1c57a82ab01ee05dc3228b0115fe1c243e3898b17960a644c68bf91f322bd471989951272277c490863286bb19f431481830bea05dc3228b01069e2be4312835d155e3d8c02a89af12d6289454c435d82ee18943268afd069e2be450c835c8c9b05dc31286450c52056c2fa8b0113be1ca457d864d0e9326344c58bf9179620ac3f747298cfa0d3c57c8629030605f4395931d0ee23c1c3808a0519164df4349467d95ee18a404980f7069e2be457f86cd21461b2c540822315a918a60bb8629069e029457c4645869e2be407b8aff0e5219141a291c71501191607b8aff069e2be43e3898b17961914572867d1a32069a394ca990c8a2b9407b8aff06761f1c4c593290cfa277c9d287c104862bda348cb9d007919f60bb8e770c8b3c1407b8aff069e2be43658a1915a9190e83f8d7a8c7b124c35345f98f8217e21a7c0f715fe17e41a78efe8c2b332421d459d852a236220ac92f0c75103e38089030f590d568b4944c869f03dc57f87090f8e26345fc869507ea1f5c1d0867d0d222a6217dc3d921d107665118b5682d705ac0b788a882ef1dac0bb8b0101ee2bfc20a81d882ef05dc561839b01ee342457f41d985f62c043b581771586277c30a898d13162f3c5e5834f07960f343e08af703b22b949d28adf1d0e211c69e80c9103a11448f441d9881e2a640ec8fd8869f103c54c87f10eae1f041aa8af918960d3a1aac35515ed166e35b8d22881f03dc57f8afd05f62c043e08af70f7a05dc56183c90f822bdc3ff82e301ee2bfc19f81d913be158c3e3898d1316265c5e788af16b220bc689826501a230c457293a50b6e195c6eb87e514e615148c28a8086bb0d7456a43af86a24dea1aac0f70d662bfa0ecc1d905f705dc56180f71a062bfa0ecc177158603dc57f834306aa2a6458080f715fe0bec57281d90bea1f0457b81a708d60eba1aac177158603dc57f833f0bea325430a42fb9a760bec57e80f715fe1b4c35c863d06a90bee2078b010e1205dc56181d90bea0bec54c93f3190226bc4db8bf9105e0e6c3ea84010e160acc1a9c7ab0c8a1eb217dc40f16021c2407b8aff02ee2b0c2fa82fb155e2f146a642fb9a760bec1a980f715fe476c1998a81040e1ca21a9c61d1a760bec0ec80f715fe16742cd8643075e0d4c1288af715f203ac35f8ad50ac61174259464381f2371c1c0440f8c862a6469d81d90f82103c57b4681a532081c64f440f881e07ec1a7464382ee2b0c0ec85f507921f0457b87f3136222f484e81dd081d10d60c8900e881f03dc57f86b30d962be47ad8ad485f70ef42fa82fa875f03dc57f86cd0d662a043558af885f705dc5618bab05f50d3e54080f70f4a2bfa109c39b13aa0b8c10941d98ed603dc57f875712ed05de0ec834f0f9e05dc07b8aff03b20d3c29c85f50eae0ebc68586810f0a1fbc4d88c230f8e03dc57f833b068a2a643cd8a80875f05dc1a781d91a760ab41aacafd01ee2bfc36886b915aa2e8457c434f82ee2bf40ec875701ee2bfc4ef840f075e2c04384834f0e361c3c391872115ee)) (q (ReplayFast.packedGroup 6 0xafc16245cb8f72172a289c6010a252fae1ef8bea900b1dcc699462d99c220122f8c06b26d116fe2df862c8bdf16fc2f845dd8b7e17ba00dc5bf003504ce2df813289cb16fc27240f78bba03da2edc5db01ed2fde95a80f6819f033c07b4125824a03da26ec4dd01ed17a62f480f68ba7174c07b4121824203da2e8c5d101ed049e09380f6825b04b407b44d789ae03da2f3c5e701ed188e31180f68c37186c07b46198c3203da30bc61701ed17962f280f68bc7178c07b45e18bc203da270c4e101ed188631080f689a7134c07b44e389c603da26dc4db01ed2fd600f84911d252fb63c48410871b1edc1c649c98c1239b21b7c2e506dd115e2ba84568837153c4e442a386760a8a0f1c3d903c5027620d809c97d70d347fc4b5f812a2d7a5f3c56f1d3d2f964058f3c81cf055c0734bd9a202266a184c56f06112f360138dae97930d0c79541d7a726075a5e3c5b7096524ee2fd893a94cb00a45324a6190063702015c02b14c12efe2db934c97573f340c74a4b8056292a5d1d22b12610f961f28cce916b366445a4b9f812231c25ccc77717b105462be8150806b200c01a42c780de0b1a5c9c33d2165095e2d491468117095c0454b8f9f6e277a5c1cd8f13350f461e8893096ff315c4dd4b77a26627c25bad1f313e12d96948893096c350d43844b4fa77a25c25a6d27f0d312cc622191fe81bb03744fb421d88ba08724e8cacd0bb21ae4a1a45d9811239f453883350bae176455f45d7809616dc0a285d68bb30cd45388e7d1e9a29c473e8b490da22b322ebc1ff00962742044ce7d14e20cd41a180891592175c56680c50da22afa2ebca711cfa0d0c0448ac903fe312c7ae8dcd0fbe475c5988b6116450cc68b98de5163902261a1808906531afc55f41fb8bae03da0c9c5d901ed022673e8a7106862d3c0fd81f70112038484193bf0902012c5a68559096a1174596408986862d340448e7d14e20d0c19a809300963a24198832c81132d3c73e8a7103f602241a18b4d1cfa29c41a183350d662b1c194819296c30ef41f58fa115512d3e1a1833514e239f41978b4d2122012c11680e121061564596804b03a24efc24093c6969b1ae456649d197ee27449fd94529693373462545df8bbe03da598ce7d14e20cd41a180e116622fdc5644b3186861f04596c6b3158d2cae9c880f693a307fc66a8d4913a237ba593cfd91a7607ec58e4b2392e60d0c5684b1d81ca0d441974b1793362c563848a318d7625c2059c99b0e121af44fb40979b8629c40c789f113aa26ec5188385012e35644d789b7119a20bc52d8369147a1004059825f035a2e7a37ecb290dfa25ca585c7d3154d221ea26888696030e147784aff9f2a2892004c0091f5910c6004843095fb00246334afb80122fb257cc00924bd2bde004920695eb002460b453b801214ea027c009009d2bc60048f588a5b00242964ae580123e1a570c00926e12b560048bea959f002492c4ac380124932141c00905052aee0049204955f00246694aa580124fa254cc0091e312a360049382950300249a44a7380124dca538c0092481298e0048b3094b7002492e4a5780124772528c0092625289e004926e943b00249124a158012486a051c0090145284e0048fd2806f002401b4a1180122872506c00919b527de0048a8c93e3002458549df801227da4eac009159d270e0048b2286bf00241af49bb80122a924cdc009164d2036004880c90230024408497380122caa4b8c00915c124c60048af0909f0024732470980122c7234cc009162910460048b2c873b290402a41db801225cc5858b2b07ea076c2fa85fb01ee0e743ab951b26e236a41de937317850e7600483f516162cac4b981db0bf603dc2fa839d1346267445888cb08224dc40048b2b15760e2c1e18b0b0bf603dc2fa83f500aa49743f1810b2482177c5f282ed1c3a03ac64d938a88231c245bf86990822385a384cce11c22095c615812706fe15f48ca441196fe1a64864870908211a660938699019d10465ff941f17ca104400a439d8012339c59541db80120fd43708789220a063c6bf8c811a861fbc3f9829917462a943ab83bd03b6020c4c7885d113e25c43b7839d00b609149b9800913ee1f5c4d1899d134e36f449c8fc722e615fc546884f140d0e760048c81154a1fcc1de82991a8624c44fb8837073a1f5c4d389390c6645cc61986c31519076e799893517f2076c3e9497380122c2c5958af1240e25cc2bc498f9a860a6442145798ada1f5c6b889a3133a062c6de8c7b17962eec2c085910af232044bbc29914a525ce00483f526e5172e2e285cb02d24492498c39f031a35c2491ce7f0aea02d47cf88a111da171a486c6cb152901d603a86a68f8700243e148f3966a23be54e86b3153d0e3633386690719239602585b71e6d235e4c6869505c6295c5c98908918f34fc3494805900a1c0a443c0cd131d1fd641289728d3350048fc4411830605fc2ef93f7131d0cc60048acf0d8229ec848804b077a16dc2d884110ab22b143ef8ac118fe11ac34d84b50fea112c4d88dbd25ad0ca62d88ac10ada16dc56287df06a24dec5648329077a0fac5548c7f0d361a64761432986a20cb20c9c04b21220ca419881f7110e3a240838105032639a2443c0e1110d0cc6025822d0662475c0e88887882237cc9df4329a122012ca3784111d12) (ReplayFast.packedGroup 6 0x180433286771212252c43e895f02720ef410489d507920f2c42e8847113223e42cd8241035a002c61286b508f5166e42e88ff0cca2e2c688800b0872166c612420993861c2409c880106c6535c2f485e7130a01c497282d5204904e64f885fb1fd9043e08689c3021e27c42b786651ff615bc2fd87150e2619944ef858110fa24ac5b98139104621942b7887d125626c42e28b730dca02bc08b81670fed043e33b89c3181a2abc38a87130cca27c44ef870b021e24c457b856d19ee21f443d846b126e26c4488820913aa341484d8e010fdd08262b68677100253fc6a28f6f158600ac3538b99034a01ec356877904460822087c677155e04340c78c0d0e16043c1de8bb50bfe2a041d4836329ae04641bd85e90bce26146d3812d00e24b949cc8dcd23b117fe07d80e525320592087c677181a2abc086818f13861c5438989f10e16043c47189b10bfe1f264ea89df0fe2306434387570ed22df441b8c2127a11a1e6a18a230fe117fe40083a90bfe25c408c838e8bff311c5cc8dcd100e11d6096837a821f1c54389870d0e162ed4087438f8d9e27da1b1c80127a50ce607d81b782ca1de488d410f8cee2b0c4b888bd1b7a16244f889df1ede28cc2c380cb0d9e208c41f89f710b622ac7ae89bb021e0b0408c89d514e2344c68680d8823320041d481df21561fac3bb8f7c821f199411d81c503d2214a086c6771386303455787150e2619944f889df0e160b9408685f515ee17ec3038605036e11d408788b106c60ce442e823d10fa19942b98571071e0174411890510ca344408c8c3f12c90e3e2b885730cca0e3c7c58369038a23440068961120a344219cc8b110720ce47c581c5140d0d8e45886650ed221f478d857306c5043e4e189df119e257c08783690bfe0e3c700410f86c2270c4ef823d047e21745038839026a032c1c78a5b0216043c2ed85df009e179c217807109ce51fc293921f1842398a23ac3d318e226ea0dbcaf713e2181430389c30cca1c2400481b7100211d44d8900d07a626ec62e80548bff0dc437c810b097a177a23ac9c30cca00240db8709116221f478d857306c60a1435b89f705ae40921b1c9df10ba013c41c81c51f1506de4ea8b8507860e144d889af10fa3c6c466857306d208f411f804e821b270c33b8aaf181a0b9408685fe82cb188c3108014821b043438a87130cca277c1b181b70ece1da423a89310ada21f493288cf17aa23aca7f88a91072256c42e816506e111d63ab870b18e211d228ccc4712e111d66088c6703be27dc6238686836f0d8c08687150e2619944ef847518e214645f785730ae206dc3fb81c5136226bc45888cd12ba3e2c1b8805d1046241443287c91a212fbe33291168a3319944ef8bee88eb19944ef89310ada47ac43e9265222e257c5ea8b8b29fe14644ad4363821a1c54389866513be08fc63783bd07860d8c4ea8c711bda24c44fb856d23d6072493287bb17aa22dca7f830b12b611d45e64c71878627541de8ed498df08fc37387150e2619940db4c6793aa26b4632cf5d13ed2f767ae8f4b163b27dc343c6cf12e10ce60658dbd116216143438f8a836f277c88b87f713fe26c441b8dbd11623e2c3438a32821b1a5438a87130cca277c38589bb07a606dc58e823d0dce445c3fb85730ada281c4ff89b1135e215c4448837116222f4466838f1e2e37ac19c810d03e203641914b1d836e26ec1e9866513be2c0458e87f70eae1d9c3b481df13ee2bec0e48bdd071e2ef47c54bdd907220dc42e89ff10fa1eec46788c31e420dc258ec9b1135e3c6c46680ad102a0da41c78836960326ec1e9836113aa2c0451441b793760f4c1b0866513be001c11f81c5123e15bc58e81b703be27545148385262a26c20efc801218506de4dd89f715f6077c0db8e74963b1d5c6e687f702b626c44d788b1119a3e2c5ee83708bff270c1728709001217fc4dd86650baa26c445883d3222e26dc38a871313be2c744ff88370d063e2a58ec665047e07140f588508bff270c33287150e260b940048709163a499488b8bd511d617fc62e8c628bff27c44ef89310bfe53fc4ad4b1d93be1c5438985710ada24c458e8bcd13fe20dc35b89f718ba1fdc4d88dbd116240447c54b1d8cca071458e8c638d6e27da58ec23f18ba1fdc4d8885303ba2c7262ec3bd22e52fbe2b7887d222e24ac1ea83d717de171262bc0d101ca245c4984c3f91aa0dc2614c53b2231021e4dd8a71010d2df60c6818b16f930865388a13189627da1c3c36906e20e1c610436d87060db2610c11310b9307e4838c1f0992171260fc90712122dcc1788a2a982f49a47ea8a8a981b270c4cd870d0d3118c64e1870f1335172e57981a712e513c6278818b0c6221742e288ff1c8d0bbe4838fa912fe0bbc26185ca980f15bc5fc890721e92ffe9c48014965b034c40c4a398ce619c45e789071a7a35141848b73015e292a4eecf1315f527468968014899f15bc26745b986ae10b40a98102813302642dc45d985ca5272053c205014d120612b801488af02245388e7d08ae02245388e7d0bb22b244e889dd066a16245ff8abf009653f42db856309763cdc29b8481147237d42258c970ac616dc02584bb0c12300c03884611659300e0ce85e50cb12ffe2ec86bf1591277623589dd29fa30845604457964e2b021c6c7b507190b163048456857f)))) (q (q (q (ReplayFast.packedGroup 6 0x44c08886e7047a20dc3fb860d1085070e08585da82733d042ed411d90160922012caf712e21ef449840238b8a36c431a400b801604e4012800b1386047401189f707e6063c2508c99094e15bc0db81c3100e113c0968623098b177c2ed84fd1281113e00a84691cce113a0dbcbf5036e3312253c69913ee128464c870b13e2129c2fa85fb198a46040e187190e2e201c2628dbd13461f5c1c1837b06f2033c0968991265913162bf8581089628644638971034a11345e644a7894216ec488893313e228644b8857f094e18ca250c78913e2277c4988af70ada13142dd891112663514429882d0c663db43f78299186612843718cf68b772f2c43d86e30fdd0fce02a80238016008c09cc631230103b60cd85ba8047002c34c8025027204744f889c313be008c076893115ee46048e389bb0ada1e6c416887d0dc634b2076c3bd148a32644b5801513760f4c0c780ed03f204ae09787f9092205e40be85a681db1ab4248808d03a204ba046c3570119008e522918110a63264095801513760fcc0ff80ed0045214e4f889df12622bdc61a412b93e20b5c38589df1932005442987570dc604ac3d68c4712fa1aa443e856503f215bc2818bf702ca176a429cbc307060e440c7885187c6349209cc02500161a644ea8139189626ec35481dd013e45fa09cc9d50d2a1d5c6e68777027226ec5408a710fe226c44db88b1105e084c8c0413993aa27c40ff8b3708d604e40c78aa523ad04e61e18c7f1eba24c2012c11d00161a644f889c313be1c2c004802510a204e44ea87c112e6204431887190e2e214c14282cd0f6606a429e8383196e1f5c30289a716fa3632429c00913861c2441a86990f8225cc4498811204a0b4c12d885307062f0c1de91731501224e5398bc305da2a02429ca73197a2f0a0d4d0250f560abc728413980161a643e0800b023a009409c89c30e1220d442883f5042200244f88973035226ec1ef834b065a3abc48a80ed01d605943fc801509ba049c24681fb1dee11220d4c66b13be214c4d7900d1abe38bc1ec8825108621744828bfb1c660e8c06589a3134a22c478d887d12c20c2c50381a91a21214e38b87190e1e277c5fc897f1c662fec52c883913fe249c429900d1abe38bc1ec885c90a707ac4ef89b1136a253449c8c250dbe1294319863b0c0e2d8a428c18f00161a6408e813913861c24335800913e21f044b98a271f060e444d285730ae232dc5e189610c0e1814425c3d5104a013c48294548273270c09c8708804b270c08e800b13ee00940e1d18114e61c6438b87d7142631644d189d703863c6c5e6402580aa063c4e18709023a0094646883592622bdc99b40259376002c08e878507b20f6c4fb870903ce0fd44e189f113be1b0c35e8afb23020094161c0cb0746275a012c7170e322fec52c883f108620d445586051abe00941618bb31362259c449821e8f0b27dc38489bb03ce002457d8d1a8d0f0a443c2433989d20ce478745f9946e40321aac3550b410476005811d2301113e0678380867308cc8c68378823b0ce44ea87b913e2270c4ef87190e2e0e641b082e705d2339c4d1899d134e36f45e5893929fe350c08e8f330796113a1eec9310f7224dc4998c7b17962eec67a83dc898b13cc27a89be86730ce41cc43dd8f7224c457b89770b210e66172818e86730ce41fa800b13e232341a683df15ee0f744b9832d18ae31ec49b89b1086e125219cc2e313750a9e2838692821f23a4804410d8f7217eca9087ee801719dc5578c0d021a063c005810f10020ea417189bb069a050e1ef837923124d642128e0d054d043e00587b9021a063c4e18677181a1c54389866513e2277c4ea810f05c60b9c17489bb023a26c44d789b71b7a31ec4a6895d105e160417c82f701962f342fc84010806208c41f88371446216c44f80d71736245c37c89310992131421c833916fa1c242de8c24823b27544ef900d0fe2350c60c87f30d0e1744384876916fa17ec41b8c150f92032c1cc811d028623822e8c7f10ed209066a18c1910b9063604881bb03ad043e4e189d50f7227c44ef82e705d20f341e5810f16fa210c41e883710ca53fc0658399179e36f44258935023a17ec84d410f8ece18143f789b1135e36f44ae94ff107e20dc44f8815048213145c5400b8cee2abc086818f13863034385810f0e1204e4005856d126206341de859b150245cc631459b90020ea41b194d706f617a42f38985025a174403892e527320b5400a80cf084a10a424680f30b4d0636005856d126204340c7818d137632340c689bb021e1c24631800b0ada24c408787090a23326c104c6b512e10636005810f00121c24086818f138619dc6068aaf0e2a1c4c4f8870b061e082430287f7136226bc45e895d031a0c6c35b89f7047629c20c6c9f10c0a15c42b980090e12063c4e189df03ce07ac4fb89ff103a20dc44d8ed71716144411d89d5031a311211dc80105ae4b3481242098ada24c42b885730cca04e438a89f113be082430387f7135e257411d81eb103a4cba11dc9f10c0e1fdc4d8894d117a0c8c61286b501a211ac5b48970841304e44ef8a1f17b615b42b887130cca309435a868308f623dc47d88ff140e2094265823b171621444b2400b821e1c2433b8aaf021a270c60687150cca1c2c43e89b1201a27c44e1818f0e1200245d986050c0e) (ReplayFast.packedGroup 6 0x17941ff407d900e109a023c07d0016044402381c30f8225cc318870b018217842f2918f07ff01c416a880b1cae1ecc403936e8183011c03e800b0222070c3e089730c6203041de83fe881704b430d85da87ff202c0d082ef07fe005430d84750cba15848c743ff8342202c1678c5328350bbe2ad86190cb907a623a801481831c2c005811100fa070c02387c112e618c414489bb05c613ac4e180c107061fc44d888bd063a034440581a104921e147d5812d0c3607a2144c80b15f60b5c72b88071e250306171880b0f8225cc38b87190e16030418381a105120bbc2b68af11262185c32d42ef85c63fc2144c671094103061b089df116622b44b08bcb16b21fdc18d831d0bea0344060887b0cd61c247d5812d033207a61f1818481831ed42b9857103f612f437c8ed7035a03020e1c07d008e0444005870b155e30342f1836280fb270c02381111376002c38589d5150229c4171807d155e1a645728c0d0bc61c3438987150ffe1fac1c1918d0ac2070c78a88ad16b221ec18e856d01a224c430b8af10b41070e171862f13be20dc41c886f114a07a44ff887d1212238c45d831b03860c720f4c2e3038a209c45688af16b221ec470831b230a15b40f489310582185c28a83fe80fb26ec53889c30cee45fc17189d513be1c6438b8a73209a027c4fc88b11e3623040658a4e808f01f4023917f1819011e17789d5022201f44b9856f138626ec005862f13be1e243e0869915ca2a0453887130e2a0b8c484887b117623844568cf31a263c5441c886f114a011c1c181c3a88e0a22023c7c10ffe0d8438587eb1bae0fc4023898527e21eaa023c9df1376275434c8a710ade0b8c48488bb10f622b445088ed008e27dc67981dd12224344561857e808f1c4c38a82e31e2a20dc42f856f039246140238c6903850fc613782c907e10a266b183ff05120b02177c11100fa25cc2b789bb00161c2c1d488030f821fac5728c0d1bae17ac16a81a105c64d5c2148ea3002a142c1de8b8d267e1d5c88b93750c1224c20f3c80307521fac6eb82d522721ecc72b879f0ca204c69ab801480fb15bc08883611376002c4e189df0e1601f43188719026227dc205880b0dce2fec42f8539033e06647d5870903ce0bbc4a58c250d8611ac4b885630f662f1c16a8cec8a73270c4dd811106c215bc31881310dce277c5fd885f0816002c38585391f56056c36c89070e2224c430485c70b8a045c37480ac8e233eac3e887bc8db3002c373840b1386277c31889bb022204c45fd870b09d614e47d5815b0fa224744d786d912e21c4449887bd9fc60f8c405938f0b5a158432d80e70bdd1c462b786090fee11c4387c3d910851b66205800b0c62270c08881310dce277c38585390d2a296449387110e1e127c36c453993ee202c38487bd231e4d5c361897105421e1c29c93d68f7b1584384880b13ee1ecc3d482cf216a005429c853728ce1e6e5e386eb8d8625c2373c1310ade26ec57d82e30bb30e8c0658e6289d718c4005880b1386277c385875700123eac3d587a902b60b542b08a2300e204d45fd440b826227dc4dd949913a9070e261905c826318c403e856f022226ec00589c3026224c40e180090dc6291464c801517220e544ea41c3826224c4318807d0222002c0e18a45193200541ca8a81077f29cc5e1439590160b5c0cc8c531d45070e318807d0ade04441b0800b13861c240e1811d90160b5c629918f0239070e38c89bb13be27545408bc30fe20e7c4d78bfb10be0bba098c6311386002c3048131038507661de8f12838718242b789bb05c6070c2e286e9222e0ef47898a808387241c14b41318ade270c4dd86e30dca1714430892a8223270c09889730e2e1c6429d818f1376277c1e981c3077e26c4088839516ae289460c8bfb0ed2183c42141c3826225cc25381c30a76063c4dd800b13861c2c20584eb1f5607643718cd883b3056c4ef87bb10fa23544d885d907a60dc41b4813b03b22fea275c40b031e26ec1e989c30a76494c384440b8016129c0e1856d1262185c20585df0bb61784223440b8ada24c430b880b0816067c2f285ad0cb5111e9ba841d888e13aa205d0bf210104c60e1800b094e202c29d818f1376270c38586830d322b941e986eb0bc61fac690838307621b9c2b689310c2e1efc0fd85db0816135c26990bf026210743bc814c8dcf1eec46a83691bd61b9c08591170bea176a375c3d30ade21f44d887bb11aa1c5438989df0bb20dc41b4813b0226076441b46838fa245fa2ecc87d13621b9c5ab44a7981a18c48bf44a18ce62f321dfc56f1e3621f433986eb0dd228ac4694111919e26c408841c394e226ec0c789d5077e270c0e18aaf12e619dc7b188e1135e09ae4b989d51376413480688b10425070e0c789d5070a29c44dd83bf0a76002c4e187d104d6178c3e0918115ca1c4c38a81c30942071411f8bbd104d070e0c783070bb222b42b688cb1262296c30b81c28943063c1c283bf13be032c5e688371e3615c442f88cf10263f0452d426b8fa2063c4ea83851376270c2b7826b0e1219ac57a88ad104e1a0c8c0426b894208442b7818f13aa0e1453889bb077e14ec4e189df0d2a129c75891c910fa3c7c4d788ad119e209c1b4826b10fe1c4c08844a78f822b92250c7c107e727dc2b7818f13aa0e144dd869915ca358a088c36b06d2)) (q (ReplayFast.packedGroup 6 0x1ffc2b191c5053e158c3ff8333065603cc8d8410f8d6e1ad44fb8971059a0d6a054c15702e62abc05483ab03a627dc509870b0016011c08780910376024c0e083b512e603e4008818e875702a4385800b008e055c0b9810f012206ec1da897313aa107c3ab809301f20efa087cdcd1896446c00a855b2a3e1eb2054c173155e055c023870b0d26043c63a80a900de0eaa087c173155e1c2c4b9815714e61a4c02389d50126355425586a90d4e30841028b31021e1eb40c782b307863d8c4708400895705cc1da8973008e055c4ea875709561a9497e818f07d60dec0bcc179066512ae0b981570eae1c2c5578693012635544b9804713aa34e408783bfa5fa063a087c091012605cc1da812f008e38fc1f5812b03f6043c49843b582e62abc0978157008e002c38583bf0d260ed472f80a9012602441f58539095634e409587f91262043c09644ab88862cc43528463066612ac2d7453998961a9ca468b310f5902a66e686a7223602a45d343bf808e09f41df8dcd083f312c72286a8877f011c0ab817304fa02440dd8093076a0eec55293428757373462586a7223602a4924848f234905ce005804702e615bc2b68931071f185c7ec4173825e1c2c00587ff0fd6011c34a815702e60eac13e8279031e1f0434c8ae5048e27dc05183510451091e85e89d482e71c2c00587ff1fba011c3e881730ac625c4123838f06a237bc3e58c4a848f158c4b887d1048e0cbc1a88971071f27dc3679180848f1a5420f80a282eb1b3c34c41738e16002c3ff87b30e16002c3ff812f1fba011c12382cd002a05cc0c1818119f505ce32e817302ea33ea123c70b0016055c3ff9278825f055c023800b0e1604bc2ad82470ffe375c1df877703862e643d7869912e20b4c1c743bf8016011c09782470e12270c2f1815713aa375c2f58009077e182449885390a1725c43e884c38d6a46021dfc66b0ade09743e8850f13be142c16c818f231a460417482e7077e1fdc1de83cb079a0dec0278687021613245c5896316e50efe2b7825d13be26bc48385c517ce130a16cc56f07861fdc4d789070612307a15ac379031d091e005812f0ab6055c023870b155e091c0e1c09501261ddc05486a718961eb424781c305b1091e00589c3008e055c097870900120efc3258653056a25c44b987170e32143c04a89d513be050463d824713ca1e9c498424793be270c0ab89d5025e143c4b987190e2e1c240a08dbd0012002c317897313aa277c5398ad517860f2c1e6824710990ad64e187090cd600244b987170e32055c005812f0ab6143c4ea80470c5e277c57081411b7a17e45398ad517860ef41e68e9916e2143c04a89d513be1c2c4fb82b5291a213442187ad0ada2fec29b80cb219a12ca2fcc50f0ade21f44b989d525fa29cc67382e905ce2b545e189a50c1e0f2c4b08687009e132437c43bf92e6156c04a870b15c2005c4988e57077e29cc23343bf8a2a1514a4683bd077d14e6072827a856311644d74207819640e20a0c9a3136217e2097c00b028218fc32085f502ae27544e189df0e1604bc30b8d3b0c3e15bc1038dd704ba0b243d787571b9a1c24335850b0f821a6438982b0840f1c2c8e28157008e270c4b98c750e1200246fe8ae1135e082c15487a8825f270c005804702ae27540a085f5040e24c42b6863f0c82277c385810f1bae1f0412e869915ca1c4c285812f031e0f0c60f89af0fee1d5c3d4410f9386055c4ea8047021e25ca103c5e3040e1452158c12f031e0f0c60f911484ef01bc03585ee828309dc0a087c112e624c40ab89d5008e002c4e1810f0a2a339c023815713aa270c4b9810f040e1844309856d134626746de82b1031e2b8437191c88563277c5528edb025a00541428247908637545fd420792e644140c78aa51db604b400a8247059203e41c18ad50eae002410382b0821f15b44ef8609220a063c552810f07060e7c5fd842f135e241c82985c6885f0a64599410f8c12119c3eb810f1339050613b89310ada055c4ea800b13862abc34c8ae50bc6375c304850b073204be4e187150e26055c4ea804713be2a941d58edb06f2042c125824705d20b9c5b98015125604bc0bc8dbd116210bc1968bcd066a0504533450b90fa24ac2e385c502161b9488b83bd07863b6c0c744d59bae1ffc34c84d5002a373416487aa89ab0cf44b888170c921b3c2a289f687ff193c3d64277808e3f6400541c3998e09dc34941578386002c405804702ae0ffc26a865d0ab636647f044eb8242061226ac1a100150ffe0ab800b1016011c38583ff09d63eac6cc81991fc10ffe0ab800b008e1c2c1ff89710e12142c26a45158bc21794038450b8ab619446cc935309411356384880b0f660b5c25043ff83864f5c00541578386002c38583ff0ab61354385800b07fe055c27587090ab6202c72b87a905ae0b5429b89f700e2141c3cd44eb8016156c405870b0eee1ea226ac80b1d0619721ffc1c3008e002c1ff818f231e0ea4557811113ee202c45a81a119561bac38443ff808e36640e1800b10160d841ff81a1069a376c8f682d5002a0ee40708e4303090ffe4058bd70ac217ac5d641c3808e1c2c005880b0642070c38483ff002a0b3c3d985630c8e25c48f784a18d8627da190c55b06410ffe384880b216a430c15086eb13ed070e6668faa8223202c26a40c18bc2) (ReplayFast.packedGroup 6 0x6e45a789bb0d962d321dfc98b179617ec022434789b607ea117c80b17ae0ec41d48c2d249e158493191c52a121efa107c38314c215f4a578aa6820f041c9db865a83730efc4dd820f068e2a7c50c92eb16ca08bc1c181b9250a2a6c24f8a7107ea19dc3e08aa704d232dc6b88b471baa1d843af8d7c868f26ec0dc86b9250905c6071819528de05c43118184849b05940fd422f94e208bc0cd819515f6012c19a83bf2a0a036c038824d068d08be4dd81b9250a08bc2224489a0aa397209fc8e7027d0d1e4dd81b9091108be11781b91376083c54d8afb009629c419a8a1916ca0efca8280db0b6a01c49c487c1068e20340218426877f26ec0dc9384845f06e45bf89bb14e22bec0dc928500960cd49bf83bf088a26ec5388afb03724a141078a9b00960cd450c85b516ca0d1c9ee80cd01da08bc068912d0a7e005457e91bb094f138438043bf93762bec0dc928500960cd438586b9153e16d44dd820f153629c457d81b9009628645b292eb26720d1c9ee80cd01da08bc06891f10b22056448e85e917f22c2a0dcc20f15f6012c538833505ae307411881b9077e129c3a6868f033612ac11b82e129521e847bd82228957083c57d83bf066a29c4253873d0e162c2c4d18c7b0e9a066c5538153074e39347078a910b62034450a8b6525d61642253d5050886307402582d7046206e454d90c30f5a200429e85590abe2a9c11180712952066c2118153074e393454885b125d63bca1dfca7115f6110c19a804b05ae2d341df8da28887307416b82ad25561ddc11143bf809637d42ac8223153e1acc4dd43b585ae02542ac8f6925550c360ca8dcc849b4e745ff422f841e2a6c57d83351c9a383c2d880d116ca4bac805830d123a2a9c5e78bf90af5083e117855715f6012c53885b7195a0cd4107824d01c64e5c00a424d841e0ed457d8a71066a16dc02581a1021232b412686ad1e9e087411681d1017d093657d804b0b6e0cd453881a121a626ec1da9285045a2dfc35c81d1153e1214126420f95f629c419a83b5045e155c02585b7195a06841df801501c6129c2218955041d129e57d804b14e216dc656822f0aae0cd40d083b5077e005425381f9096e093422e8b7e894f26ec1da8489a50a111635c8a9e877f012c222422f876a2bec0258a710b6e32b40d08335045e0efc222c09103fa07d48698a9f289a4ab4241821c877f012c2db8cad03420efc0c08d3b21a50efe2db804b034204241df889502aa110c473820e888716dc0d0804b143207e4242824d21a508be2db804b03420424656822f153e28646a484bb21a6107c2d781550a0e17bc28a422f8b6e012c0d08109045e0b449568ca1097208b425d807103a2110c066441f9006375c33043bf8b6e394a1dacafb14e227749eb94fd19763072186c30d13762bec5388335076a14f41a3863305ae24dc63d8eef09462d3c60e85590abe36041118bd7037252a465243b5861a112c4dd8afb14e20cd41cf92850da22d3c02584b508d63bbc63c8c7b018e24dc31a86b9030e2dfc54f8e0f09124e742da93dd13a10e7e40082d721561d0c6168bd705c10c3657d8a71066a351464b8911179e11ac63b8935115218d431980d1030e14f42528b4f0096383c25a830d10020b5c6a790aa861b26ec57d804b14e20cd49428b7f0d720c342da8a9e8717049c07b4347a50a0d1c3688b4e868f4a1435c86c5169a0d1c81143779d3a35021a3c62f0a7a2bec0258089066a16d41a3830d01fd0d1e2c4862f01a20cec97588a918f624dc319430d8096117407680da81ff012c2da939d0c5e3cb429e95050ada39c407680710a06154400a830d032a2f3c07f89351c2643cc07b430d802a065407f80c70b010bc635e86b913ed0a761a280dc842b270c4cd897315ee387a105c80706f5011e02384a683c311dc40a41bf8c120b620a0d18d06f504be75e903a821f178c0fd40a9a072178a023c0a90e16002c0238157021e04bc7ec87c112e61c244e185f51a76185c0048dfd135e15bc57083e904160a741548352825f24c402381570152043c3e08973025e17d44e186770e1227544ef8dfd136226bc63d8bf919d60d1c52c8141124e1e2436f414192621c246fe89b113aa26bc5fc8347116215b45d987170e320c3c4ef814108ee29cc50982e7179a0ba4532830c828337f44d78bf9068e2fec42a89b118f615b45d98597042a02d41e680d6825f02a44e1800b008e055c097810f0f82275400481bf13ee1c24375897313ee0bc449887170e321c244ef856303c211ac23c8bc70282085e225913483c3277c38489730e321c5c4988377184a078410b821486ef253c4a689b3005e050210bc3cd079615b44b987190cd6277c10b8bfb1ee2210a10bc3cd12e60e7c1a3846715aa2694308896103f61a1c9d54215a01a26c44db894d105e309410a821720850bc649887090cd6277c1c583c3170a26c44d789b7129a2fe44178a99068e0bcc1788bfb102a11dc6128215042e10020dfc97313aa0efc4988a7308ce176c09681fb037e06ec26e8aa5187906fe0fb81d1037e0ddc95743ab89ae1114a1980708377033c2ed410f81521c24097800b0e162abc34c87ff021e0c842ad87ff0cae16dc104410f81521c2c0058aaf0ffe043c3c382a1015205ce34c82090e11043e054800b155e1a64384870b0ffe043a079c7ff06b6))) (q (q (ReplayFast.packedGroup 6 0x13ac21183bd064513ae19a8a710e161f044b980bb03420294112801515f60b2c23a89af133613ac0c783d3064513ae3e0870b12e60e0c3ea89a7133a268c2be833514e202ec0d080a5044a005457d82cb08ea26bc142899b05c60e9c8c78f730a0a13fc57e8fb51a820c4c1ed85f50cb216b45788931177621f478d820f0ce6064c027810b0192212223acbf91ec61f540c7838307c2108a191c7f10eae1d748578708844b02ec53881a10f8225cc4cd82e3014a1c2c57d821102b613ac23a83830faa268c4ce88bd1796089439a8f73231e05240c783d318a21fcc7f28ef9183217d44238185111603445ce8322844b1f04385897308ea0e0c3ea899d17960a042be8a710342266c57e87511a82141427f85f5044911d65388afb017602944cd87c112e613ac0d0870b066a51a42938f7300e22bf465c850519063bec6a0818f0bea11d432c90870b5a24c2293ca71066a02ec0d08afb014a266c3e0897309d6024438585270b5a34ec25c856704c514e623a818e8a4f320c498852707a62e040c745278fe6411c2fa85e50a1304842ed44eb82b60b8c38583bd100e060c0c78f630722354c8f08c51135e380c4d18fb50fe230647f28ef91162270c3ab883d10ba1c247b988651132156409a8a0312620c2c3048f0a8973038c231c5b11cb911160ca8d2501c60a04a3e81848883012c6d5410385a20a04a0140a5820602ec57d8a71066a02940dc844112e21f0422240958096025450c84870b621c249558e4d097239cc1598e130a7a149c3ca8193078a25d2222c04b2a0a18bc3858973101a1f4c4ce8bcb088a1d4410a85050a122d02222cf73033611143f98a25077a063c1d38426888b18bc2fa8af70bf616c42708e4d02aa07ea220c0bb0372040c4cd80a50e1629c42208f730e6625cc22285f50bf613842ef814b03f511162a581350a1e0fd46ba87610fa626744d38bcb127238bc49786368883029408181b9133618bc57e8c370f8225cc40686bb0e12387c38580a529c229c419a85f509364e8c206c3bd02a207ea052c0bb067602921dbc4e103f5058e02585570b6e39347398e28814b27c405281031ee630dc3a3897314e202ec0d0870b15f60cd40b1806f05a205849d141639ee62bf43a38973020629c40d0899b00e232e42a984ff02c6089632c85ad133624c40fd820f8c12387a0b1c5f51c3d02964f88a7101760684081899b01261c2c57d833500da01ac10787c10ea225cc1db8931044a434c2db897102c61c243bd80a50626135c304903b180e24720b1c91b286e179430c84e102c50896025822512e2110435d8708876f27c43e0897301760b8c28785ad07621c243ae93a307b20f6c26b856f0fa6268c8768dbd0cde19b47b7804e8763124c8a8420f95f629c41078803049b0ec4170420f80da01ac081899b0e161d444b9833514e202ec03681a102c2025457d824d041e0296052877b126210342db83b6881b1dec4988a710342024c57d833521a6012c1dbcce3135e411c2bd424d812a1874107877b0ab1083e9558b1482071c2c57d8a71066a0b5c39e874d0e7e1cac08181b917ca27c20dcc33b0175040e57d8a7105ae02ec19d833512e6066c0b08103193200249d141638326049c0c74161877a0f4c211918f031d040e3178af71262380c17f8f5681772bec29c8aa314e20b5c0dc89cb0aa22a9c0b1862f0176040c3ab87ad0a7a240c1078a9f02c23de42b2809102b640142818afd0d4e20ac23589a3134e31ec49c83b706ce09320b0c0bb15f614e45518a7105ae040c3ab840c820702ec0dc8b4f1376058c2a88aa715f6111429c8aa314e20b5c19a816102060ef43f889af1ec61afc5488a9f100e0f8c6e6840d908a1eb20b0c9bb14e206540c381b9169e14e45518afb081a3de40b0440d8176058c3178afb0a722a8c53882d7041e2a7c3bb8c990f5a2d94975853d1885083e0dc8b4f0d7e26ea081c62f13762a9c16b84231dfa4bac0818c9902c1040e31789bb0bea4bac2fd810302c31afc54f4103948a005407181850b4e04b40908491227e01c42318f968177058c4dd8551154e2bec2228539154606e45a78a710e161d340cd8161133a2f2c35f8a9f041e2d9464c8a45002a038c05d87f129c20ef40b284ea817714e455184451376154455381b9169e058c53886bf153e2bec1078b6519321cac57e874d033604d438582d7066a040c21183bd100e02ea107ca71088a14e4551855102c605844ce8bcb0e9a066c57d82d7066a34b462481031b2505863858b0a81771da43b38dc3152205841c88fcb18a247844ce8e030dde05a443d885d01763efa081c33514e22bec0dc8539154611142a881630c5e1d3439f8757041e1cac57e8763153e1da43b3819b026a1c2c55383f5070610340a98149074e1f5454889a3133a269c63d8bcb127238b4497884710b2164464c86a7215e037c00a81030b3206122c8c1b9169e058c3178b6525d618e42528fb2841f0b5c0a782e11b9e0e9c9314163937615445538afb088a14e45518a7105ae0cd454d8bc90342202c0b18111077a463c1078dc315223d8c4d787f30fe217d43ab865b218616b4385872b267205846288afd13461bbc43e457b80ea266428a81fa8ab316b44be86a903f24ffa2a8c7c1088914e60dc8b4f0da226ea26bc5150977138425bc61903f512ae2d694ba888b) (ReplayFast.packedGroup 6 0xea4025833501fe08b64d0870713fa08b207fc1b915f601fc538807d089a1fac1d4818f15fa06e457d807f143224c42b68af713e2266c05d8a71066a14fc48f80d101fe2b92226c803084a493ca93855d17ad0eae127927d100e174c9b3433b8bf615bc6ae8937126a24cc6de8907179615fc2e28d410fde0624229844d0a3a3a0203fc07f0372266c3e889710d8e4602090c17d024205ec0fd9469067507e61d48505202e1dec0f4c80703d104de270880680ff06e44cd807d15f604dc03f8757186e1d740fc8708862716b419141f9959e05863808a050d260744256855300e901fe09b81b912e2266c0b08283037202ec4b98cd9031e266c03e8afb14e20cd418986bb0f221c2403f8d750aae07445cf81f9215901fe33b807e8627151c2a081b9017625cc66c818f14e218bc03e8afb066a13ac57e80471b16387c9d189a3134a0c4c1ec83db18f62584412884d120a1294236859309961ed43794161837202ec4b98cd9031e29c409b81a112e2266c03e8afb066a1aec56786c70e1201fc57e80471b16387c9d189a50bea0ef44bc87950566108c0b083a70af6155c2f081fb075606ea2bdc1d103f208a203fc70912e633640c782e313be1b8427590170ace155c3f78ad51aea26c44d783a107461c84483882300ba219403f456783a207e4a16407f920a1c242ab8553126215d42e285c710fa10fc266887700fe159600381168aa716b469d85528aaf17d430489310b5a154e25593fe8aa30b441d2824f290513ae0d081a3100e13ac1d2946889d7068428a84d709b6463c0ac807089af4b1c00a84858c3607ea0d1c4e10be2135a09bca7100fa06e44b989f115f602ec2428931066a04dc27585fb034617d44cd89710a961aec3848cd9031e149c57e8c8f1b15149e80b85050ef6201c00a819501c6142609681848a0b405c670870109c2138c26d8807002a13fe8c78076834717ec3ab8c370fda1c0438184e109b608cc0d1818f0c5a201ca6d44eb933625c44f8854b12e6277c09e42bf8ec234da0c4d0f11c5e34dc3f7413d827a18dc622893512661d843af8bf917963e643e98e2f101d04f67978e32826f20344f8897305c608441fa818709d6015c1d18e33031204dc09e89a3134a26746de88b112f22f2c46588e9061637ac0c782bf15aa1fcc3ab8c37077a109c380918f097a172426d42bf8382266c5e590f112e2152c302808311560afc27f8795159e1d5c61b8693140a1c0227fc1c10e361a645c3858689d727c44b9899b13be0fd427586070c0a24bc3b083d927461c843918b6289d727c44cd83f5094e26d449c899b12e235744f844a7a1e238bc3f7875f125d12164cd89710c02357449a893317f22f2c3c58d2c88eb1dec25344639b1a2652222c33b0e0102fe0d085b7017d088e11180930769109640194030fd60b446eb441f925e35aa206c70118560cee26d8070864734ec9b14301825a546c316427f8886430a11fcbcb15be378442e413f834216dc7268e4f027e058c052409d8fde341c319407d95f629c419a807d169a027416b823f04fe1b2c5a7427f84fe29c457d809d049a25cc03e8b4d0e161f4c4d189471b7a15fc2c387b505c30c0434442818d6a1c2213fc33515f601f404e8a7105ae08fc561424d85ae30b4400824c847f012c6d1827f0461089606a80d3009d027603e809d159d087630485750dc225cc4cd87d31aea43b4800899d0eae1d843af8667097a2f2c4e28de109d232c205ec0bd103105a62ba88a90b02034495d41078cc61c2204ecafb009605a403e8a71066a08742db810300be0274531405f8342200c39d805f05c21f945ef82cb1a76041a081c1a102061d2a10ec07d02d2266c5f68a19044a087211bc5e902b1087603e8bed143224c44f880bb05c62d3410e8bcf121219e46a242258ada24c210ec91d135e3124189891682d301f49c2409d9432012c0d085b71c9e434ca378181013a15f4a3494a2813b196c32c809d0aba51a43aa41039006040c3a78505083d056609394d502b2033427180f680fb02ec19d807c817f012c7268e5d0b6a02fc242821c829f037c8a841498e9a066c1d38236814b16c402584630972042400a813f02a64dfa03ec0a501762bec538833505c601f416b873d0e9a1cfc39589730336058457e89df0e160524403818f1ec60e446a991e118a226bc70189a302d208fc11e87f1183221743778a0710f905260cd82d70e16108c2158f1307060e9c3cb87d51c06063c4ce85f515ee31445e5844504661fc400a9029001101f605d82e3014a1c2c57d8a71066a266c3e08973044a27c4406807d032a066c00a8f7305962bf461b94e1029226745e58e2f1a820a042fa814f02a213fc0fd414992e61f5452b8383100e109203ec7c1044a20344b980a50e1629c419a8149135e2fe47b187d5031e0e0c03e41498f82089440689f112e6266c05d82e3014a1c2c57d8a71066a38bc0a482cb002a0a040a8842706460f4c0c783a7231e3dcc27f8afd186e3504a7085f508190c8e4f88fb50fe6270c2fa85fb0a123dca140c70b077a201c7da87f30fe230640c789c30bf61d8441e885d0722354c8f08c511ee6219444c89a3140604d44588f9a829327c4216842b0afa0a041de88070fe60ee42fa85fb0292176a112c7c112e6266c052870b15f629c419a81a1044a00541658475135e)) (q (ReplayFast.packedGroup 6 0x1eb2090c0a113e225cc3ab951b0ee633640ca80e3031e201c21183830242061409685fb15a904862fa8ad480db02844b982d71206048403685550256063c66c87571bcd04ae16b88071bce546c3ce93248243240ca6c879d0e01025616b80951e02401476085b280ff01bc02181b900fa2bec538833502ae01fc04a89f1024204644b9813b02561d5c6e6877929c2038c1f181650a1104ae5388afb008601fc090863d100e3de40488d97025504ee0ca8c0882430cd45388afb00fa010c03f80950372055c03780bb031e04ec861830d024104ee1e989f105ae20044b98cd907224784a0e8e030eae042c2fa87ad19161a9c0c985031d81048605d81b9031e0f4c19a8a7115f601f4021807f012a27c457e806f05ae0b8c86187b329b21f6c21687571b9a240c89f8503030605ec3e88193230217ec2b78bee812b0b5c789914117ca37343e5861f210101fe0dc806f0176002403f818f19b20252052c22f1e2502560dc8709098625c203fc1b90e1201bc4b884c303720024384804314e2055c57e806f12e201f405d83f500fe0a244f8407f990653843358e2f1abe1fc418883d910ba210c47f886d0fa626944b086f317f2357c49a894b184a1294237863b139a0164265406f95f629c402182d7037201f405d83350446110c60e90c300c64aac6c087ad287e07d4a548801076a157c4b9806f22ea1c0c0048cd9056901bea82807103360292031c1950971010e0dc807f008601bc0318ae5008e25cc05d82e3039e43b2037c1b900c630dc0238afd008625cc4cd8afb00fe02ec53883351c3e5414025806f12622bdc10781a10b6e328405f8e4d21a601c4384946f02a650dc29c406f893e0b8c4ef8a190b621c2404089f103423934037815505c102063358d8b0c0e18144d193a321da287c4a683d90c2a3092037c0950149018e03181b9008625cc4cd807f13be02ec57d821114e20cd40378b4d14c61c6c50c87d312622bdc4ce86090c22184c0d085b71c9e2f2c72680d121e2031c42e8847111630543e989a3117a22c46de899d05c615b4876858513de545c33f8841225e0c2c09d811a80df018c021807f037201f405d8afb14e20cd40378a19017e2bda037d5050cee25cc4cd804b093e277c19a87090eba33640c7806f0fe20ef404089f1101a2bdc2fd85b101fe066c06d80711302136c98540ff884e0e9c1704081aa0a012c0d085b7194213ac03894ef02c60294498406f85c626c44d7894d17f23e647198fa30fae20dc41d82ff11ea23c4037843b0f6a27fc0f586a280c71b840dc804312e6266c03f849f01760b8c4ef80630b12286453187090cee1d743f789b1135e25345fc8f631f3238cc7d188371076225c47a88f115aa0bfc17e806f0f6a15c44ff81eb10d21a8c122808108f501be6de887d28ea1612031c07f00c616dc57d804b066a29c40d090d30372010c4b9899b00fa02ec037871b0d3202fc38492b90eba33643f7818f135e301c275406f80c606e4498804312e6266c03f80bb05c601f457d8a71066a1f4c6ba899d0eae1d745e58709144a02fc0c78b4d043a1412031c1b913e224c40218973133602ec53883f50ada08ac2c094ff05fe35c43eb8c41094d010e57d807f009606e44cd80bb00fa29c419a844d00de2f5c07f8b4d00861fac0bf806302e224c42b681690242105c296815900e251a4127950f100d048622689f100960e4c0fc8195031e04841e980f718fe11ac8f14169866a1ac41628709000a0e4c4d881951b7a05a20b8ca1914c5018e4f8804b0bea17ec57b81fb0bb616c40b884e11c260d5400a8d771c32018a0bfca7100fa03fc57d807f089a06e44cd81cf06ee05fc57b41cf8ada24c40bfca190821010e07f8b4d14e201bc0dc8afb00fa01fc226899b01760b8c19a822d00fe03fc0218a1902fd010e5388afb00de17a403882d101fe2f5c03e807f089a012c0dc899b066a24c457b856d06ee073c021852d08821086a8783aa8087012c9ce84750ad200540218d24845b27c42fd856f0bba366c0cd81550e12383c50c80d112620b1480540ff83721a0a037c7c1037201fc57d8453143224c42b68a7100fa113457b80ff00de012c4cd80bb066a2d346d1842106ee08b4162816916de00121bbc0bb03720b8c57e8ae506ed08b603781f909b608b220bca7103722bec19a841708421104a6b856d0a591106a1f943085c316c4025848882ff06e453140ff837229c457d807d00fe11344f8804b01760cd407f85030a0e0b8450c939d096a4e244988af708d6005463c8195018e383c0bf84270752063c1e98c7e85c303fc2f3856f03721c245388afb00fa01fc22689f10fa2266c05d82e30bf6366c8c040ff94e201f43f583a900de01b457d807f0372266c07f844b01b613ec5f68b4d0372063c57d807d009602ec1718335143224c42b6822d008e2b94932887b17aa250c170858281ff03fc0dc8a7100fa2bec03f844d0096143425e8441143212d44988af708d615b4777891d120e11b42e284da88db1f4405d81b905c62bf48f59180888301f407f850d097a06e453887eb0752063c57d807f089a266c05d82e30e1211b457e80470cd61d644af8441153111b625e89f10fa2136c8c0856f0cc6499447685fb0b89114e0dc845281ff14040dc806f01fe114e4cd87c117d903fe5388afb00fa01fc2268f2d0fd6) (ReplayFast.packedGroup 6 0x2be424585a916a24cc430f8d3b2976168c5c492f101d60aa44fa838086ef0b6420883771386266c34c8ae512621b244fb83c113620ed21e0c56d10fa0b8c06289ba876b27dc4cd8fb5018a2a021bbc37715de1b14574437786ea1b1411687c713162f2c0df80c515f10dd65908b13157619947bf80c515450d5633386690ade244446f88ad0b060c541328bcc8687178c1aa83430c3618648b5830d002a0eb4093941e848715b4121436b856a45f21a1c77d0ef60d0c30d801486ab178c1a1916b06150d0e3be877b0657005409685da862b15bc73c4079862a0cfc03c43159a0a2a5a03cc0790623184c06a821a861b1cec222430b8bc6043c26d84e3231a01c40dd812729a90bf62fb8e3105c31fd43b742dd8c2e043a16cc7c1159d06fe5638b11162606fc54e42d18eae11ac35542b585ce0dd2089c11307810abe3338c60854b24c44dd82e319ed09be4838e8704de1712144c4390b8909f6a1d8ac084e7049c1bd427196061b2c56b426f89922062115c22b1589098e5628c811535092e26d830101ed09163e3898b17964a2c3048ac1155a2baca458b8480ff18245608aad1e460e141e191c90b8601fa062c351018908be1f58184845b0d0c22b401b80e24634125801b06f2185c16e84e703f508ae1e18ab0843b0f0c55c41f9a08e2bba0f2d0970fde17ec57341d783ca4a34583401b84962d2c0eb801a83d32c0c0f3c6cd150507962fd928a839f137425b41bf87923ed20dccbf3208e2b9a0cac2a51c6d05fe56686c5158d05ee4868a9c82eb277c42381e511f21a8c361847a82e315bc370804713be21e443e896112561ff437a4169937630a40c7415380de1ffc09d85d5026717d49e740bb87861fdc16c89af04722574a3c406f8dc21f0457281530266063c05d87090bc615bc6eb87450ffe011c4ef81690ac6156c0378ac313ee135416989310f5618243ab8a17122215fa0b4c6e10f822b940a98133031e02ec3848dd70e8a09742f187ff0f661ea416a87570eee275426a89df037e24c2037c56300dd054e3e0813301761c242f18dd70ade14ec3708ae510f622b443e895f031e011c4ef80051e2e054c3ab8dcd02b61e920a9c7450ffe1eac89c82d307e504ce05d85e30ade375c3a285ed0bd61ffc370918d0f822b940a9800513760b8c43e89091256257c45d81330eae1eac0f383f082671b8402386f30dea131c264823303ae0dfc1bc810b0266006c1de85c701560c6c30781ad051e013a0a9cdd70e8a1ffc3e085eb231a1c240a9806f13ee028c1698e57154a4aba0a9c56317321ecc13780f88177142c6eb87450ffe158c2a280ba806b1c2401a850a827725c435a8698806b1c2401a80bb93ee1f0435b8698812b1b844cd8c371a623b0c4d8818f10fa1b2417189f7006626ea03fd41106d62ab203ec3df040a0d34195406f82ea25c2036ca0d0e05010e37b86f50ece132a012c4db0e0d007680b81e8800b06e400e802515ee27c457d8a7100860b5c03e80bb066a0014025822308863074955827f0f5a07d4400853d0abe25cc0368d67001101b63f78cd9136a063c49c918f0c72061c9bf400580fe06e400e802515ee24c402180bb12e201b43ab80050ee201bc384400580da1d5c03f81b9003a009457b800515f629c402182d700fa02ec57e8157012a1c246e687ef135e2fe44ae86f3097a0484400897319b21f540c7838310a104860ca82d70f6653643ed8503030605ec0c94095837201b43ab897100fe00740128af7126201bc05d406d837201fc00e804300fa02ec57d8a7100da0252037c4731aca31ec4a6806f0b2902560ab893105c6077c877897280db00940dc8a71008601f405d806d15f501fe0dc801d004a2bdc02180bb05c601f457d8a7100fe1ed41118443183a1c24a1f8bb30e06270a03fc07f008606e403e8afb14e22d345728a0d19161c0203fc07d004a29c433b87b50372007457b89f112622bec02182d701760b8c4ef83f5230208ac69e882d05fe35bc04e4025800a00740dc8931008602ec171807d15f629c419a81a108121d4c7898383045e25cc01285150bca09f4139856d00fe3514a5f8dbd13461f64023870716d6281450686930d3101fe225869315850096538804315f601f48a081b914e2010c19a8afb0ea606840028f13045e25cc012918f031e3d8c4d79263077a1d5c15787f7002a17d40bd85da80df0c5435140259016178489f82ef100d001657d8a71008606e403e8335000a25cc400827f004a06840528752804b06e400e8a710086001403780bb05c601fc012870880ff06e400e8af714e22bec03e8043000a25cc03789310aea02ec17181df02321d5c88c818e80df25cc050917f15c9001600e8a7100861e2405d81b907ea01bc0c78095024227c449886090aea277c03f8c7b0c0600144d789b517f2241c49d8ce3127238cc9c382710e4a3c72090c04300fa0a245384095837201bc0c78a7115f602ec1718043003a24c42ba82d707ea0cd443e807f1e262f94403407f936224c430489f11c5e1252037c1b9003a24c405d860915fd00760378afb14e2010c0dc807d066a01fc04a8709024200741048b4c803b16b4789880b0342025416b90c3165e2f94a8d87cb1a76098c2d285b9003a125a090c1b9066a29c457d807d008601bc03f82d701760484036412b89c61c02036c2d700da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d642298de90d3a0c6a24ac8ef000a0f243e384398e5a1ffc4c58997179620bc3f887571856375c21c448b81d605ec087c72d0ffe1dc40878d2888a72f2c5ac892d088f4064517417b8f8205ea17ec7570542206a0bdc17b11de05ec075807f06160bf40028d690f8e26344c58bcb1bd215bca2d93c482f70bf451a807f01d61f0416e817b000a1f1c6e180050d2a1e244c58bcb16b237a483090190eae28bc6238447158e2aa42b79108888f0cfc4c6898b17962d646f48757088e1edc99544478ade2424175923485bb1ffc2f1861705ba111c1d9c3b31a3d0bf607587c100fe0bf4229830a89132b1c237c6b31591114e4778d69000a1f1ca88898c86171ffc2f1861705ba4f3c50085ad04390bf607587c100fe006c00287c7131a05ec17e8acb158e15bc33293cc85fb0f2417e417b972605ea17ec00513162f2c5ac87f10eae0b8c995401b81d61ffc2f186170bb653dc09380cf003615842d6865680ff1f0403f800505fa1f1c18580eb131a22bc0028dc3176e28d44c58bcb119a30643f985f50272411c54b8aeb0ade235a09cc72d0ffe178c3f58139001d10b639687ff0bc6092ca0a430b81d601fc39687ff000a0bf43e3898b18ee2f2c18583bd2642464c6eb87eb231a092c21682a10eae1ce484b878c885b10b41e490da885b2a544f28a96861703ac03f872d05fa1ffc3f987f10bea1d5c615830b208e0a847128aea85fb03ac03f80050dc21e2434a810f146a1f1c03ccdc3000a262c4cb8bcb16b220bc6f48c1900f22b0417e8a9280f3370c002807905c20a3480c8401070a2a42087c7710e5a1ffc6158dd70fd63ee48c6407f8f8210b403f80050f8e114c2f1898b179603ac08785630ffe43842fa935488a700144c58bcb26aa182430689db152e2bac2b783c911ad110607585630ffe178c122930d21c2186400a82cd18aa1ec48c68e5081fb2e8c574407f81fa043c07580050ac61ffc3e3898b00fe2f2c2f18de914521d5c2fa86a70f5207ec3a18a2080ff26344c588cd179601fc51440fd821e03ac21680050ac61ffc1928cc1002a091407e8441236d03f6075810f0ac61ffc6608325002a0914216800501fa11063ab87c713162f2c3f883c90e7103f607587ff19821ea46cb87e71c6e03f2122c5e30815043e00287c713162f2c4c688cd115e043c216935508a61fc422093c5048a115e1c287e288a73894990410f821e10b2220c0eb000a10b43e38997105e262c5e587f10fe61d5c2fa8441208e2b4c3658ae888831ffc2f185db024e30b421cc7eb07064634200856110e510b65658ac7158249cc549410f821e0f240bd410f800a1f1c4c58b5917961fc43f987570bea1aa4353807503ba11ac0878957088103ae3e080ea87e7012c63e43c18a462a2a1aac7c705b308644c687f30e5e2e120f7c55d08c207ba154ca1304cf2c9c4fb421d8c2e167a0fccb27150d03ae16c837501d506c62028267080503ae0fc80eb03620cd40028a1d26f610420d8c0eb133607e410e89310ada1a6416c862f036228740628410836327540c78b85136e20bc4d888bd0786277c29d89bb1a3621f497381b10cc6199c06989ef10de0aa43648c6085530adc7e49035288d08760758931133607e43ab875d0ebe1d8438482a913623084498856d0d320d5445e853b137621f4973866904390aa64cd875d0e121d5c610899b0ec21d7c4ea8d05108621b40c783c30eba1d5c2b686990c5e0f0415488df0f1e101481a819087831c241aacc4b14390aa64dd853b031e2d64710887b25ce0876333822481d707e416c80eb02fe087494987f11362308c3e3841107e62be210ec411043a2e1492240eb83f20b643ab80eb158e2ba4a528b0f055226c461187c715f20cfc6258b7e85532c3c2b68b130ec21d7c5599293158e1d5c24f862f1a0a210c412886d11f62be43c78c4b153a0cfc17587c722fa26344c589971d1e2f3c63b882f0b2640c4a23840483e306c40f840eb81d61b1456640eb882207e407586c515dd03ae16c80eb043b26c46118af90d8a10b2075c0eb0d2a1d5c37082d91a0a2be436282a918962ae410e87c7154628bc4c582eb16b240620fcc41103f224c4229843913622f2c34c89d501d60b641a1845715f20f0406287b70cf22a041aa42af8ada27544ef8a811376344c84e86c92a16034c157445794e2284c22b4439887203aa236cf1517a640c2229c1f9126215b434c899b13aa277c07582d90eae1d743b087090686182422989b111623aa46108af914220f0462587b70cce19ec4dd8d5918d2318222bc0c513ed114e3849047150211166258af883f307e40bf44438ada1fc467a8f7f0b3907e6075844303f22ba411687c713162f2c21c41f98d8a07e20f7c4db0a1906be0d781ee888707e407582d9093e1d743af87610d8a2ba4587856d045a0d0c3e38609131a262c0d38907179624b44128289095d11066798a9683f303ac5779219045a1f1c4c58bcb03f210e684b8343082107e657787c7131631dc5e58f7508220d0c49681f8885b0aa43e344238c3200520fcc6e10d2a0d0c17083cb03f103ae16c80eb06eb16a48a9841081d703ac16c837513aa30dc5728931031e2e142b692a486eb104411683750d8a2b1c7928ab3178a2e121bac37515dd105e3f18b8487e70cfc1dac0c516fd0aa619a85d7170503ae16c83770822) (ReplayFast.packedGroup 6 0x270c075806f13aa006c3ff803f031e02a4384800901e602ec2fa860912624f3c28540bb938619ac02389df017503ce4e1800900de011c1c782e50e1219ac1e18931153215b4467895f222e495c37985f5021612f40c940a9802e00fc0c789c300361f44079856f01f246040548c6481f3005c2b7801b0fa224c4304918105ca27541e18665015247ac88b82d113ed03ce00b818f01d6270c037801b0ffe0ecc1c7801701d61f0434c8ae5003624c408a856d048e27da054c665048d00fe00b80eb00361f448c0803f0e12002405480f901e6082207cc56f0f822b943e89181138601bc02387ff12621ad44b8856301f21fac8c6829712ba014429986f281f324c430487c115ca1f448c087e701f224744d7903b0fee03441de833306f206f40ca40f9808e1ad44b8856f1386257402886b728f2112c4fb8233177e03e2054c7090fa246040e58208807f005c07589c300de006c3ff80fd007e044a028c945179e2424a038688807f1f9c3e89181138601bc3ff80fd13ee1b3c4b88563064a330400a8e3f25a100c66eb87e9049e0d7200bc7c101521224075801b002e02a401f86e10f12328c4c6898b132e22bc4668bcb105e00c4496805121d62ec442e8899001e0f0c032c2e5070a2d0c3f04051a5da2ad451787f1051a504a018c72d0ffe003c1e18d4d170a17d43ab8dc9006100fe3e08489045a10b43e08ca300a21cb43ff8439077a464c6eb87eb231a43042748ca313162f2c875892d1762217447f898d18ee241c37086b3164e00fc57440518f82328c4c58c77131a2f3c216856f0e5a1ffc5878b611d0e0c5421c8065077a1fac8c68051042207e45758351025d02a6075801b002e1ffc70e84f88063178c2ed87eb02160db200bc7c1002e12240548031002e07b210dd0910f4d07b62b78d69194626347588cd1156502a600b8489002e006c07580a9225603ce2d488170ffe158c12b801507d207b433080f3185a1f9c6fc41ed9bae1fa49a040a9802e00c4895849f0ade35a4651898d13162f3c4838909179631dc5d282e705d202a43598aeb0c1232a471540a995d2484c84b40659bae02a42bf825d08a22f32018c01b071e005c2448031002e328c2f1898d131623345e5928b0bea176c007810b0786495a018c5e301d6005c00d87ff006209143f5918d00a212241c180648397178c3ff80310fd646342b0824521c21864079801480cb15840e5822d0ac21f1c4c58997179631dc417806483970d6c87087a9059a18643c340659ad201941de83cd079607b42fa93450fde37f457589eb039645f20f6c1fb09a630f20e5c7670fda1d8c40d884715d613b415a40658fe6019420140178036005c19e8f5d0ad5005e075801b0396005c0f68acb158e2aa4560856f05ca182436691eb0d9629ec23594fd157d07b60e580170c5e086c73e823d03da4a4a10dc62f03fe08b411e83bd07862ab430489d9043508f62b7916f1e46504455683851d6221f447089af119e504c2018b851832495c1468a5e83970e3c3ff80170bc60ecc08a81cb14f61b3456341cb8ffe005c2f183b3022a39f43c4800f07860e140e583551565072e0e586652621072e3668a7f1c4e45f208ac5e303fe312c3568dcd083a121200bc017158e03f43668a7a81fb312c0e583eb1b99005e08a80fd077a08f400b8de2847b045407e83cb079a0ef4116856f039607b44f38ae9162218243e381a7043626344c580d1120e2f2c56f83ef25320a2484b88470ff20ad4085917d0dda17320f6ca510d9a19942b78a7f138e45f430487c705d226344c58bcb15be09bc73d41cb989607fc1ac40fd845a03f419e87c713162f2c3f8875702a7312c2b540fda2de03f47c78c4a822b1ffc2f182451b9a312c01881138fd601448c64031848a178c61687e7024e507c21185da803703ac0188a8100361f044dd82e3000a1cb437089d50ffe1a6408787090cc6044c0c7838502a615bc932887d0f7646fc409862911d6233c4d888b703da296c1b4807f1b7e045406c8a03113a216a0a9c18f13760b8c396830b1532233c1b48139046604ce30d8f1082271a6433182e30e5a1ffc216938d0ade21f43dd89091362230c48e831d01a201fc4988d3b1862082203fc60913ca1fdc4b887570541006e3e08031138626ec0758ae500361c24004807f031e14ec089893106160f144d78152822701bc3ff856d02d204ec2fa91b480ff00c438480eb00de26ec54087ff05c601fc498830b0ade04ec099911680ff00c44dd86990d6e27dc1718a810ada04ec88b86090881006e018869915ca270c02389bb150227544ef80eb0d2a006c0c7853b00fe24c416e856f121221ec3dd887d117622b446a895f000a3c5c92b81130f4a04540bdc76711b501fe29d818f137615b4484887b0f76228445d88ad11aa23b403f8005070a344c6798f17135a495c1b488c11f8208f483d886280ff15b429d818f13be18240b483090ece1da43fe8386803700c434c8ae51386011c4dd8a8113aa277c075800505c601fc498801b0ade242443d887d17c222ec4a188ad12be2b0c6958f150d1207740e586a90eae373437986f502b61ca203fc2e315ca15b448488bb1a56077435487571b9a445c304824480631f04245848901d601fc245830b02f600143708789092a28d46e184a5092e2a740188a9e894b00145e044979796)) (q (ReplayFast.packedGroup 6 0x2a7c19f8b35131a262c5ac80fc805b025c03f86070c0a18042fa80170226274c5658ac70cca02243e3898d131625745e58b5902761fc40168a9301f604cc8b689890ae2281c47f9454805b2574457866507b20b8c41e882510ba242442d89050ae2281c688802d035a06ac18f413b81121f1c4c58b59131a2b1c56586650c0e181430085f50fda1da441e885b02762a4c0998f5d29f104eea1780ad01b1044e04b807f0bea005c0898b1101121f1c4c58bcb02762e143f88ab3079203ec54e413b8c0e181430085f50fda1da409d80fb1eba4f8209dc7c7131a2f3c45780f9132e20bc4c58b5913ce2a7471182650c49044e04b85f50042005c08980890f8e262c5e58b85026602243e3898b17961fc41e4812e826703ec7a5911c825f2ed448641138d2a025c03f86070c0a17d40108789002e1fb404487c71316265c5e58b59105e044c170828d0546504c55080fb156d044e3f687570c0e18143008113188e054a089c6650f8e262c5ac898d0d9603f4087cbb5152903f605680f785c6236a05dc98d13162f2c5ac80b6812f01fc300801715da2ba479180970d66482a04bc60113b62ba400b87df0c0e181404487c7131a262c5e788af12ba2f2c07c8097170a1fc497083bd0796211c4218339106e0d3c38a87b9056a114402840978fbe02243e3898b16b22f2c4c68bcf0c02181c30287570ed21fb441e885b0d9a303c7b780d91a26312c975407f802e2c0c03f80878d662c1203fc07f002e2c1c56280890f8e26344c588af119a2f2c0438ab10456115c5c2408793162f2c56285f5010e1fc41e480fb1535021e2c485f50ece1da4426816d13162d6407d8d9080ff005c583801715ce184c3088b030cca2b144f1807f0112213c8be898b17961fc41e58847056a114448c407f802e2b9c3098665158a288c3f6886d0112213c8be898d132e2f3c4178d3d20620be421a40218f82008420840318bce0d1a010c7c102fe26c46de807f0d321a54010899b002e275401886e1010e351c07e8a1912e1021e043817f136222c403f86991336005c01886e101ee025c05d877d260e0594087409793aa063c1e18c67012d03de043817f136e20bc4da8939136231ec45e88b1135e01fc34c899b002e27c44ea80311262426c2b689170a923aa4089812f15020f0c07b818e825f4c1c0ad856d119a277c09780f7031e495c7588f9f1f82199c40f40f7a60e1dec0968aa501ed04be4ef89bb000a0b8ca8582650719044e018807f13aa04bc1de83c30226063a097c017006201fc34a812f010e05fc4db882f13621a644cd89f113aa04cc15b8401080a0e0c1c28187031e45ac11b830c810f01fc34c80311336005c2fa8af7021e4c1c043410fa05a1b1c4b84087802e01fc4f885fb15ee04ec0bf89b7105e26bc46689b111621a6434a89d500621b8409780bb147a063c08782e5070a495c0438265060a0da406494b480431f04010417f804205fc3f740f786f60e048c686ff0bce03da0bfc0210fe204ee00b807f15ee17d44ea8a81078603ec0c7410f9eba287207ec56f13e217ec4d789070b8a2dcc4d88dbd1a8e26d449c8c7b1366277c4988be7062a17f41b38e2b0c6a15fc2a18f9f148629242788a4d10fa0f2c14d402180fe1a644cd801713aa00c43ab875d0ebe1d84384812f01fa00844d88dbd021e0ef454083c3079a0f240c78113022a351c09ccf4b12e1043e6de801700fe1c244cd89f10266043c6a38518821f01fc01886e1002e043c05d8096826722f438489310ada31fc754846b055e1abc36480a2825f1c2422280048043005c018807f13aa03f4018807f1336005c3ae87090ec21d7c3ab89f113aa32044dd87f3077a0f0c1e6818f022604547a5802112e1045649882c5044211544e44113a2d60c341d68272821f01fc4cd801713e227544ef80310176063c63388b11e961c744b840fd93361d7c3ab89f115ee17ec3f680bb031e0e14143878f080101fe3e0807f082103e6a2294fe80ff1f0403f817e81e7129c31a40bba2d60c342f483ad024e176ca0f816480ff01fc4d88c230f8e02ec57c80a9866a4dea03fc07f002e02a407980890f8e262c5ac828315f22ce45d08a9d1c462d52079c6c500fd02a600b80a900fe1b1490087ee81531d5c22280a881d72dcc1e78e7a815301fc3ab80bb131602a45ac86c5153a33cc0ee8f5b159d02ee59a8b7e815301fc05486c5153a321c574407f80fe26c46118b35011e0ed457c407f802e02ec075932300fe2b3a075d2090fdd02ee58987570176311c6dc40bb8eae005c904844522e21fca054c7c1002e4e7a018c7c108221f0434a80170062270c61b804713362b9434c86c712e202a44d889af18f6257437986f5143227c44ef893115ee15b429f858f121202d40d98a4c815300c400b89f11336270c6988931186e00fc34c86c712e201fe59c8af8807f2a043f840318f8210443e08031002e2be404487c713162f2c01f8b13037e1b440ff8f48807f1b1450c8bd880631f041bb401b81121f1a00bc0eb0036005c4ea803f0f821a6408787090062063c03f838f0ade2f8c133407f831e0e1417283c30e12198c39687ff12622a642b688cf13623ac41b4891d046601fc0998138806303ac00b803f015203ac01f872d006102a6396810f0e121f043ff87eb231a158409d82a12a3616dc46e403f802e) (ReplayFast.packedGroup 6 0x262c5e5809726420f243598a9c812f1cb43f887f30eae17d40958ce1037617a42064079802e02243e38997105e262c5ac8bcb131a233401080010e5a1b843c486950ee21c0c1198085146a37a45148079012e16245628a931552181c05d40979b8602246f480971a8628bc718828d28262a4204bcbe91561021600080210e5a1dc438084db02560c0480b8ce1081a46341bd8c1b0bd206ea03fcb0f153e2ad409d833f05d63ddc4c5860717962d64223404386fe17a42f393da807f24e42fe402d8bf62fcc322892d182a006c49a898d0c6a0fe43e3401b8ade2f3c016400b8f8e262c5ac8bcb131a0f2405680f70fe100063e08017000227c400d89c30d322b94010800b13aa1e2401f856f0bf6270c4ef8709001237fc5d986b5021a26c44d789b517ce02e46de895d127239e42bf84d128f217f4319845102ba06cc11a804e807f005c4f88699007e0c3c2b785fb13aa277c34a8bdd12620b147778923008626c44d78dbd1d52241c6a38ca8808727c42fd8d430fde0a643b38114807f15bc2fd89d513be2a044dd87f3123e26c44d789b51b7a291c48389390b02218c5b985fd01d1006e000801b00121c2434c89c3002e010c3dc8835007e1adc28889f6807f15cc2b687b9002e27c44ea89df00421e2454089bb007e1adc4d889b7117a20bc0028d13213a0dcc0f58a0710ae229406c818b0361010e000801b00121c2434c8ae51386005c005804300fe0214310833118c502166d985b1041101fe4dd94e3007d010e4f889df12622bdc41a900329d63dc405a89b1135e36f463d895d1cf23bbca3c86f308ee06cc042401b80022b944e18021002e002c00d856d1262010c028c153031e03ec3108aa50bfd010e2b689310f721a644f889d513be2a0400280430fe626c44da89b7128e36f44588939105e03e41328bb512e22b0c76e8689106e07144ff404393762a042b689310ae61ee434c89f113aa18143038bb51586010c0e2868912862f2c5ac88db007d010e2b9856d0ae2277c503804f10ae174406c89b1117a0cda00dc09700021a6457289c30042005c00589f1008601fc00d869880871a5434c801713e227540108789126201fca858043123a26bc67a8eef0fde0a6423587570ece1aac4fb86cf0441010e49889d513e2427ca8589df179e25744848e8700a239e4174845108aa27a401582b5001a208440a88191202256444686dd0086284c15c823503e620cc1ee821f14762eec44740978002005c57b85f50d322b944e189f100fe03ec0c791c9115a319a03fc9d5150226ec00282e3121221ec47089af122222b41328e790f91006e5da8f5d1639000600b8001003500b6483858101d22dca000c02d000200843c48017131a262c4ca8bcf120e2f2c49c829900fe2b145658ac70612351c31982ab186501fe016800113162f2c3f7898d120e2f3c4968d4d00fe2c442b7876701d6160203fc98b179600b4496800100421e2403f856f0d66286a03fc01713162f2c14c87ef131a241c01087891bfa2ccc3b3890b0612025c03f8b04812f265449c898d179e351c9f6407f802e262c5e587ef0ece0a643328c810eae01fc54d402d805a1224651802d0002262c5e584b1002e262c5e58001005a35a4054810f012e080a089cd430225025e4c58bcb131a0c3c3f983bd012e2f2c3f787671bfa350c14c8c7715d619342b68112821f2c1c6fe8b04815323cca56898a805b00b4563810f025e1b343e380a914f504be087830f005a2b1c5658665002e2b14000898d13162f2c3f987ef0ece04cc560812f02a73d7402a413397960a6463b856d19ea245c48488d905e6294a087c02d158e005c000801b1526005c56289d313162f2c717824304fa1b2c06bca19157d00b600b801b002e000401680d71622043c4c58bcb1a9a1fcc3f782991a862acc1de87570ece17fc044898b132a24e484d8c77131a22bc18789e715d21dfc48b846b14a61aac0038c69150a071c4dc410fa68e282454e40d7802e006c000802d021e262c5e58d4d01ae04be00087f3077a04cc340816481af00044c5869500421e2406b8aed17961fbc14c8d4315be0b8206bc01713162f2c63b87ef0532350c3ab8767107a216c0448665061e035c3668c4b14fd035e48b917d016a035a087c02102a604bc3658b35021d04be4c58bcb02a60084640812e82a7005c00d898b17964cf44c6898b18ee2f2c33287ef053232046a1827d0ece4ce448b811382262422016c001002e2c0c01681530fde26c4611816c82a7005c000802d16062c1c33287570ece1da403fc07f002e2c0ca148ae702a605b6366884f01522a0a0a9c30f131a262c4848bcb18ee34144548113816a294a016ca9b04c60cfc4d88c23109d000600b802d0bf62c0c043802d0bf6005c3048ae716062c1c562800102a62a6c366811282a70f240b640018bf62c0c3048ae7158a183c30687570ed2209442388fb00fe000454d41139eba2a0a03fcb030d9a09c454181ff1eb5000634a89e3067e1f1c2b78665131a2654484800108a2132443586cb08fd00b6016807f091103f650f8316812f45cc860407f802e01fc01680970112044c3e3898b179603f45888b0f1a1e2a7207ecd6901fa054c359932081fb03f4101415382a62a740b6ca090fe1054e5d4813b8d662cd454f4113a182326c89540fd8fda181c30286010ec6))) (q (q (ReplayFast.packedGroup 6 0x445c36594888283000408a8f5d000a05fc09d88010d322b0c0ab8ae513760b8c126839f0232077c481818f1b9a0f4c0a0856f024105fe08a8a4502db3264189415d80020ea40a9c8070851050643c8f1f1292077434481c1011904ee00088010ee21cb486141078b52041a08ac1150f82104208ac7c1022901e63e08078826719cc1b7412f9e6618cc31a8c3300b224ba08fc3ab09c217c203ccaf9082201e4081d1c7000102a600083df29ad023e072808f00c62904209408f8b622cea03cc0790152023c002810315462ae458487c71eee181c035408f8d8a2a740548ab300f2001435c8b0f01f2286404740f9a4023dda054c0a9162603e4590866515460014171917d15de485408aca19159d03e6054807901f2008457c40f9800a1b8403c8b09010a1f1a054c1150d8a001458880790f8e262c5e58d4124021b4407c80a8822b2be43628a9d000a01e40108b0306c204543e3402180020ea4010407f82ca01fa08ac98b179626342fd810d9c5e062460a801a81773be46bd8fc305d60f4c34840a98d722c3a010c10d0152386403f81651c7e5474010916b061901fe1db832a80d716244c58bcb16ae0f4c05d402180020ea40358127071601fc27080208153043400087dd0e764b34054838b09c20052086c0010bd2179c39d8071049e1082081caa324123ddc55c405f80020d5c025844d00be040a083c817090103e650c8ad881ef1b4435c89e115b502fe1ab80be80f31f0403c40eb85ca18245e788af119a241c7588577040e3c0c184867314ea20e451584c70de226241b840b98dda29d203cc0b900f103660da81f11af502e61ba8ace816b1b2c56e407980f21042043ca9d1efe2ba203cc08700f102b618783f50c1233d48238299077a23646f68516810f00048e384d880f301e42f185ed0002493c5bf8001010e1cec000842515f1021e002808716262c44574860919e1021e2b780050d8a2c8417180871b7101e603c80ad159e127c00286950f8e262c5e58b5918ee1b1454e8ae91c460c4405a83431c562b7c7bf90f119923a3a05aca9d15664b141e9897a80f302b40008803000a00043e3898b17961b147928b1115d228b484b83a900f21faa056cacf000a00044018b1315464864171808716422be41c98e4f03024b42054c00107520f8c3f5837b023e1cea043c6cd0cca2a2c34280c70342083203ccd411f6a17d41de81fb04ea539201fc4fb09c900c692a86f48057215c42e80d9066d008671f862a802f33ac7678a4a8003005c0108001006201e401589d50fa246042b789f113be1b843c480a9007e063c02a8d3505ca38744d78107121100fe2fd8361015a26bc4da803f010d02b61b0856f0bf624b414c87f3010e238449a8f330c6a18cc4c783fb1866016c18a8911044e0fe41934087979e3dbc04340a98ade17ec6a38911179624b435a8a1a810f2f3c2b7857f08a23a1c40f801a8057000400b8021006201e43e080890f8e1b843c4808501121f1c4c58bcb131a22bc5e789e3158a2c0c496856f1d0e081c76c85810afe00ac51f8451069e1f8440e940f10c6006c2fa860915ce03ec04340858bf615bc4c6898b132a0aac5e789071796286c49c81470afe171414c8bb1086632c203cc7c100620084000872d002e01e44ea89f10d3226ec6cf85fb0ade26bca858907141a3c242e24079800a1b843c480790f8e262c5e5934704c615bc35982ab143501e600286e10f1217ec5628b03153615bc17187c7079226344c589090cc6114a018c7c1006101b682f8a45138101963028607143e02a2018c0010042005c03289d50d3200c404b818f07860b9403c806d142627dc70e87090fe6198c4d88511153101b604b818f070a0b941e186e100da1c243f98663136226bc4db8dbd116221f4466882f01f209941828573292501e603280170042000401886990bea2bdc6d985b112e20a04036c0970172063a018c0650d32275401080010e5a1b8454089bb000a0b8c0188079031e0e143f98b01136226bc4db823311622334417806d104e3c541328deb015a52d203cc02100021cb405a800100421cb418080eb0282489c60d403180ca26ec171800515021a6400b89f113aa277c00080210f1217d457b86050c0e00c404287090cc603ac0c78431070a01e446788e313620da42008b850526097c537871e81d71cb4180918d1f7601fa042c02100021cb400b8771010a3c1c3818701031e240c02a8a451b2e1eb41698258806317d40184079917a21f450f8bd080cb0004010801700f2025c0328ac7155202e423740658042000403c8065012e0f0c00740658042000403c80970dc203ac07b8ca3131a262c45788cd17961a34a688065048103de010800100f2025c00b80890f8e26344c588af119a2f2c07b8ab5070a105c6a640f7812e02e400740eb80f2005c58180170042000404b8ab1010e02e670e8054812f1cb41808097016b179c125409793da46341bd837f07d6093c00a807109c217a41c5407f8062176c2f4807080f3000437080210f12005c0448b8f0f8e262c5e58b5900f2025c51a8dc300fe2b145638a9315522b24331831b239238b46af8a1e80ff022494187c713162f2c4c688cd115e37a46a18c1900fe1db442e868d00cb2264032409780f2025c24440a98c0a181c41e885b03562de204bc001004201e400b80890f8e) (ReplayFast.packedGroup 6 0x72e0008ad08393000459441c780022c7a0e2c001161906fe0008ae2837b000457941bb800217ca0dac001077106ce00083ba8363000454741ad80022af20bcc5fb02f106ae2fa85de834f059427085de834b05942ef41539016546c3d487ab0ab6054a0cacaad00662a5a0a7c14f010d05fe0bf87a880b701d41c5405780022b444fd8abd251e0b941c28219170a353460c828728261fec201828d14de228c160805700b609947de83fc83270f24109418b80022a9c0ec831a82ff240c3804179932a24e44c58bcb131a2fe43e9870b013905ce63b8bcb0aea182484b8bbb19ea0a64170417180ee00520b4d137030905761de8e1a82a70b3c00a40f393e22bdc0794141800a04ee8e3829c824700044f8897315ee15e44984119905a1fbc34d86972339045617b82f5187650e2086c001157a00cc5534103901606848f687a681d30b94171818f191a26ea05bc1271c760c0205ac56d233a26aca5f40afa39252ca056c7c7131631dc5e58cf50b9d02a6050904d1581028663b8b59179615b46d68adf19ea20e4826885d05462a4a04bc7c7171e025622c898c810f185c2d0407b80021f0a03cc61716a101be1d3815280bf202c16b834b02422d22010c12d0037102c76d851480031f0402f80010036200c03780010142008427c90c080df01e434c89c3004227dc000801b00de1b3c001897080f3006c010856b0b6e00040d088030006158c1458dd70f323eba039c34d0071010e03989c280371f0402180210002006c0508af88037010c34c801b13760b8c01089f715ca1adc3848af900f2063c1e9807b12622bdc2b68cf71c16445a03dc6cf176a25c203cc043003626ec34c802113ee270c35b870915ca011c0e482e313e2277c002807900f624c457b856d19ee21f43dd846b12be22dc3678e930d4e31a40d28757149a1bca03dc097000101e61b089bb004227dc35b870905c615bc2fd86cf297e22844b8845117aa23ac47685810b8a171c2638bb512620a94301847d01d2219c47d40438f8201e4010807b010e0294396800107520c040218362810f006c0028095004207a43e3898b18ee2d645e5898d171e02a45748b11153a1dfc900856d1152180c04382a3087a3ea40698adf172902a601086cd151229dc9398a7e812b008403d8079000201540078095012f025c64c8806812f00041d4859b06f6049c61640958042430203dc07b0036008402a80050f8e01e43c48085000a2e3c00083f5011717ec3e3898b17961fbc3b3829917e62634483856f007613bc5b985c505563ea405784c9172901ee581802103cd006e3e0801a80e71c24004866b02e1006e000801b191a0084052401b800201cc400801b012a01ec01080551d15006e03d800100e60084396809700360ea41ef898701520d8c6fd808b02963f5c091951b0cea05e200dc02125de008400083f500aa2ab414e801a812f01cc0108097014b0154007407b80f61a6204ac34d028101ee0008073004227dc35b86cf0e1201ec4b840738f82017e03c8699004227dc364899a806b26bc05640218f82008402f80350002200404a401b8c121f1c8b782ab178a26344c58299003613bc60a823e806b008402f8119022a00d400082d7100202d405292cd016e2bac0818777064a01ca081c001075205744038e41002902de01a805f022a046405b800501f2017c010803500020934086827081f318040d387c708d6432a05bcd691efe2a7a052c0051b86003c05b80f9014a3c8c81e40a59b86001481e86651542029458340f981f22a7205bc00528524ce408183d30f8e3ddc4c6898b0c0e2f2c5ac80b716ad046608c81150d2a35a401a805f000a1f1c4c6856f12121acc7114119822a1a546b48035016a017c01080050f8e26344c58bcb023200041d482d7100208ec61687e50716049c657820a823300146e1800f12124ce4081948b16ad0456010805f000200d409d872d100209fc895410d8002200413f4103a8524ce4052c6011eed017e010805f0002471c00083e505ae2004126902480bf0084000834b05ae200402f951b07ce33bc215405f8e5a077c00040358002008440080a115ca017c01a80958342029412440358042000440080350eae09348614035816a2bdc01a8709126215b4010800102d209341118118806b02d4498856d0042000405089c30d2a1d8c01a8af702d2093411d405f804200040508ae50d320d2c02f937b0e11017e000834b016a24c42b680210142270c16b88010d2a1d8c35a803512e22bdc62a8bd7194a0ef41ef8399222d00863e08411020601e434c805f0042270c5728079016a2bdc49880010ada02544f8402180be01e4567849f137602d457b89f10d2a1a6449889df0ada043448b858f01a6001417181150042063c64883d3123e26c44d786690cce27bc45e88cd103a22246bd886301b20a3c01e411580f2277c4cd8001022a21f448f892b1362063c1d49056822b29244f785c5216e0622086c0b500f22bdc4f889311336247463d89b11922063c086802080bf00048e38acf0b6e017a05ac7c100020454400824d016a023c13f40b5816a44ac0b9414180020ea40a14035806a0002090c19907ce10aa05aca1902fe0504000811505ae3d74002813b100209341cf811903be240c6e187571b9a048499283bd016a2c0c54e8969156502d62b780b50cca)) (q (ReplayFast.packedGroup 6 0x1a45758c8d04e901a64c68bcf17f21f5c72a8e3304da262c5e5899512723ccc15583f50cee01a414183c5050101a64c68bf90fae0e0c5e793c913221c142bf8c8d0d82525201ec05514f21b04a60400b8016076401e89d514e6076c0238009274632dc1de8a8122e62bda01ec9f103b21c2403d83f5007a0d8403489c302ae002433587d3274653844d189a5133a25845e586f50de6357c6fe8291097a17d430388d910ba177c0fd82e311fe049c10f8f1b00e213a4265406985ae27c40ec870913be19dc395801713760b8c087806912622bdc429882d0fde044e1de875702e1043e3c482b10bf61fbc04e8757180e24d2034c72b00ca0e0c8c78c59049607041534065816e082ca6a862102ca359c40387751305005e39582d713e2277c33b8c8d12622bdc2b68065136226d44168dbd18f624e417382e91a8a051c00b4065861e0d841fa8069013a0fdc499403d85ae27c40ec870900f6063c51382e507223d8c00889a3134a275c45d891d126a26bc0e08961019238b46af83571b0208a40ee8d7b1376315c01e89c3001219ac6ff900d1e36212a01ec9f10e5602742fa8af70b4e0cb46668b8d081d004e3c486e116da13cc27a86330afe17d42b7820a8017004c00581c5005b340c562400b8f12004c01e836104221f1c4c6899313162f3c4ae894f179631dc06381c70396357c01690eb1a862174041882511fe223447d810f0b1201940f682090cd6002c6fe8177184a1afc9d7843b0afd01963e3898d13162f2c63b81cb21d6043c1b0802d03ce01ec05b880500c9043e6af81bd041a08d40308c871dde1fbc34f811280cb1f1c4c58bcb039643ac1b0802d03e22d642c480fd0482077c3f982e30636019468940fd93da01fc00a81f307d60dea063c7c700f619dc810898d17f21f5c1c1826d13162f2c4ca89391e660aac5e78bfd12ba0d8467390d71caa2b242898ac100ba4db4928866b0ec637fc13e405d932a24e44c68bcf0f121b840428b6d016e13cc27a94d50c66161c2fa80c70bbe138c724403d807a084407e87c7131a262c5fc8bcb03ae017207ec2110dc21f1c4c68bf9010a017697c8056802701ec3c483f500260d8407e87c7131a264c4c58bcf17f2253c5e58c7718b6017458281c515ce50a47198dad15be11640878a9b03560d94583866b1f0225fc221883b26020ad20d5c72b00d1043e3e3898b18ee2f2c67a898d17f238cc45782fb1efe30042e7406987be02dc0b883810eae1bfc0d587ee80bb03f43e3898b1796004c1b082d707ea01ec33b878900ba01a41398179050501a63e3898d179e316c4ca8939131631dc5e58bf90f121b84395808500d2071c0de820d00c2077c624829906322972034c7d7013a0e0c2fa820a80bb004c07e87c7131a2f3c62d89951272262c5e58bf907ea01ec3c483df021e09cc81085130fae09b45758aed07060e8c00c935300ba1afc0c38068821f0f7c4c58bcb0f121b84395808502e202dc3ab93b50fde136c0d540fd978a004c07e8255160e0d944f181c5160a043c3f887c7131a264c5fc894f1c6600647c08837191a2a6c17182fb12fe282c0f5c9ff03d6309212ac0fd038a2c1403d87890e561f1c4c58bcb16b2323454d82fb1ac2025c2c480b7168a0ef40b8877502ca01fc145820a82e302dc98e87030e021034095825509c20e9c0b840fd8b120b5c03d86770f8e26344c9898b129e2f2c5ac828903e2071c6af828d03da19ac6fe900d0c0e32340ef82e3203203f44848825184a15c447d86bf08f50a364ca893913162f2c3c486e10e56021405b809d0bea082c2ed828b8bbe13f48c74289932a24e44c58bcb131a2fe41b082d707ea1e240bc87d30e161f5c04e83830bea082c6468283931a2fe43e987d704da262c5e5899512723ccc1558bcf17fa257486b8e5504ea0a043358763201a09f64bf826504fa23642b888fd05223442140cbfd16da2a846b582fb125d082e05b85df09c2082a009c3f5007a004c3e3827f0f8e262c63b8bcb05ca3d9c0e381bd041a53b4777427f835a144c556403d838a3d9c5584013802600f47b381c703da1f1c4c58bcb201a081c35f84bf037d00f60d689cf156a2adc3e382ab0cd626344c9898b0e922f3c5fc894f1796181413e87d7201a23d44218e550d7e0a544928908802701ec39586e105ae1e2400782e51ece071c3e3898d131602144668bcb16b2357c71694d1107a219401e834b097e103c3b9951b1b32004a01ec1df040e3f0c5ab8d95007909f6719826f803209ba132c98d13162fe45e58e3304c909de8268aca84eb38cc58c8a9f04cb3e0400c8265106d09ce0e3820d1bfa07b2138c72b081d09be7c0883684bf097c046426b99021fbc133cc9d137505fe3b8817e83fb07f43be83e104aa409a132ce2f10561fbc3f886050e1d098e4748cb31435097e4dd81dd1af500060008276842b000410a4259800209aa12bc0010bdd093600085ca848f0004591424580021bf20edc00103b5090e000888284830004786423d80023a6211dc00115c108de0008ad4846b0004935422b80023772113c001257d088e000938084430004546421f80024322106c001241908260009246840f000494a420380024a3a0fcc00124b50186000806083e7000473041f1800227ea0f6c001164907a6000880c83cf000440841df80022a9a0ecc00112e5) (ReplayFast.packedGroup 6 0xb947b1891d129626bc032805112e2022c498856d08e611c42ec80a51386055c004866b184a00c443d828f047224445358d571071029603d872b00a225c440581d91ec626bc38480a50fe21d5c86184a0814b202c1e98037137627dc16b834b0242004204ac51b1099022e30b8589031e0764317807d1fb226ea03ecf63135e22ec17283d319b241847188b4480cb07647b189af11c20e4417289d505860f0c5c287fb080630643b6887080a307641c882e50e12014403289c302ae19ac54c89a30fb101b602e800b0f1201b403781cb035a080c3e3838505b101be7b3824280db01ec02b81c70d8206c4204874d0bca000a032c80b0ac61cac008835b0332186c16a85150cb901864c68f63156a1b0453c40519016185c9e780510bca1d3202ec03b00af3d9c00740519016185c9e7835b05aa145201ec6c10d7e29f201dc1c7005b1afc0df401f85ae0444405918f03521d340cf82ef00dd004e6ef8ab480231cac0a9400b8016007c0ec89f1002617ec00889d514e6079c6738123046e267464c87571796311c13589bc8023004c00f856f13e217ec0ec800b00f6004402a818f007e270c0ab802d0fa65384671900105ce0ba44ce87670ed226bc264804f11d21fcc0b38b728023007c00989f113be076403d800b05ae004401989bb05c600b4395810e805b15bc2fd81d91386055c05894e080471bb4800401183b2063c7b188bb0021004e00f81d900161a5403d8677002627545398ce7134626a4458882f032626ec02881228027007c0ec89f100f6002c3c483f5002601540c7803f00da055c4988af70fa615b460989a3133a269c6de8c7b179624e46a28cf505323b8c097401383b227c44ef807b0cee004c0ab87d31346269c6de88bd12720044019803d137624c4171825280230b5c0ec818f0022070470a825e803f007c0e280230059007e011801f0bf6015c0e587c7007626344c589950556032c0648907179624e45b98d351e66045c60a8e7a80af340c032401f80161f1c4c58bcb00ae008c02e80c700aa06b40f38c99003e28641208b5f0fe21d5c8dc405d80161f1c4c6802318d601746818513158101760f3801f14322e3c4c68bf918461f4c385817f04ee09946818a92803f03f463a8623003d015e011800b00ba031c005802300ba1e2410880570f8e262c5e581cb1a862d642c48a4502ca03ec12081df18321fc41718ed911b501763e3898d00f619dc635805d0f8e26346358c2300c201f45c780e704ed01f63e3898d17f2312c59b8dcd1bb21f5c0968c2680c31f1c4c68bf91c66308c4c58e1d171e4e1c054405d993229140b2801501f604b42ed85df03e613f40dd8135131a2fe43e987d704da2e3c6118d0300ba2a4c13282768047008c03e8060810b0a8c6b08a23175e210a03ec9e3038a1e24035c0950f8d018601189e3038a01ec00587c7131a262c5fc8f6317962d6463b8e331562018401f806d160e2b9ca148f8119ea173c14282a305322a6c2fa83df003e373403e80150d4e02943fc401f825a19f400f84c480c307143e3898d1ec62ac45fc8e3313162d645e589e3002600cc583803d15363e045739429054602b2011c3f500161e2401181f100c217ec3e380851316022c5e5836100aa1fcc232820680c3008c0f883f500f6002c3e3898d13162f2c63b806b00aa06b401f806d03da06f4106823500c22b7c624829919ea211c46c82e31f52034c2bb881c80d71f1c4c58c7716b22f2c4c681f1002607b4035810d035a0a8c171803d037a08d40308577047e3ea4596403d948a059401e406b93162f2c716806b018f03e40de406b80d6471c0ef402387ea008c032c3bf0f8d008e03d800b0046019401f806d07ea1f1c08980c7171e039e15580e68227144c57640e784ca4ba43a440c78f8e26345fc83df0fae0e0c8e58379025a399c6e6807d002a1a9c052c48f019d01b664c81b7100e113c0488623007900fe3b8905f0e561414380899109361a4c59f803e80cb0294011c00b00f61f1c4ca893913162f2c16b83f502f2004c011836100662e3c81085130e16291404e85f5007a2bb41328194807b32644038015025a177c2ed80e709fa06ea011c7c7131a22bc5dc91c70045004e16b87710e5616cc009850500da1a4c25486a6804726347b18a9104ca2ada009c77104e1002e03d800b00aa00f40ec89f10e12063c00989d514e6076c67389c3008e00244d2866b2746538465b8961077a17d4a3c86f3046612f41bc81f303f5004e4f881d913ee1c241fa80131386055c004866b0fa64e8c4d189a5133a36f44a6896117963dbca3c8d5f29d637f4148860711b205d41718f1a802727c40ec818f13be19dc01189b1135e26d46de8bf921ae24e43e987d707060e840094023831e1cac1fa89f103b21c2433b8d5f02ee26ec1718e2f0586008c032893110a6044c69640238ade17ec3f782990eae1c0425e892f0045019605b8065074e463c20684db0eea0692032c0c700c905de6af83f5061e06ac2b785fb07ee1fcc14c8933086e2362063c20b059e059201ec00b03ae002c01e8055018e05da07ec0b713da069c07e40c7818e090a01ec00b007a075e58286c1150500f6005803d02ef071c034c6c1036100f600580550f8e01ec810803d131a2fe43eb838304da0fd42898bcf17fa265449c898b179619dc3c48e330026)))) (q (q (q (ReplayFast.packedGroup 6 0x4c005801900f6016c7b381c7005a3d9c0e381991016158c01e80510e5610240344037837a158c8b780370b6e41d40d8405b8f1206b44e7806a807b187c2d4865e8027002c31780130e12063c032807b001600640ec839105ca00f4384404393ee22fc5bd8fdf137500f600889c3008e0024021866b0b81004e02e8019001601ec2b18013007a06f4028801100e901460d682e5037a18240e381ed0b6e19ac05a403d801601bc02887c68027002c2d4807b0026006402d81c7035a0b942b780610396080c1c2803d080610040c382b30d8206c4a7e804b090e120c650801504ae05541f981f503a24342030c56f05ca071c008820903da25fc4d78b570d82018202dc00b1ece016a030c07300720d5c53b405b84862ad43608a7906ae00e2028c98d00c22fe465f401380a200ec0288f670025014602d8051003201bc0de8075840645ba02dc0030015014603d800b004216a400c807b04863d9c1728563038e072c10183850ade00f4a0984030566061c32c85f5176607b4395951b06a500f647188df10fa2f2c34b8b84804316a42b1880b214a195c0cf8d3b0e9a0b3c1ad4019801601ec00c8021007a076403d8019001618bc0c782e51ec60e4447089af00b6056c0288971011624c427b856d0192032c03a89d504760f0c04a407583b2063c1c882e513be007c0ab89c30fb2268c4ce8dbd1e3621f44658d57026501460ec818f1ec623842b180750a2a01444ea823b0786410c3ab82b30e81016e01e81d9031e3d8c4d788e107220b9403d8019001618bc046805b0bca1d347d589d504760b0c1e187fb012b410c6a691d314de438a02dc0191b9a00f40ec8f631176002c04a89bb2236005464c805a812b30146bd408d9b9a07640c78f63135e238445d83910d2a19dc3c48c47126246a44dd83d31f8635ec06a805113aa37a412c8c190b7a0b8203ac56303b23d8c4d788e100a216dc4ea83c31a9a474c2fa8b5c807b01ec00c800b004200f202dc61900e90086010808d00b6186c09680950816177c2f28fef140a1d3434982231e02063204ac197025a186c04985630b6e229c60186590e9a178428a8edb07d602642d984e70bbd016e6e680950152005402d85e50a2a1d3416483ff0f55016e6e68015011a01d402d874d05be0d4a054c021011a156c30c80750bca14543a687410386026613c83f080eb01d40fd40958ac616dc45383250129008604c83e3004102664058dcd0132067c05440999016373404c80a98e9a1ea43d58561185d026640585e5074e0bbc098408d8c2e326404681b7012a04b420584c50bca1dc4395840c812b0264227408d9932185c03c8a45002a04b420585df0bca1454502874d1f2d015e38b87d8807b00640058789007a023402b81cb037a06b41018385043235345c28d0505ca30641439413080629bc43681bd0c5e11b40c8408d80160064045c5ad029d00f602b807b007a01440df8235005e01b60df81ad05ca01ec00f81ed037a07c440586770422119412481df040e0e0c3b2806d117624740c58fc308e2077406a808d038236fc45688cb239219c41c4406d85ca22bc46685771f5236fc1b4882104c22212028c56310164f5c001861b0bca14546e68498807b015c03c81bf19321b5c0d88a45062500be36b81b0803f202c6a8905e8033002c03d805106c200640ec8709003e275401e89310ada1a844dd801b1386011c004866b16a6268c4d2899d153225845e582e728f2341401787f10d0e08cc1de825d06f20e0409381b280371cac05b81a3271a2a9400d8014807b00640ec801f14e627543848051001618bc03d85890162270c02380090cd62d4c67189a511c226bc4b087fb0fe21fbc37983cb0129007e00c870900a2002c03d808b003e27dc05286ea803301441b0803d0152006403680fb03e2072c0de823503da1f1c7b8866b1326262c7bf917d129e2f2c17382e921d6341450780830d82309444681ae81f734044e98ac1159615b46d687c70cd61d8c7b8898d1326262c8be8bf9129e2f2c63b82e705d238cc7c08443106e07846124019807a0064070406d95921f1c67f81c6803302a401e8019041200b4005861700f6158c2d486c103623d7c601804b0482077c65082e300e201b468d4019807a0064681832880331f1c0058051007a02a42c483610c5e26344c58bf9179603ec187936d19ce1f5c0838019201a37f44e9828502de1e0207dc98d17f238cc4cb882f13162f2c4c9894f12ba22bc611935501ce0e6c5a990eb0ff6153c5a2884d04ee1fb428d851f0cd63e045fd876b0df1039e4c58bcb26aa26345fc8e3316b2264c4a789d315262b2c92882e3054600647c0897f141607ac41b40a9807a02a4070c1c71a062b22054c00b00f6014401e80b1015200b4005807b0346030411040a98f8e26345fc8e33179e316c611898b0e56068c9c680150c3602dc2ed80d30a2a097405440d393da005430d819701c208ba060c56311c902c639581a3016e185c2ed85df0bca1454271840d049e546c8fa814c807b0144005807b0116007c01e8a87014a1b5c56d403d80f6002c028808b003e00f40058051014b202c9eb81a10006186430d8515058e0052045c72b0346201c0b8951b0816178408f8514803f044400f918f0bca1d34060406d83a60b4c0ee90d080a3002c317807b00da07644ef8709031e) (ReplayFast.packedGroup 6 0x40c002400b80f6002c38481d900020014006801913aa29cc0ed802c803327c40ec830f07ea32340c780551f963d8c10883d507ae26bc1a48d5f10862312006c1d9066a00344ea81db008e00247e893a2801b323400c818f001a015200cc0e5191a0e740c7400b800200140448c8d01ca002c03d8335053a12fc0068b770076000404483f50f12006455a822b044e3f2c2fd8cb705ca15bc267899d04c616ec01140199bbe3d8c4d786bf29a25224009cf63135e24d47948067025d003617682d701ca05942d38ed31b3214dc24685290f5a1d340928886801702240028a410539000600080310026006400581d913aa24c45409070801700040188013003200dc0de824122dd000600f80310032004c2b78001001601ec08e803f001a26ec0ab89c303b20b8c4988609200225bc3768d74801b15bc03d86950cee00dc0f881bd03be06c40f6800d0dae06fa006c60905c6127c2b185b7016a026c33886731472003448e88fb1c563a3c2358e35178e085c49540378f12025a017ce33010a09ba00fc031002600643c4801f146a00bc0ec89d520e224c2017c09700b5007e03d800b0002007c0188019002600dc6e1856f0f1200e401781d913be25c44fb818f126226ec4e1839107a6182445c87650bb236f44588f1b1aae106a017c097005d00e66e1856f0f12158c9eb85b70bea00e40ec89df031e26ec0ab89c307223d8c1e987d9135e12744ce87f711d202e201ccdc30ade025c0f881ad037a06c410381df03da03ac04d80b5117624744d786710ce635ec3058c3919b900de0058001006200640098f13077a01ec00f803703b224c40ab8052806f01ec05f856f0f12025c0364031808600c400080130032014401b81d913aa29cc4988ce708ce20a44d140378d2a1e2484c898d13162f2c63b8037037a425c7058e2a806f2f2c4578bf9006e0e6c01c8b531c66153c3048173085e2fea028cc4b166e0d446ec8dee8087004c018800100320174021800f00be3d9c028405f8406411c0de405d98960d447a68dcc80b745bc0de405193aa24c41e19070808726c44d78c2317f24be484c81d8806301ec000800b0043017c40581a1069a47b40108093116900866e680150d521a9c2ad8205091e1ea49df874d019a3cfa009c0010016004c010807b1932373400a8c750b5611a46238a4505be22fc1af897d0b5a037c08285a1019a1d341a9401380f600040058021002500be01781be804302440b64013901632646e680150b562d9c2348c4712fa1aa41678a450a4222fc3a6908f0b5a037c6b940018032002c03d80010042076400989d514e600b43958031126218242ba846719ce1d5c4ce870111d2470a018c72b271a1c240ec8d3b0ade1a844dd80311b6a4e34a8d801519c21c0450084df18d900c6395938d020d00b638489df03b2270c02380090cd62d4c4d2899d12c22f2ca3c84d10de624b46fe900d0522132442382b50b81004e010870900020064005807b002600b4001c563126215d4405870900064f5c0d0811d00860f8c0be80511386011c00490b50cd61ea42be803080a30f8c395931d0a5e1a4c230845d09fd010e9eb80030b6e158c49885750c12202c38480110b7e270c0238009064214d4335874d0afa12cc0a5844b008626bc3fb83bd006305441be834d046626ec1718030808707645e78bf9078a161417c87d88027002c0108709000201ec009802d92e204742504021805a008400c856f008607c40e381cb037a18248b78f71049a22441e583cd08ee1a7c1b5884680871e246808036807b158c2db80c129fa012c1a88537194237d4038819d02c500de4e9806a805b0084070802d001600dc30f80e3186100de01080e1007a00b600c8037005900f600585a900f600840008019007a010c0e38ac9150e15bc6739499133a2a7c47480e504f600541f485a3066636cc24182ad04020a7c2fa83530b8e1d340858886808701ec0058019004200f4110807b00160064010803d0b5200042b786c114f6339c350899d14ee2f2c072827b002a0fa41998db3055a17d474d80c2807b158c2c4821b29fa121c00a803d00862c640e38ac926422a7c1cd904d05c627e43e68bc3117a03240af817a8087010c12081df03da15bc80682e321f5010e3e3898d17f2339c073403d8e56468201cc9db08b10086010803b003200de3c4856f0f8e2de44c6802708b100860058001004201ec0e3811d00d10086005807b00020064010800b07c601ec1ca819910161f1c4c68bf90fae1f4c1c1870b08520a8416a90b51bf601dc0ea845d0d2500863c4802113d601aa010c0130022127c40580210f8e26344c58bf917961f4c38582fd212e1b0453f40219016044420482d7228a463c385874d0eae05749d140139016008401c8013231e1064a66401390164f5c0d093571a750006005862f006e1c240c78065006e063c0ec8f63123a1c240098019001600044b8803d13ca24c201ec199101607647b188bb05ca1c2430f85ad271e038c021865b0ac20b5c2dc825680030664405818f03b23d8c45d82e50e12024c01e800327ae03040008181030627dc5bd89bb069a3cfc2138155036900de02e81c7005a017402d8051038e004c0498019001600dc30f85a9032e038c36081b11fb2012c1f681011c26061202ecf6700b70144121403d8332202c2b1803c80a3)) (q (ReplayFast.packedGroup 6 0x1b4454a401f8f8e000c50c807b0df626344c58bf9115e2f2c5ac8027003e3e643688ad7152a40ac7198e2f0546008642e8fa31071007e001807b0df6263445780271ec62fe400083f516122a8c55c826516420efc25687d302ca1c2c293400380020024001801f000a0a740008020803f007c01e803715d618244488037007a007c57586090eae000494387c7180e263200fc023003e000c011807b006e00a454f82e3058600f45758039000200fc44886130c22010c6d68a550e460e844cf4043978a43c201fc02d250d00a6011801f000601ec07b8022804f009c0148c84807b008c00f80370046000c0128dd080773e647d18e33107100e601186b91ece2ad201bc6b9004500c620584bb0029008e0008b1b167a00040018023000a0086010807a804700043e3898d1ec62ae403d89f31636000c22c802315460b8c0168b2112fe48640008003004a43fa016c357034213ac39b8f730a2a0e9c0ac402586ae04fa011c00100f6000c010c9e121fd005e3098ee88007000c00b801f85e246b200bc001078100464c58bcb000248240224003800200240008b7507ea000c0028b8f0f8e26344c5899517f22f2c49c8e33002e144c3e98011152e1c841558f9921e2254200bc001002e43fa00dc3a10399005e00287c7131a2fe471989951272262c5e58b8f07ea012c2d880631a120aac1d080111f4625445b182850c76005429e88308023001468483a10f8e262c5e5899512723ccc155898d17f21f4c7198b8f00f619dc0008b1b1546099417d841f16d9003649f87d2800700045ba8011001a323403d8003061e0d8433b800107ea045400b89eb16362bac905882d04d248a481582991a7a236417f80671ae1005e00086b913e6482408c8aee80230004122400d80020c3c00691f317563d8c6c2891d126a26bc4d18f331c5a48a46de83d51ede294c32689170d722bba006c08f000243fa001c00b0002000c64687c707ea0034289853115dd00360008b7480170004004c1c70d720722001c00121fe0fd404780190f8d0006000800500061a540048247001627546108a130eae1dc46e689f70146011c8eb83eb2242063a005c001045a0026000800500060024010807a8013000c34a8001000a0024044824713aa29cc61083410ee237344fb80a3008e475c7ae83bd15ee380a004c00b0002000c0028335001a00240c7400d8002000c00291c700a9002e00081410005002645a9189232e1ddc79840038016005c498870903b200240008005061e0cd40018a1313aa27dc03d803d12e211cc2b68f71001a270c023866b16a6268c4ce8c7b129a2a645e5910b184a0b9c3d1900c801b15b44b88f7108e60c3c395800d123a26bc88589e50b26006c068818f170a1d5c3b6832f0256294c0fb80aa801b277c0ec87891ec6116400d818e8007005c0008009001a000c38486eb01b9000e0008005066a002403d800b002e24c438481d90ada000c0c783910022270c023866b015d00469eb91290021000e004807b002e002c00180a4802f0024000829d001a08b2009c3df0a55003640582d7000200147898249034239646cc4009801600340ec800913aa29cc091400980f6002c0068af712621c240008005001225c400986c301b9004e384847313e2076400980471825004e23983f513e207642b68727002e31fc7b882ff0196063c1eb83d50605002603d800b001a2bdc4f8870903b20004002801300aa063c00f89c3001220d417a8cb6803f1e240188177006e26ba009c49f07ea19dc187878904220d2446489290dbd003603d86770002002c0028013003e0c3c5bb803b022a00344f58aeb15b6482c58c8a6d105a128c6968c130dc64672006c023135e0032011cbcf17f21f5c17f8d3d0d7e2b4a00fc07b0e56004c000800501120a7416b802d081d004e00080050016022403d801f053a30740ee849f0cee004c10681bd038a071c139820903da08d44d889b50cd62ecc6de894d12721a8c17382f705d2051c23b8a4b0b05004e000829d000a42440448c1d03ee01eca82800b003e096c0ee804b093e0b5c19a878900260f7c0a48025006e24d44d7802306ca0792012c3790ff2463c096845b019d004e03d8677000202241fa800b0f1200944f58b0515d6482c55a8115105a0a640094025800202241fa8789004a252c4d7803913c62b9c5588b0728523dc41c8866b201a47244ce8e331f02015c4ad40399abe00e4a688e2d108e23e401f8601002500fe576866b184a37f421d8f8280732ab4a758ab6804b3d8c9708ab7242e04545d9401f8e560a7416b8d8100963074a828677004a07c410681bd038a071c11a801f06c205dc4d8882d0f6e1cc200fc1f103ee0b5c4fe81ad003e0b944169097013a1a5c7588934804b1cac370849f053a19dc16b83450f1200944f58b0515d6482c08a882d0db634b404e829912a624cc4b68adf0edd00961fa830f0f1200941b08031006e24744d78177176207940dc8ae70eda05ac46c4037979e316c22c403187be1cac0b8802d999a546a012c72b053a30740fb82d71b02012ca8289fd001e0b947b18935135e007c0f2802303721a5c34d8ae70fda4672011c5fb0139007e01289a100e2138c9df80ec803326347b1827f1561003635f8ad329d62b72005c001000a002c00682a90002001419a8102801b000419a800b045a) (ReplayFast.packedGroup 6 0x4b4067801503a22e7a00cc0010006076450e818f19b2471c4dd401780f6004c0078017005a463c00c81a300390066016918f0e6e3dcc28a8036802f000c00c893100261a54000899b03b228740c7821105ca3d8c45d89af002e3f946058083107a223443291c713762bfc7e180d90176163491e401980f6004c007862f0002000c0ec8589004a28740c786fb00fa26ea009c0010006266c4ef81d90e121d7400c89310ada00ac0c7801329de083c30489af138635d411b89070e161c8439183a30b8a009c41b84bd137623f498582e30a1e3b842664013800600044cd8709002628c2016c5e10e6a136c0d184d68027000c000899b00321c24531800f03b2004c31889c3007200b417840398e1219ac498856d03b20b8c876402d800627844dd4013800600044cd80190056063c3848a63001e0bc40098515005a463c0388037824e507c018402d8e6a07ba015c9310e12277c0ec82e51ec60e444d780171fca302c3e289a311622a64183866d0cde03240274019800600044cd870900320bc2013c7ef046e26bc1c189072396042c5b94025804a009c09b85f0804f00941d28e38804b185c5954019800600044cd8709001e009451840138e6e1542007c00f00f619dc00081e9000627c44cd89df03b20fd400c8a1d004e24c457b8215005234b400989bb05c60624161803b1ada03ca014c9310002266c5a3849f01dd004e1ef80010eae317c16d834d232e333400987352935009e001801913ee003c001800113362864011c6d512e100866468a1c8033000c4f881d9001e01ec33b80011336277c1fa801912622bdc00889bb05c6214c161882d07b20f6c253813d1ae20e844904019801e01ec00189f103b200040f486fb13760b8c1618019000607640008cd9031e266c1fa8a1912e2152c19d80210c621f4c6ba93a3134e181c30283d912721052010c35703fa01fc0b285270e16544c0a8401993e200044cd8757186e311c6cb90af0d4e25f44b891b30676188c5fb85db0bbe221c26d81ba802307640198c4b031e1d5c3e7400f8002000c05980030002266c384875d00f619dc4f8800f12622bdc35d8b471a59003e001800113361c24518835700060764000899b0e121d740f4807b011e54144dd8cd9031e003c274872100e24e8c0cd83bd01fd003e00181d913be00044cd89f100f61c24074808f13761d7466c818f2a0a127c161835703d20fd4008899d17961fbc3f8800f077a20e407f87230742066c0408c5900e2036c4e181c11c950046161875d1f3200ec3e988370f22003c4d888bd00222d8c6228605172e210a008c60702be04f2007ce2f21e2357c42e4003801e00040e48037000601ec00780010392004405f8028801f0064007802b0046000401087c7131a262c5fc8bcb005a0f42010c00f0056008c0008aef25e6182401c834d09823132007c03f001e00ac01187c7131a262c5fc88af17962d6401380431ac243c4010800107a1010e3698a76807f003c011800100732a8c171800115de27cc90c87c70bb226344c58f7f06222fe44578bcb16b2300480c85ce801f0004015851700060044007802f869a068462688b517d646248c782050bc2073c9df402b804600aa016c78b212d00ae016800300f6004405f91c7171e1f1c4c6898b17f22f2c01d86d1152a00ac569402d80061a5400089f315de1f1c7b3898d13162ae45fc8bcb16b200cc551802d005e05ca016c001000601ec3e3898b17962d647b38ab900662a8c151898d17f22f3c57789f3002200b45908f812432162c05640238046001414e80030df601ea011c043007e0004001801100f6286460b85ad14320ec42558023008e00e440386d100a226745e58055215e01143ab944d17e21fba02ac5ad07620c4a028ca190fae362c1c18add1bf607f42a9404799b22bfc3ab85f50ab1008e50c8022808b0d5c165857a8087000401f8aa3012e0004001807b0b120044317807d157201e42d6821d010e1244249944d064609441cb8c16807f000c008801f80f61bec2a640118006007c002801103be00040e481c5007e06f410687c7131626545e59329127240ac878884711f2010c6ae81be808706f434a849f049a3a3c7bf403f8002000c00881c9007b286401440378da606c200fc0110002072400f80298da206fa00fc0030282000c00881c51e96031a00cc0050276000a008c0030282007c00087c713162d645e5898d115e2fe41fa8019004e00445848a9b15ce43c46b08021981600ec42e40118f8e2634457802713162d645e5898d17f200440108513152d006600f80010f8e26347b1898b18ee000c03d81e9069a00645588ae7189a462445a80d1040a40ec9df848f09ba112422f868b231e11d40a140198002000c0f4801f00f61f1c0148019131a3d8c01b80390002007c3e38037069a000c0f483df260620240c384630a9603e45694019869a0fd400c83df189a22d498180a7277e202422e80f501e24e2465a40398da22aaa01bc3f5002100a600f80010f8e262c5e5898d115e2fe400191c7004e00a45848a9b15ce00ec015d0f1047d00a600f87c7131a22bc00191c7004e0fd47b1898b16b22f2c5fc8bcf0022144c01d902b032a0aac7b7802a804343c46b08020803f000c00f80011432305a00fc0010006007c19a8005167224f456740219f3238cc81580208047))) (q (q (ReplayFast.packedGroup 5 0x11e43088524801b335c5ad8c0b10b9002e000899b0eba002c4ce8bcb0fe20ef48b982f0801707640018ce713a900260008009000608b43e3800b0006308c006400b8002000c6818acc800f0004001800703b229cc4cd87090eba002c007ca811785002e000800713361c243ae81d9000629cc4ea8123046e17d47af8b16800f000c044800b0f8e308c003800da09a1ae456440078006000432a40038006004c4988001002200340038005238e2874007802e802700440068007003e0012008c00100061c244cd8a31001a000c384800113360044003800513c20bc2008c0030002298a006c07b000e0014006800313e2000419a899b03d2004c498801113ee28741ef9189189a22d49818205277e202424780f501e237c40114013800601ec0068001000e001437d8020801b000c38489f10002266c3ae86b1001a24c457b80291a5900360018001133628c40018001000e0014006808f143900360038c8d0009001e00080031336277c0ec80130d2a01ec33b8015002e0d8400689310c12083c4e1800f13760b8c00382c30031003e001800103b2266c10789c30c1215d401387570ebe301c48e8034801b000c00689f70026003c000899b17c2008a00cc6e10ade1a546ba87ef0e421c8c4d889af107e208c43e8907180e21945b985c5260e10fc0ad856510e9001e17182c30ade1d7c3b0875b0eae301c45d89af20c20afc0418c150076268c4ce887d11d22dcc2e28117087e001c43a400d802e005403d8013001e000c00c8931017e25c40069097136231ec6de86091dde128c6a2400d926218242ba83610002266c0ec8757186e0584385800d00a6313c0b383cf057d00660018013002e00cc4dd82e30422005403d8677001e00040ec8019003a18c44e180250c1a183c3e9896f2746268c338867307b222c4027885d019231a4440801b13ad009600180191aea076200ec1fd0ace154a00cc75712fa1a9c6cb90af092646cc69d8807033204a40b44017802a01ec00980010006076450e818f1ec626bc00b89310c12425c57f8266802f07647b188bb0df626ec3218cd8802b000c01289f7002a24c400780130002005c61b801906c2270c4cd81d90056184c308802f13760b8c0f182c3003900ae0018001002e270c4cd8e1f03b1009600180151262003c009807b0002005c61b801906c2270c0ec8631133600cc4dd82e30ada0b0c05f89711226387c309801d07b24e8a00ec56d05c6277c0ec885d182a00ec08d89a313523c6c43e8673044a02f200ac00f002601ec0018001002e30dc00c899b00f225c400a86d513ed005630b801524ce126ca7b80cf0bbd00566dd8491098a) (ReplayFast.packedGroup 4 0x312c0ff8b371bb211ac534400f800200240e4803d000d002e00181cb000e00040d681f9193a2e12004cd03001600040018009045a2b3416189d3001e2b043e3898d1316308c5fc8f990141003e001800700022b3436880d68017000c0038001159a1b4455f86d3018a29ea004c00100062b34003822d0f720b941718aa915261b4c3688a7b157e312c0ff8b3716723764199846b158203446a540078002000c00481d914e6266c384875d001e0024000899b0e121d74531800313aa001c0058335142627dc00889310d7625c402585b719420514009899d17962e143f8818f077a08f4084819d00e2074c118804d28e1004e0ec800313aa29cc23380011336277c3ea803b0e1618c400689af1ec6063c0d180d30c4e18b2008c0090006002c154800680170024000899b0e121d740ec86b114c6000c53989d513be001c3178065031e002c49886bb0d7a0bc44b88011134626944ce89a9116225e45e5882f19ae2d6c3f88c0b001a0ef4421823d10da242c00984e900b2064402583510b6e101c08482b3033a410411840138092004c39182bb0f29004e44088391e2a032c99340118012001c3178709000601940c7800113361d740ec89d514e6119c53189df0faa3e647d1803b0e1618c43c98791001a068c98589b5136e12f44179043146e)) (q (ReplayFast.packedGroup 3 0x4b40c2931d0702010437f845d1ce1004e00480010eae003c61b401180f619dc004800313aa0764003869513762a0482688b10f06084a007d14b1d361454018400d800e002449880011336000c4ea89df03b2312c3ab800f031e15b4008891d18f62fe44d8803b0019003e001800913aa4bf40ec400b800600244ea81d9000e1a5400589bb1502027c82681dd116201ec33b86a91c12064a005c0090002266c003800b13ee1b5409c400b9eba001a004c0090002072436981b1000608b400781bd0f8e262c63b8b59179608d40e5800b03be004c7bf400b800e00440054013878e001c34a8c0b19ae33cc83e88468023) (q (ReplayFast.packedGroup 2 0x29cc0058001002201ec00681230c5e266c4fb86d5057a287449889df1a0a302c66b885d007626744d488e9105e410c20383bd030e003c3048a5f16e5003e00080030012266c4ef81d913aa335c6828c0b10ba00ec4d28979134636f4412890f0c5e25c400380130fde17d4007863120661e52007c00f260e) (ReplayFast.packedGroup 1 0x90006000450989f7000a0ebc00340018012076400189d51afe000c00489d503b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314630 : (runProg 6 (evenMask 217) (s2314630,get4 s2314630 0) p2314630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h42 h44 h46 h52 h58 h59 h61 h63 h64 h76 h122 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314630 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z3940,Z935,Z935⟩,(R Z1609 u64 64),(R u63 Z2388 63)⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,(R u52 Z2553 52)⟩,⟨⟨(R u76 Z575 76),Z3665,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u26 Z1283 26),Z4138,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u70 Z1944 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,Z3962,Z978,Z978⟩,Z1633,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3540,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4072,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2607⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4158,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1977 7),Z2767⟩,⟨⟨(R u76 Z784 76),Z3875,(R u76 Z784 76),(R u76 Z784 76)⟩,(R u26 Z1499 26),(R (R Z2219 u105 105) u123 123),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,Z2464⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1186,Z4092,Z1186,Z1186⟩,Z1857,(R u52 Z2656 52)⟩,⟨⟨(R u6 Z650 6),Z3774,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1386 26),Z2017,Z2792⟩,⟨⟨Z845,Z3900,Z845,Z845⟩,Z1537,Z2287,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2487⟩,⟨⟨(R u76 Z506 76),Z3615,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1215,Z4110,Z1215,Z1215⟩,Z1892,Z2700⟩,⟨⟨(R u7 Z694 7),Z3806,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2051,(R u63 Z2815 63)⟩,⟨⟨Z902,Z3922,Z902,Z902⟩,Z1562,Z2357,(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,Z3946,Z945,Z945⟩,Z1615,(R u63 Z2394 63)⟩,⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z579 76),Z3686,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u26 Z1293 26) u58 58),Z4143,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z743,Z3854,Z743,Z743⟩,Z1484,Z2170,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z999 u116 116),Z3966,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1637,(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3548,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4077,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,⟨Z1365,Z4163,Z1365,Z1365⟩,(R u71 Z1991 71),Z2776⟩,⟨⟨(R u1 Z798 1),Z3879,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,Z2254,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3386,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,(R (R Z1687 u105 105) u113 113),Z2472⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3585,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨Z1193,Z4096,Z1193,Z1193⟩,Z1869,(R u52 Z2660 52)⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1400 u12 12),Z2025,Z2797⟩,⟨⟨(R u26 Z860 26),Z3906,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u63 Z1541 63),(R (R Z2300 u46 46) u61 61),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3452,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1745 u106 106),(R u57 Z2497 57)⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4125,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1905,Z2706⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),Z2061,(R u63 Z2821 63)⟩,⟨⟨Z909,Z3926,Z909,Z909⟩,Z1571,Z2365,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3313 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z3952,Z951,Z951⟩,Z1620,(R u63 Z2399 63)⟩,⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4063,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,(R u122 Z2587 122)⟩,⟨⟨Z590,Z3707,Z590,Z590⟩,⟨Z1327,Z4148,Z1327,Z1327⟩,(R u7 Z1962 7),Z2758⟩,⟨⟨(R Z761 u12 12),Z3861,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u26 Z1488 26),(R (R Z2193 u44 44) u59 59),(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1003 u116 116),Z3970,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1644 1),Z2444⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1158,Z4082,Z1158,Z1158⟩,Z1832,(R u52 Z2648 52)⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2783⟩,⟨⟨(R u1 Z808 1),Z3883,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1523,(R u76 Z2258 76),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3408,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z3992,Z1041,Z1041⟩,(R u42 Z1701 42),Z2476⟩,⟨⟨Z474,Z3594,Z474,Z474⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,Z1879,(R u52 Z2664 52)⟩,⟨⟨(R u70 Z674 70),Z3792,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1409 76),Z2038,Z2803⟩,⟨⟨Z875,Z3912,Z875,Z875⟩,Z1546,Z2306,Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4010,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z558 76),Z3635,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1918 6),Z2719⟩,⟨⟨(R u71 Z714 71),Z3824,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R u57 (R u42 Z2072 42) 57),Z2833⟩,⟨⟨Z921,Z3930,Z921,Z921⟩,(R Z1585 u127 127),(R Z2380 u106 106),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z964 52),Z3956,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1624,Z2410⟩,⟨⟨Z315,Z3519,Z315,Z315⟩,⟨(R u7 Z1130 7),Z4068,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1796,(R u52 Z2597 52)⟩,⟨⟨(R Z602 u5 5),Z3715,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1334,Z4153,Z1334,Z1334⟩,(R u7 Z1971 7),Z2762⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,(R u26 Z1493 26),Z2201,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,(R u1 Z1653 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3572,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1174,Z4086,Z1174,Z1174⟩,(R Z1850 u116 116),(R u52 Z2652 52)⟩,⟨⟨(R u6 Z638 6),Z3762,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1377 26),(R u71 Z2004 71),Z2787⟩,⟨⟨(R u65 Z821 65),Z3895,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1532 u90 90),(R u76 Z2268 76),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z3998,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2483⟩,⟨⟨(R Z496 u12 12),Z3610,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1210,Z4106,Z1210,Z1210⟩,Z1884,(R u52 Z2668 52)⟩,⟨⟨Z682,Z3800,Z682,Z682⟩,Z1419,Z2043,Z2807⟩,⟨⟨(R Z896 u90 90),Z3916,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u63 Z1552 63),(R Z2324 u105 105),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3481,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,(R u52 Z2544 52)⟩,⟨⟨(R u76 Z567 76),Z3645,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R u26 Z1275 26),Z4134,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u70 Z1935 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2839⟩,⟨⟨Z928,Z3934,Z928,Z928⟩,Z1593,Z2384,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z937,Z3941,Z937,Z937⟩,(R Z1610 u64 64),Z2389⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,Z1774,(R u52 Z2554 52)⟩,⟨⟨(R u76 Z576 76),Z3666,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u26 Z1286 26),Z4140,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u70 Z1946 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3839,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z979,Z3963,Z979,Z979⟩,Z1634,Z2421⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4073,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u52 Z1802 52),(R Z2620 u59 59)⟩,⟨⟨Z612,Z3722,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4159,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1978 7),Z2768⟩,⟨⟨Z789,Z3876,Z789,Z789⟩,(R u26 Z1500 26),(R (R Z2220 u105 105) u123 123),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z3985,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2467⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1187,Z4093,Z1187,Z1187⟩,Z1860,(R u52 Z2657 52)⟩,⟨⟨(R Z656 u46 46),Z3775,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u26 Z1388 26),Z2019,Z2793⟩,⟨⟨(R u26 Z847 26),Z3901,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u63 Z1538 63),Z2289,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z4003,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1741 u106 106),(R u57 Z2490 57)⟩,⟨⟨(R u76 Z507 76),Z3616,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4111,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1895,Z2701⟩,⟨⟨(R u7 Z695 7),Z3808,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,Z2054,(R u63 Z2817 63)⟩,⟨⟨Z903,Z3923,Z903,Z903⟩,Z1563,Z2358,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3310,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,Z3949,Z947,Z947⟩,Z1616,Z2395⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4044,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,(R u122 Z2584 122)⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,⟨(R (R u26 Z1294 26) u58 58),Z4144,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨Z749,Z3858,Z749,Z749⟩,Z1485,Z2181,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1000 u116 116),Z3967,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1638,(R Z2433 u127 127)⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z619,Z3737,Z619,Z619⟩,⟨(R (R Z1370 u89 89) u123 123),Z4165,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2780⟩,⟨⟨(R u1 Z802 1),Z3880,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2255,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3388,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1035,Z3989,Z1035,Z1035⟩,Z1693,Z2473⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3589,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1194,Z4097,Z1194,Z1194⟩,(R Z1874 u5 5),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z668 70),Z3786,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,Z2028,Z2800⟩,⟨⟨(R u26 Z863 26),Z3909,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u63 Z1543 63),(R (R Z2301 u46 46) u61 61),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3454,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨Z516,Z3623,Z516,Z516⟩,⟨(R u57 Z1229 57),Z4126,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1909 6),Z2707⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u61 61),Z2062,(R u63 Z2823 63)⟩,⟨⟨Z913,Z3927,Z913,Z913⟩,Z1572,Z2369,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3314 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z3953,Z952,Z952⟩,Z1621,(R u63 Z2401 63)⟩,⟨⟨(R u71 Z312 71),Z3510,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4064,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z596,Z3708,Z596,Z596⟩,⟨Z1328,Z4149,Z1328,Z1328⟩,(R u7 Z1965 7),Z2759⟩,⟨⟨(R u76 Z766 76),Z3862,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,(R u1 Z1647 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3568,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4083,Z1163,Z1163⟩,(R Z1846 u116 116),(R u52 Z2649 52)⟩,⟨⟨(R Z628 u69 69),Z3758,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2000 71),Z2784⟩,⟨⟨(R u1 Z809 1),Z3884,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1528 u90 90),(R u76 Z2259 76),(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3410,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z3995,Z1043,Z1043⟩,(R u42 Z1704 42),Z2477⟩,⟨⟨Z490,Z3595,Z490,Z490⟩,⟨Z1202,Z4103,Z1202,Z1202⟩,Z1880,(R u52 Z2665 52)⟩,⟨⟨(R u70 Z676 70),Z3793,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,Z2039,Z2804⟩,⟨⟨Z884,Z3913,Z884,Z884⟩,(R u63 Z1547 63),Z2311,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3473,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z559 76),Z3641,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R u57 Z1235 57),Z4130,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1921 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3825,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R u57 (R u42 Z2074 42) 57),Z2835⟩,⟨⟨Z924,Z3931,Z924,Z924⟩,(R Z1586 u127 127),(R Z2381 u106 106),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z966 52),Z3959,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1626,Z2412⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3521,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1132,Z4069,Z1132,Z1132⟩,Z1797,(R u52 Z2600 52)⟩,⟨⟨(R Z604 u5 5),Z3716,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1344 u59 59),Z4154,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),Z2764⟩,⟨⟨(R u76 Z777 76),Z3868,(R u76 Z777 76),(R u76 Z777 76)⟩,(R u26 Z1494 26),Z2203,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1017,Z3975,Z1017,Z1017⟩,(R u1 Z1655 1),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3574,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1178,Z4087,Z1178,Z1178⟩,(R Z1851 u116 116),(R u52 Z2653 52)⟩,⟨⟨(R u6 Z641 6),Z3763,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1379 26),Z2005,Z2788⟩,⟨⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u90 90),(R u76 Z2269 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z3999,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2484⟩,⟨⟨(R u76 Z501 76),Z3611,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1212,Z4107,Z1212,Z1212⟩,Z1886,(R u52 Z2670 52)⟩,⟨⟨Z686,Z3801,Z686,Z686⟩,(R u76 Z1420 76),Z2045,(R u63 Z2808 63)⟩,⟨⟨(R Z897 u90 90),Z3919,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u63 Z1553 63),(R (R Z2325 u105 105) u125 125),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3483,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1768,(R u52 Z2545 52)⟩,⟨⟨(R u76 Z569 76),Z3651,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u26 Z1277 26),Z4135,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u70 Z1938 70),Z2729⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),Z2844⟩,⟨⟨Z929,Z3935,Z929,Z929⟩,Z1595,(R u63 Z2385 63),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z939,Z3942,Z939,Z939⟩,(R Z1612 u64 64),(R u63 Z2390 63)⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,Z1775,(R u52 Z2557 52)⟩,⟨⟨(R u76 Z577 76),Z3670,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u26 Z1291 26) u58 58),Z4141,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,(R u26 Z1482 26),(R (R (R u42 Z2142 42) u46 46) u58 58),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z983,Z3964,Z983,Z983⟩,Z1635,(R Z2429 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4074,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u52 Z1805 52),Z2639⟩,⟨⟨Z613,Z3724,Z613,Z613⟩,⟨Z1353,Z4160,Z1353,Z1353⟩,Z1979,Z2770⟩,⟨⟨Z792,Z3877,Z792,Z792⟩,Z1509,(R Z2221 u123 123),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1028 u5 5),Z3986,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3581,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1189,Z4094,Z1189,Z1189⟩,Z1864,(R u52 Z2658 52)⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1390 26),Z2022,Z2794⟩,⟨⟨(R u26 Z854 26),Z3902,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1539,(R (R Z2297 u46 46) u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1743 u106 106),(R u57 Z2493 57)⟩,⟨⟨(R u76 Z510 76),Z3617,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4123,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R Z1900 u69 69),Z2703⟩,⟨⟨(R u7 Z697 7),Z3809,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,Z2059,Z2818⟩,⟨⟨Z905,Z3924,Z905,Z905⟩,Z1565,Z2359,(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3311 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,Z3950,Z949,Z949⟩,Z1617,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,(R u122 Z2585 122)⟩,⟨⟨Z583,Z3690,Z583,Z583⟩,⟨(R (R u26 Z1295 26) u58 58),Z4145,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z1952,Z2754⟩,⟨⟨Z755,Z3859,Z755,Z755⟩,(R u26 Z1486 26),Z2183,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1001 u116 116),Z3968,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1639,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z622,Z3739,Z622,Z622⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1994 71),Z2781⟩,⟨⟨(R u1 Z804 1),Z3881,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,(R u76 Z2256 76),(R Z2908 u116 116)⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z1037,Z3990,Z1037,Z1037⟩,(R u42 Z1695 42),Z2474⟩,⟨⟨(R u76 Z448 76),Z3591,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1196,Z4098,Z1196,Z1196⟩,(R Z1875 u5 5),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z670 70),Z3787,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u76 Z1407 76),Z2033,Z2801⟩,⟨⟨Z868,Z3910,Z868,Z868⟩,(R u63 Z1544 63),(R Z2302 u61 61),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4008,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,(R u57 Z2502 57)⟩,⟨⟨Z519,Z3629,Z519,Z519⟩,⟨(R u57 Z1231 57),Z4127,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1912 6),Z2712⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u61 61),(R u57 (R u42 Z2067 42) 57),(R u63 Z2824 63)⟩,⟨⟨Z916,Z3928,Z916,Z916⟩,(R Z1582 u127 127),Z2371,(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z958 52),Z3954,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1622,Z2404⟩,⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4065,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1794,Z2594⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨Z1330,Z4150,Z1330,Z1330⟩,(R u7 Z1967 7),Z2760⟩,⟨⟨(R u76 Z771 76),Z3863,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1491,(R (R Z2195 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨Z1008,Z3972,Z1008,Z1008⟩,(R u1 Z1649 1),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3569,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1168,Z4084,Z1168,Z1168⟩,(R Z1848 u116 116),(R u52 Z2650 52)⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,Z1375,(R u71 Z2002 71),Z2785⟩,⟨⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1529 u90 90),Z2266,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3422,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z3996,Z1045,Z1045⟩,(R u42 Z1707 42),Z2481⟩,⟨⟨Z493,Z3596,Z493,Z493⟩,⟨Z1204,Z4104,Z1204,Z1204⟩,Z1881,(R u52 Z2666 52)⟩,⟨⟨(R u70 Z677 70),Z3795,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1411 76),Z2040,Z2805⟩,⟨⟨(R Z892 u90 90),Z3914,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u63 Z1549 63),Z2317,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3477,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4012,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1757,Z2511⟩,⟨⟨(R u76 Z560 76),Z3642,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u26 Z1270 26),Z4132,(R u26 Z1270 26),(R u26 Z1270 26)⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3827,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R u57 Z2076 57),Z2836⟩,⟨⟨Z925,Z3932,Z925,Z925⟩,Z1587,Z2382,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z969 52),Z3960,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1627,Z2413⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3522,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4070,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,(R u52 Z2601 52)⟩,⟨⟨(R Z606 u5 5),Z3718,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1345 u59 59),Z4155,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1974 7),Z2765⟩,⟨⟨(R u76 Z778 76),Z3873,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1496,Z2214,Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,(R u1 Z1656 1),Z2462⟩,⟨⟨Z391,Z3575,Z391,Z391⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,Z1852,(R u52 Z2654 52)⟩,⟨⟨(R u6 Z644 6),Z3767,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,Z2011,Z2790⟩,⟨⟨(R u65 Z830 65),Z3897,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,(R Z2270 u106 106),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3428,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,Z1722,Z2485⟩,⟨⟨(R u76 Z503 76),Z3613,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1213,Z4108,Z1213,Z1213⟩,Z1889,(R u52 Z2672 52)⟩,⟨⟨(R u7 Z688 7),Z3803,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1421 76),Z2048,(R u63 Z2811 63)⟩,⟨⟨Z898,Z3920,Z898,Z898⟩,Z1555,(R (R Z2327 u105 105) u125 125),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3486,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,Z2547⟩,⟨⟨(R u76 Z570 76),Z3661,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R u26 Z1280 26),Z4136,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u70 Z1940 70),Z2736⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2845⟩,⟨⟨Z931,Z3936,Z931,Z931⟩,Z1601,Z2386,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3308,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z3945,Z942,Z942⟩,(R Z1613 u64 64),(R u63 Z2392 63)⟩,⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1777,Z2560⟩,⟨⟨(R u76 Z578 76),Z3672,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4142,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,Z1483,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,Z3965,Z998,Z998⟩,Z1636,(R Z2431 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4075,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u52 Z1811 52),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,⟨Z1356,Z4162,Z1356,Z1356⟩,(R u71 Z1988 71),Z2771⟩,⟨⟨(R u1 Z795 1),Z3878,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R (R Z2222 u105 105) u123 123),Z2905⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨Z421,Z3583,Z421,Z421⟩,⟨Z1191,Z4095,Z1191,Z1191⟩,Z1866,(R u52 Z2659 52)⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,Z2023,Z2796⟩,⟨⟨(R u26 Z856 26),Z3905,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1540,(R (R Z2299 u46 46) u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3449,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u106 106),(R u57 Z2496 57)⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4124,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u7 Z700 7),Z3811,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2060,(R u63 Z2820 63)⟩,⟨⟨Z907,Z3925,Z907,Z907⟩,Z1566,Z2363,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3312 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z3951,Z950,Z950⟩,Z1618,(R u63 Z2398 63)⟩,⟨⟨(R u71 Z310 71),Z3508,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2586⟩,⟨⟨Z586,Z3696,Z586,Z586⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,Z1958,Z2755⟩,⟨⟨(R Z760 u12 12),Z3860,(R Z760 u12 12),(R Z760 u12 12)⟩,(R u26 Z1487 26),(R (R Z2191 u44 44) u59 59),(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1002 u116 116),Z3969,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1640,Z2435⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4081,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1830,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1997 71),Z2782⟩,⟨⟨(R u1 Z806 1),Z3882,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2257,Z2909⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3401,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z3991,Z1039,Z1039⟩,(R u42 Z1698 42),Z2475⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3593,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨Z1198,Z4099,Z1198,Z1198⟩,(R Z1876 u5 5),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z673 70),Z3789,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,Z2034,Z2802⟩,⟨⟨Z872,Z3911,Z872,Z872⟩,Z1545,Z2304,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3470,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4009,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3632,Z526,Z526⟩,⟨(R u57 Z1232 57),Z4128,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1915 6),Z2713⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),(R u57 (R u42 Z2070 42) 57),Z2829⟩,⟨⟨Z919,Z3929,Z919,Z919⟩,(R Z1583 u127 127),(R Z2377 u106 106),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z960 52),Z3955,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1623,Z2409⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3517,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4067,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1795,(R u52 Z2595 52)⟩,⟨⟨(R Z601 u5 5),Z3713,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1333,Z4151,Z1333,Z1333⟩,(R u7 Z1968 7),Z2761⟩,⟨⟨(R u76 Z772 76),Z3864,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u26 Z1492 26),(R Z2196 u59 59),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1009,Z3973,Z1009,Z1009⟩,(R u1 Z1650 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3570,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1172,Z4085,Z1172,Z1172⟩,(R Z1849 u116 116),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z635 6),Z3760,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1376 26),(R u71 Z2003 71),Z2786⟩,⟨⟨Z814,Z3886,Z814,Z814⟩,(R Z1530 u90 90),(R u76 Z2267 76),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,Z3997,Z1048,Z1048⟩,(R u42 Z1710 42),Z2482⟩,⟨⟨(R Z495 u12 12),Z3606,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1207,Z4105,Z1207,Z1207⟩,Z1883,(R u52 Z2667 52)⟩,⟨⟨(R u70 Z679 70),Z3797,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1418 76),Z2042,Z2806⟩,⟨⟨(R Z895 u90 90),Z3915,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u63 Z1550 63),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3479,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2541⟩,⟨⟨(R u76 Z561 76),Z3644,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R u26 Z1272 26),Z4133,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R Z1926 u46 46),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3828,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R u57 Z2078 57),Z2838⟩,⟨⟨Z926,Z3933,Z926,Z926⟩,Z1590,Z2383,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z3961,Z972,Z972⟩,Z1628,Z2415⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3524,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4071,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2606⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4156,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1976 7),Z2766⟩,⟨⟨Z781,Z3874,Z781,Z781⟩,Z1497,(R (R Z2217 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,(R u1 Z1659 1),Z2463⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1184,Z4090,Z1184,Z1184⟩,Z1853,(R u52 Z2655 52)⟩,⟨⟨(R u6 Z647 6),Z3773,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,Z2016,Z2791⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3898,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,Z2276,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1725,Z2486⟩,⟨⟨(R u76 Z504 76),Z3614,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1214,Z4109,Z1214,Z1214⟩,Z1890,(R u52 Z2673 52)⟩,⟨⟨(R u7 Z691 7),Z3805,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1423 u90 90),Z2049,(R u63 Z2814 63)⟩,⟨⟨Z900,Z3921,Z900,Z900⟩,Z1561,(R (R Z2328 u105 105) u125 125),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1771,Z2551⟩,⟨⟨(R u76 Z574 76),Z3663,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u26 Z1281 26),Z4137,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R u70 Z1941 70),Z2742⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R Z2853 u127 127)⟩,⟨⟨Z933,Z3939,Z933,Z933⟩,Z1608,Z2387,Z3304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314630 ok2314630)
