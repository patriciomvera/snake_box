import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1884262) (lf 548883) (lf 548883)) (lf 16040452267) (lf 14027432139) (lf 1144045712696787118)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 101717040857240) (lf 1761367) (lf 3514795)) (node (lf 12684861595) (lf 105015911309471) (lf 140202699579551) (lf 3522875)) (node (lf 98967590576290) (lf 56630687883331) (lf 61030076604459) (lf 3506535))) (node (node (node (lf 1679533) (lf 139650057355316) (lf 1679533) (lf 1679533)) (lf 3959840787) (lf 7449731147) (lf 25233924152)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 136903762026697) (lf 3293455)) (node (lf 6375596059) (lf 1441185969646010400) (lf 6913024067) (lf 3227975)) (node (lf 126456052375714) (lf 1646665) (lf 7315742821) (lf 3506547))) (node (node (node (lf 10109040946669330530323) (lf 125356808634426) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 101167217803412) (lf 5436465229) (lf 16980484285)) (node (lf 7969822190145161560200) (lf 4094074909) (lf 14967070923) (lf 3195163)) (node (lf 2214846489) (lf 1630403) (lf 129757943210180) (lf 3473749)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 10182981046451145187346) (lf 119860995244116) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 104465886920854) (lf 1761427) (lf 17047716088)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 6376087631) (lf 3260715)) (node (lf 3422904355) (lf 125907840311491) (lf 130857454854342) (lf 3408225)) (node (lf 11879686309) (lf 120410282221763) (lf 69826438324327) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 2080894) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 14027432133) (lf 7449747505)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 188022327394326) (lf 3211529)) (node (lf 14832378013) (lf 140200551833775) (lf 1144036915530023070) (lf 3375425)) (node (lf 30239724199971) (lf 118210990497987) (lf 13355938164705535279146) (lf 3285391))) (node (node (node (lf 647215) (lf 117659958689846) (lf 647215) (lf 647215)) (lf 29140480991253) (lf 14027448523) (lf 16712016057)) (node (lf 10330428900450345582600) (lf 103366643761306) (lf 1117012018962530504) (lf 3195157)) (node (lf 10805829787) (lf 1597507) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 58827026571307) (lf 1477224663142154248) (lf 68726792478821) (lf 3408249))) (node (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 663629) (lf 210015244632158)) (node (lf 50029859659795) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3178789)) (node (lf 270361) (lf 46734143692867) (lf 1892455) (lf 3408215)) (node (lf 1053944579064430763) (lf 8560262142083443769480) (lf 1135037413930598572) (lf 3383707))) (node (node (node (lf 99516339658901) (lf 136353669906516) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 1744981) (lf 3162371)) (node (lf 981886983818403986) (lf 4228341791) (lf 8523604055) (lf 3375413)) (node (lf 11476983971) (lf 125908377215173) (lf 130857387475110) (lf 3514795)) (node (lf 1433647) (lf 129207314800843) (lf 69826438291503) (lf 128653061865496)))) (node (node (node (node (lf 17716936713) (lf 116560312827956) (lf 17716936713) (lf 17716936713)) (lf 3691421747) (lf 15906611405) (lf 1657385143260282928)) (node (node (lf 118209782161559) (lf 139653278580836) (lf 118209782161559) (lf 118209782161559)) (lf 94902964506261946789871642) (lf 14967038151) (lf 3244301)) (node (lf 8117414157133615939732) (lf 1144019321196298398) (lf 23623090208) (lf 3547567)) (node (lf 1324087980348203042) (lf 127008023060679) (lf 131407546245291) (lf 3441009))) (node (node (node (lf 1695919) (lf 128655075131446) (lf 1695919) (lf 1695919)) (lf 11363464594523139899412) (lf 13893198023) (lf 2072701)) (node (lf 119309428007063) (lf 4094124077) (lf 1794139) (lf 3211543)) (node (lf 10671579287) (lf 5033746499) (lf 1603340847750594628) (lf 3195211)) (node (lf 58827831861283) (lf 119311039013063) (lf 7315693645) (lf 3506553))) (node (node (node (lf 29138736029715) (lf 119860189937736) (lf 29138736029715) (lf 29138736029715)) (lf 11437233557518980268054) (lf 14027440328) (lf 1720444884026638398)) (node (lf 10404368998033204142098) (lf 139100906021037) (lf 139103053717661) (lf 3326245)) (node (lf 1335331) (lf 55531042021443) (lf 1612349146651181126) (lf 3539287)) (node (lf 3288703013) (lf 58829979623499) (lf 1957999) (lf 3506559))) (node (node (node (lf 954848893111279762) (lf 125358687682646) (lf 954848893111279762) (lf 954848893111279762)) (lf 3825639449) (lf 186922681532436) (lf 3227907)) (node (lf 1946378261) (lf 8523341879) (lf 52232909938719) (lf 3522869)) (node (lf 55528894275619) (lf 1026937276696404162) (lf 136904835899593) (lf 3391845)) (node (lf 3154468903) (lf 1053962173263995074) (lf 131407411994799) (lf 1474612)))) (node (node (node (node (lf 630829) (lf 126455917625396) (lf 630829) (lf 630829)) (lf 3959873587) (lf 5436465223) (lf 24831082546)) (node (node (lf 819742003801809042) (lf 139653412798566) (lf 819742003801809042) (lf 819742003801809042)) (lf 11584834533905444192282) (lf 136903762043093) (lf 3162383)) (node (lf 4228128799) (lf 4228259873) (lf 7181475939) (lf 3227973)) (node (lf 127005875298467) (lf 963883583378350274) (lf 1071986469458493610) (lf 3359091))) (node (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 16040714439) (lf 208915598770236)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 1558297154224209946) (lf 3375385)) (node (lf 14966579351) (lf 13356277955) (lf 130307766132933) (lf 3457357)) (node (lf 129204227498147) (lf 128107668906181) (lf 139104127639781) (lf 3375485))) (node (node (node (lf 46731190542357) (lf 136352864600136) (lf 46731190542357) (lf 46731190542357)) (lf 105015642742935) (lf 1745091) (lf 17114587327)) (node (lf 102814874558611) (lf 851282596235411612) (lf 1135028616763637916) (lf 3309863)) (node (lf 6644080675) (lf 55531042086981) (lf 13208364209366475784230) (lf 3490139)) (node (lf 7315365933) (lf 12175328513094859710530) (lf 7449960495) (lf 100065759117336))) (node (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 14832803989) (lf 3350935)) (node (lf 4093878293) (lf 34638576148511) (lf 140202699612375) (lf 3506487)) (node (lf 99517413499043) (lf 47834058006599) (lf 136355080077512) (lf 3359079)) (node (lf 7449600047) (lf 5436448837) (lf 140203773452463) (lf 1736788))))) (node (node (node (node (node (lf 548899) (lf 1917034) (lf 548899) (lf 548899)) (lf 12819226791) (lf 13758980293) (lf 1144045712428351662)) (node (node (lf 47832447049751) (lf 136354072559706) (lf 47832447049751) (lf 47832447049751)) (lf 136351858475188) (lf 52232641372183) (lf 3547567)) (node (lf 14832345243) (lf 140200551866551) (lf 1144036915530088654) (lf 3277117)) (node (lf 125355869642914) (lf 56630687948871) (lf 58830516477995) (lf 3359083))) (node (node (node (lf 13691617436) (lf 102266795671606) (lf 13691617436) (lf 13691617436)) (lf 92484965266054652776169490) (lf 6375989319) (lf 25233924152)) (node (node (lf 18143619768341) (lf 139654620758136) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637226) (lf 119311307448473) (lf 3326223)) (node (lf 4228112407) (lf 1441185969645944864) (lf 6913024035) (lf 3342663)) (node (lf 126456052433063) (lf 44535120453701) (lf 8389501035) (lf 3539315))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 663631) (lf 16980353213)) (node (lf 1269787) (lf 8389107765) (lf 14967070875) (lf 3244315)) (node (lf 270367) (lf 1663171) (lf 129757943210148) (lf 3490133)) (node (lf 129205167022243) (lf 7969930299079227113608) (lf 139104127590605) (lf 3506557))) (node (node (node (lf 99516071190675) (lf 125358553464916) (lf 99516071190675) (lf 99516071190675)) (lf 1515577) (lf 1794243) (lf 2081020)) (node (lf 120409073868947) (lf 1564735) (lf 8523604059) (lf 3309867)) (node (lf 6644129827) (lf 125908377182403) (lf 130857454854310) (lf 3440993)) (node (lf 12684992677) (lf 129206375243971) (lf 61030076833871) (lf 119856968712216)))) (node (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (lf 401455) (lf 15906513101) (lf 7315529777)) (node (node (lf 100615582834835) (lf 128658162139236) (lf 100615582834835) (lf 100615582834835)) (lf 33539064422427) (lf 14564384967) (lf 3227913)) (node (lf 12684861589) (lf 140200551833759) (lf 1144036915261587614) (lf 3408193)) (node (lf 56628003266595) (lf 127007083520195) (lf 13355929156955920744490) (lf 3342703))) (node (node (node (lf 148439304618014) (lf 119858981978166) (lf 148439304618014) (lf 148439304618014)) (lf 11363464596172608782372) (lf 14027448519) (lf 16711884985)) (node (lf 101715094462613) (lf 104466155389082) (lf 977398781112287384) (lf 3277077)) (node (lf 10805829783) (lf 4765294659) (lf 1876069) (lf 3457353)) (node (lf 58827831877675) (lf 1477224663142137864) (lf 59930565189709) (lf 3424633))) (node (node (node (lf 1237139) (lf 139650460008506) (lf 1237139) (lf 1237139)) (lf 93694038668630720082395158) (lf 663625) (lf 210015244632126)) (node (lf 50031738740763) (lf 103916399665325) (lf 139103053766861) (lf 3195173)) (node (lf 10805821596) (lf 55530236715075) (lf 61029808365639) (lf 3424599)) (node (lf 1417261) (lf 8560262142083443753096) (lf 1067481769849749676) (lf 3408255))) (node (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 3825655833) (lf 22817710148) (lf 3187075)) (node (lf 981886983952621714) (lf 8523341883) (lf 6376054815) (lf 3391797)) (node (lf 93469629776035) (lf 125908377247941) (lf 136904835916005) (lf 3539297)) (node (lf 3288719403) (lf 129207314768067) (lf 110621361574202983892762670) (lf 136349643374616)))) (node (node (node (node (lf 17717329929) (lf 117659824472116) (lf 17717329929) (lf 17717329929)) (lf 3959857203) (lf 8707854109071898132676) (lf 202317522141232)) (node (node (lf 100615985488019) (lf 128658296356966) (lf 100615985488019) (lf 100615985488019)) (lf 11584834534455804051498) (lf 14967038103) (lf 3260685)) (node (lf 1302559) (lf 1144019321196232862) (lf 193520355377184) (lf 3490115)) (node (lf 1324114368627269666) (lf 127007486173379) (lf 131407411765419) (lf 3457393))) (node (node (node (lf 13825851550) (lf 136351656640566) (lf 13825851550) (lf 13825851550)) (lf 11363464596172608667668) (lf 14966972619) (lf 25502392428)) (node (lf 101715094446217) (lf 4094124061) (lf 190221820584010) (lf 3227927)) (node (lf 12819095707) (lf 6644359235) (lf 1603340847750594596) (lf 3244363)) (node (lf 10994520702001000833058) (lf 128107668906183) (lf 7315693613) (lf 3539321))) (node (node (node (lf 46730922074131) (lf 125357748158536) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579666835849238) (lf 14027423944) (lf 1720444884026638398)) (node (lf 10404369013426501156891) (lf 139100906021021) (lf 1135028616763703500) (lf 3162407)) (node (lf 2617548835) (lf 46734412161093) (lf 1612349146651181094) (lf 3359067)) (node (lf 7315267629) (lf 58829979639883) (lf 7449960551) (lf 3539327))) (node (node (node (lf 954862087250813074) (lf 126458199326806) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639541) (lf 14564368581) (lf 3260675)) (node (lf 4093878299) (lf 8523341871) (lf 69825364418639) (lf 3359031)) (node (lf 55528894341157) (lf 1026937276964839618) (lf 136355080093924) (lf 3424613)) (node (lf 4228243499) (lf 1679437) (lf 140203773485263) (lf 1490998)))) (node (node (node (node (lf 147339658756124) (lf 128654940913716) (lf 147339658756124) (lf 147339658756124)) (lf 3691405347) (lf 6376005711) (lf 2039929)) (node (node (lf 963857191877664914) (lf 136355146301546) (lf 963857191877664914) (lf 963857191877664914)) (lf 105016045559979) (lf 136903762043081) (lf 3211535)) (node (lf 6375612447) (lf 4094107681) (lf 6778806339) (lf 3342661)) (node (lf 127005875364007) (lf 1035941177416278210) (lf 129758144315562) (lf 3391859))) (node (node (node (lf 3422724115) (lf 116560715481146) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 16040845519) (lf 208915598770236)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 14832853195) (lf 3424537)) (node (lf 14966841503) (lf 13624713411) (lf 130307766132901) (lf 3375445)) (node (lf 129205167038635) (lf 128106595131529) (lf 130307900350669) (lf 3391869))) (node (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 104465954168998) (lf 1745043) (lf 140203706269886)) (node (lf 120409073885339) (lf 1135011022429913260) (lf 1135028616360984732) (lf 3162411)) (node (lf 2886000675) (lf 11953868503918762827842) (lf 131407277777063) (lf 3539291)) (node (lf 11611234469) (lf 12175328519692063703115) (lf 8523735143) (lf 102264782405656))) (node (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 14295802005) (lf 3416479)) (node (lf 10478020867438799962132) (lf 69823216705591) (lf 140202699612367) (lf 3522871)) (node (lf 125905692565667) (lf 56630151028807) (lf 1925227) (lf 3408231)) (node (lf 91277957943850287122169894) (lf 7315529805) (lf 1144045712696983758) (lf 1753174))))) (node (node (node (node (node (lf 141841429446674) (lf 2031736) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 14832738507) (lf 7449976913)) (node (node (lf 10256632915856673923090) (lf 138553095848026) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 136351858475160) (lf 188022797295686) (lf 3383707)) (node (lf 10805813397) (lf 140200551866543) (lf 1004422578034032798) (lf 3277119)) (node (lf 125356406571173) (lf 12027664488512367419458) (lf 13355938164705535475786) (lf 3391851))) (node (node (node (lf 385055) (lf 109963377180726) (lf 385055) (lf 385055)) (lf 1482805) (lf 7449731143) (lf 25233924152)) (node (node (lf 10330428900450345598996) (lf 139654889193596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466222637210) (lf 136903762026649) (lf 3522835)) (node (lf 6375596055) (lf 1441185969377509408) (lf 7181459523) (lf 3375433)) (node (lf 1400875) (lf 40136939708425) (lf 7315742797) (lf 3252619))) (node (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 5436448841) (lf 139104060407996)) (node (lf 50029859676187) (lf 8389107757) (lf 14698504347) (lf 3277083)) (node (lf 2214830105) (lf 1613893) (lf 127558718357668) (lf 3539285)) (node (lf 837765199746654370) (lf 8560226109437932765320) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (lf 3825655861) (lf 1794195) (lf 2081016)) (node (lf 837756402579759250) (lf 4228341815) (lf 6376087583) (lf 3457327)) (node (lf 11208532131) (lf 117111747322053) (lf 127558852591782) (lf 3473761)) (node (lf 15906218149) (lf 129207314784459) (lf 61030076833839) (lf 125354526933016)))) (node (node (node (node (lf 13020446866) (lf 102266661453876) (lf 13020446866) (lf 13020446866)) (lf 401453) (lf 14832738501) (lf 202317522370640)) (node (node (lf 100615985504407) (lf 136354743648356) (lf 100615985504407) (lf 100615985504407)) (lf 34638576115755) (lf 14564384919) (lf 3178765)) (node (lf 14832345237) (lf 860289795624386718) (lf 6376005665) (lf 3440961)) (node (lf 56628540137507) (lf 118211393167559) (lf 13355938164155175485482) (lf 3375473))) (node (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 11363464596172608782356) (lf 14966989007) (lf 136904835801273)) (node (lf 119307280507029) (lf 1548349) (lf 1117012018962530456) (lf 3326229)) (node (lf 12819112095) (lf 5033730115) (lf 59930162520133) (lf 3490121)) (node (lf 32438747488291) (lf 119310502125765) (lf 59930565189677) (lf 3449251))) (node (node (node (lf 1269907) (lf 116561655005256) (lf 1269907) (lf 1269907)) (lf 11437260579666835947558) (lf 114912858317001) (lf 210015244501054)) (node (lf 50031738707987) (lf 103916399665309) (lf 139103053766813) (lf 3227941)) (node (lf 10805821592) (lf 46734412128323) (lf 61029808365607) (lf 3473751)) (node (lf 3288703019) (lf 1663051) (lf 1135037413930401964) (lf 3441023))) (node (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 8120639543) (lf 22817710100) (lf 3195139)) (node (lf 1286173) (lf 4228309039) (lf 52232909938767) (lf 3424565)) (node (lf 1351717) (lf 954875284611965122) (lf 128108608659657) (lf 3309923)) (node (lf 3288719399) (lf 981897982156300482) (lf 140203773485287) (lf 138548666662936)))) (node (node (node (node (lf 1245321) (lf 119858847760436) (lf 1245321) (lf 1245321)) (lf 3557187619) (lf 1695823) (lf 202317387923504)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455804051482) (lf 122609976533143) (lf 3293453)) (node (lf 2214846491) (lf 1144019320927797406) (lf 23622975520) (lf 3178821)) (node (lf 100617059360931) (lf 127008023044291) (lf 130857723322570) (lf 3482023))) (node (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 103916265447589) (lf 16040714443) (lf 208915598770236)) (node (lf 119309428007061) (lf 8389107771) (lf 190221820583962) (lf 3277079)) (node (lf 14966579355) (lf 6644392003) (lf 1603336999258325028) (lf 3260747)) (node (lf 10994736874783114616866) (lf 128106595147913) (lf 8389501005) (lf 3187075))) (node (node (node (lf 46731190509587) (lf 126457259802696) (lf 46731190509587) (lf 46731190509587)) (lf 105015777091751) (lf 1761493) (lf 17114718431)) (node (lf 102815008792731) (lf 139100905971885) (lf 995415378645057692) (lf 3211559)) (node (lf 2885984291) (lf 55530505183301) (lf 1612345298024710182) (lf 3391835)) (node (lf 4094009381) (lf 58829979607107) (lf 8523735147) (lf 1245208))) (node (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279119897) (lf 14564368533) (lf 3293443)) (node (lf 2214830101) (lf 8523341855) (lf 69825364418591) (lf 3408183)) (node (lf 1315079681447600162) (lf 1630279) (lf 128108541542600) (lf 3457381)) (node (lf 4228243495) (lf 5167996997) (lf 140203773485231) (lf 1523770)))) (node (node (node (node (lf 1417373) (lf 136351522422836) (lf 1417373) (lf 1417373)) (lf 3691405331) (lf 5302214727) (lf 3080313)) (node (node (lf 963870386017198226) (lf 138554169589866) (lf 963870386017198226) (lf 963870386017198226)) (lf 105016045559963) (lf 119311441666201) (lf 3244303)) (node (lf 2080595991) (lf 4094042145) (lf 6778806307) (lf 3162439)) (node (lf 100067236438178) (lf 1035945575462789314) (lf 130857655943338) (lf 3424627))) (node (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 8781650092566125297862) (lf 208915598770236)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 14832853147) (lf 3490073)) (node (lf 8191210140627843104918) (lf 1614019) (lf 128108474179749) (lf 3391829)) (node (lf 102816082649251) (lf 128107668971721) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168982) (lf 1794263) (lf 17114833145)) (node (lf 102815008776339) (lf 1135011022429913244) (lf 1826911) (lf 3195179)) (node (lf 3422871587) (lf 11953940561512800755778) (lf 128108608413863) (lf 3318163)) (node (lf 12684992683) (lf 120410416455883) (lf 7449927759) (lf 109961363914776))) (node (node (node (lf 47832447000599) (lf 125358956118106) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 121510330671253) (lf 3449251)) (node (lf 10805813403) (lf 96114251522628260181950494) (lf 140202699612319) (lf 3359035)) (node (lf 125906229436579) (lf 56630687899719) (lf 61030211084387) (lf 3424615)) (node (lf 11745452199) (lf 7315497029) (lf 1144045712696983726) (lf 1785946))))) (node (node (node (node (node (lf 1335443) (lf 2064508) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 15906480331) (lf 7449976881)) (node (node (lf 10256777031044749778962) (lf 139652607492186) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 136351858458776) (lf 188022797295638) (lf 3178761)) (node (lf 12684894365) (lf 140200551866527) (lf 1144036915530088606) (lf 3350935)) (node (lf 1368103) (lf 12027736546106405347394) (lf 13355938164705535475754) (lf 3457387))) (node (node (node (lf 647199) (lf 116560447045686) (lf 647199) (lf 647199)) (lf 33538661834773) (lf 7449862223) (lf 16712016089)) (node (lf 10330428900450345598984) (lf 855787295844155546) (lf 136903761928345) (lf 3178773)) (node (lf 6375858207) (lf 1441184869865881632) (lf 7181459491) (lf 3408201)) (node (lf 32438747504683) (lf 1477224663142154308) (lf 7315742765) (lf 3375481))) (node (node (node (lf 1220755) (lf 136351925076026) (lf 1220755) (lf 1220755)) (lf 34638307680279) (lf 5436448841) (lf 2089087)) (node (lf 50031738724379) (lf 8389107741) (lf 999920078253801626) (lf 3490077)) (node (lf 270365) (lf 42336097181763) (lf 129757741613220) (lf 3359063)) (node (lf 1053937981860438178) (lf 8560262138234951729288) (lf 1135037413930598604) (lf 3359103))) (node (node (node (lf 117110136283283) (lf 128657088397396) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813337) (lf 981902380739608722) (lf 2064632)) (node (lf 981871590655615122) (lf 4228341807) (lf 6376054863) (lf 3227955)) (node (lf 11476967587) (lf 125907840344261) (lf 1071984270166769830) (lf 3490145)) (node (lf 15906349229) (lf 129206509461699) (lf 69826438291535) (lf 126454038577176)))) (node (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 1450156) (lf 15906480325) (lf 202317522370608)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 32439015923739) (lf 122610110881991) (lf 3195149)) (node (lf 14832607389) (lf 1144019321196298414) (lf 23623090256) (lf 3522881)) (node (lf 56628540203047) (lf 127007486189767) (lf 131407546245323) (lf 3408241))) (node (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 11363446580124630417428) (lf 16040730831) (lf 136904768684216)) (node (lf 101715094462601) (lf 4094124085) (lf 1117012018962432152) (lf 3162391)) (node (lf 14966595743) (lf 6644342851) (lf 55531981545509) (lf 3162443)) (node (lf 58827831894059) (lf 128106595147973) (lf 8389501029) (lf 3473785))) (node (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 11437260579666835947542) (lf 14027440332) (lf 1720444884026638398)) (node (lf 10404224882845128286226) (lf 139100906021045) (lf 139103053717709) (lf 3309861)) (node (lf 10805805208) (lf 55530505150531) (lf 61029808136231) (lf 3490135)) (node (lf 3020251173) (lf 50033081294923) (lf 1135037413527748780) (lf 3473791))) (node (node (node (lf 117110136348821) (lf 119861129461846) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 186922681532436) (lf 3219847)) (node (lf 2214830107) (lf 4228309023) (lf 69825364451415) (lf 3506485)) (node (lf 55528357404707) (lf 1026932878649893058) (lf 136904835915977) (lf 3375461)) (node (lf 4228259887) (lf 1053955576194228418) (lf 131407411994831) (lf 139648178307096)))) (node (node (node (node (lf 1638537) (lf 125356405981236) (lf 1638537) (lf 1638537)) (lf 3557187603) (lf 5436465227) (lf 811059)) (node (node (lf 118209782210711) (lf 138553901154406) (lf 118209782210711) (lf 118209782210711)) (lf 11584825526706189451290) (lf 999917878962077846) (lf 3326221)) (node (lf 2214846487) (lf 4228358193) (lf 6913040483) (lf 3195205)) (node (lf 127005338427555) (lf 127008023109831) (lf 130857723322538) (lf 3506545))) (node (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 14966972615) (lf 25502392380)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 190221619118106) (lf 3326231)) (node (lf 12819095703) (lf 11880144576919061954627) (lf 1603340847750348836) (lf 3342667)) (node (lf 102815948431523) (lf 128107132035269) (lf 8389500973) (lf 3219847))) (node (node (node (lf 46732801122323) (lf 128656283091016) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 1794261) (lf 17114718399)) (node (lf 120407194837147) (lf 139100905971869) (lf 1135028616763703452) (lf 3227943)) (node (lf 3422855203) (lf 55531042054213) (lf 1612349146650951718) (lf 3440987)) (node (lf 7315234853) (lf 12175256455500821782594) (lf 7449960527) (lf 98966247473176))) (node (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 8120639513) (lf 14832804037) (lf 3326211)) (node (lf 4093911069) (lf 34638576148527) (lf 122610245099727) (lf 3424567)) (node (lf 1315106069726666786) (lf 56629748359235) (lf 136355080093896) (lf 3506533)) (node (lf 7449468967) (lf 7315497035) (lf 140203773452495) (lf 1638472)))) (node (node (node (node (lf 1679517) (lf 138550545711156) (lf 1679517) (lf 1679517)) (lf 3959840803) (lf 6375989323) (lf 25233924152)) (node (node (lf 963870386419851410) (lf 139653681234026) (lf 963870386419851410) (lf 963870386419851410)) (lf 103916399583387) (lf 136903762043033) (lf 3260687)) (node (lf 4228112411) (lf 1441185969646010416) (lf 7181492323) (lf 3211591)) (node (lf 126455515504802) (lf 1035945575865442498) (lf 1941613) (lf 3473779))) (node (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (lf 103366442524820) (lf 1712209) (lf 16980484317)) (node (lf 7969822190145161576584) (lf 4094074925) (lf 121510733373595) (lf 3162395)) (node (lf 1318945) (lf 13624729795) (lf 130307497435301) (lf 3424597)) (node (lf 129204361715875) (lf 128107132035209) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 10182836931263069331474) (lf 117661971955796) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 101167352037526) (lf 1761475) (lf 17047716088)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 6376087639) (lf 3244331)) (node (lf 6644097059) (lf 125907571876035) (lf 131407143297191) (lf 3375457)) (node (lf 15906218155) (lf 129206509478091) (lf 7449927727) (lf 116558433779736))) (node (node (node (lf 47830836371475) (lf 126458467762266) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280857) (lf 990910679573102740) (lf 3482023)) (node (lf 10537361557) (lf 105015911309487) (lf 140202699579599) (lf 3391803)) (node (lf 125906229502117) (lf 47834057990211) (lf 61030076801099) (lf 3457383)) (node (lf 12819226795) (lf 12249124497688531386436) (lf 1076488969238724782) (lf 1867876))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc3194a6f889629b60a4851494d70df43a6c4850aa21dfc3a64a698ad6158a3c9c7950f25299e1be8a6588960e9a531c34307d929861a2898f8c3a263c2354a5f89be1d0e1be8a27148a1212377c7430dde08b252ec2eb0c95296e2ed837d12f6192252cc07d04d6283c1788a17049d295e003800b08cd295612788e504991a7634e802a94a70df424447ab8f56289a528c4e31451293e4a585108f571eac31247678ed21d9a526c4df128923b62d186328f7723b42c3467b8cf61eec319496392c608aa525c149141e29142884a49857218da523c2ad0c6d29164bc875e9487185c2a94a418c1a1f1e3e3878d8f921e3251fc06d018128f64c486489383270430f4a3b8a2228e631b8a3792561d8251ac27d017d28ce2e9851f0aa128c6108822a8efb0a0c03682848cfb1df433e87cd0c9128be51387ab0c3928b61c8856f09360f22515c49b0c5d28a60a48510944f112c2874a2585e226041268a238f9a1bde3d686f694431f3450fc7ad0ef928763e8868108d5286e02d8a1294330abc14a4a178e9e1da437c4a158e921ef43cd48db86fa0d5c24288db08d5284e4d98620928b09dc0a486210a221eae4a287aa942325e43d34a0f80fa121a506c5d50c91282e23280e494130dd41e24a0791621dca4cec99d0a65281631288e90a65280e0cc8568940306642b249ff829225c2327c94b0c9d27f628c853293f7052419049f9921208ca387c2770c451a0e341870e8d0b1f1c342876f0a6527de2f0855093eb17544f849f38f7e19f43b9853293e313a4324463b88da256c31d49ef8432093a457c63b115e1dca4f6c27b047927ae225860c93d3112c30a49e78bc2154a4f2c06d0485278e0a480a493c301f44efc2e5049d27762d486328de716a431a45ab8a3216ac1ac85308d731bcc3e486b893b7013c12049d9855a08f24ebc5d10ac1275628c85a10a61274e00286d50cdb1edc336468f8d1e00aa0eac1d513a3074418f48c58036231436949cf83aa074419348bf86fa112c306878d0f9222fa4e6c211049d272e2c6858707ee0f5a4e4c05b08dd271e1578320938b061c2a949c384e6084c157822a8d1b1a3400d49c191621eaa4dfc67b0f76260a4dec05b08d926ee1ab8530937309d431049218cf61eec45c48cd924214c2335c66b119926de1be8484936726cc3d849b58f8626ce340846c9363016c11647998f3218624d7c1ab036212d425980c7019a26b61ea83d11191193e175864e8e5f1ed439742dd8676100c1b942db85ba007416d49ab82ca095c12049a9881610242a049a7832e15924d2c40d06d9268e206837291ab133446a49a1871e15824cfc2730c412676474861c933724f430e472b8f2a1caa4ccc59f0a81265e0cc825e932b137c2884993830e09324c8c2fb12a1244648887a8931f247c3d4498d85e2192a3a3c6850e8e12124c5c633131324743dc4987893e18ba4c2c4e91301260e161863693030bc4326497f86fa25f6274895112f72434242474b8f5a1d2a4bcc7c90e8d25de09f80be8e0b1a7c3c4870492eb147c351c37d0aa119e601586790d45182619286090a2525ce15c829492e3112c289496f8ef21f24392496d89be12d24a3c94708e11cf639e87bd0ec1179e2f3864892d709ec31749118cf624424b4c0e30555259e48e876e92cb04ec101831292c7257431b49618b3e18d24afc3690a81257645786ec92b722bc39f49598bb6255e28b855092ab145c2ed855292a70c0c152495189d219324a7c3910ac12536324894b923a1d7a4a4c2030065251e39f8515128b19f43b148d991b21f1a4a1c70b0dd71ef437547718f7a1dc235ec7690d7925061c88496927f1bcc3e48708927b19f43d546bf8f6a1afa49dc7ab0f5a1c32360c7b70d8124e62d788fe926f12142128648926b0b3c15249338a3e1ebc3bf8552926309ec12e492f856a18da496c5c5004524ae3de87ba925319ec3dd8636924f126431746e991821ba2492c4e30c99248e484822a8de31a0c37846818d021d0a490c46f0eeb1dd43ca87408ddf1da437747278e4e247e3de873c923b1f243e3491b8aa2246648087a6922f23a431149158f561eb43c846d78f4a1b5a37ec6850df91cb6340872c92271ebc31249118e7a11ba487c383090a109c2a8490d8e961eb43e647218f4a1c82276c4ed12170e0c24249098c46239e47386ea920f09ec12f4905872215bc2b246e18d8a1e24370490384260ae411549018f921de247fc5170a6523f60f581b291f70cb41fa83d706ba1cbc3da871491f315142a1840f06d923de21c88ea91eb17e421c803291e7070c2ce48f18a3216842c348ef8a3216a42c248ed8f721e0e3e4878291d7081c01948e98ee2239e3de87a891cb020c04088b68eff1e543bf48e3809e11b2470c3070a02196a33fc67f0ee9237e03e824e91bb0d5c23548db8e8e2366342873a91af06042a348c7800a05cc46348d58996008a469c2d3117923462cb859d03ce1a6e20380228d1f1a6c337c01b0cde1a3a467c5d30aa52336334800491970fac2cd48c9800a231e00d8669118b1ed434648c38c4609343d388c18f921bca45fc7790aa122f62e085bf004522ee17d864a91730b0c31a48b7831a063c45ac005005619b43db869a91671a6c01548b18c6622be33e87be915b09b431048ab84da1fca454c263047a229e13682731015) (ReplayFast.packedGroup 6 0x21d25cdc49b07952e66292869e9287016c585894304592e5e1578b9582860c825c9c07d0fa90ade10982b70b1b017411643f78b0e0fdc2c64b858a8a15040b28b84972316c4224860c96771f343e587d10e7e1a7c388876708d6146c28e8519096a12cc2878359019a105c59d4b8f8e7e0d142374b8d889617543064b8b8a4a1c4a5c4c2af04591116222850e970f15142a08b8583ca06025c1c09104b92e0638e871496ff112c42b4b7d88962dba5acc7cd0fa21cfc3a58b590d3d2dee39e846a96f31d9c287494d8bb625345134b7786ba017c356871a96eb0d140b685448d6b19cc35a4b73833a002c0b288f896e324343244a6b8a3e29aa5b7c56b0ae221525b6c2fb049d2dae28f85e10e262da63e5864896cf10e41cc4b658ad615825b1c4a307812d86035847e96bf169c3374b5d84322d0a5adc0cd11912d663b38485168e143a5abc35d000a1c6a5a3c333083211b4235805707460fe45a34b558a2e146443285ed10cd2d4e109871296a31b9c3c189af0b0d2d3e24284871692047438980cf169b08545a5c6710d852d2628b851d16812d1e1ae87150e3a19ac29183868d671acc34e4b458f7a2d0e38987ca967f147428d851708d611b41ab8057167d2d0620e8b3f870e00143914b3d86b211aa59dc3d90ce21cca59cc86109be217a59bc6c11165221e13987f090df221c27184e910dd221e43d84df110d2cd610c824c966713fc598c50100652cbe216843707912cb617282b5063d2cae0e18ab696531124221868e84df1fcc13787d4964f0dac2a34b25840208140b54b23832e15a2590c0310866167439c81c4963f1f9c54f87dc963b10b42284b1b886e0e7a4f3c51f13cd2c4e5898b1985d6193258bc7bd141a20c258ac5d30b092c4e4c088228f93146429847bd85f619323dbc43b0c06141e016850a8a07141c01785028f6b04e404d47ad86ca0f0a3d2c139013d1e8e3f9826b0fa91e862d185af11151e7e3f1807d10551da600387688f3b292431985af102d0ece2b18569076615e23cdc95d0c691e6628b87128f2b165439c85ce8f1320cc006816904b51db62a3870782ce1c1a3b4c0670ebb090411f81e303051d6625087558ade18ba3a9c4a10e9f15c431747398b2a077c2ce470783b6060200dc7070035001638380048da31c1c36846b78e0e1ada356c7070d5900ae3ae802a8ceb1d7433a46938f121a4a33bc7890ced19ce3c486728e6b1e2439a42238f4a088a338c7a50ce11b363d286cc8d671e94359468b8f4a1a2a398c7b70e611b763db86dc8d971edc36546a98f6e1aa236dc7b50db51b4e3da86d28d5f1ed4357469f8f5a1a7a389c7bd0f351c463de87548dff1ef437f47018f921e62373c7c90ea5010638880408dcb1c4438043378ed20cda07dc76901f51b1e3b487588d4b1da43a743ff8f2a0ffa0fdc79503f518663d186188d431e8430c469f8f3a186234bc79f0c3114a63b6852887ff1ce41ff43378e260cda111c6e7044507ee37281fa81f71b1c07d40418d4a0102015c6a100551a4e34f802a80371a5c00d46918d22006a33bc6930035001633b80048ceb19d400246738ce60012338c67100092c4613a8a1a961f174c4ba43118ada0c42586c571145523f60e688fc9517100c54546698a2e1484291800502ee19a43da86c89617052413883209613043c26d8b0780420b82582c7cd12a12c0e1cb856896030fa42ca4aff849a288c3254afd87d217bc2ca47878f2a1e1a376c7ad0dd92bee27788608f0b1ef43c24af98b761654201854095ef04d41524af583760a8a34cc69900552bce1ef859495e3077c0e34aef83f207dc126469580361d7434a4aed89de12124cdc99b0f212bae2d186349483112c52089f095d324ac3a44abd957a1832573c98911d92b9628b88628e0b1c14015466d8cda001238cc7a50e312b8e0f781ed04992b860e082a28e2f1edc38b4adf8b42219a56ec04501fe01d256dc16905452b662e88ad786ea158256ac7c70c1d2b4e03e87de95a324345074acf931218d2566c1db05452b2e0c685230aa52b262718ac78bc21922562c1c305452b0e48c861c95830d1421f83c28f1b18343bcc78d0ef12afe3078abd8c6a2aee495878e95730d9c2a04ab785560a8c08088d08d0f00ac34c86868b9316e42cb45c78b8e00842e4471d8f6a1c7255ac21905f60a52559c19904c12ac600f801d0b950c461c78564861f0c44016830e94ef1efc3b18a770c6d29d630b8a750c952abe18088f6955b08040e34aab89a2133c0114aa989ce144c553c41909092a9600f802105b12a8e13e8091154a02fc1da8aa2954b04140a5812d04b92a8e24b825d04be19644b24aa182760c4a54fc44b0ba6168c3064a9d848208f4085807095370ad44224a9984322a5e172824c8f371e6c30c4a95842608444114a9386ae2a4630c85310cfe1e7a547c4c706860fba546c5170a32224a34cc7b50d312a2e19d83ee942b186450a8484951300ac042869f0f121ad2543c21304551dd623587750a692a1618182608e4f0d5c1d3872708d52a0e10888de940f281c2984a7f8b5e29fa540c95b08d51cfe3d6873e94ff0d5c458c46b11621cfa53ec60d14f719ec3c747738f5a1dca35dc7ad0d7529d653a87ce94f3016c4da89828e531eb43944a7781ee144237dc7110df529d63bf855094e7145c2d789ba94e3)) (q (ReplayFast.packedGroup 6 0x12ca67fc131013533f63df88b899f70df4382c4df09090bf638282fc89e301ec278848699f318a41e54c9f993e187267bc61d0f4e24744924cf5812e0982661c19f040a330a679c5e10c950d2e1a5851b0a6933c621f83c499df13bc2434ced84162ca2675ca37130533a6277864c99cf137c2434ce58be613ec32d4ce3811a0a1a670c203033d337e314825a99bb24ac3854cd983ea336266dc15d02a608aa462c8c5032133660f6831e99af285c2444cd5843a1c4a669c349119133461678242999f0d442354ccd8ece29ba494c9290e15332e225861293a7274c0c949d1857e2744115404180ae0102664c1c10555331e6088010998b1b340bb4cc383fa165a660c207062932fe0e08305055532f60e382a89977084413282ef0106093a2c6c2c10b1924ee310893b0641271e13282e5138d32e62ea864a996f0d443384cb589be283a659c2c300b632c611686ed195f1efc4c14cad8baa23c2655c19d0ad132a601c80ce942328442444ca789c6193425a82e301860a92381c6770e051ba6374822c994b0cb41eb4ca38106121a622c05b1889244e3bf89129943187c64fc7010f4d2e5e1748b9681ef0c9407b831e993b0fe42354c9b99360c8407a846c993703e42364c998ba2194264bc20b15de183a64ac2b50c69324e26f8a26992305cc15f822a991f07042cb4c8d85e20932645c91f0e2614b42354c8980ee04fc05b4c8782920c84386893d0e1d321628d851d0cd5320e161822c8f371e6c1164c818f7e18d263fc0c1017a31f6095814a98f70f1c5fc83ca98f305244de873d0a2131de2b7839898eb1f0c3b38a6c98e71f0c3b38a2898e32efc0b9817100ba31be1ac8351119131b638087b898d704cc1864c0f981e0c82634c17313f9319e2de85bb0045319613f8c6380da08fa630c96f0751317e1a0842b073d31761c083831169316e16a82d70045316637d861898af0ce41cf4c55854a07741554c538c1a245648a861e98a30a9415481ff15e1313e3b8878e989b093c12882ef0d31312e29986170455312618182a2988f0fd41ad48c782e2231a18bc51d042a1c4a093c5af0a2e176c624864b024e15443bd8a1f12561e4431a83170c1d29ee13d825a824f176c6248649084629ec3258c47024e145c2d786790e46281c211832b09d20e12624c5af131529ee62485af14f531262ed85170b5e18341d18a06988f176c2d781f503de25543bc860e988b0ae43774c4389fe17dc32d49b982620262128c24f03ea0942467c51f119d239e02d89b911ce08b2620c155039e06d261fc74b091130f63dc86e7096530ee37287c4987303340638060986f082c18f4c358a321a7a4d8c271136130ce19f8431073130c63248a0d0bb6224a617c9d512ce2832496c5c3125930b628f871298570bac3268c298f9624ac4974c278c62198a612c5b50c65308e15d85b70c6930863a5873f090e028c2364c1f8e7e1d2c3b3846d17a6121a60ecc170fe1306e2b58542983316cc3074bf197e2165a60bc2b7101130565e48a4898270df41d34c118d161a42607c6830ed530361be848518171c941d3411b8a1e046c28a4c0988920ff43064c078a4a19c2602c1470a212f4601b8086978f129c3a742b7856e29243dc891d05d62f444a88bc69807112c3fb4c018a86151c2b8836c97f725745244bed92ba08b25edc45508ae21ba5eaca49146e143a392c9790e491e662b5862e856f201c3cc87f9056e138c2748bc797b61ff259dc27117a90ade15782eb042619343e586ff0e220a4c0d282b70ffa12cc4d783cd1006166c2dc8b3b0ffd0ade175864d0fa61a0c5f68213055e1f2c37f8293052a1f3425882b717b525de05e80bf020a052a15bc74b0dda0abc10984851782121c34f8333023a058c33686710d621b0c0428265056d1e665e384690cca0bac109864d0f9a1f2c3e887d30dda1d2c3b3868317da1f5425284570ffa2fec3f9827d0f32005c3fb844b12ee2f125fdc213055e0bac37f8295019a031c1498265144a2a1c11681f102b6073c5fd4799894a09f43aa874f10021e643ff4bff8ade253a5fec71f07091d562538754946b024424f8a3492ef121c289807712ed2fee03086a70db619ac5c581b497f310ac2274bf7802e03025fac54717e71c1c2cd4bf18e0e150a5f7c05d08d92fb61758beb855e2c2a5f4c4470b4a18325f3c0c709692f9638884b897c7066c2b44be1832a096a5efc56d129d2f762dc864497b711743fd4bd9910e1882359cbbf0d652e2613a89b900b61ea43758b8897af16e42a34bd58426250a5b6c21916d927ee15a89fa97a7028c2884bd189c629244c4864c979f0f6400d8736979b047401e80d09797049c27388b2921324241164bc98f861d9c2884bc789d22f1622a87fa978700dc2434bc1807a121a15bc213056e08b402b80d0977f015c23649378efe1a5a279c4f3126d109621284848bcf13cc4bd85e6977b176c40c4bbb8baa206a5dcc73111652ede28e851b0cd92ed6274848697672d941ca88f897471a6434e867117461a325d8c16903892ebe338811d0d8603424a1c2af12852eb617288368ddf1bbc2364ba78c421ea448f8ba697570cbc3894ba98d321a341ac8470974f1a6434e868d174619c45d2c05714252e8e1a6846a8d67093c57786b3010d2e8602b846e973f0d5c29b46e181a21b840da4b9d8a32) (ReplayFast.packedGroup 6 0x20a23bec23d0efa090a379c5190de616a43dd4d738bee196c21b856883b307646b94e5d81ce008c09982d1036e0a8a687c2a9054604cc6874e5b82e623fc0ec822a9cb3041c6314e57842609cc6504d6d8a3235b272ac2ab1ca704040734e5183ca090a727c4fb1c0d39366be82609c972aac2e64e4988c20262723c1e31c8b043c16f4e4399ba3252720c14309d62f2271fc56f078a0f0425380149c7b22f42cb4e3b85a60b4414e802311aa0f942634dd784be15946eb85629c730c1415182010cb52bde09d8af69c6f08140ce4c0b981612226cec5db1b3a255271ac2f10ca138ce2cd85950402071260cc20d183138c61728e2f84da2952716c08500be1aa43584e2b83fe0712714c77f0f9e176c4f84e2789d2296a712c431067e0fb2711c00b07ce071a710c09504c1387e004809a9c3b17e432d4deb826237aa70dc5a31035386615a880c9c2f15b42b14e1581b60aa2709c81d04da202a708c4430c19383e0ba81911c1b1b4c3644e0b831a05d2654c2c5088f083418f4355888e0d541d34121896e12cc0908ca89c13146465040898112003251eca3d0c65381e27e80329c0b2dec5134e0394ba262464a4e018336158a36ec7130f96194a15ec3451ad503ee4ee87c10f0e23c447787b90dce1e4c3df87730f8616a428c8a070b5614cc306860f06a205540e7844303d62ca445986dd0e6219b447e83d7019a01545f382bd0a1a03ea6ffcb19101937f610c8df29bf7203410c880a9bf3137c28749df84ca277a6fbc5171beb16bc6f9cc6d0c6537c609b830c9bdf007426d4ded8b5e21026f5c04901c937a640587d7101a379e13582e513f537962d78983102d29961ab8a6494e7204440c8a73101d378e6ef88649bc3145c2984ddf903226f43f34d259a4a2062214c4290802113a49bc9371465278e02d827113c537761558169033d1ae650a861907060e0437d8a54814b0994108807d00b6052446f86b901491ba637488de9bb70f1c1e4840906e537662cf85950f41375e09b88f69afb08140194c6999661f82473c27511cd2ece22a8d7c950715ac5d945fd84ce2a0a2d6c5ad18d117ee07f802289af17ec01885fc89a7134c00f84d6969f2f045a74d398c2e34e26eac6471839374e2d78abe856f191c15b4c45842631125d9cbdf1765353e28c8d4e996709c46594b4186622d025a4c33516912c8621d8b2093ef147c4fb49bb8a3226ea623c32d188d2ec60fe8bb09a23059c68849b9809226e26e8c3450781373e53f8824934326840194cff809233fa6c5c4eb1b15373613e8bc69b97139c24242fb85f62cd26e4c00702fa2a724dfc9bf0f95371e1618a3184ca28c26e2c33d08aa0db2606c4e91819370e3c98b8c9337266c3064dc1893e36fe13f862e8f1b112c2e9878d161d36f6181825a9b77024413c825e8c0f2a74303800719c1307e3df8c1f0f8536e64df87489b6f0ae431a4db585e234b2490c9210f1d358e28b8d629b6701dc6734db182ce060a381c2cf0c890b2638182c88d0f1a1c0084daf838613d26d6c1c30b2d36ae22d8455013d27be17289ee9b530d041cf4da7800e059454e4da586ae281a3c5c51d02a614ca2f5c78b0bd5368e00583989b4316843074d758a3235d26cfc16d13390dbe23f845906dd367651086509b3718ac12e4ae995d218ca6ccc1d303b20c9a1fdc3fb0a29365e28b85529b2b06140b54d938b5214643798533055a05b411e4d9182ca060a6c7c5b30d19363627189809b17048c2434d8986a611aa6c3c27d0c5d34861058d209b0b16dc106860e884f0c540b482aa884b109c21244f392f224742794d8382fa090a6c0c32b091135fe3e687cb0e7e35664958d5908d526661a289989afb118403882428837106c213860c9af707142ce4d79846a151419e88f89aef15e42b04d758b422672303c24100862a72191c607064535ce0e9831e9ae31874474853495872b0c5874d6f89ba289a6b6c5a90a65281e2d78a069ad7168c4584d6999ba0c826b3c149149d359654f878f125623b2627c44b06ae183462785309ac70d5c5034d61968633a26afc3990ac12b5e56b84849abb0d142a04d5b818202fc021809e9ab30d144cc86329aaf1d1c3d34d5592f226da6a9c3c918ae0f2a6a8c2cf0545353e2d0858499c3097c670825c9a9b00240384d4b8386166a6a1c241047a042c6a14d49847a351e16582cd00453516120823d0a861514085840f1a87079c011478b8cf21e2a6a0c27f002926ee2d089ba9a7f119469ec46300191086208810f0045047e38884b3096a1934210811f007203c40fc86930d3a22cc3628671176e033c10f87129a77158c2b0838b0332003269cccd5043619c269bc61f11d2275269ac06700de039a699c05d180a34c639e846c8e6b0f6439a86c49a5f012c3da4d2d842209941264d2b88923422694c25b04be04dc04d4c5f8796317c1e34d27808e01ca692c5d31035348e120804715393486106868e9a3f0cac2424c7198e211b268ec40f06dd29ae2e98a6a9a37189c5c34d1989de192268bc519193d345620183ec990f09dc6434d1382020392688c1db0389343e08180e69a1b09a410889229a1717b42b444f58306090a17ac4f505ea1942684c4e90a1d231e1ac8351118d341e487838107b60cda682c4890846121a5fdc07d0149240e5fd89029a0717c46474d01879a))) (q (q (ReplayFast.packedGroup 6 0xe6278ec845108234dc4234f1b84e609944194f19983a20ea78bc89110da227c42e88a51e2b14646d2425584aa34fa771c0451dc53c4e024809b1dc60302788c7a10c693c3e39f89bc9e1b007c01082de875f0ebc19c83709e030b0c40b425588ae095229ac48f07310ee63d08f01111d095612a800b077214d429e8edd1e0e00cc070813b098e2a2c1f281c306da165c2b686029e0f080c782c1bd02d53b761828973860e00ca29ac3b904aa002c171834506e60b741b880211a960ebc29a813b006625240de830512e63b7426e8eeb10121ffc32687cd0ee614c43d08f018b42227276ec7031b2909be137861e92e706f426e856f02d605b44b9864d0f9a24f476cc61d100925ce448889f1ae2228a29acd4b05c63b7426380e1054200cc4a48207060a05ac591816d10123bac3ff85351db21dbc44e8973112d3b6609388008773095478283af07760ee41a28f070a7a15b41b385711e022a2c784803302763c240198137092e3b643324f0b8c9a192c2ed84f69db33c24019812d026e0b8c75e81a302d606e401186670c8a316c156810b0fe202e476c891f0dd63c2c43489c90fd53c2e54a8887045a1f5402d87f89e13081c0ff85969e0f0954005837305ba3c0c00f800701ca131c783845d0a153c1e00380e50cb2131a782c00b06e20db429e84031e033c04781c13b0266131a780c03312923bf60ff816a9df700bc01883129dc703fc072429b9032204c4108e29053525ce48e8cf284ab115c12a4779842625ca1dbcb0f0ef22a7a14dc8191026206c587880e84ab0a6c018802f00163b8c29e83b707ba0fa4600836d07720eec2b682549223244430e4255800e0b8c333864518b60c34742816b030e096412a8eff1dfa21a477d8bd89dff02f405f810500e93bf677d8bd9108e1fac59d881c9df71ebc3d9877f0d063bd477cc8cf10053bde28f85529deb210c40c8beb0fcd3bc641e887310ea39c44094ee990ce147c43243b7853600c401783131dc614f414d8031005e002c00382e3068a13ec76d80c301ca007c00e80ff020203f43228c0106da090c1dc83bb075e0edc2b6843d0ba217cc0e4816b030e068c12c8255017e201c7748bd90f521bfc3d487af123e1dfc6f185530c2e147c54d829510893b8e14d8031005e002c003837305ba007c07283131db713ec2634ed7911621c4444885306fa27da14dc4570535279e778885a92cf13a443844f789d221ca14dcee31dae002c17189670ae214f42b5836d1db6100c26e84f71a96198c322829b02d6061c4008a6b0bb619443e68a1f13ce155c42b8ef386fa21d2535ca6b10f53bc64528879113a225c776ce29161d2c7e58f87e894d7217444f8a6b1131259e7718ed700160b8c1a2837305ba0dc401084091a960ebc2b78ee709ba13dc7758c2712ce1c0c3228185053605ac0c388091dda3bbe445867d11113bb66ce880092cf229443c889d111e1684298896713e93bae546888b0a3e2222774c89b1ad621a2773cd4b09ae10f276dc45d0a7a3b5c005836d1db6100c6a584c709ae0a842ad816a9dcb13a443b4ee39dae19926b8c5191ae13b7e43889d510e93b5e018800b060613ec76f86671dae15c429e856b0346115c0b5836d0542100c2634ed788ae002c27d82dd0cae3b5a770c85f1ad621d276fcedd07ba399276ec4c7053a191276dc53d00160db42018409098e10f4150839d0aba05aa76cc6f50f52187441987eb0bfa21da76aced510393b5e22b837306e210241d7843c9dab202c40d881704da34da769c2d300453b4645b824c9c2b351c70a4ecf826e04c41554ecd84060c52765c1310092027a489c5a10a322a4217cc9131b2d0bde17b82f9116524de28f89369d93167c44882dd0b2a168444f4ec784421c02762c5ed0cb526663c9872b0c1a26641d34cc7828e05246634915922a27a25adc0c716b53b0e101819c9c430b741e24b319d82125627f86590caa2cc40cd82611c4212545914ec188c23b0432d8eb315663ac2760c30906163a9c7584db7857236dc75fcc3b05293af61848ebb861600ca049c30b01260982759c0971d31388667a8e211d323acc0064cf5861633d275cc2c306413ade00b80b89d6b1c843484eb3872a15a2475c43b027623aa758c45f00193abe2f885ef00653ab636686909d57025c1858ab31d53117c230800c9d4f066401985f7160524a615a892913f53a962f9865a9d472a740388ea1803a060a74fc42b07313a760be82409d37066c184825a9d3317dc2fc80329d2f005c05f4e95802e12a405e4e0d8606196a0f8c15303e2073c7064a1194221872749c069047d3a461618cd904562744706c1931c1a05da4dfc2f10a9a26fa747c59d0e722ec2746c46500193a2e13e801495eb0b4457a4e8984ee1fa2743c2ad055e254c42149bf937e192a742c1dd03913a0e1848e1c8cfb178433e89e69d0316ec2b58b650ac638940b4859c96cf158c5b385649cff289c4274e7d82fa151a73dc015078506fe0df8032856f0adc4094e7784e639da73cc17905aa090a73bc61f0f521bac4e14e758a3e3282739c5690ac615b41cc4e718a3e395a737c1990aed2c9e73782d505ae2c9a737c2431cd611e449686449cdb0aa409980e69cd701bc1214e698ada2682733c54706d611dc732c6451cc70b4c16880229cc30b4c4964b27804624b45934e5f85e2) (ReplayFast.packedGroup 6 0x13744048801141a3f143e6472d82962fdc04d825d10123cf4400851f1f8a1f3432484dd1dce37ac0c388cf0f021dfc3968c1304221a5a4b7c3af08ae14f460084090042007c22e86610ae20e7479580e503e609541a28e8d12de117422b8f2f13ce3b8479e8ef315d6381c53380e1054a0aac1568f3695d7389c42b4a6794ce0ab422b845d13ce3bcc5758f2e9e6f06943dd4aeb9f8a1efc5754a67854a2b6c2618ee71bd525be22b857108ba0d1417082a3054a0694261865b0ba225bc4018f271c0e0b0c3ddc5a30f762baa4b7ca6712de3cfa703cee90a3e35ac44b46618ad615bc1b843af8cc215cc330866508ae0dcc01081f3030a0ebc16e846501ca09547c38e0700193c86603869c98170bc4417466188ca00346058f3708ae15b4795853d01ca09546a58e070cc13b8677088789c0f3c847038adb1ae637aa79bc465001a039432284570ada3cac29e82551a961994703ce07055605ac261855b0cb53c161618aea981715dc07283671cca199a566c1c3055517ee6a38acd1e6d07ce22b80e504aa07cc20689a31a8e14f415182a50486038c7ad85fa816b090c05a823c83e7039412a81f308ca1c0c1a28c0b06e60dc400f8f050ade00346a58f43055a3bac1dc87ff0a6219fc3e08f11100d3d0e15181671f713c8607084fd1e95302e072825503e61194381853d1e0a15ac2b88c01003e3ee43318703068a11747908d3f1c0e05ac6058f429c0f0a7c0de8f4b1db6381a7a1c1a302d22c9415584c30cb5302e498827b00ee09040278c0a9de721946b5889298173bcc44b88791816216a779cee11de621944268c0b88960df46054ef388de1d043958d6b1de53c862328b169e0b039438186669bd73c140194b179a9600323bacfa1106507ce20182dd1a8e14f415182a51e6e038c2fd81b71e4103967998fbb1e8619140728aa51e89039622b8fbb1e663d0c0f9864505ae316c20182d50c521dd412a83710ade37ac2b7880908ba03947758fc7162e1f3434f87f51d9308643f94deb926229ec03b8deb030e36442638fab048213743db804f1d1e3bac7648f3d18621f343a58a1f0aa63f365da88729d930d14448886d1d9223327e5cc1d0fe93f26772809a9f8f13a43fd45078062141a79ac19b04b503967c585951c66166c2328f35005e0392799c45703e615c42b58775068a2694799845d10121fd479e8a5d0f9a20047e2c729143e3bcc7e1c9f70fee0df43fd4fbf92563ec27ddc6630eeb07cc7dd87750ad615bc22b83709f7719740f94f478c5233823bac4570ee93d06172882e8eeb07cc1a28fbf06e60b743ba8f4110c621ac7a388649e83201c540ca811f691dd601084651f7605b40c181670b363bac7a0888f0eea21aa7dfc34503e615c429e8c0108ba11947dd8fbf1f8311ac3fc4fbf8e821cfc39587bf1f6a299a7dec27d04b93eee00f8f0d1f73090c11e827f00e13ebe16a8fae9f6f11c43fc4fb58c6e0ad44c1880c94cf225c43c8a6710b53ece15a82c310193ec631b86330b462a6a7d7c4651ea53eb603e8b6c9f572e0c30340ab84b602ac1304fa985d620e27d3c46b10cd3db63268f6d0bc23dba58bcb17141a2112024c04900192eb65d6884a9dcb04e47d348a39dca228a7d3c131098d3e96274883c9e673cac1b68f330b2a166c7c5801f000e039401786029de7224c42b8b7f1de60e9a7d1c873141e1f9a7c2c0331f3600327a5c65b1f0a131a0f9c4571e95074e30981d30c1906d614b829503e606d27d0c825105e20c4561882898272094414844b18253e7e32a8f909f3b20944db882e98272094609882e9eff3dfc69f4f9b832a09827ccc86510be26dc4264f97964a34fa756cead02e93e5617288269f2708643894f9180662c8c0064f8f810231727c6c0430019039607281bf0876131a7c5c5950402166a134c26904ea1f627c4c02d0c053e1e7628afd09fa1954685859703fa00ca7c2c43515153e0e3d486ff05213e0617888229eff06fc2cb4f7d8372166a06fc13101be09840b4800c9ef73b8c1214dfb952a37ea7bcc26104b609e46974f7790ea3db44a84f7584b600340ca80329ee70e042424f71833609827b7c2eb10853db617588449e8713244d149dd9e8618dc4ee8a9a9ed7212440f8beb0fd93cf62ed85d5112532f617f8cbc9e773cec79e886313aa219a79ecf3b1e7a263c4ea889a9ed306ec2cd4f6789d221d25cecb9d10e13d9678481bb1ec7165c2cd83e90c053d8609b80329ebf168c4184f5d93063d527adc1b700190ade15b887a9eb3084c14c4f57944e213212ac46304a93d56476881a9ea7090c11e827900e13d4610988e69e9f043408782429e9b20f403e87da9e7f227442d8879161e225a12ac4571e7e14f412a840d18023d2e1a28805131e1fe27a4c279048130ee15c8a4918760a4a7a3c517140d3d1622b83729e8724bc4204f41877218cc3df87730a621ffa79fc4571e72095279ec863131e223279dc7770cfe1a043d7861d08d621a279cc46313453cde6a382429e6b15bc3014f339e560db40108e3299e728846794f3199b63a42797c89f114a21746b288989b6f084c6db4f2d88a610f25ddcbbb10413cae201833b06d93ca62ed8842856f0adc41e4a1984262862793c819101e359440d4f25983a212a5c4c21317113c8e018830c9e430cec0064b8d90a62e344454f1f8672)) (q (ReplayFast.packedGroup 6 0x5c54d8e039aca1fda1dbc3b710bd2a6e42b886710ea2a6c1be863716fe1efc3e1873f0e961d9c23684890a2a013c03b813f016e4162630cc610aa133ce4838931030e0b8c67988ce95d72bac43a4a4188ba201c83788090aee15c42ed8fab20ce167c83c8e03148220f2701c59f0bb6380a83ccfe7147941de0be8d3ea0eb0d5c42e4f639ec6241c53d813720e73c24189506fa0de201a393c37d08961c9a837c7f50ffe41bc2d78c9520e31efc28b8ec90d3d41be2bb827b0ff241b681687bf0ee61cfc4edc93908da05b44ed4ae7911621c457389f4a0d71efc497506982ca00322f0c87b0bc221d2832c8670bc221b2830ca1f0d461fda2bbc5771009416e01b82b50c6e1efc39f87b9042626f402e87010a4619c433686c30d221ac406885b71ba602127bec8d5097617047be4ebf85ca2cea73dc05d20111b4636881749ba7086415a8c9505ca3afa465c20b0bbe374a0bdc5c502f6151a2bbc45d08ae199c46585731f564184832857720ce24b429d85c30c82416c12184c7151e01a421484311cf5419e23284630a8e05f4006506591aa18fc0bf8546a0c3232c30e90610f4d0a361468ca0a0c341843fa50639386206a830c8011006147c7f687f093c71fe43f889e30fa9417e41d880d13c61f6a82ec43507dd416e322892d0a76416a16cc92d0c8a151c0f182d8a0b703fc121505982921fa282bc84310722114587883ca0ab35d4420505384da20c2828c5d310e52fee411883d17f61f6a791c02f1e45413e184865aa09b0c2c32d4da1902e34946d048cb8cce15cc2dc86651f56151c7ea87070b360f942cb85f51196221c0b68b010aee10a422b845d098a12ec1cf8bdd17b239ec15681e30cae1ea401186eb0066041c09e808d1bf608ac3f846e183c6040401141eb80720c7c19081eb022a1b82825c5531111412640b85171031411e10b8ca0a08b2104821c8432083145c650501f86a2407a81fc279013540f6017802d0bfd40ee4218839107a2b0c4224b018be62c0273dc4ad1cf52f2e29085230cda31745e58484962b147c58a503987d21ce281bcc6720451e561f48794a06b0e0c819c38111c938c610c8e30a06323440ee82dea05f04b409b80bea05b18cc31b82b51bd940ae5388888a053007c2088a0aa04f21ac4de881ea04b098401981951a7d408e78490218b2e34442a3501f843e3fc280cd01910a540762aa82490e01406e438882d17f61f9280cc889136e21c280bcfed101d4056432885f1e7e2132809c357131d2fee0a48bfaa0232774403500f860a2cac006500d917220327f2cfe510b5402e43c892f107907b63bf87930bbe365c0f6860e9a0f341c335411b8bbe181408d88b28da71b4c34c8cbb0321402602b88c6a00f145c47f88c70a614016214844f085e1652801c80d04ea1f6a5b4cb5316d140062748e349fff145c4ce498d94ba26344114ffd917a19127fdc27310313fe632084129fef070c0b54ff5820a041c11f4ff384221c4a7f8c68d1d8f3b1c3354fe38306059c7f14fef83fe0a927f6c2130e01282e50584c69fd70abc139831e9fd320f410988129fcf13a4427401180220eaa7f2c92f10713f8e70a83e50b35385670a80229fbf088462e4ed38832154257acfdf15ea3b4a7f0cc5b0c893f7e15282a301b606ec0114fdd87ca104a5cac66f05922e544594db183b636c27edc1470a293f6620f8ca49faf09dc3ea4fd59faa05fc46a8bdc9fab078c2dc817d18b60f947194fd391aa19127e8cb7f0c193f3e28683269f8f1e1c3e74fc58a7616ec6a149f78a421542211c41b08461e4450f89f69ec7330c7e281951ec53f160b48cc285730ae410982929f77307442141ab83561a327d5c53901c93e9e32686490bb6302a7d0c827101626f43ec4f3783c63d9479b8bdc9f0f1c1c2cb4f7b86020bfc0194f6d8e0605fc46a4f5b8302078c79cc707054537be0108dee9c4f0a9415481ff038d332e0f182e0971b1efc3e087730f26389c5c6410f99962172072c457021e3ce40724f338586207212ac2eb175902d662d80b4821f043c2318f32821f0954072810f1e97235425e8c5489b7112c426410f88ae0394206825509b6036c08782a49e8b351c7dc4f438dda371a79fc5170d453cde7b484bf18a93cbe41c87431085039623180e49dcf09f47e44a0d87722832770c43b0c01283644e885b10d628344474ed787721f343e587731256389c447888b1e0a205a713c7c91005344e6898f7a9c0f0b944204ad59eda1922533c5a1141b14642ea8c4e93cf279c42b496f941a25ba4f3c893136e21d24b7c98110611e0e43888911c523b5a3c0c893113e215c43a8f3d1c521a8a14fc29f0b351dde17888308e5b03841554681941a175456a43af886e10ec2b4429b832e00ca0f9c1b702d50396072845708ca0a6c16e8b170536115c1b9802103e60ebc0c2866108ba1a04746880910061ffc79e88010e5a061c0b58fc7034a19243e5878511e11cb67e3867c8d030ebc22b829b06e6008400f866101ca07cc12a83450cba3bac22b83b905c21ffc15182a50a620694261876f0eee196c3c186810ba223c47d3429b88ae0ebc23280e50ae23cac58b83af08ae14f46008409003e11743308571073a3cac23280e503e609541a2896f0cba189c3148e8d0536215c4498875113e2dfc606429b853601d439680e1098e) (q (ReplayFast.packedGroup 6 0x20dc28f909ea16720f43ed8823108a13a456889f4a1633e8c41750af90be1f7c3868826a13f086462c870ca10b210c84f883c95d7421457550ad8e7e238a855c17f0a8542a652e87d10ece1f3450f874b09d22ed46848511090a110c0a487e70fb21f948198d96a14b21b4852884aa14f21cc5b488708e4f1c9c43650a58fde416c4104727912221ec44c872710b9428e2d08c4ea14319743444a419482204a4a1c8271016250c3ec4ad395a6217a344c45d0d11427620385409a8b05f46a24dd18f7e1ee439f874708d60dd46e846e9a13a1fa2133c05b04ce1ba284fc845213b13a45b5509b93a219a284bcf2b17e5424e132826b0fad2786377831f00ae27825bacb7508d5416e157821300b609c437746898d12201a59bc73f0dee11ac1a48a5493c303441058b368d131a244004729936e1224092905a8d6b021429186b48d131fd43fc89e10d1215dc3fd892f0f7e1f043e1873f0e521e4c3b3846b068a15042cf87f706fa112c6c483a90c2a14541068cc6a0ff21144c1851f18d941ee34f851f100541c62328463001a41b60be88f8a0573cac7c5cf8b1a22166a4f0c9e10cc536fe2538dbea04709ec81a5005907620f4425880d1f6a13a43dc8c79123a1f6c6e68b12950309fc5e349e18fea1a242bb89e115020ad43fc8dcd08ca118c811902b20d234a4745862b18be0d9c29f900516020e7c1e4502ba0da1512811c5770c6e1efc39f846b068a15142a081e50b9a101c20890291e06408a540c27b178e40d24f0c6890aee1fe44f0874f04c641c48158d410fe2240c5ba8a80a0e326a4227842f182140ae1e483cb18ae10e4608cf230cb5278634487f9094e18ac4f08dc91a7d27864f089fb1bf632cc3f849e1856a3044693846513c237ec16d8293052a0694061902b0cb633942fa80331bf6278415a8295018602742bb813d029e0424263858f0a8241b61a28a80a057195c2ce85970976319c6b1c111025a0532608cdfb0c6e1efc3e286ed0d3e1a0c28f8de913621fa24fdc2e50fb1278637287c51f6924fe7ca88270fbe09ac49f49db814a203249fc85f104e1f7c4fd88cb927e1c3610c826b13c11be61ba843f07811a26344880680271bd437c86f7123e1af43868b3d014e0c8464d801305623042344c8cb13b609ec13f8d630d121ffa6b1c84320561f9c41787c50d06379a344c8cb13b609ec13f845d0ff228ac3ed8689104528ae838902c93b71ffc46585770c5e276c25387f920da29fc42a49db919615dc4ed884320561f9c0a487c30f8a1d9c34185151bce112c4178855145640d2344c83d1bda09ac03e81491ac6145c8168a071be61efc1a8821d04361aec33680a70d12004a4edc7f9205a1efc39f877313b6232a6fac5170d3d232e46588010ffe1fe428b907b04fa37ec6fa507b8a2e41ec406907f0f3941ee16186370f7e1cfc4de87db042633ca465c45d0aee232c4218865111220641098cb320f61f9c84288549197232c539c5170ffd232e2bb87f91f6a1f0c3b387bf143e1d2c39f877319e6232c420880d127208a423648cb856a084c10f8221102e29cc409862f094e11ac465890f0fae0d440a4866d0a2213ac4595085894e18ba833c69f195d41868428b188dc3011411f82411e1a1b8281ac46508c634a48348a9c808b011407f807091c7238c11f495b92b626f2679cc6d1f6915de22b8576948320f442f8b3b0fc115de2bb8a410cba33ca7d2c7f916761f52316c62d078538a640b85a1103533ce520857719e6117415b4095812a338215bc571056e15c47d58c891c5220244008aeb9e7a2bac28f90610f9a25bc52e8fa49c5316e48334c899f5609ec2328463001a05f46e48e9d181b151c034892c87571cfc394874b0ece11bc64483aa96d3145c2ed8e29206a2da41ab844b181a20f452e908596a61f2a81ac81311b6203a5b4c8391fce2da2714c85f1c524052679ccf31f9532265da8513009e003c6444cf3a10a20023c1c78310a622444b38a5b10e11e0e3c1887b10ba1c9c43647838bb61e0c41e909310711e0e2ed851714ba1f343a58a1f202a15442a987831fce213c4128c13a06a121a3c1c72906ae304c10c869e8f032a6c77587830f02168484c8cf300ee425c52e87cd0ee61d2c50f901513763f9c243884ea1332174627886ca12f20f441d883911b713a446d50959fba3f82849ce291e7d42267818a0aa10b4224842509183ca08f2844d0890aee1174847ca9b0fea20247758a5d0f9a1d2c50f8553030e241c846c077176a1fea845cbb510e942262bb8a4108ba18a47b190858fea2d7640487ff0fe6176c52e851716b93d8e23284631ec600342df88bd0c82350c11f816500d234a283dc86514fe225a520c80108ae201c3fa8a410aee42142b8845d0fe212c410987f90fee1fec1be8a490e861efc275873f0e961a7c2368d8920f5421e12e808d00650ade7928c1d056e13a4797508594824202841c30917c1420640387ff0fea16bc64a907f8f7e145c34f907d84261fc283dc4890a42416a7c4c02f1f1129ce5398816a04f409c3f6506f8822173a520c4571481418683087faa04740f432d4a9b9e7a174c44f4a41900e41bc520845d0aee15c43148a9a876f219c1db884c9483290483790230ba215dc7d5857120f61fda811c5770c52408a83dc44b14fa167c83350239f56196c7e290229537) (ReplayFast.packedGroup 6 0x8c43fc81ab002628ac2838aa10f6e307413d8a7b1262067c003816913561ed403480ad0c5e198c6448e3d211d06ae3fd823100261fe45158c69182e095426e84b116ba0adc35c880915363e9c4bf85e70f9a1f2c3e886f70e961e143b387f710061214695838103562a043d18a550fe506ae110821f0ce219ac3998c050356272a5aec2310ff228ac5ae4c6989ba20846fd8b431bfd305e3318a2b8cba28aa5a5c8e5119d285e5078a170e1928ae00984fd09f613745158c171696207a60bc01309ba13ec27e8a2b182e204c5a5cb4b0065305e00984dd17e1291e48f892b148e238a5f8c92f0f7e1f0c39f874b0d3e1d9c235846d1a3e088410f8c050a2219ac0a486a700bd28ae4038a2b17e2213c8058c15946e289a5f8cbf104321d0c4124bf18e0228543dc837d1fc928ae3f88bf104fe2f1c51587fe97e32fc43ec8c73125d2fc610c87010f7224ba5f0c165033d2d2e13d8be0952b353c2d583d6846308c440249bf912216e444f4729937e32322f2c9b10fc908c62f284dd09622a5430b823110ca21cc4218729055e197444c8f6f163234cc3e687cb0e961bfc5da8485052a0a4c1998bc1179a058c5a54729846221cc43284dd112e210c4c187bf17aa305439f874b090a106459f42318462145c30b84dd044a3c64394883d1096176c5ac8648938f16e43c08d110b2d1ca660b82318cba1fe427e84fb0a3e1374118883d108a2fc442442318a46148428f85170c2e0894258872918d2402c15787bf0f721f147d786ed0dee1bf434188291462277c4e382e504ca07540a382311cb931a64038517182b08947da8bd50f7e1cfc3a58b4709091ca630b80331ec607a463485230a42145c60a8bd50286051c3948b28952b179454a884309ba3f6483088989fb3210c50d8fbb8cba225a7d7d00b0f861d9c513884f1b9a420254ac5e5044a2a547d78fcb0cba21227d7c225183a179454a8f729f53174c8514fa380662f861848be11a7d3dce32e88069ec7416c3f64f138ba6219a6e8c2af042626c43ea4a9589ba089450d883d107634cc1618c791e5e1f6c7898dcd152a41fc8028bf19076137469982c31e263cbc63c87db0ae2129c11284fb0caa2be42278dd10c6a167c5f84f139bda210431b87bf0ee61cfc5df90069ddb102c2274ee980663af47cd42318d9a08c43384e5d8d861b7c5e681b48e53308c3df874b0e7e00642368bbf08d619ac38a835d06fa1ca272dc68d0d2219ac366823180ae05dc1184e4b967a38d45f7866e9c6b16cc0b988fe9bab001c6ea42678422099a711c45d2069025600380948083085c0204df5803a3eba551c4a7154530ee1098c3a9bab397407445e78706179a6dfc1311e25037e09980de97ef2f1c5fb418b8a46062a2fdc0210bf5277e10889de9a5f17d48074a9b8a922a6a68ac4811789341e2088e4a84ab0a2412a4cf187ea3f6229ac4370a6932960188e2298c30fd46524493892634ba5b4c33b1a2910860f3842095d719bc34688b3031619aa50dc21318da29224f0c68d174e19ac2758f7291b730241ae478383a2075c4e7850d0c290ba6174814312751e062dc85428e4f267c3d48ee916a51b9602e86ee8d1313ac343c1430a21062e2ef818b0aa517a62ef8cd90aa50f6e2ee88b2866f1a9419b848509ce0f6a2f2c013100913de02b8b3d1cb605c4804801b0d1a1cdc68342f385e617a432843ab8bca063c77b410f9076400c3ed8a1b1019004e22e801281173ea44078b3b0fb9004e344808b0aee004c08786e90e4e1b94421886510e63dbc27b885511121a1c2258f0b06ae09fc3e683ab0fa11b96344808b2142004c08785770dd21c9c3c0868704fe3d8c3c146878d12022c8508013021e15dc37487270d0e1b923c0c83b107a20e446d88408e4f1c9c6ea88428e4f429c5b4896714b6214a374c5b90a8240ac2a1410f8aee043c6df85770d12022c08786b90026428434386e5108620f43ed88230bb613a45688e348dcb09543728f0b09ee20bc3e6874b1f451a1e344808b21421a1a372c5db14ba1f34372882910e208646fa46e58bb642a2087d0a11f95004e850808b0d1215dc08786b90e4e15dc344808b021e1ae41d08dbf00251ae62dc8fd50a85004e85087ef0d12022c087886d10f62244009868784f63d8a009c14910962eb441b870d04d601f4009410fa1423c92045c45d0dd2028485085770d7209f431784a7021e3cf4343808b1dd61e0444488651126428c42a408b9a8a33840458d3c8d0f42847dd86e90d7209f42bb862f094e4284050810f183a20f44228eed1071043e43d8899113e21742e9851f06fa2c3c2258a6b18c2287c27384eb0f22043c10586868d73428437485770d7209fc4048f3d0dca210c4178a5d04321f2c4e48d451a7d272677587128e13118c47c46e58aee428437486b9101209fc57546b9a14212c46fd86b9210a12c48508dd50d7337ec43d886d1132212c44f8bad106e208428f8265055e1ae47f6861909ce13ac39d87090dca326c4f082948dd311742bb86e9213e408c8528843107620f43ed8845101a13a44fa814900b609c452d87cd0fa220e439f86bb0e961d9c4e480a9090a144c1a2800f06ea33c2852d0a11839427e37490a120464292374d0a10dd242cc42546e98ff6428412a909f1e161f3437b87f304321c3437487e6a13f21ec44c87ef113e))))) (q (q (q (ReplayFast.packedGroup 6 0xede30d8013024a23ec60c84f308ca34fc0be89bf0ae23eac2a3859f076e2a6c131827f13123ee44a8878d112d262600f898892a30ab46a389510c7a0fcc3df87c10f861f143a587930ece1a0c58f8689029201645548d21064d2a6e0be8e9d047a013c156895192a218ec3c6c85b0f1a22724dfc5430a8a103c7a28989803a17321dbc865076e21aa4a8c63b112d24860be8ff691f7049430d801309e6198a46bc27f0e87351c6a4823f02fe01a401144f3859e197425f84f30e8618fc2668f6d08ca3ee23a1c2cf0e0624b42e185c501b6385449a8c51037a0c5409d802f151d13ce25f82cf04f632246a2823d1eda24b406d8c50897f16e47b680e58a8e03942a14323897e0a9a092c1250ff50bce0a88d3e824b0bcc30d80130ff2049440c83230cba225c1618c19112618dc3df87c30e7e1bb43b38ddf177e1a2427985d10bb2175c4598743105e0844518869f1732056433647439b9a38346b7885489e7049430d801305e61fe440c83230cba225c1618c19112618dc3df873f08d60d143e087930dda13cc2d1882f146205b42a28b7d0c1913ce40c865d112e0b0c18184f311263bcc78285a30f7e1f043e1863b0e7e1e4c3b3805d1bbe373442a8689144e112c1a984e71a421842377c4e709d61a7433c873718c216242c28163180d13ce1f58ce511f50c8e30d801311321bbc191889713061ee448e84f312a207e44df43238ba20c8c79e46ef91321bbc4c488968ddf226437784d70b72118c2328b1709760f9473246ef89d214ac191889313ea1f343e8873f0e961d9c695846b177e289c5ac8d1f0dcb08545ab43238b72165c0e18d3e824b186c00982f3024a235c3fc8a9b100e186c00985d10a56174c19186e510360fac72783eb0cb60c1c5ae80328dcb17742ef85d1195e1cfc37b874b197611ac10882c304ca1bbc02b86e50d3a1c643a184dd0cb60b8c696818d174616dc6548cdd11711d0e3a18d1f06ba0ff449043238ba6186c00985d10646206c56a880a864732bc39f846b137a2efc1a28caf0e9617742ef85d10646121c24484dd09d60df47068c5d104a05442b88b8686470b0c54481430d12048c3b0876b12561a0c19188b895ab0c0c56a4a9b8c36004c179812511ae198a4dfc4e9130631e43df87b90f861cfc3a5891d0ece2efc5da89810d122a2246bc65d0ba214ac2e985db153626fc59b85950b2e3cac0dd81c311ad2d761f48b5c966f16e432e85710f0215041b38f371cc63f4a4f8cc55038d04963f889f1024a1efc4c18f7293e304943e689f110112a7e4c188a4945731e43ea49f785da082c19245578896155a35ac8351b9a216a2abcd210c2504963f88a1f0f2e1fe4092874b05e63c3c3ea86b506fa26dc529855709ce13a403b818711ca356441b4797870227da35acf0f0faa1cfc50f846b177e28ac54f844918121e5c40487671a1104963f8865d100e0bcc3fc873f177e11ac4de861b0026287c3a68a2b0faa2a7c1d0837d024a155c35a818704fa36f254fc52b16ae2b2c3fb8dcd0fe528ae1c0832f0aa11ad63a58a1f1f3a209427586a314a60d2435a41258e9612142738489024a1cfc5df8a1f0422099445b8b3717961562394c21104ca1ca45154a5584221a7a490c4490a1e28dc45c48fb953e00ca3a6c5b50892248430642f38fe20bcc3ff4145828a1442179c7fb10021fe447d880909d2176c69982f3143e25540c3874b176a01dc37b851709d2176c3a683810706295478787f30faa356613e825e99fb3f6c3374cbf844e11b2647c37d14c9029e3b8891f1c95003e0a4800f014d295610882f104ca295247dc65d11f531ce2e9880298d3082c30748fb8c36004c47d88191026204440b881f024e208460c881b1eaa349472080fa91f723ec3314989930626244f848fb900e186c00984b10ff231a443882c318321e8444588b91ad61efc47d863a9833306463948fb91163c143e087c30f261e1c3b3868911f531ce76e8a9f00660fae1f580e3197d2a7e0708acd1a7d23ee3a588891dd623ec34f802909ce085454f4c698ff220042d78cfd0e7e1dcc5f78bbf18d131b62fa8c8e87d717d40e08d2f07d6167260cc3e90be62d72369c5170aa2154c17a83830da61c5254fc4851786317217ac5170d4615445c8838106b50bce28b874d07061d8c3c887cd1a560bcc17a869918321a3247dc88b0f422a7c47d8b1498d316bc8034bcb85da2f2a60bc21118d92ee66f7906e96bb23cc69f4b459bba098256ac46515432cac69e4a5b8c9a192417185d1165528ae10890669357020c7c7497f84322d122f3c91f1ab10ade2dc8fd50d7208c67d58546835716842e9867f0f0e07b45dc8a94802720140098800815b147464286710d1a1b0c1588bcd1569004e056801309ba08c428b851f056e20f4406883b108221140d5884b0bb6296c32488390ae21ae46bf88488357004c26e85e70356208a15bc0ad0a3e145c30b801309ba25fc60e86630ffe0adc35c889f15aa41ec3e6497f8cba004c26e87fb0ff2201c3dbc5230a42145c15a86370f7e1f0c39f874b0ece11ac23689b7090e143c01b8c9d16ad02b600984dd046202b4439884310321edc283889915422c643e687cb0e962ed403b89311f2620ba3dbc8651086004c26e887317e23eea056c0ad0fe9179e13d801309f613f47d141ab9e5e292c54087da815b) (ReplayFast.packedGroup 6 0x10d42188a028997132c46a8e63036f06dc154426784ce198a266ce5d129223dc2b1426783e60b8c09284651a7e002c7bd845d1346259c266856b0ade005c1cc8f910ad2038409b812d030e05a415487f9055a0b4c16780750c4e02e440187a31962099a266c1f3024a34fc4d189670ac6252407084cc92cf081c30044cd83e634fc22e89a31ef60b8c0c3816905520b3c73184cb1bba131c1e68809099a259c40189f58a3217542c28fc70c95268e71d8f7d0386191415480db11790dce04e814f02790c8e730888a853f213c4fa885683e7117414f8031005e0c8c09281f30ade0e3c4d0842f06e634fc00589a31c7d0dce14f8125006200bc0f9856f134210bc2f78d09030e0e3c191846508c600347328e3f06e6103c55087030cc52a8640484cd0fe6200c28c8aa104221fc2550c7130dea2aa464644cd905a3c6426649679c52252c10884cd1217168440144cd92ce2aa451241f3853e0c8c09281f3099a3d2c23283b91e2e28343198ae70f821ee43c3891d12160e4c00684bd054a0aac58481a502d229ec4b78fe714fe32b4433490b86463d2c09284cd1e2e28341dc86330f821e4c2328463001a12f415282ab055a06940b485690ba21bcc7e844cd95fa13345dc41f3853e0c8c09284651542118c00683711216171c0f98b8d1d3e10c42098d4719e12e3678b8a0d0b8e0ee40928e6519e20ab46a3863707ba104c3e087b9087e1e4c48e896f0c1a17547b341f38646049414f8aa11e2e283457385c70772118c1b88465001a2eec74f84310826131c06d8023036e0a8c1568ccb0c6e07cc3dc8199123a2e344b78fe706ae1fe25ddcf17141a2b9c1dc81251cca1fcc6e18bbb042222e43df8b8d0ee61a7c28c852f10ce2e7e5cf88569b870ee43f98a0d15ce41e43fc835705e23b5c325490b824a0a7c5508465064600341b88dc31d3e10c454d84c71dce00bc558814b0b3e2b74787855d002e189c31480c104b6200c48586171e323cbc79bc2110fe53cbe408880f1776428a78cc817042220b2787cd090c822b6a6e1c3231b863b9e1678cf09b870a7c0178465024a2a840068e65013e370c00b832306e23b9c2e88435085e131c54d80db15ba167c0a586270172242c3f88211189d3b9e14f802f08ca0494550800d1cca027c6e18017064615a40c38adb05a6052c03a86270172200c3d18809196317543ff85a1196139960cc8a031566096c21a8ee69b870494232829f001a0c8c1b88d091c82158456d842f0c822a6a658c7f305e22bfc32582110f9e203c6e1881a954311942f78aa0853f0a7c33149518aca15841028600853f3d2c14f42d18a32426214fc323024a119414f89510ade118c006872d0c0232c47cb82a305a235440c2472d8ac6065c0b4872d00652546092829f08ca0c8c228846307320dc40068c350c0233946588f97098a2a6c6a88950986b15a47c881690e59242e4858a5990061754404490b900620243fd8c4f130a296461a87cc899b132c73188d5099a22f40dd890a95eb21c4448882d09d2399252cc8711122259c4168a590fc90a7e57a85bf07ca191414f84c69de717043224c4f904e2094418882d0a32313a732c97b2001398653288569cbb15946be85608647117419186629c2b0e646ff88f8864704942b58323005e00c46848e15071e39a42178e3f06ce34fc7318ada9c8310d421885609c2b119423190690e1134262b184390ac9290e6848e610a810c8e092856b1486385425f83229c2b15ac6bfcf4b1bba036c49685411afe1912191c5b90f02385432187070646166a70ac5b917ba15046bfc3671cc5290e092856b1e96290c25f8d7e948711946ee80db125a150c2a08a431e3e37fe83485649bbb131c5478403213935fe2dc8781212e15024f9c2c30c7b0ee4775863d13e61ffa6b7ccff04b935ae28f8586968708445a14d5993120b82684cf390a8933c615282a301b6038c6d88fb8959f2b3c3264ce599620aaa133c87b106e099c4104cb780162e1a658c465037a34f2133c2670fdd1a6e644869b0a8132262a281e50a81315610882651961314600f801d0b9d302e102859c980f41944324bcb882217325daca2316252e667f782a896fb20b43f28817042232ca204c3c9078e10242274b5d82921f5259bc7df10222fac41d4b1f8d9205da58bc7df04d6209a045c08b10712b567d487f6958f41645bf8512955309943f84a9b8c8a104c73149cd84ca27324a5c82d0b4220c247dc51312962b1a3bbc8fb181623ec56387769487150432283611cc5049622e8124937f078c0c2495183ca0612170c1e705c1242e1918f68824b04943fd44f38e7e1a7c1ebc46b043a086c65b43b7948609320d5c3d719e2242a092c7f909e60edc092865d096220043ff83b9100e200c2e988ed1ad629f43e087c306a2110c0d5878d8ece1a22342c63d100d18ee31d888e8c37087433841258cc61e3430d8013024a0b3c4a886851011254600384cd11aa05e47dc4685876e1e34092861b00260b3c27987ff000e3bac381859f15623ee40b681671aa20b8c34289508f1b1e34331495189d223ea3c6c4650c36004c09282cf09e60edc3c680db1f72060c0f284bd0e0523ee79e86508f1b389c1548021003a36c47a244f389e6186c60c801289e70edc30d8013024a34fc33181c3000e0b3c6a882a901b622f47dc8f651fc5)) (q (ReplayFast.packedGroup 6 0x121c46081e917de2f34449884504e60abc1c183810426416c17489091c62015c5444bcd89ba25e4243807709622f3428f88cf07060e047f6818711ca39944114bcd9ff6210c15782e904263fb482d89090666149c02b866d0ce21ac43618085179a0b946ab472790221c9c41d4c718422098441744f783d2339430e87b10ece1ebc3bf87930f521dc43d38eeb09ee206c6928e29101a206440b88131b42154c5c88797180a08343c58ff089ef18743d887a712f21ebc3bf87a90dd6247c3b88eeb18e2219c43a888b112621148318bef04e60abc10984f7121131c630e87a711821ebc3bf87931dd628bc6388fed108131c630e87a9123e1dc46ba8c7113a933960f48305175318743d887670f4e25e43d7877f0f261ea43b88eeb1752206c6928e291032205c4098da10aa62e443cb8747180a0e0c243820d1a421e2c346807f80fe19aa5d4c61d0f4e25e43d4891f0ee22ea443388751116224c5f78485090e38d41c18b3d07021a34347807f062e19aa5d4c61d0f4e25e446087af0efe1e4c5178ba910e222242428487119e0e0c1c0807711ca061c130882c975318743d887670f5e1dfc3d4877113aa16b42d58351118e21cc8288a3313363014221868d0e3a0e12463cd7502e218743d487710b4216ac2d689d505121e9c4bc8785123e12142438e7b17de231c346807f0db61cbc5d481b30bae3392517c85f10c621941398d751a6e174c0b886d28e4b201426185f9145e115c27c87251e8b385c62bc1971a7d1c9626e861d0f4e25e43d487f90e4a206c40b88130a32121c389807718ae37ea392c61d0f661a0c3d389790f521bac48f81e91e8a21d4445884520c62fbc2428273055e084c0b88173167a1a343378b97121222cc02b87249e8b18743ff8e618f4e14647f687f4945f115c27c84dd09863984009903b0c3a1e9c4bc89e7145e215428f90169cc313ec27c84fd115d33962c48e610f91130e18284c319c93ce642f884d161e2192797c02d006213347624f1b802a0f2a78bc3070cb53c3e1848f9a9dcf16bc40345fd8bfa205a709cf1b1c253b5e2b68c8899bb40f466e4ea39e3220b44448e2f0ba61e5a74fc5a30f821e1c58a414182822ca2732c30904c1398620e8c609ca314647f64e3b9fc2316c7284e0b87f2143a2fec82d1c0e17f26f6c573002a0f126f4c5d3119e183c0e88e0a9bcf20e44208f3f10793376099865a9847308c66e8ca89b8709e412e4d939112214c35188709adb005c05b4d579032286442141e3925a008c32281e30a8534a6182865a99e328bc42a4ccb8286348263bcd570c3923a630e88e91bc12a2e7208a8b0a82262434d4c35925640424cdc5a113352e7e61a8c770f721f145cf86fd0d0637a41618b0b03d61f6a4fdc9fb0fb532c6706819c995b051c1904c8d82921f92641c33f0ac123be4ee87c10f261e1c7e888ef0ffd300e601860c982317dc6084c5786123dc262acc5708112fb667f826092730b0c62a4779858622e4108826517d90ae63b9893883d70b0c75c82b90ef2051c0aa81ea98ef2eec3ce8dec9197232c6f34b9f9bf61efc3e286ed0d062e7c6f44c35977637ec3df87c50dda1a0c6418de8977732548064b9f858608aa3cac5ef0f292e361cc8e5c86db23e45c3818100420db25bece41067e39722f8cea30eb90b462cf854107710a762f8859c84cf049409d8267005e13f418380e10cb63b1432e85d108ca0a7400582a50556117415682d1034a059c0b482cd14f60dcc384827f073209042b2804f0ad618ec433886b0de6218a31dc3b90c7611b43a0873f0cfe1e4c3df8fd11b26201a14ec0e1060e27c2133c13b024a099c69f81991d3236f4314856284cf04ec092826709f213ec14e856f115f34fc396c00b00660e642fc8b22853b04ec13384fb024a0a7469f470984fe1d5214ec0331dba17e439642678276049457384650e1215ac2b780171a7e00cc2fb82670cba196c31386290772117404f829d160e233405f87ff115e1fe2466cff5029522be0928267153a05b40b382a9055a201c45788cc960f005c77f8b06853b005c06d829d029602fc022823f160f201c5838b7d10c52c1e58387f8961314648514ae7860a3872384c12515ce04ec01985f71a1226840b287090066049409d85f71342197440387f90ffe2c1e53f87f695cf04ec092800d1542133470e8032954317dc1c98560941b1bdc4e649f1805a268a1d7c5e70e9212120f9c485105106f621b843b0ac104ee0f98125075e119469f800b08ba130c0de802d02762b34300872d18ee30d20dec033037a0aac26682070ade0e6459149a393e20aaa213c1fd0402158a1d7c1f3024a0ebc018802f1a7e130c0cc84268bfb21c441685fd0fc923366b68b9e8e4b0dfc33542d196122a3c14fc01f160d099e1f4872483e70b4469f8267006200bc0f98125062a066447b8d090ad615bc22e872507723c5c3fc8a0d15ce18cc3df87b90e7e24742358357053d1c962f788f285a307cc69f8125134611740038267006200bc1718315033234242b5856f002e23dc26580db05420a7425e814b02d619140b686270c52167c0f2825f1a52172c03b80c10816013c16885d1087a0dd43fc872510ba227c44883570a322332392c5d506461c9484542d19542227c168889095431ffc32587cd0ee61d2c29985192115132e26584c691ef) (ReplayFast.packedGroup 6 0x7a4243848500ee25a44008ad51062206c65d8acb1f1d2b5630e89ab060a1ebc3bf87a712f2121c24284c31a52174403b896910023bdc60987f292d300b40189024918b1c9c18283eb090226ac22b81e9005a00c42588eeb0c3a1ea43d787a70ee2247c3bf897919ca17446be82011aa225a44628c57121e15441ba86a3090636f4130809b016202bc2b9840915aa364a351c88b103613ac72588b289073bac30e87af0efe1ea43b8891f0f4e25e462b85530d46154448784eb114e18743d4891f0ee200ac459869d0d9e120c4168e4b1015120e30e87af0f26120c3bf87970f4e1ea448f88c1159634e46788ba1102d33c630e87b30d061ebc3c987a9123e1dc46ba8e4b0f0605d262bc893111216ac62b4ce5860a31de261865a98af224c444881909d6139c2d68bef0d1d231624081e9118a0e846724c4d84da18943d787a70efe23043cb8e3097e3174c30e87a90f5e1e143bf8a330f2e272c38981b11fbd28562148e208da7219443385d310d2218c30e82f51aea16843d787a702e223a43c9877f11821b4a4d5c4c31c3a2b9c23189ab142a20125d1c7a90f66247c3418b3d1645285627384eb08ca2852591cc9b1695006627384eb04da18843d487a70f66247c37f88c10d06326c34988b30d321b140688b2304322cd40a9870d00321a320a9c2b1063e073414840198d261aac31087a90dd6247c00c8a131746017c0a989c29697348433782b1063d2c8e31087b30d061ebc3c987a9123e210459e8bb70cde1e0c2d9899c942b0c24171854903d200340a88a150fe52a4e158866e942b18743d388c104da00ac36c87f503262cd24d5c4c31c3a080c2fc856906ea121435287b11db1239e2b58e5c85d3084c699899f04e60abc3d487a70f621ecc17488e7123e1bac4bc87670d0608b4243848500ae0e0c544808505ce1ac44e88d568987130c72748af86ae381227ec6271d2d05be30e87a712f212141c087af0efe243c243816f115d13ee3d487a70e2625e429184851356121a118c5b904621e02261c4c30bea13f427d8d3f037e13042ce49e7908620f44118485090e09b4040808318ba148c10d8ca08e8f00546ed418d904e3e5413682190c4a1e9c4608b35049e0634040808318ba1d1a4c9c7a711821fd454b87f2927f1edc5f849118a3e2fc22b3c83b127e21aa27cc7d5142e1fca261c4c309f2115c09285f90ad6315c2b144f99006130c22b812509f2099c39385670e4a1374488870913261fec4f387d90292197441a8bc913b9279e50b87d4932720f44118a4b0fb5244639287f50ffe1fcc28c821912221fda2b3c5f909ba279c2b787f51c0237ec3f987fb0ace186628c87fe8acf0b945548a150c320dd437d89930acd279e32e87f707721fd44f389bb102e223c2258bd493cf19fc3e08c95100d24462d08a928e4f115c3fc472584f63a6a261c72709f2115c62684f90ff61c944f3852b0e4e089422b81e909fa13ec26e84c310ce187444987a70f6225e43b38487090a26dc602807707060e04457883106124092457c61d0f621d9c3d38979141e020c04088b30d521c5c02f89111c160d72261c7270e4a13743ba84c30a3e20023bac61d0f4e25e424380770f5e1dfc184825d04c209e40c388cf128a1f9a261c4f90e4e2c8c26e861d0f4e25e424387b10ece12143d7877f0f26279c2958725044a07a43ba83a1115e20bc602807b0986208a03dc3810ba618743d487af0f261c4c110821f0cd63174353871500f6017c46d8910915f18743d38979090a121c3d7877f169620023bac485090e1dd404188af1697243c81988ce915f301442a844506f222bc2d3868e96471c9c22b84dd10ca31dc1c183810c3a1ebc3d3877f12f2233c0c3848700ee2394732882693cf13e4393845709ba3bac30e87a90f5e1ec43b887930efe1d9c4f3887310be21d482888711dbe3ea46028a3313362e442d083510886183c1c2820d1d69279e22b84dd0e4e13e430e87b10ece1e9c4bc87af0efe1ea448f8eeb0e4a08940f484fb118a0bd4242848706ea01dc4f38893111630144878b3d02de20c4184825d04f215cc2568015081105be1c0808301022bac62e85b302de26724f3c7270c3a1e9c4bc84dd090e01dc24287af0efe3bac4f38889121e0e0446788e5030e399441649e78e4e115c27c861d0f4e25e426e8725044a0bd42438077090a0dd43d481e9118a1ebc3bf87711dd612c42d585a113aa0d141a884c303560c2412e82790ae612b400a83c683571e1436887130442086410f8005105e1cdc0d58b148da3210c411890f16950bd630e87af0efe1e4c3d4877110ce219443185a11aea27542e988cf05ea183c3c5871b041a1b42462c61d0f621d9c3d389790f5e1dfc3c987a90ee23bac80c8cf113ce3ce42428487180a16ac48783810b42174c467860f0f16239410688c48e4f201439284c30bf213e427e84fb164620f4393861d0f522e747c9882903360c247bc4b238c3a1e9c4bc84dd0bf212141ba8b231a7d22be225837913d2332c28947279e8a22ba392c45709f21c943938c4d8986004a5d0c38107060994626818d19761c5462e88db1741355e3378bcd993a143a393c4f90e4a130c77884c30e4a115c39384dd0c3a1ea43d787a7123e1bfc3bf8979090a121c03b8bcd1036349440c87971dee0e0c0c388e51cca202a5e6c4dd12f2))) (q (q (ReplayFast.packedGroup 6 0x16344388841105a062664d8219049e09344628ca1010206bc0c48525175e0a622c6c2e30c421ea40898519050620f47c98828850718843d986831aea07543d487710b561e9c4bc87af0f26247c64d89730cde176421288b283df20ec433882710c608641368e0881c3115c2618c110a92004c6fd88a70c42038414185d10066044c2fe88030c421ecc34187af0f261ea437587710b1a07bc4e889928bfb229c6fd87a711821ebc3c985fc93271ecc34187af0f2625cc4388841105a3fac10588c492e716844cd8ced0c1d07be1a981ef12d32114172883086a7381c41641ef8b42266c2d6860f03de2ca2141c45701c2229c6fd86210f4e23043d787930a92004c26184b10cb60b8c186811306a60a0c2fec813101a38a440d880b192e2312141c283114e18843d388c10f521bac6fd8993030e158c2b483b3076a40bc2fe8dd11cc221121a9c0e106a6203c76a8357102d0d4e45386210f5e1cac3d986830f52247c1a98875108a0c8c44588571fd60de459e820b03550d4e45386210f521bac6fd858d0f661a0c4e886ff0ee225a44d58feb055e270c1058293045a2ca40d88057174e03442eb86c313363312070c8a70c421e9c41d886710c6394440840a58986004c0528e0d060617dc01980e1126a0aac4d181691566338c6de40a58026115c58782e3060e029432b80331cd210544b9828317b20d4c5d1886897b3005c2548d5b02960414232809f1d2925ce22b82cf08c634fc0be88f919a208f47d58c0d05090d4e25482830ff2200c3f888a717b21ecc34187af0f26005c1a985d90416184c192813f1ab61cb622581490fb90d4e4538bd90f661a0c3d388c10f521bac48f87fb0fe61fdc64d8cbb042222cc4e8866f06a6263a052cb0f060e004c52980a4859316942d382c8814b20143ff80a508ae1fe440183bd859e35d40b688a917e102962618b0f0e5a115c00987f905060c1c171897308ca26841c78457013e34fc2b48169077a029421e43bd898a0f7473182a8814b0ef41df8eff0ff61fcc3f880a50fa91cb658783070026294c3964bf199a229960278a128e5b115c3fc872d08ae1fe42bc87ff0c3a1ebc395856106ea29943fb472d8e5a3cea5d1c8771066207405287ea964714641088ca0961f130c32d85f7161e2c8c2b68d7e9647130c32d85d10026294c07089f109960aac1e681a51006201430e87a90f0a16242d087fe961f119423184c30cb617dc0098457161e38547d5803301c227c415582a502ce19042a34b0f8986196c2fb84630732004c01980e113e20aac0b485790ac9294e2fb80329423252c627472d90b20d5c446401388ba130c22b8013024a38741018457024a17e401680311a7e158c2b7872c93cf203c5328816939320ec4208a65107126ae45386210f521dc437f89691432203c4dd881692d320e44dd88408027117400987fa8a97139c29085230cda02045298a110a962fa23bacbe918251b462758ca28027004c33344f78a3237f21f5c8ab0c4105be30e87a9123e1dc444988891032315c463401382de004c01680310bea16e47bf401388ae12044d5872707d6004c0b7852b098607a427b861d0f521bac368807b0eea05b483b90628eeb130c69f8f970cb6080c77e407b8c3a1e9c4bc87b10ece1ebc3bf87930a3e174c5618e711466243c3cb8be9090e301403d46d188ae12044d58727002618743d389790f5e1dfc3c9852b03d2415c42283a10a3e174c467890f0f2e061c5f4848700ee399436844f78aee210c449848103d200b4018861d0f521ebc3d387b30dd61e4c34184f7118a1dd441748c58f4e23043d4826d05ca086454b824f0e260204292852713a513de7fd881904260abc5cb8fed13862424292852702da015c33685431166167c22185d70c1905be25881e908ae12044d5872707d6130c009816f0bea413c2bd88010c3a1e9c3d488c10f6213dc27584e70cf21a7439b86a30fe61bbe27382e51c62000400c46a3923e21044118517167a09b48228cd5066f086c69c8c5d06a20cda27bc1e908ae12044d58013098617d4827861d0f4e25e4460848513ce0e041c18e310fe506ae59188b282df26ac775845709021c9c1f580130c3a1e9c4bc87af0efe1cac3d4891f03d200b401884c309621bbc48781ab108a222c59e8c8f09ee05bc27588b30d461dd682784651afa0c24367c25b207e0982351d05310620b945d1416f844a1e9c4bc87b10ece07a40168031090e30140b780771062413c1848e4c89ef120430e87af0efe3bac3d38979121e1ea448f877103d21a8c27b41ab8e4e115c24089ab07d6004c30e87af0efe3bac3d389790962130c377890f0f521e4c3b881e9119e231411281ab09d600ac33c86cf0db21cdc5f8884120aa16843c58de9032106ae30e87af0efe28cc1c088cf1dd61ea43d389790ee2121c3ba8c13129620b429885ab03552316240861d0f5e1dfc5878eeb0f4e25e448787a903d213dc275867911661cdc5f88841014e2032377ceeb0c3a1e9c3d487850ee207a44498843111227547f685a11392206410c8221105e413c3ba85d10ddd0fae40288c5098634a42e88727135625a440083eb100618743d787930efe1e5c3d389790a5607a428f8975121e2fa627586790e36236c4c74ad597d2155a4b4c9ab0c3a1e9c4bc88c10f5e1dfc18284c31a5208046a885d107d6) (ReplayFast.packedGroup 6 0x18743d7877f0a3e1e4c0b787970f52247c3d98bef063a1694575868d0d7e00a2058c4570c3a1e9c46087af0efe3ce440880e308ca02c404d40e38efe1e4c51788630b4207b2058c0af01620f247d583c2814f004c2618e0d0bfe10542e8824508ae21944498ffb1032010405340db859e354449a80db01c61b3c7a9816901a7076c0e340a78c421ea448f8bef0f4e25e43d7879302de0c7456a89730b4a19bc34886b10e322e944de898f010a360446d40418c421ecc34187a712f20c0c2758143090e01dc0918d3f04c20c841568ada804b0094402402997de034c0204025814a009443a883120a6224c31087a712f200a403dc3831b9500a622b88670c421e9c46087af0efe224c258802915961e5c03d818f05da0eda03dc7a712f21b443d787930f621ea444988b30d3a1cc43368d3900f6335427d852b0a9500a622b88670c421e9c4bc86d10f52224c26185d10bbe22cc35480290cb60b8c2be854f0a9a1224124871280f7247c4498eeb11161c4c66a8b3d066d00a631087a712f21ebc3c987a9123e1dc41088e4b1942152c27d4025814a115c25880250ff600a430e87a90f5e1e9c3b887850efe25e440085d30a3e1e5c48780a710461c4c110821f0ce21ccc54a89cb035e01ea053c61d0f5e1e4c2e9851f0f4e25e43bf890f0f2e233c56187a90da2063c47288b3090e1b2c5f485a11aea029c6f4402990ca20ec41385d3189a00a4273818c804b00943fd416f841a169c307402582de029417a88ab08ae18943d487af0efe1e9c4bc87f90f661a0c3c9891f0a56089414486310c8e20042e9851f12ea1e5c487828303ea326c24180250bd20b2418e44838c4a1ea448f87b30d06326c3d787930f621d9c5f485110286120a2bec6250f52247c3d9868319361e9c460824d04a6087403e858c85eb05bc0528457044a0bd477582cf0afa10542d5826d1152252c6cf882c8b5718743d487a712f21ebc3bf87930ee23bac11285ab1586174c4678283129620b450281ed0c1e1e2c1068e0e8507174c467879714661b44565818f182622cc1418be88b5722246ba816d17e115f600984c30da50a0e3658cf082df029445384c30c421ebc3bf87a702de1c9c4bc87a9123e14ac3c982890026191c3698415050615f42d5881910162b0c5198797119e063c3ba45ab8c421ea448f87b30d06326c3d78793082a1e9c4bc877f0dd616ac417851f0f2e1b5c18e85a50b4e2e9457546d78c4217f63c687b08b57326c368821115aa0c744e885a51a42006c30983250e3614342358d1f11b515f60fa86d10afa2fbc236881900aa1e5c45b88ce83eb20bc5618797119e07d45f4848702460bf22bec6d105da120e459831d0b4a2d7a18ec60f0c1a327469042838986004c05288a70c421ea448f87af0f261e9c46087270da610543d986830f621d9c37585d10ba61764692882f042232ec5f7869d0dae0a0c32d82e31a5a27440c98b2919b6145418e8614850715f4650416f88ae229c31087af0efe02942fe8457114e18843d384b111821ebc3bf87930f52247c318801309861b4c20a828305c605bc2418889105a3c6440b8ac314661e5c46782ed11ca2e82241c8a70c421ebc3c987a90ee216844dd860f0416120c5d4416f83f2174c0b742838c421e9c46087af0efe3a8c31087b30d061ea448f8c9b0ee20a246ba85ab0506075401284eb118e2e52369c5ff1e2e00ca2fec865104e218c36985d3051b063c6cb40a5814a2012070c05908d9029614680a5110e17f2052c0e108ca02940098463001a115c0cc817d02d637d40e445fd9006115c0708245014a130c00985fd02260c2c3fc88c50fe218843d486ff0fea0abc50c8fa51276030c046813f027923163f886210f4e1ea437589790fea1fec10982af20b60b9c4d145fd806610542fb865b05c61fc431087a70f661a0c3d486ff118a1fd2146c0e10026130c14682770bfa0c2c401826308ae1fe444380330ffe18746ba87a902da1dc411e89d51376316c3218641068a1fdc1ee844d082517f6131865b0bee00cc12e808d0fa90a3622b80e1014a130c00985fd00661fd43fc828d132526ae0468dc2851b0c2c401865b0ba218843d48785051a1ffa4d1cfed045a149429380570ce219b434e86b1010a3412146c519051a23c22fec457014a130c2a484150bee196c17185fd0ff2264e40187ff0c421ea448f87b30d06326c3b887a70a3235d469b85ab1942075480f48c584260abc5cb8a191fd63fb448480390416149429388b48bfb18843d986830f4e25e43d4891f0ee220ec41e884510823c7482a8b3d19360a0c4dd835103aa006c2758723070e12122c6c05f1425038640288ab01c1062634c866b01023412070c5fd1d921fcc05280e10986004c60880330bfa1b3431087a71182152454b81870b1a195c3fd86210f4e230412780770f661a0c3d486ff100623140d7818913ed1b3617287f28bfb02943fa458d88c639ca0f7ca610a81062614c813f018604f2070c80508ae02940f788031156004c2618c110066044c07082250a9212c431087a90f4e1ecc48f86ff11821a0c2c685d10bfa21c4420882d06a606222fec6210f5e1e4c3d487850b4235d469b899b0c1e110c0e8820b0d3a19e4366873702ea31840aa85888b1b18843d986830f4e23043d486ff123e004c2618c1100661524258865b05c6)) (q (ReplayFast.packedGroup 6 0x130c2588dfb0496030c146875504c630d440387f50e163ec415a87f10f721e6c48186fd0fe60b946f98c230c3207aa146c02f013a0dcc09e801f02122a3a125c3b9100e1fd46e987f28357003c22b8125014e15bc06f802f01b6099c261865b05c60c2c23184650ac6061c83483b902a615bc0d58709002a2a74403862b1f621efc39f846b08da0d1402783cb04863c3422741ab986a1bd40c8c1890fe62aa459a4189904634b4406415390d6219c41d882709ee218a053c0db001e037c0178457024a004c26181890cae118c232800d0732029c0cc8cdf1401029e2e88267077206ac0a98125189e0b94053819101860f342638def039239141258565030e41a41418c3515521bd459a42839e9e3ee2125c5d10c52156c0b58185047e013c31d82b5100d07d619f839883df0b94132824a814f0ee45088dd3014e22720d5c86b09b629f20c8c3b911de201a0c4c00f01be00bc06d8457024a130c32d830b026e118c2328399002e15a42b090690c4e18a48178a9d160d037e22e80df001e115c09280130cae06240c6c56f1341062622b800f04ce004c06f830d0cae036c09284c308c61194019800d033223dc5018d0906ea189c314801704be06246f781c91c8a05ac0c2823f009e1fe423687410e7e19fc39587bf064627747f289bb111d0626263908901fa36fa0a9c841109229fc41c40df801e115c09280130986294c32d40db8cba003a068c85f1076209c5698cd7215d024e74f88ec801f1174007404192361872007c00f100900962ef828c801f003c333401982d20672007c025001e00642dc8b008033004c01280db001e010422b80190ff2024c41e8871102621cc28b8e568127004c020841501be130c00984150be6196c17180410c3a1ea448f87b30d06024c37f86eb0962034440b88870be6196c171841502a6167c58041538f52247c59e87b30d061ebc0f685fd03550346139821317de0abc4e18b971fd62744484820b00ae2e9c45981550d820344148409391123fec40c8b3d19362e5c04940df8c3a1ea448f87a712f21ebc3bf8771108621044068b3d04e638d45f7868d208a0c5c10b89e10cd6177c3cb40198986004c01280db001e01042f983e90cb60b8c57e80190b3a18fc41e8813034a3b6c13982130c460abc0618f8280830fa42f9802f2072167423288d51a22344c76d401988ae009400785f30986036c1f4865b1e460b8c017801315fa40e42ce88bd0c7e06947158d1108ca3b6c5018d1301863b8c07e8375071e12a430e87a90f5e1e9c3d986ff0e5625e4341848900ee3adc4e480191eb2279a00cc81117d61f7a007c7fb004a130c06d80130032003c22b80e3056e15dc3c0816d008216e40f74041907639dc408400f8032010432b800e812734847f5400f804a130c009801901c618743d4800f0f5e1dfc37580db008215dc0c48463073e06340498841022618743d3897900f61ebc3bf85d10f2e1ea448f87b30d061ec43b387930dd6091406f83e50b1e3a340a884bb098a3f843228817055a09cc1098bef13860ba42f2831d0f06023472d813d027e0fea049c5d108ae3cfc6cb818701260984006808d095a06440fa842907ca164c2c782dd02d60f040b689c302a6203a0facf7d1dc906463a38de6831b004c01941898986004c071880082a712ec7f040df81be131c091cf7d1a7d037e06b80df117a166a007c457004a130c009801901c618743d886bd0f5e1dfc06d80410ba215dc019886510c60c2c6cb8b55202a061c2a8837508c6098412d8077011a098c25687df001e376a020c4c300260102071cebb1d89006601284c301b6115c00c85ed0aee038c2dc82b70a82229c1a286210f52247c7e040e3804a00642f680db01c617442bd84b10fe6187409187a712f21b440a98800824718743d389790da223043d7877f0f621ea4421884100f61e5c6cb8123116e087471740e388ae18743d7877f0bda174441d882710ca218c5aa85510706313200cc0db004a004c2618c770e4e00642bb89c70fe612c406d802500260c3430e87a90f661a0c3d389791182044c2bd87f502a6004c186811309620bcc071401981b6009400980190b72271c7d5902080331c9c06d8c7705c61fcc13686210f661a0c3d3897911821ebc3c984b10fea086454b824f030e02042b48375090a00645718aef064a1434309415384da18743d3897900f61ea446087b102462cd4626818f0a9e1bbc242412385ca0bb4459869d0e621a8a071c843105e3d04444826d123e326c37f8b3d199e086412780810ce6029436280d102a5036e60c8024816341dc2a240a790b62c2444740a58d221a34338818901020942014c7a907d5009633388050ff6009426180a50052200400980a7100612c412284150c3a1ea43d7877f0f0a1e9c28f85d3119e1e5c3fa87010442087c33680050daa1cdc4e581af0321029e2ff8041a09a00ca014c7fb08ae029401280130606130c706903d01b6029c2e8861d0f5e1dfc3cb87930f52247c2ff8415085e10d40148867103609cc5f78041063a167c0588d3f099612f43228a9b1cc60fcc1b3855710ad02c630e87a9123e2fbc3d7877f0ee23bac4458e35167a411c575402988ae029401280130606130c706903d01b6029c2e8861d0f5e1dfc2ff8415085e10e414484b1119e061c6de826104c601dc05880410fe2) (q (ReplayFast.packedGroup 6 0x18a4315854b062a3b340188eed08b2115422b85631aa634d468e847e838f0434381801d03be115c1f4410d8cba05fc167863f0e86343c0868aab03b611e4121410d8506059c0ed800d081a04340e3823f0c520cf42a0440d80e2008c11f84f5081a18a42a04743899204ea0e3c01d021a13d20bfc2cf04fe08fc031823d18c6099c03483e902ce00340ed80230cba05fc1b0874310de1e3401681c7117a0f8c2ca85d10c921f3439f82cf04fe08fc0348c6304ce018c1f4823d02ce076c32e817f0f1a00b40e388bd001a008c381840d005e0f8c2ca860310ba189c2a087430f3521763cc8db08f1b039c5cc831505491d0e13f823f00c63ac21f4c2cf0f190d8632e880882ff197440482cf04fe08fc034823d18c6099c03183610cba0fa4437885d02fe36c21b0c2cf1aa20aa418080e682ff0b3c13f823f00c601a46318267047a1d0c0be817f125a00343818361080a15042b58ce1011a039c1528cbd05c632642ca485d84fe0b3c6318267047a08fc03183e90cba21bc03487cd0fa21d2c3b3885d0e862a040be892d001a0d842a0856b19c201dc2438e7e90bb1f3439f827f059e318c133823f00c60fa432e879b90de013c3cd846d10c10fa613f83e91b751e6e3e58711059e09fc11e84b501861e566d882a88ed30b3c11e823f0ed236c4037878d9cda35423c1cb2f08111dd65b383410ac91d1e6e0849f025a02441da84968e83214c2d088568e4f2b7c43147198b722fd2377c4511fb91b8667784ef16e11b6626f8a4a8daf28746c646d5803a06ec71e46d3901e1f74045865d14f2216a045c85d101e11a43ee808b027621442718c788d9f0664021411f823e1922096c27f146a2e0c09688cc8d970e445168bff085e2542360ce4316591aa65b286a39c6e159233fc53f1e3511f620682431e9e11f426a45e3907a141437b8b048b0b20dc43d87ef142e212a20fc3d30bc61612000c001007212dc25a841f07b119ce27484df106e003c415464396f21f4231dcb65072a2f7c2b58a8302ca0db2311c01d09b1186665a87e48bfb06bc14945f185662a4a2f2c8a509c62212265c149099516ae0cc85939bae096a2c6cc831c82357a2bec4631a7e06645b340438eba010c2f8454f89d22b444c2454d80162d9a2a5c2a9054604cc660450b904e217c4368ad310c233bc486864a84ab2eb412a8f808a0b2cd47a6825289f70bc441544f794521f82275c2551669139e0a487de89972dec28844718c961f343e8873f0ece11c44308a510fbd130e4c082f1141a1f3225eca27107112ee25280c1017a11fc0848c7c895b16c46c7448381223bfa1fdc16516cd0dde1bb837b11690fbe47f860f0f16074475643e988be41a411e43e598f2205a1dac3b5002d0f0e2938712876f12c452b437f98ca01b43218c5b06ca11fa19fcdb104790cde72083ee86472ec4605430d87160d7c1e242f5804624b455c42f390f2265444242e9979218ca16ec505001e142a164c38f089a0f1215ec56d0a810ade00b829180de09fc2528e5901810a3622b812483d7331c28a41ab847e352403781e50045064e22b813a8057064c36a86d90cda00ac273837f090906462b58d091ce5062637b8cae82a7195432b813c81c7046408b824e81bf21b483a889081b732543df88030ffe1fdc05fc773137502c62fa904e814f3b1418480e28027154448c88ac801f115c2618013001e049405385ed01622d9406d80e308ba02fa06dc457024a0e3c0d540bf801e02c422b81250ad6029c2f68b6504ce130c23180df0732158c009819d02ca15141a281690b2e167c06d80bf1502201c4588566817f003c0588457024a15ac05385ed04ce130c7628563002606740b28545068a05a42cb8c670b3e3a3c25d830d025a31ac0c382e301b60b6c088804f100e3edc39d873f11821efc64a81888163117422b800f04ce004c2618125014e3b142f680db017e0c3423182e3016215bc2b1818702a63c0c74683e508ca05a40b285970b3e173c00e81e71f72099c40381910f7e2eea0c8c6f70321054e6f78bb91762165a05fcec501c60c2c1f48afd20521e52058c0db08ae003c2618125014e17b41338ec508c60b8c2bd80130962037c6f8830d073204b468585610c4e18a46558017017e001c0b481651d1e165c54e83e50b3e201c2e781cb0f462e7a053c45d08ae003c09280db014e15ac54582670026054c05884651a7617dc0f5830b1a7e2acc0cc8ee514f637bc5e58541068a201c7da824b8f7e1cfc7e040b188ae003c09280db014e15ac69f82670162167c2a1816d02fa201c7af8fb51c363d0c3df40b188ae003c09280db014e15ac69f81510a56099c2a487f9100e18cc3df87c50e7e1bb437b868304960a3405882bd10050a366fd87f305ca2aa43f88e911a59092e411846b068a1514058816d1b8e20320f5c56b134223d44734153814e003c0a981ab88ae04942b58aa11a1223e4232906882a7115c0078125014e15ac23184651c29037e22b826718220492053c45d001e036c22b8267024a029c2b781ab0cae34fc06f8a0115660dd403b87fb100e277461f87be81bf115c007826701b6037c1dc84650356195c09280a70ade130c0a981eb0e120a34370862b1a82201c7d887bf0f861cfc3b3846b068a0f2c21f8b5d0a2907ae22b800f04ce036c1dc80df08ca06ac32b80a7024a) (ReplayFast.packedGroup 6 0x1cfc3b38fa111de424c0ff87f9188a1f5247dc6270916158214ec29d10cd1d967548455145e115422e856b05b2203404588fb0ec9022e045884c91f7052422587fd101223ec40147658fc628743f742d98b721d942b58455024a251c32e8ea908be11844cc8f2b17ae1c1c4b9859707da180c00f8405005a081c0738acd05b1266622f8ea90b721c646a58dc5134a2a945ee494788aa1d943148dc91d511d9622a83a58b7215043c086e91e5604345f940a98292112c53789470ec61d9435d8999074a02a2406c7e710ca21546ef873d8e7a29ba14ec7e9137a206a0ffc83b0fb626f440641f583fe2f8c0fa829c8f6b097412d87b5000e067a430c4e310c119f6439867d10e92a563fb87fb136e2002549d07d0fe92a3e40a8ce910252a2e7e18802928737ec4a1882294e731e43f34a6b9ada12aa1f7cdfb07de2002530c49b0ade0e4433186550c5e125c7598e99011e0a02529c7f70ffe1fe44038f1510050a9e49587110c6e12d415680c3054d11f6291871302ba15520c9c1930fbd08c62dc8bd7046211f2351c6a30ac1272e0a4826b139529460588ea91ef1050628881410a1d29163f2856f105a153c438849b072200543c146438c862c623c1c7830812125c0178e48945b126c2b88a2d07222f7c2178408946b002c8364a2f8c52372250ec4e31299286616b892c942f359c58c4a1180d209e411f447d88fa1912506c00f09a901960328242940b019400645c58b8a42aa4f3cea908be41b424d8bdf072217dc20449e180ee1b8247dc4e311f50c36186838b089e10bc5b249dd93ba019406c8d630549277613f8e929397303c53749c980160d0c71942f58ae20bd234dc56b0d35271e51b8c9293772da421a8596936b070c2a0897316d2352a4d1cac502022b324b2cd090aca2d9c78f8cb68e8f09f45c18dbb12ca1d1a4c9c007140234ec21c8600930b1774769860c835700bc0d5434f8cda0d3c337497b8432316459a49738b2e10d42cd49598bde2c0a49dc45f08ba246e2cb859d080e0fb248ccb4313011e7e242848909be1e7a487c2ff19912436252827f00da02f236fc27b1c451a0628b835106b2287c4aa85db12b21a7c324815d0f961c443c284b5096600fc20e86710dbe1ccc1ec85a10d0223c44d788fc920b31e43f0431585520a8c09983148e6b176c68c4689896a12cc69584178d12143c06784170e690f961f288af01150f961f287e491ff2134430885f11eb324c52289b691df1f5c537880e91cf1d2c39f846d1f31239613d8d45118e33844b5848d0135236e4da8632918f09ec670802d026e067c53d48c588be1184697800d03463fda458c46d08d6362402c805319a522b60e182a8915330f431948a78a421c4a452ccff013604ac0884899832e2c942b1488f83ca060a415c7ef0fc61b843f0479b806217bc6bd458f880e38942c745cf83ca173a3cac5631a1218022c7c58f0ac112be23f8455095d100620085948e1b210c417870d0fcd1e363178e8b165d1da641e821910511d0e13c8b828e4305940ce46a999d22434677447189de25ec6744467801e119c2cb85951c5600847124467801e16ec2de8e251c561672206c44b14f90fbe539869e86df2aac23c8e7886af03ac0bfc14d02210436086845b02fd06ae018831482ff05fc086804707dd064e1ab87dc82ff06ac2a48193021a001c32e817f059e0dbc00a846708e22e64152840d17ba16e4003819f0012011c025823f120e18a431583150a8200bc62a89a488e30134086446788c20432206c2cf0552389c00e840c8357043423081aa881b00840ef84d50e050fbe0c9810d000e0b3c27a8021003a135471d41ab83561fea1f4c27b047d0dbe22d810c83570b3c08681ab008e08fa0d5c2cf02fe1974086819310de0dbc01a828904f606ac171804d12690dbe3f7814908b621b45258511106e1d8c13d90ac832719740c941ab83561f8c2a7882a838f1fa45258830835733a43e687cb0fa21d2c3888767090a30146fc8689096a12cc20c80cf06621b0c3908c93070d04360bf82cf0356071c086823d047e01143ca410d838e06ac133810d0e06167c32e817f059e0894131827b1a8218a4315836f04863ee4027804501da2ac41548b99054a16440e1819d05c6158c006845f067a317c40483e90fce21cc2a7882e87d321bc7d387cd0f9e1dcc39f86bb0e961e4c80d8f991b3a2cf42ed83ee86df0b3c0f28db103063544154854b07d2002c099801f15620c542ce803107d9071e167836f047e18ac0e3436f821a1c0c2e285b9059e06ac133859f0cba05fc027804505520a9471381a505c6002c6e4817d02d218a42a288f9068a119c48281db10123cf432587cb0f0a35ac40141db91323cf423841c782fe0b3c00a810d0e0616e40d582670cba08fc668827b0c5205f429f800d08be0d0443786a9078e200453587770f9a1d2c3fb89b70ff506ae0868703059e071c49685c300de06ac668862b0a7e11fa0e3c1c7021a1c0c16781db081a1d0c1b787690046172c0378dae8ed305fc207840b08ae005467c876886df1c0c2cf865d06de115422b886f08b21da43148b6714d63bac4008f3d0ff622fc3fb436f917a16fc037836e8e870b3c0fe816915e213d403788bc881b0b3c315833e83b70434381865d059e3544154813303b608fc22b8d3483b70aa4099827b1a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf862dc80d687bb115c13343b1958a3aa204ac09104fa005c04a812d1dfd0eb600b890d04fe129451f812b1b550e6e22c800c86e701b47a44189831234b2164c63f16c224b2141c2d7047d095e108896283cf15bc4a7865d14c1078e13e8091132e3aa20f0c56f0722280475441978e2a1c6c36d8699003623f42728be68323051c289417985e2208209dc673105104be03880d7801e198a038c45700e223541cd82d501ad044659d881a81bf213c4388a6710e9035e2318465050605e400640bf8896190a038c45700e2035c05f845d04fa0494007813b08c61194006819904be096c0468efb0732259c7c840bf88ba003c03880d708ae049409d80df017e15ac3fa9071183902fe3ff87f904aa03443fb87cd017e200a06fc00f00e2035c22b813b113e212c41b82190222224406f89128223003c09d8f25024a15ac83840d788ae0494007813b0e123f2a068ccb91eed01c62328457024a003c09d80710ad6034449681e30c8a150c83b8aa481a3115c09280710ad6065c007813b1a7e002c06881bd1a12131c0c3819920d2117407f810104aa090c7928c1d029a178c41140d188ba003c22b819700e2049469f856b12a20dd409d8fc90222377406b8033099a2264559817d04aa03440a68c1d1482250c4ed87da8223065c22b812500e234fc005856b1c2a0784007895106ea04ec26e82dd0a0e04bc06b8ee1132604440c882550b0a034402790690c9a15145c787cc83c3002c22b81250ad6003c0808641098e150c28381651dc20642038c00f08ae04ec7e58071003e2ac47f040719a7a115c0388015024a117473c802303c2191411f8243081e102c314862b02ca0f2c2a641e188ae01c40cb8457024a002c007813b1cf2008c0f086610ade3fe42288b1d005e282a0f0c457024a003c09d845d001607841b886df04aa202412b81e7005e06f450541e792a218041ba83ad0ac625f4317818704c6079a12bc00f005a141c50541e18c8207820f3c829173a095a0f0c457024a003c09d845d002a104c36f8255101207843178263046a2264742816b030e079c017842d1415079e0f3895108a20dd4522851912fa20a412bc97b1079079e43a87e90a9e20c20f0c4ab07620b244a8419788ae049400783e504ae007c201869b001e115c09283e504ae0f741f0800d12a20dd40f3864502762a9422e84c50982007c1e686df061e0dcc0198427032e078440485d1131a2bd43e587851a9e200a1f2c3e508ae04942b5848392161ffa1f2c1e70c52115c092856b0ade191400783cd02760e6c7f082d707c20f74038800d048211740b28e23073215a412a85d1101226343e787931fa227d43ff41e788ae0494007840704ae15ac2e581e70c5242441cdc457001e0cde09d8fca84af095c641833684e30e542b04257886a180482e802d16f9082632e808b08ba0822119c2030345082640487f70ffa138c513875f123a36343f9408b80b6005c24f845508c209f4241405b8fe2026422a845d0466117422a80990116016c104825710d90826138839b09c608242f2439b91f630544c1427190c221ac6758f56846720243fc87fd09c60f9202dc09908aa117c02d876511f1016e22a8099011611740b6805b10da1fbc39e89bc80b705343fc823300b61f52119c46d0e761d1448e86e70de208cc15682af0e7a1f8c65387da84af1fbc4ad8a9e841329e43f1419383261f920ffc2ab1ca60a8a0a6c7d504e21fc2054cbeb0fa90266754846108ba11546938491013219741cd880d0cba134c32b82e302a21cfc054820906060c2c16d80eb029a044412b81ff1f6a1f143418b3708da11ac02d8345032640dc3f2425791de207c70c8a3884131cfc7d0909304121f5c408880f103e272c16288b084131bdc376873f042227340ff82c3146208b44c180370d3e1f14334868303a907fe0ff87ec81531cfc406865d053a147c10480a914aa3e82054c3030dda197405442099e4e207a054c7f5055e1fe410989b10fba08243f640998922115412b809909fe3a9432e839b0e7e02a47d0439b8ec61efc4778983041f1fb4537885a8153203439f829d0a3e02a481341ff937a21aa054ca551e4d026612b849108aa118422f8ea90736083c32d865d0152125c03b8099137240f456681ff1f6a1efc3e1873f0d761bdc3b38fa111de277c82f41ff8fda20d440f886b1d7e2122054c65d015217fc0d188070fe2278c0b6816b038607fa4f1c2c313061efc39f86ed14623e82054c65d0ba217d4592816d100e189c4068f270ff21b4c104805b04e202a44f9420f88aa1244406850109ba197432a81bf11f63c9c107884d10ce3c4c4ccc5a3081923ee3f6881f18f221aa107c6d318f208266b287e883c308240b581e1041d06fe75481bf1275095e230845f04ae140427f84931f09095e24884550cb6197412b826119ea01dc40388fb0f3317cc2fa803284af1154248865d0cb61e642f9843904ae097403b880711f73c9c4c187bf0d76278a12bc62b04ae125a3ccc45f073635f404b8d9b092d124675488fb1886124470e80330f32066467a479991f6310c248865d08aa118422f8281133215ac3cc88f9091637fa248c46108be12442808f9e93333b1452948fb9d52195c47d89479d7a0e5c50148fb8cae23ec22a865d0cb2118440381ff1dba0c1c1cb8099092d07fe7da87bf0f86) (ReplayFast.packedGroup 6 0x5f475442db85b634821abc7c713d50b6e1fc898e841f01942dc8666816300c401682dd0161044e26f87e281fb01cc3f7409f8c922c6479440738fba119451340658b72198c039820f01fa044c032862f0b721fc44038fb30b3e027c13187f9098e37ec5ba8962849700c401685f5037d044e10780fd00e616e41f0809f00ca167c2b88dfb100e044c04c848105b5083e039824b0a76231410742db8ae2200405086330f7e1f043e1873f0dee1e4c3b387f315521fdc22589eb13d2143c28a85dd06321fc43fe87f909ca1aca107c24b01fa027c03283e10b72167c089c5710c521fec10782db0225092e07e809f00ca16e42cf835706da15141a28807049618ca1b6c3e10b7a319c29f818114ae0db42f9838d11e610a41e0436d800e002c69780331dba10b21abc06500e616e404f859f05e6002c47c816d100e18cc3df86ed0fe6371c3f842f386da0cf45c340fd80ca03f4179849f01310bce07e809f00ca0f842dc859f02261fec52b83568227225c442887914be216a07ec09f0936129c2b885b907c201942cf8a57170e0d143fc846b123e1cfc3b087bf0c66044c179407387c2027c032807301fa15c424d8a57170e0d7c1f2c00d009618ac67040fd80ca022c0398245013e01941f085b90b3e295c3fd84ab01fa0d5e3fe84df0c661efc39f874b1f3211ac1a28d1a81fb225c1ab888480e709142dc83e1013e167c03980fd04fa373416d8897110a21e41abca5f0d690b6e3fd80170ffa137c31987bf0e96239c673804f00ee02f207ec09f00e616e41f080650b3e00543fd80fd041f201c3f888b90f7e1f0c39f87670ff226f43f18c930fb903f61f0809f00e6295c07e857100ca16f45c38c55006217cc59081c50cb616742338429079103f62b88073013e01941f0830314ae2e1c62a878d1d4901ce04f806507c2319c2dc808b1d5237342b880730606268a039c46100e60054269859f05b60d5c0178eed07960d1407e411382921fb207ec80704962eea04fc455013e019463385b90b3e03f41f284a508b61164239800d0226189c006806507c216ec2dc859f0a8a05343fd816d02ce083a089c113100d0f962dc809f00ca0f84633859f08b6116400683e50a7211dc23d862f04fa201c089843909770c0c595443985b6229421c830b06ad10e632d82611d1e10cc5b443e5813e03f400b8c6707ca01ac13e84ba87cb116422d809f0b7603f4229806507c2319c2dc859f07ca11641ce845b001a1fec40381130872026c77484bd06060b8c32c843d079a3ecc31a87bf0f8a1d2c3418ef50ace22a44db8850897b18a412e4439805a0c2c32d86290f69044e07685d10bea17cc75e8033022610b47d98abd157e11242218d20885b035456643e5801a01941f085bb0b72167c2a2814d0ff605b40b28167100e083c2fa85f30cae00cc1308ecf1f661fc431a87bf0dda2a1c3fa420f8b3a0fb4219865b1c1a0b8c10787610ed624ac3418bbb1ed5083e10788ef120620fc26f84bc81fb37342b884a106d2005462f409f80ca0f8463385bb013e15c43a984a106d20a045c3854508aa1164035816708fe108408188ad085a0f04712839f0872167204fc4550ff616e463383e100ca131400b859f01fa0f9403b809f0a0e1efc5dd8806813f3b2c22d8459001a027c09b8acc8a0f1d2c083cce70ff903f62dc8c6707c2019426284a500d6167c084810701fa11fc1b1845b001a22b44038fb30c6a1efc3a587f7100233ec3fe44c58b3e1fec403856706fa1d2449588b90fe10f9603584a501710df68588f9d090e26dc03e87dc86471bdc3a587fb136e1c32182c2e512510ade17289290fa901961f283e118ce16ec2dc859f06460adc00a80651a8e0df41828571098a3aa41cd84d313ba003419e834118be0f14315843f047e013c2c285670a0d161643c88db10bd159e26f87fc8a0f143c3b1873f08da1fe2262c17d12422cac78381a2860b01941f285bb1a8e0df415b83230b72167c1828ac50cb63aa426e8807089e131441787e7149621ca262c7fb15d226da227c84f0fba292c41243058b760f9403284531a8e0df419183e118ce16e41198307060a196449080330736134c4ee800d06820d0c21e437d8bea17cc2c88033060e0a8a032c0650c523f12032c2b706460f8463385b90b3e0194227817d146a39ac22a82ad100e0df4640444f9d52201c31987bf06fb1bdc3a587f70ff61c341be879e80cb113c13182b7002a0c8c1f283e118ce16ec2dc859f085a13141718f230a0e126c2508a570ace019429f8da90789141e00a859f1aa60f2c22a8345098e11ac277c86b107624a43ef44c78e7e1efc3198806898b16ec1f28323089e10b415b8015098a18ac59784c680cb15141a2835f08d6003439f80650f7e0ab434244c78c5619546a98501037d131615b801506460f94752865b0c5617d42c88d530cfe068c0b58ea8889f0adc00a832307ca16ec6a1862f1a8a14fc754839b095610b41e28341073e2c6c262442d889e10b4262cf231d490e6e22d839a856f0c8c1f28c670b72167c034827f15023f147fa862f130e0adc535804b100e027c3d28633026e1f0432d87930ba2300a191c3e50b7a16ec13d8fc51a8a231c670804b11ca003446b8343098a0c241918a50898b071401985f30b3913062778e5e8923138c3fe446589c61f8a1f2c5b90cc5)) (q (ReplayFast.packedGroup 6 0x338424d8e1e81a315c40868685150200541c4880901a21fd21c4c49b07121e0a27cc10d0ae21714342817d05ea0b5c5408a0507d205f4404810d0fea3aa4068c25501a21f443b3886f09f213da342c7810b7217967c5854116d20d9c1af80311a2212722c0cdad07350ae653882b90f7d0e962b583a48aff28d475444c584f613142f2454b826603aa280c39b03862344456449d8b2e166c21a83ec862b0a8c2a583150406158a245cf7b05450ba61088b6a815f0e443658951015e06f4088412f813204bc3fd41b1801e295a097c1b1025e1a142ea88031012168c00787fd09be122c3f985070faa0524174448b89be168c36c87d50e121fc4108857e87ff00c401682dd15cd06c60d8880685ef213c43c885f14fe21c2097c0990ff6296432e88070d0a296417b800f0a9204bc42b882510a2168c26f86330afe22a43df821d04361d2c5a08484825f17443428a59001e04bc3fe84df192612743b1434791da071a17bca590cba04bc04c82f714b2003c3fb834710ce220444e887514fe324c280888a868f1fec3fe8807138e23b217bc7f7025e296414d87d50896003c04c814910061fec3fe84df0a261d8449588ed1ee50a6e13e8466818f29bc3f240998d0a04bc2e880990ac2122c31740998d0a04bc2e88803018e06c414d84551d52158c5ff816501322a0c34d429b8cc606c62ea8360818f1a142e88bff04fe082433188071006168c007827f0ba21a145ff81e30bae098c14d87f51f661acc3fe87f70fe61fc42258f05187636dc2b386c10f821ee42c081b1022a03340638d210dfa0bdc1a383fe8537174414d86848d671b343fa429b91c204bc75485610ac60e5c14d412f825e17562ea8802825f202432e812e8d0322242e9888a825f04bc40186850ad60ee434088070ffa1fdc3ff86330a3236943e187f90ece324c5e2469b802e201c3fb87ff0a32369453887f90f8601243b38a6f0fa9012613f80488d0b31cc4004681900615bc2e988008cff02445c18ce103863dec08888eb08661672339c56b0a81198639a8a2112a910ae1b48571094210aa31ec56b08aa279a31dc56904c217dc75d460189be2f4c673444189c2110428745fd81fe00221edc5df07b5179e1038f608bcb1d7469180471d4235322f1cb7312c916f64df8dea8b23340c1cd8d4b038623dc7bd80331d9e2aca2bfc8a90afe37ca2c2c55503ee15422bec27918c5159e6b486368a7f340421e453b9b72121229cca2313210f0e36281208523086c1e1404980da12941488c7e8013002409880ea801301240988008823717743028cfd0235141e13e87548a03179c3b044ff844a3f2a275c63b14d10eb638483ac829709ec3ac84a500da005c05e8291147e02340a544c78736131613d819904b6241c25ec13700e912763a58ad6830305940c0448d8ad61ba204ac49f012910ae1e583c7085611ee776895e88ef138c39a87cd0e7e1a04235447389be307c53840e59f160392233c4a50c5d119624d80150ade0e444b58782804f23b425a84b30002033c01383d888c32c9c22dc17d073510e62d982bf02e6312a1a7cbb70a6614c40b8834e885b16242c585d90bae3c8220fc5270b0d0bde10c86710cda1a7417b85fc87470e8c235437d83320e6a184c6310c7902560f1809485e70e6c17942db89020df213bc517130909d612284ea826b04d466e420f8a3e107a0ffc45d0af907be10981ee81d303744f840e788ae388a033c5ed0b290036033800c81b3036400640dd81ba0032031c06300190136026800c808f011c006404b8096003201ac0350019002600480e6813b002404e4007800e03a2075c00701cd026e00380ea80eb001c04d405188aa1184754845f00a2097c12e8f0f20d23af459980751a46044400b812d04ed04461c6849d092d01d6754805104be05a412e8ebd03fe09d41858461001e0c0c07582e30332115410780750296044405b80bb093a005a088c11105b621a440e884720b61faa16dc14d085a188428f87a715261c02088c8670fd20444422427598ce25ca0ffc05104ba0c2c230800f060603ac12f8ea91e1e2ccc75e82e308be41a40b48199030e11540ff823d041e09dc1c68497093a0534087842d04ea18843d487af123e1dfc467829c84eb21a440e8275108d07fe028825f1d523c3c599825d1d7a0c0c171846108be41a40b48199030e11540858241021e07fc1078869103a211c13a82779cde23e213ac38d092e2cec24e87ea841f2c3404541ff9002221c30f87af0efe3be2087c20f12e501467548461001e025c02883031b7a05a472a8ada80a307fc2468ea908aa02446e484390a56043c04b8461001e03ac048849308aa117c028865b04b63dd42e88e990be6061c13a8819103624cc30e42758faa10b413a82131cea2c4443340519d52054422a82e306123af475380510fce1f5c13982130fbe18843d487b3174a1bac38986832136270a028c415001e01445c4881504ee052431087b10f66284c4a287670d060164272851505b60c92028c811055e084c13988650c3e395c48487a90f66148402886eb0d0619ac54389d1163d07fe2468ea908aa02446e48439012e117c23087eb10d220740ff905b108d07fe007824506061e240ff44398e9e022a0dfcefb0626081c0df442d9032225443287e71d0e3d4442143c1892e140427f81be86db) (ReplayFast.packedGroup 6 0xed41e08655092d0316613800f0ffa04bc775861b0f421efc3e087b914fa1dcc3c987870dce112430787ff0a66281c0e88801100635ac07d815509ca12d44d780c9018a06ca462c8c511f9240623580651ab923f647e8c2704f6014247ecc270c6200540458571093603441e3834508d61cfc3df8f5c903f1efc3dc87c30e7e1b9c3b3846d096a28a4602803900bd1ef63e88767144e213c19b880e81cb049413380e487fb00e407880ce87c305a448d43498c922b6457640d1801e15c406840e587c2039479586728003247c49587111b1211ac31b88ed069203e4348868d0ce21cbc000426b89c6293c3de402780b2014c0a4826b0c6624bc6cc83fd09ce1a340a880030d7e1cbc75488d9004d0416082814e823f1d243a5891f0f9a11ac2368351023d1dee3e587110f9a1cfc23680f1096914e629c8b6c8c4706ac48d458f801e1b1c2c786231a0e257a363c4a1103d1a5e2538d868b9f1dec3c78957159609dc203c66d17f905be28b87130d2e1a84548877b0f1e1e1c0f686c7159609dc0b78196871f003c2f685630ac20e3c1c5891b003307f400c410b801e101c4f6824111fa042c1818dbd1262067c0048acc880f36c45f08a7b0cae16742cb84070b9d23f600789ed0482042c786903105be350c2f981dd14c6166a47dc00b072632aa47cc1610cb50cee19d854081cb0f8407247398ad617b47628f2f16ca29a457c8e250b2a1ce42ce8e81196238aa477cfcf0c252396080800891c301942a145fd8bfa0fa2464c2ad056a0fa43fa85fd8606254c2fe893080bb015c02e88c891b7387c7c648d98ff613a627484df0a8f2024264c00f0ff90eae1d58c5c80ff18743d887670f5e23a40f68e0b06b601fc38a447982f6013c23c85470c8a05b415689f8836f133c55584c91cc637540db487990f229c443841978ba62c546b58b910c1e065c62348d5837613d22c8c10d0b220e6c2e0819910c3070c6ca45cd95b212122ddc65d10dd0f1e644854107960f1c4d485cc878f15041e583c70b762fe22c7c39b08b226d40e180650b1e21842f6891a91972cac1cd48c59b9a115404a48b98ad620d2458ce1f00950b7622a81da82c300c401682dc82bb05740b081fa8b6b24044bc85b487f70fec2a148a5904a1f74465884e913322642f98ebc914700344638e1e913f0da462f489d9d7a195c32c843c90db09fc43648999f120c4a442c6df06ff12841bf481f86d21d4c2b88c5f103e11fa03cc4f100f1220e0a3814315a90d5e1ab8ac886df0dbc1cd4881911e090a311c0210c4521f61818bed12a521b60368e9d073521ae0b2824090c317bc2ce485b806200b45c648518fc227fc427483f9f5a1f5230cc87d0c3220b20bdc47f155605ec1cd46d98a9e1b64404800f10f920d61cd845503321dd2410c7e710fe1b64417481f8166005240dce7d073520567c585468fdb3f5c31247e38f221d8c4b88ccb13d101fe03f86988f8f128c23f44238a3e176c21186490f9a1f2c50f87850aa2107458a45df8bbe31a2134c26912451ed643b88a309be003c44147a5959631744ab45b5a03a122219fc33f0b2d034603280d081e71c4449588ed0c6618dc25a84b30b6e16d40798331083a2f3a3cdc7cd0e7e2cfc5ac470d8e1a21ca3c6c765109d1e261608cac8f032b9443246cb8d9621ca3b2c54f0fb91d566a58405079d12f612f84bd04b51cf62ce84331235186e3d086328b53086c30d44c5865a1c5c398835d0b520f62103c27b098a010c67041f59df60c4c10381f48e6b0c1c0078735158a18743d48711054a030c75487fb12da1ff239ac65d10090f8e0e181bb01ba03541f180228dfb330c13046f98df20bda378c6f1106907ce09d81f28673151419c88f88df312143a4874b12561d8c5138a7110a51bc66e7882c8dd300845d846e581b2008a36fc0170091171632e81da897f1e0425f85c50b7215047c5868508063cac5558fe0897f12fc7ea46cd9d5e15a2218cea906820e6421887390f351b2e28b88708d83368c0ce46bb9256292235cc35d17020e1a221c61d0f52247c5df898f17de31ba0a2c44309c2143a03cc14500f22baa35ac32d07b11ace2cf82bc8d370e1c5c0835a8d0f139434346958a3a175610f870089f7110c2eb899a8367146434a86910dc619c41968d4f0b1617640d944e78cee1a443628671065a0482260cf35210d0f3e005849c86bf146c0668b5b176e0f3c45942f58c920bd432541bf9b4e06fc53d40d18a8603442a042f5898213ea174cafb10bd076e057866281a31c1c1b3835f093902be2b8880901a2076c27c82f509ce373405787f1100212443f982e9100502be5868571015d139e3fc849114561fc217ac8090ae203440ed84f90baa0bd42b880d103b6139c27cc7810b721c1c2a089bb0b35139e6e684a703b621bc2b8880912de1f343e8873f0e961d9c3fc87fb071311ac1a2850f0df2121219bc7d10ece1f343a5873f08d634ac68f8bbf0dca2d6217ac86f002a192446c82f4861b241440942f58c921f343e8874b0ece13dc288850f090a10fc1ba83c5068a11ac27341db866e03462b8810d01a21ae403840d18ae2171417a82d701a227b4086854506be09541218a05009e0d1440486850baa1fd4540801514ae28b40ed898d0f9a3b2483d40d18ae2171417a801f150200540be84f9061a03444b5827b118e))) (q (q (ReplayFast.packedGroup 6 0x1ec1c787090406003c3fe8469016e17dc2fc803302521a8c1c580e901123ecc7da87b90dce28ec25a813f017104a66138469036102e60618152816f003c47c856314ae0672047c203184e023c2b58629016e17b4762818d09ba1f0c04ac767144e1fda047cc27040601ec007808f0bda3b142b08563037a02541388b33084e1cf204ac8f90d81023e097820308d2023c04a8dc109d60e4a04ac07b184e11a447c809516ca29a43908338811f309c10185f70bf21954019808f027e04ac09480b911b228ec28882ad0ec20a947df40b9825e080c234849f1b82261c24b826301720ce41c940b982da1c1c15587f512061fc2047cc270bf217dc019801708d20a7424f8dc1011e02e456e8152853b309c2fc807b08d202542f1827f1a8a06743ba409588d2236431887a1053a0bdc06d8094840701ec613800f08d2195c101856f17fe0ed62b18a571d850a7623486310df1080e14e8c270cae158c613846900f6195c14e830b025e003c76182030e42295c54183938f420cfe20687f68617003c2b085631d86295c0b4839712750a7661386570ad618a405b818d0f7e06ce39f87f711ba1ffa0c6c6370c660314156859f067d03be60185af0ffd02de2b5812f0c362aec2b5818c812b309c00787fd0c6622a43df87c10f721f0c198873f0f261b9c3b3846d08d6300c25a8c0500720fd4097857b082d01ee61380b70cb201ec04a81e30a0e309c05b865511b209f400b84c1086e10cc5b285611bb2189c31987bf0f861cfc3b3846d0a22013c09f80c0816f01ec04a827d184e02dc2fb8ebd098102de61381b31c1a01ec04a8e8303c6236400787fd01de1efc3dc87c30e7e1b9c3b384b3079a02da0c6c7a1180502de04a8c2700f6078c46c830b1d7a09f40078469031a005c23685110a1e013c09f843f016e227452b8393009506ce32d8c26812b01ec6138095092a309c03d8ec1012901460288ebd0bee0452028c27b126229ec02886ce82bb17b47628115928e3aa2077c00f1f621ce4816409580f6309c00780950c6e18cc156859f01de1c944f685fd1a223ec42f6859681df309c03d80950c66167c31b82ad1f6a29c46248f010e0e306a04ac7c30ece236427b850f087e14443df807b08961cfc23583450e96308424287dd06ea38fa03dc245184e003c3fe809511b201ec0ae80ef0f7e1f043dc87c30e7e1d2c373876708da12d428884f7028a00e408a8c21090e2a243f387e50b5e07b2077c15d01de18ac613809500f6003c8168637053a0ab42fe415d81de18ac03d809508d206cc6e4815d0c6e0ab411f8ce1118e236a0aec52b01de309c04a807b08d212ac1d088d9001e1ff43df87b90f861cfc373876708da11ac25984b50a2213dc0ae803907ea0cb461081ad16ae148c3f341b38a5603bc3158627184e025403d846909560e8446c800f0ffa0a743df81b30e7e240214ec6371f6a0ab41818d6f12a506ce23487bf0f721cfc3a586e708da11ac6f1829d096612d401c83f5065a0d7428f80f116ae1c5434f86bf042a087c3eb881309e2033a03dc0ef184e129c0d9807b001e2324161880e80f7025407784a70366213c42a80a111b20914613800f0ffa11a431b8a3b0f7e1f043dc873f0e96239c373846b090e01ec5e184b307ea0cb408b808515121ac438b84c503da0d720d9c09511b206cc1c4cc150c6d06ce07784a7012a2364613800f0ffa11a41568a270ec61d844738711009e12d41f480c312a63eca0d6c63714761efc3dc87c30e7e1b9c3b3846d08d612cc25a81451c16289c01c832d022a0d745ab87150d7e1cbc34c83fd07b217640d687ba81df03bc613809511b2003c3fe82ad03660c247d98f0112a6030c25a86e70f7229c2184c00f119106ce1568c2711b2003c3fe81b30ec2057439d86e7096a030c4a982b50fe906ce156800f0ffa24ac3888633096612d42cf83cd0186254c7d98fb112d627b429e881482bb0ab446c8a27058628a4236804f07d2203c6e687d681df309c04a88d9001e1ff423486370f7e1ee43e1873f0e961b9c3b384b5144e03bc0ae8701007e0c240d9827b0e9e239c51d804f145204fc5fb87dc861314ac46c89bd042a0c242358d1f1c162d5a0aec0ef0a56309c04a800f0ffa18dc3e1876711b2289c3df874b0e7e05740d989bd03a20c263f08dcd109d07462428b471bf106ce409880f0ae20e220aecc27001e1ff404a88d90c6e1ee437384b3066a1f0c3b38a27096a1efc39f846904f625ac3a78b6f11ce213c28f8a3b08d6382c01c80f50f6e105a077c095184e18c40d980ef20923bac13d80b1021503be613800f0ffa025446c86370f721c040d986370f721b9c25a803f09661f0c3b387bf0e7e1f0451d846d08d6051470580ef022a0cb440f8d210d4e1afc39786990cd60ff41ec85d905ce05720d9cc27001e1ff404a88d90c6e1ee437384b509661f0c3b387bf0e961cfc1128a270612286c3fa830303660742184c6cb090a37e45e08b49168d074612e80770c6e28ec3df87b90f861dcc39f874b143e1b9c3b3846b177e2fbc67384b3096a0514705832d0d9621cc43881151c6a2baa0d9c27d036502566138095118a003c2348631036609ec303816d11920c2408590831d5106ce06287bf0e7e1fc4064c9bd0fa903166f28632812b11a404a8c2704fa261c24f8091118a031433f8aa3017a) (ReplayFast.packedGroup 6 0x514224809d0f7e1f043dc873f0f0e1b9c23584b3096a2f9c19680cd0196006c2d780c9013215ec1ec80c50e6d03263dc86e7096a033425987bf0e7e11ac1968be7019231bc346851d0e5e2d441ec40c98f721b9c25987bf0e7e11ac19682bb018a1cdc1ec89af0de50316356881e80370cb41ae8b570e2a1c6c397869900360f642ec81a90b6e107a04ec92f0fe9023e3b187610e7e24ac388846b0c663ec481684b3068a167c1e688148003236400087f50192023c27b8a37125d023e064809d184e003c3fe807b011202dc46c80010fea089404780c50ae201942f288e081930274613800f0ffa02dc46c800104fe129c5e3902d0ff61efc3e1873f0e961d9c06c409d811202dc46c80010fea08943fd893f10aa0ad41c4408f813a023c3f384731111027641684730fb1023e10c8df70ffd000604780b7184e2364044807b001e11a4000887310aa2084513838904fe1d8c156823f009e239a000c08f011211a461388d9001e1ff404e8389144e0b143b18761143e239c079847d000102763fb808f816e309c46c807b001e1ff404e808f150215c4064846b068a005407487490e9624ac3b180ee81d3045c3b080f30e0a1fea047c12f00f6236405b8c27001e1ff430d87bf0f861cfc3a58767011e129c13f87fb01b3339c236851100ee013c09f80ba811f186c3e187670f7e1d2c04784f70d0e03ec0e3409d813a02dc61388d9001e1ff4234857b14ae0364094810501d211b4235804f068a08fc27a82431a8200840dd81e50b3210a4712862d142903a603d8c27001e1cec39f89790f7e29c404740d988d2309c00780b714ae15ec04e86310112236426987fd150215c40328af9020a42ac2ca80230676298c02380d9005e05fa04ec0b7184e022446c800f0ffa11a4074857b14ae17d42f98033060e0274540857100ca04142a082a5067a037204ecc2701d217d42f98033060e11a400780b714ae15ec03d88d90ffa04a40828af70546027446a410585120ab46a3863707e61efc3dc87c30e7e1d2c373876708da11ac25984b509ee30145e1832d082d02760828045027a02747c6412988d2309c00780b714ae15ec13f875d009e018c1948631184e0a2446c800f0ffa11b439d891f0e7e25e437387610f7e29dc25984b510f230945e0841681d318c405b8c2700f6022446c800f0ffa11a4269903d01d2129c540827f0b8e186c3d0862f119a1efc4548d5b0e7e0f341dd83bf0826351c47140e9984e003c3fe8469016e0324236804f08d60d142e888d9002a195c2fd80e914ae2ab415387490ec2045e28784f7087e282424240e98192236405b8c27001e1ff42b886290f42291c3b0878f0d0e0514602831c8193236448f873f0ec21efc28888ed20b1031683586f710061c3448887fa816f1fc408b80b7184e003c3fe80c50192028407482650902260c10887bf0dee1a7c290852304220b0c49c80570cda04a4095c3890fed03264c187bf0e7e0322062c117018a022403d8c2701a303443f98211130641ec3df411781122002074c07b0fe503160448801184e003c3fe807b011202dc24080e9022e22244168f19018a099449c8cb30f7e1ee43e280570dee1a7c37386830a42148c33686710d621b0c09484b50256038c1778eb88257021c4ef83fc82531ac427084e51166021c128411780f6145c2d78f371be503a605b8481011201ec613800f0ffa202c40c9049102e02e65388a7f0b5e0ae43df87c1125637cc5038157143e1e4c0f6821d06a20d64002866d04ee173c39b88b30ba613941ec88a8816f022403d8c27001e1ff431888d9016e02e4074880b1032412440b8a710b5e1efc3e087b911521d2c27981ed0b6a1074368869c81d3260c3df87b90f861cfc3a586e70ece11b42358bbf19ce12cc25a8a270a22347c07481170d3e286c5a683fc81d312145df8b4903a102e6414881310f21b2c60b40b7816e204c03d88290422022443988d9184e260c16187bf07121a7c427851f01a221d205bc7f111b214ac613800f0ffa14ec4c182c301e61efc0d687490ec21cfc0e8408f8c3221c2044c0b9011211a404788d900f618c405b856f0fe6113c17b8a7f0db21f9205bc0b9011211a404788d900f6309c05b861b0f861d9c51487d4816f003c2f683b5016d02e6047807b184e003c234856b017217b439c8659016d02e62b580b90112023c46c807b01d20d14235891f0e7e1d843df80ef868e13da074c6310a8a0b440be86330d461f0c1ba8767075e13da05cc52b011e2364613800f0ffa1fc44c182c30f7e1f0c3fd873f0e961d9c0e881ac811f01ec0448015011e02e409783930ad603a205ccc2700f6022400a808f0a92003c3fe86470bda02e4314856b0af618c43d184690de206343df87c10f861f1439f87930ece1a0c23580ef028a1a1c2f589f70292064a05ccc270bda01ec0448015011e11a405c82710ac214d41858ec481d302e4613800f01d217b439c848f0ac103a6613807b01120054047812f01d218f436940e99332200a05cc0b9072a0e5c613800f01d217b448d856302d23aa2074cc2700f6022400a808f0c5e0a04097863d0725036e3c98c02817301ec044862f0502309c00a808f08d215842b286a30bda17dc32a8d7d02d228d424b8ecf0f42036c3fa408f8ade126c1c887828113309c047870903ce023c46c8c270ade)) (q (ReplayFast.packedGroup 6 0x21c442f88af109d06c6133803f011a1ff417183010606133440485ef0ac20dd423887fa811b00fc0d8856f04ce295c3fe865d0c5220244378503011a097c12e855b0aba0b8c18089490daa1fec67487cb0e22070445e8af30045070600f84530a7d023602583410686070404686cd1d5e09642ca84c10b7e3cb20e0c0770ff633fc70f86e1026e174415288d30b2906c6133803f14ae3d1c133803f14ae06c4314812984ce04a412d81c1033d06c613387fd0cba202401f807701160b8c78587cd0e963f343fc87ff08ee1fea045c03f021a099c52b84f90b7218a42b58cc304be012c1a1833d0e3100fe32e803f021a0b74045403f8902099c3fe8269074207840d8812f1dd6197440484e31d52054440086490f9a1f2c50f869f0e2212d4259803f0ffe255c20e8331080d06c6134849b03c2043413381b1037a3aa46d68f7b020a197430141b18b82234c0c28ea908be070c7fb8ac51ef6312412c838d092e06c439e4269821a022a129c38116ad02be3fe80af0a0e15bc0f0886f04a5095e63c881284a704bc00a81178ff6037e68c87cd0fa21cfc3a5876708d60d1408b40af88d2000440380af021a037c0f1805a81bf0004403812f021a0a243fe886f01be34643e687cb0ef61cfc3a587110f7a11ac46e84b509660d445a7880e815f04342b580af0116295c179424f8ffe23c4401424d825e01c4322859f013a06942c38802813b027415140db81b61f3a119cd2104ca0c9c4fb82bf0d1d08be1398c90843b1764634420f858208b2102c25f1b4e33820fbc5dd1c2103e60fb86a70036017c07c8cac803700ec00d41f78d5e1a645e881f704a5002613c83031422254c004825c8407382c1ad42018c421ea4375877108720c5c22141f5842e19c20f3c959030e230a0decea9038625ca0dbc4d1036d06ee45e86411cd506c621d8f890a1103fe07f8cd0835b351c1b5881a815b146c05641a983822ada0d0c279126a011466841938916063647282aa83130b0c0c482111e6106060e081bb07c600cc1ef8ca50dc905ee205840082571e2c10d824c82530a8c15582d3001104161008205121e0a8c472826081f7148c33840b386a214bc2d4870081571e9c4bc87af0f26109420d8aa718a501f6108826880d70da476b856d0a8a257c07d845703021c1c70b85d100d601f40bd847f1a0e104426c85ed016501f605583691dae15b42a280fb030215941ba845502da12842518e13020a04a403e8832825312842b683690a8a03ec76b81810aca02ac70984a306ea044e22b812880fb21dc3da881d0fd61214108807d0ea21bec46f82e3148627bc42341058942384c25183750fe604140898f331141044e22b8bc50c421e9c4bc8485091201f4089410588ae0414094cbc50c421e9c4bc879e820b228412b881c8167167c210810317b63074154884b147a2122055c10500d615b407d80ab002a02cc250828681670da42b6817b078d02ae03583691dae15b42a280fb0302385c4af829b094605ec23f8d070bda197a035c3691dae15b42a280fb0302385c188895f016604a403580ab18ce3af44b341298ada0da476b854501f6060423a8311002a11ec1e540b388ea0da42b6895f01660b242e1801518f502ce23a804f0ada0da42a280fb02da257c2cf83c7002a02cc5e3806b18ce384c40389c11066226c40e88ed0422257411741058ada0df42c940fb86d20e6c0be854481e7166c2cb8f89086a35f2077c5d9116503a609d894481b300542b884a108aa227a064c20f032d03160c782ed049902fe3d986830f4e230417780e3064102e6540886d024a2154432887f0002138c44b810d017e210a05bc4570ff9026643280011f75024e1088250811f1124536408987a212ca03dc1d903aa3ffa029c1c3158a0a7c1e7402783ea34fc0cc8a7a803700dc12740038342068c1198205165500060008c270006120405b808900f6003c3fe84690c62006c03280271d52002c0be8c01003e3c345d9827f0479009e75481c31242165c10281a28007200c09780030112168c013840d10a9009e7018003816e309c000849b004e003c3fe84e509c2022403d80030c6e1efc50f8053150215c400a878306ea023c09788031002168c04983d50a3e1fcc6f98559043a22da047c36d11c1014e613800f0ffa0004240808900f6006e04c87fe800702dc0138c27001e1ff427284e1055a0b1c162800314e21efc3e087c50e7e1e4c34185af08da2cf4027868d1a4208fc34c86150c1e098c28681f90649000e00180b70ffe2a043ea4003856a1fd416282c7055a309c0008027001e1ff4272807b014205243d180030e8a247c39f86830ec21efc28a86331652182c4fb83251ebe0b8c1d840038002309c03d80a10f4600540a482c5058e0ad41d0800f0ffa009c27284e108da11ac029834500061d6c38886830ec2145421f8b29173627dc2b8882c8007000c3e087c30f0e1d9c28a84490cee006c1e14003984a23b433b868d09ce1b14397800307b20482013c08f184e01ec00787fd14521d8c3b0876b0e7e24ac388868308da11ac01387f2811f1f540008481011201ec613800f0ffa023c04cc7f301322002047c7ff016e000413f849f011e2a0446b845f002e007c63f806302fa08f4156812a813b152c15440998a2e02e2047c7f5000202dc1128c27001e1ff40478a270a1e) (q (ReplayFast.packedGroup 6 0x11543ba8b8506d600fc00c845907360fec1ee805300b619744c48d590139016e18a8e630cc500b602d865d01e200fc029805b00e221bc09788090c9203543f987f104220bc406d880900a604bc06a8065007e1fcc3ac856f04c62bfc0c38d090f2a00b4213839b0b7a0c5202dc0d70ffa0194078880711b20354234803f0fe60a24319867b0f7e1ee438588a90dda1b9c3f884b504221a7c161877900b6371a078c45500c903560868663007e01941d6810d100e035422a8053025e00fc46c833f0b46071c43a40d5821a014c00787fd100e00fc03283ad0fe601ac23287a10cf61d24057c7d5196a1fea046c50f0e5a1442032c7f90002201c32e87f90002201c01f87f31012043413387fd0512138c01e87f080b703c401c8159066a19c433586c30d4e0ff403082ef1615014e029808b00b63aa432e808d00ca014c13387fd007e1fcc1448809007b084413289810986246451287cd0f96057c3768711096a12cc01e811d066a19c436183fd041e033a046c06500a6099c08687fd0af600fc3f982891022204c32e880902f22a3c23886a90dae1f2c3e8877b01020cac38887670d11019602982670b75016e0298267007e002c0e1805b11a622f456288ad01aa1974046862280b7014c13387fd0cba2024271805304ce1ff40e1865d1012352c1e689731b5a295c0868a5b0f961c4425c80c3159a3c2447585e70c06019402d849b1281019624f849707220822029c03f00ca02bc2e8845508ae1ff41cd8ac5159a040406180530cba22f44048bdb1a960bd41e68be50f95014e032839b08ae014c032839b158a115440388d908ae1ff456680c3055a03cc2cf86350f721b9c25a40f380ca0e6c56282cb08aa236422b87fd159a0404075802f0186116401f8d4b035a0f3425c87570e221d2c3b080f30942129423a862b0c4e0e641208d910aca0b6c27b40f380ca0e6c56684571a962b1408080eb005e2da4079802d015e00fc23f8237047618bc7fb855b0345014e5668ac50202014a08bc1530f31043e4388c9310a502be4658065873602bc150845708b2152c00f849d026600fc046891b0e7a06ac32e8064815f0b8c01f87f308ae02bc1cd81c3115a1154079810f079e352c6d68f0912e6100c2e88edd053e202443786030ca619cc3e686f7020a061c6da87f0821f0e6c45688d30b3e0ab422a81c3001602bc22b82e305c2043c76e85f30e7a0196628873900c9043e40388d9159e2022079c1c308421d52057c4570ffa0434171803f0736115445682ad059a14042e8808d060e202432587cb12561c440578d4b01bb0f3446c84b2815f2584403408d8f32330201fc03f08ae0234181865d015e037425d8ac5159a070c3cc81011d9e24c4029c2e100a503761cd803e815f00fc1cd808d0cba0c0c05780dd04c23c3c56d8b45020204d407540dd811a0c0c01f80dd1b7a09f4079845500e903ce81e81391c1903760b4818d15b502be046812f100e0c0c01f8ab3033211546de8a7b1ae609f40c9887d034a059c31482ad1ab2150c78887c10f0e093a046c03f0736309c403803f036e03745ed8455015e1b1c07981c3021e02342e440f3901230c43e68a1f1516200206ec0dd007e309c40387fd01e616440978455022e00fc613880701e6164406e856f1326342417f842703263e6a08bc7fb101220d431489e104bd03ce40487fd09c603cc40041059fee26fc779818481e703746138807021a20243fe810501e626fc7fb87cb0ee21f3c3c987850e22054401f84690fe21ffc2ed8e3510061684211821d06ae065c61740f38f961e1401f81b7021a191407985c110c1041652d8c3081e73bac01f81b70c8a2ac412640dd984e201c3fe8809007e061c0cc816917b6115406e80fd14b603cc3e588d30e2222b406184b481fb2024777867d0cc2200206ecc27007e201c22a850302d205940cc81b7001603743638e6709ae0e7432085c30916114c1f8843c81bb00fc032839b038603ca057c06b117102360828602807f00fc045c80700021fe201fc7f9007e022c097810d04ce1ff4046865d101221bc3248801129a1fec23b83370f7a076c40b408d8116099c32e80af1011022e133803f021a1ff4045808d01ba295c07e81a90d2e1974404886f002a1fe408b8bbd0bb629ca06fc0df09ed06a608682670ffa06a417183030362202443781c10d5201dc12c8ce083530434133865d101221bc12b81a904b6096613e8258835306a40cf42598bb6203212bc7fd03821b8432480770f9a0974130874b04fa061c80c8661101903f6133803f14ae037404585d1020a067c07e81b104c2096c13e865d00963e2470f41b184ce1ff41718303101221bc328812983821f343a590191f3211dc40040fd84ce00fc52b80dd020a067c0468697002a03f41808aaf006610bc1e483c5067a0f92082c2ff020903f6130808d0d2e005406e803f19fe2b34094804b067a18ac62f40dd811a022c133803f021a1ff452b81b10cba2024437850301fa141c06e85d104b201dc370882b04ae217a12cc08d04ce00fc52b81b10cba140c045880901fa141c06e85ef002a0974130855f0c56102206ece010ac226841c580dd00960a9409e82d3029d03f6133810d0ffa191c43781c103c23d5c32387fd0a1e112c429880f023e31e467780fd00ee3ef20f0c7630ebe1d2c48e83488383) (ReplayFast.packedGroup 6 0x324c1918762801b009c00680b50932025205ac62f08b615d204ac02f08b6201c46c8019205a1f0c024c76701190036120823d00de003c00c8f0d05be11646a181dd079e0032017c02f012a012432e8017015b01b4252827f08ce012400c83bb18c60904723847e812b00f4017408390ca2ce447f4069828e332a017c019004e20240178a8110da03943fe84e3013e02543e840518ffa202427180190252027a017c80904fe009c00c802f00a20a344378083110a01a452b88bd1986231c8398a7a810700643fa8c2b100d014601780190fea2024028880711b230a45894051803209543f98027005e1fd4404827f110a3c2c09287cd0fa21ff4437873f0ece25fc3fc86cb144e1aa423685110fee01dc027813f094e02ea017c0190fea202413f80270e8e198c3f98255110a086409287fd09c62c4c3e586ff0e2201a445e84b3079a02d42cd4027803200bc01380510ba204bc04180ad0ad609fc0f1865d08ba095440487fd09c62c4c3e586ff017a38f4034c069050502f600c87f50fe6086405ac1a51b62276414940ad805e19740138051010617440978bff08aa189c314845d0ffa202427187f9011a1d8c3b0873f0e2211b4259804f079a090442e859c810717440978bff0032275c1388563072e11741f0843080a3009c01780510ad6370423284610afd01ce3fe84e300321fd432487d10ece285c0394051804e00bc00c87f500a21c240f1865d0fe6202445d87cb0f9e1f4438887930ece300c22e87fd09c6289c25a897f17ce214c0668c8509590146013802f08ca00643fa845d0ffa197440484e30c9e0232013c0270ff500be01387fb005e005c041812d0cc611540284083805e005c403800100c601243fc4063900e1e8c3f98019056e1fd201fc807000200643fa8f9509dd00be38484650e12201c000802700321fd442f87e10eb2098c13d83050fe5009e06d808b0902036c01780270ad6020c255865d007d009e06d87f900c615bc0178027002a02b2013c0270ffa00bc27487e5145207841b040ad804e1ff401783610ade13a4240811f03c2173406f40838c5e1974079406381b600bc27487f9011a06cc3b1402f8e1209fc01387fd09d200643fa865d101200bc3f98255163225fc23886a90f9a1f2c3e8833306ea01dc04080830dee1bfc3b38511027e13f42b2818705f6018c4a88415063634ac10c8ab50526058c3388b5b034e1a72031c27f0e12009c3fe865d1012120400c802f04aa1aa403b84e90fea2c643e887670a2204fc27e87cb0dfe1f3437b847106ea1fcc1878503027e00643fa87750ac2061c2f78d7d05f604f4061831b156900be32e880901b61204384827f0032009c3fe8a57002e00bc0978d190dc21f3403b874b120e24c4576819b1df60c4c1ba902f0c4e2542017c70904fe00641d2875d00d2018c45e834313923e2c16a89ec804f120400c800f01e602b4384802f0cc601c40ff8027002e189c81789aa805f003c33184e9001e202400c87f516321f3c3c987cd0e96036c24080ad0e1203cc038848d0246118c242848706e20dd403b8017016a189c4bb80bd005e01a422888bd212902d669f807102461c243178775134e275c2b08721180617bc05a859f0ddd02b600780f3101213a400c87f501ce2c643e887670f961bfc3e6874b0dee120406d800f101212c427480190fea1fcc8578001090e283c6958c05100e25fc04080ad00e21f942b584be81e7202400c87f504c609fc13d87f3172614e2078c74b015d036e079865d101203c43f980190fea26443e686f701b61e8c41f40f381e21fcc00c87f501b6201c3d182b681e3036c24084c681b7052c1d640d98eba228c67040d580323f2a069c6bb1ee5027613d8017025a200400c87f50fee1f54225814900ca20242ed8a5d0fa21d9c28984dd092204942bb892680cb197422a808a80a700643fa87f316da2e4c3fd403f8942076a016c16701a500660328053005a242c029812f013a11a40298019005a2a3401f80f10fe623643fd8803117e035440381270a8e29c433d88a902de1f043dc878f07a6281c10d878703da1b9c6c2819681ab014c00c802d151a0274078803f0fe61fec45f880308d201c408687fd0fe208440b7409d80322002016c019100203c43fd802d1012003c3fe809d0cba1ffc07888d911ea035206bc4a10ae2227a06ac0f100321fdc2b8858e813b00b4404803d8ff200047b9402d807e1fcc0168807013a03c402980710c8e21bc3fe82890079027608687f0805b00fc3f982f1013a1f343e986ed0dee1a0c06a802d01ae0994394818881af014c70d402d813a1f3437b874b01aa035c02987a1003221b406c803f00a603543d087f3013a1f3437b874b01ae21b4078878d08ae00fc04e87cd00321bdc3a580d501ae014c3d0886d01e21ff4016882110e500b650f80530e96191c0788cfb0bc200b206bc0530f42000401f87f305e2191c078801904ce2194174872910223e640298019180e099c078803f1502142a06ac98b013900b600c803f01e2014c3f9886d01b21fec2a78765005a25d43f3409d803200fc078805311b21dda016c88b10da1fa200cc0d50032167c01680650ad600fc035867306c6115402dc3fb12ca216c0ce402d80320354029803f0fe60a243d0880700e238a43fe865d1012138c01e4019805a15ac03280d500d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7456240118896184c105810706f603f4272869d0d161454034814918120042083c44b03a60ea41d38c0903d50406034851481fb112c289844500d102265e18b768073149c292891f0e2211b42358089096a00e45ab40f39156016a078c4df03a103ae3d1901a81cf1e8c5fd40e58c2e16d2071c0211c7500be6d6802e806317dc01840df89621352003c4b1000d036e25880ea813712c404d40d989620fb2028c61700a1003e13984388013003c00440d7892a0572018c03111f50356195869a81a7414c04f40d19d12027a000c0010f6902f600084ae817700046f640b980023cea05ac0011aed02b600083b28153000425440a580020a12051c001050d027e000889a813b000442c4099800221da04ac00110d1022e00087ea8107000444a407580022232039c0010af101c6000857280cb0f6425b4063991a145202dc0011009014e599865915c1014628d851d0149012636d866b18820d2a01fc00f020d00f601287a4805f165c0c08594804f0004333401980021df2006c6650003009c017803d0002003400787fd007e014400c852b00d615ac4b2865d170a201c1b1805b0b3e19ec3b087f7192601244094019801a1fc4006803d00321fd4000800f0fe62aa417287fd1bf60abc0298b97063e23643ff820d041619744038ee719e6374c454851d06bd014e00c87f501a61c2a028c801007f003401e8001001e1ff42a4865d100e1fc43fd88d911ea00fc06887f6809300643fa80010fe6099415782e5001a37ec35d83050ace1bd4385893912c630ec0a18ca902aa07c40bb81ef0d921abc5e8403f8002003400c8fb30c6e0fbc3df403d88aa00be01e80268003003400c87f5183a019401787f9005e00fc00680190fea000404c8c1c80031fec0008807005e00fc09287fd00321fd402884e906c2297c58c8477066d00fe017803f10be13a402984db00a20124028801909fd014e02987fd001e009a029c02f0ff2141c0178053100e12c400c87f50ade0144109800d0cba2024437830d05d6078432684711ac205143cd4051805e0034408803f800200fa024c0190fea19745ea8806805f00bc013800f0ffa1974400880711b200643fa892f0f721b9c3e087930f7e2f9c25a80cb019a0124109869f0a42148c338866d07b61d346c28690809300343f8404396b612e201fc8070cba009a017c027001a00643fa800f0ffa00bc283806b0cba201c46c879d0f721b9c5f3800d0fe2003400c8fb30fea1e743e286830ffe1f0c3b3814d0426258c3ea80a902e60b9c0a0402f80321fd400787fd001a20d42b5865d100e1e743fd87c30ece324c3fb402781aa0036017803f001a0dfc056400d805e009c01f827f178e003477580190fea04943fe87f90002201c32e880909c625fc3f9874701fa30c40c387cd120e1d2c846403f804e00fc092800d025e00bc00c87f5008637040418001100e1974404805110de192440082eb0c8614ac4a687cd0f962dfc224884f0e7e30b44be846b043e08841294043807e022c3fb80270aea00fc09287fd0086197450e8808808700bc01380990172202201fc6df005f00fc3318027100200fc403800f0ffa000401787f9008600bc0138049013a1fea024c02f090202d2021c807001e1ff400c87f5178a120427488f5114900fe32e800d00e200bc0978073101100be017803f04f61d4c2e2808a807f0054017806308561712017c02f004e2002017c027001a3bac00c87f5007e1ff401784690002201c097804904f6081402181511b4e29ec17181370cba0c4c40481e909c6027c36e87cb044229d438884b50966032c198841d1169012601f87fd001a1fcc0138eeb00321fd410c86a10d4a1c043b7869f0f2204bc00a88030ffe24dc05785a10c1a14c41ba849b158100fe013828c805f009c0068eeb00321fd4017827b0ff200fc32e880707720c2431c87bf0f721dcc37387ff0a6614c40b6824113da01bc16f845503960e6c46c84b50966054419683f516b500fe006812f04f6009c77580191012138c04f87cd143e154c0c3890714f604dc22a807501b100be00c87f50fe6086400683a10ffe200c09785a102dd003600687f9004e003409287fd012a00bc024803f00321fd43f982190cba202412a84e312fe09ac32687cd0fa21cfc37b876708da11ac13a8b6d01c6051400d80a3065e22dc3f34095805e01243d1403f900e00fc0008b168093025400c8027001a00bc05d80490cba201c000902d0fbe136c63a40bb812a09ec013800d005e372410288c701160b644584049824a1ff440484e30032027c02487d0812b009c0068125005e022c04a80bb024a295c10340bb803215c43424095805e0034013827b01160064586865d040a025c0df804280a7000400c87f5125e1f0c3b387df02922364288400d805e009c00c800d002a115406b805304f6036425e816502d2065412089ed00de234444c893100ea3e2432e810a80a7009c006802f002a115406b8095005e1e8c22a802700321974404825500a63c2a04ac019100e025400787fd01761efc81640bb81e21fca006c455001a197401780270176025646c80948177118413d857501b218bc23a886b097902d646c88f50fed00360068662812b202400c87a30129014e5118052812b2ed4029400d900e00bc01380190fea003c3fe800d04f6115445287fb11b2) (ReplayFast.packedGroup 6 0x2f1408a86250f4e25e426480ad0cae36cc55940eb802a023200cc705146621d200ac36f08aa0034322859f08c2011c02d801f003204f40758eeb0c4a1ea43b8801500e21ffc298834508ea317a075c39b00160664097823902d6077c0e481611d05006600a805b08c2011c00f801903ca11d408985cb06ea102c3d6404786de011a073c4df09c621ea055c255124a044441b8cb510f5011e00684c9008e2f74322805b003e345431287a712f20e6c5e281bb02ca01cc3ba80aa81ab214c4388cfb1111011e006804708aa016c00f84610c4a1e9c4bc84c9178a0504055c4df1529011e22a8047001a19142cf84610992016c00f80ab00da0e6c73c89e500e636440b6854d022902ae2cf86250f521ec43b386bd0f4e25e4388893d08d204dc02780e701d604b45e280ab09be1c1416d8e0b17ce15243f180d4825b18943d887670f521dc43e48edf09be2b1a023c455001a19142cf846100b6007c0a68047025a05b408aceeb0229053631287b10d7a167c2648137009e03ac31287b10ece2f1426f8ac70a3226740b68018804301b4010414b94be020a06cc59d11ee0362017c24b005d05060398834827b21f4624830315b607f457841399ffa01bc046406780ce17b42c64137817a0cf468e412d88aa01b402380e31b2201cc2a68182803f016c00f8fd6822333dc3f7401f8222133c036801f00430d943e3401f81e60444230806d04c61d7403985ab06e600846c88db100b605b400f825b001a3af409688bd12e504b61128eeb000204564ce87fe8223016c0798c5b0afa3f5a068cd9104bd032627288b2818f25e426f8c128183382c06a4095812a218c3c0899c81732b2c2a98551031e0dda054c9b30c39029633584ac813f18746ba88e90f521ebc0b881730e221e143c981ed0191025e2ea8ec6811b029411f408b8096145203ac3f300ea0fda03cc39b1cce002c0b280a3025d01d60d28e630545018e2d385a50d1901661548b99005901161678d51126a01146d882428097051c0a1868e808f0b3c4f2404385260a642f880cb116500763888be6802309e43d487a7123e25e42368487009e01dc7a48be104bd000600080110fe213240238043003a1ebc3d387b10efe25e43b3890b0e0a339c26f8eeb0d02222c44487e50f2e169c2d2838300f1007602586250e1e00743f24043809609e430e8eeb09921ea43d787a70efe25e4673807704be09740c38ebd0606105402186812095010e4bc87050e22137c2d085b30b62224c42283810d2a2f9c5e78042802300441258482802300043f880270902167c264802f002217442ff841500c61154393804b1dd618743d487b1123e1d9c03a83a100b200742d08893021a010202cc04b0c3a1ea43d887670f5e1dfc48f87271dd6222c44487e50b4e16945198c2d0d0e11b44c7805900760cac57540758e4e1d0446e80c680c7195c3a140118b3e00bc0258b330cb63af400880911b76115408881870e4e1d0430e87a90f5e247c3bf88dd1116233c44440119666167c0178010803b168406840118cb63af4171804b1dd6167c2648071002a00447eb8455071a1c9c30e8a150f621ecc21e8c9f0ece1a0c21f844d03b23f845068063131e284c076801d1e9e00ec0c1815118dd00463a087ed0f5e1ec43c9872b0ece242c3408011111100be22a84c9005e17cc3cc865719ea26ac04b825d17c2067c0d0800b02d2166c06c801f029e001c08b402f9666196c7068ebd12e63aa42ca8d1103720f7c0118f4f1fc1005e6d9825c8003000402d8ebd0bee04543fd861d0f621d9c3d389790f521c442648df909be1c1421f84b306ea0f3444e4001805e000400b804b813e168403a401780021fc40968027005e167c00b804b0332096c7bc836f1c3a191438182351d0a05aa025c02f00020e6c00bc12d0a921324393861d0f621d9c3d389790f521c4448f8245017211b400b804790ea1684438401789be18042438705192626546fc8d1f02860212000c7f1025a009c2648461000209e44d58f35119a3a6432d8e6909ba005c05480c1009e011c30e87a90f62247c3b3846d1ead011e04c8095013a34c46494001804e1fc42cf812d08c213241db804b057a0d9c1a2833d18b6011c11f8263011a022c04a80010995023631087a9123e11ac3ef8a4d10bd012e096802f0096196c26e849304ba098c02d86210f621d9c563808d14521f72046c05b0c421ec43b387a712f21ebc3c9885112e212140a1837901dd012e3f8859f004e04b42648461076e012c2ad825b04c2098c03b805b0c421e9c3d889790ece04cc09b884f09be023209bcccd0f6104ce67387e0809711842a0833d134a012c3228d7904b904be25e804b04bd04b624a8c431c3a3aac019402f8fe2167c2f680a7060600bc49a8026814f17b42cb80670992009c06b8343025a3af405380d90dd23de2096c5ed0b2e019c2198ea507be23dc7158fe107360074506408588320e1c39186b7010a2f0425a4129889606443f185d713d5049e28a80ef8b4e16940a388830cde03ba092c38700be1ab439141018896040448a41238f0a1c4430b858b051e12da08fc3f90286143445984b30e621ad208ec3db0e2e080c6f086050a1d043630f87b10ece1ebc3bf8a13131e0d44343838502161c8c38e80550cf212b40f6410b870a1c7c391866d031619e207ecea9037a)) (q (ReplayFast.packedGroup 6 0x2d4c3f8400b800e221c001800d0fe213242a4800b0af600744208213055e1154438862109be1ea43d386eb0e2625e44e1822d02b21c145e18333003f19d4294401d801a002c0038887000611542bd87f1099211a431087a90f4e1ec43b886eb0dfe25e43b3800f0fea084c15786950e2608b400e803719ce1fea00ec51b190a19d435386e3036a2d6c0478c38801711540018007110e00343f884c908d2002c31087a90dd61ec43b387a712f221c4420888b09be005410989c3055e3fb45c5822d02b22f0c33586a714520182005c0070006002c44386210f523fa45ce87128017001c443800d0c421e9c4bc84c90e0a137c3d887670a9211a43d580668007016c00f801d073611540068007110e2f1431087a90e22008400181c30016001c18184bb18922b343cc85f31cc6234c098839f06ca352c12e8429014601c45b14003800e0e6c00f800d178a221c31087a90e2200840db8003020900860e184c90bda38f447982d3079a22b406184df0971007e02d8455000e221c31087a712f22f1400684c90736339c03b87050f621d9c46087af0efe1ea43b8801d07421fc423480210092007c444888b1e3230b200fc01f00550126264830304c205a456d82ab05a604d406d401f89be084468b88930702007a010c8870c421e9c4bc84c90e0a0dd4673807709be1ec43b388c10f520e8414487f10a920ffc02480691116005401040698992152444386210f4e25e438284df0f621d9c1d0846900cf019c4014049833218ea00ec39b08aa0034264801d00d2026404e8a5f010617b40248c3311e501a600e8455001a001c2648887178a187c3d389790e0a0dd402480d50c3e1e9c4bc84c919ce01dc38284df08d21eac42a803f05f2061c6098a85104901262f680b4803b115400684c90092007404c814b013900760248eeb08aa003400387f10992221c5e2861f0f4e25e406a84df0039012602d800d0992001c4438bc500d201244294069800e221c006861f0f621d9c3d38979178a1524264846909be1c143d5885700cf34dc27d80c080971324024c4df0f55011e288850f028a1124025403f8c421e9c4bc848507021ecc34187b10ece1ea43b8811d1b16050c304402b9062252c04f882e80431c444168f19197602041488b8b168219c425c86c3019d007e65d8081023a00f200ec61f0f621d9c3d389790f521324234870519ce005418b8713042e1eac42a801789da0e04052807e802b051c4ca4007803e016c00a82d508c2001c00b801d06e609e40688077178a18943d38979007d007602d801f002a316c26780070042005c68a82cf003a00ac41482e5107900ae26484df008e0b943d58824803b007c02d8015055a0b3c62d84cf08c2001c00b8021003a15ec68a86250f661a0c3d388c10f521bfc3b884c907e60c7c190802b109e21c4414883d0ed2051c59a8ae3041a0a54149868d019a0122015c01f002a0ab402d8c5b099e11840038021002e18943d9868306420c7c16787a712f213241f9814702861c14023820b041a00ac347837910a500ae26486250f4e25e467384df11821a543f987f7166a02046aa802a808f132426f87ab1071007631287a712f2132400e835312d22f143f98d17048e339a00ecd150c4a1ecc34183f3063e0c8400e887510e213ec034401d804218943d9868306420c7c3d887670f4e25e43d78793127a13241f984df0e0a051c0a18067008e214c44583790039011e31287a712f223043d486ff07e61fcc10c8c9f008e0a4a033c143108a210441c84fb003b03bc0944017802a316c267805b000e3454010806d059e0ab400f801d04f218843d387b3123a25e434180b7002e2494190887b027e339c03b8d6c802f0b8c073801710f62c6441e401d802a316c02d8d1508c20fcc16782ad003e095405b86210f521e9c3d986ff123a23044bc8683124a0c7c4488837109621ec10c80bf0526039c00e8c9f008f0734028400788aa0054023800d05ae053c2648c5b08c20b3c02d801f00ce0d9431287a712f201cc2df80a707362f14003870519ce0dd403b80bb022e05ea039c05b003e011c006846100ce18943d389790f5e1e4c3d487110ee201cc1d084c9048a089400080ab02320c6464690590292185430789d50fc204cc28685d30e0a02b668f80848157007c02d800d099218943d88767132a1fea039c05b002a0ab40554067802a011c00684c918b6133c23082ad00b6007c31287a712f201cc3ff80ab05c602b42df8067178a200467d87f6815b18943d3897909920894000812d068a02f411b8017178902ae64387d4808f005462d846107e60b3c156805b003e011c2648455015a27ec13787a712f202ac07440ad84de1e9c3d988c112f21a0c18f8321041a05240a18147191a1f643f0813300a214141248c9e8093056c02440ab85ca0362023c01f00b6005416784550c421e9c48e8979015602da00ac36f002a01b42308047048605b4251805b003e191423f859f068a02b43ff401586de005206cc7db196a20f2037c7350f321b5200ac01500b619147fe8bdd0b3e16fc037800d01c6090c22c816d1b62223c06c88011ffe1ffa06cc4c90bda0362071c139002902b648b8536802b011c230801506de01b4010864501c6172a00ac36f001a11840758015048605b4112800100b6007c32280e3111e172c6c8840f08fe) (ReplayFast.packedGroup 6 0x247c235835108da2cf44bc871120261a1c01b85171d8e1c4c110866d11660f6c2c28021002a042a008c7a9123e11b43d887670f4e25e441e84df0c0200443ed403790e6137c3828ce71bf218040424013801a02c400484c9000617b405383b70c82170445e81c50b3a0d0c5028880800f0034000857b0992000c003801310c620b41a988410c3a09b410c87a90f4e1ec45098713123e23043b3801b08d62cd43438145007a2eac0af801e8027001c00680010006004c3f9800d099218743d4891f08d61ec43b3868708da1ecc34187a711821ebc3c986ff0af600ec0a280370a2e00e201bc26d06a22304421802b13de0b940348695002e00dc1588c6e807709b400684c90d0e247c236846b167a1dc42bd86470a92051401c86170a5a14bc64b803b0d3217ac02a80208073247c235835108da2cf4388871304320f5c361873307fa0192012ccb50e0a339c00a80810249004e26488271076187413682e504321ea43d787a70f62410437f87930e5623044bc876710ca00ac0a285ed030e342c1ba870510be079c024893b109a0694083835515de010a003c00d000208942648003059e1cd43cc800710c620b430e826d0f521ebc3d387b10f66284c48f877f118225e43b3868308d61a1c0a280250902014c01c865b11120b8c00d803d00260cac0858a6f01f202e201ec617065e3b42009c26d0036004c2aa80f9116e0524070834d1a420c92012c46b04da284c08788710742137c65a80151a3e2f340444007804a003400084c920260b3c39a8799000e120402980391c72196c01982e30c3a263c20a87a90f5e1e9c3d887b306b21dc448f879311821d9c341846d009e334411f816d04c61a1c01e882f021a145c7ff807b0236010201ec04f047e098c00d84150076167c07e403b8a66185c5db807c800f0094000861d0f52247c236804f19a20b3c00684c9000601bc0034025801a000400188270076000c00680010c3a1ec43b384c9028a1ecc34187a711821ebc3bf87a90ee209b416787350f320894029865b05c600e4432802500f6011c27286990d9200f42d884ad0116182c07b403d812a04ac0ba4039859e1cd40298e39006600e445e80fc807718743d887670f4e25e43d7877f104e09b4264885f09be1b44513870519ce0dd4040803b10ca00fc01e403b89920ffc68583b7033900e616789591d52059407f88ac800f0edc0c14001801a000c0038009044a1324000803b10c6222c420861d0f521ebc3d887930ece01143898eeb1662043c43883a109be00e2022c1450442048c10f83d500e500ee4018225008a187426487a90a321c4c3d887670f5e1e4c3c287710f4e0894000824500761a54110868702460f541e9866d116606bc2ec8586807727f427d80a900e2055c01d8222808b0004433883b0c3a1ebc3c9821d0f521dc44ea87b10ece1e9c27d84c91a2e1a54110812307a20f54336800511661c6c272814312e20d6a004c00d00060b3c18180090089001e00684c90006001c431888b105a187413687a90f5e1e9c3d887b31426247c37f87110f0a0a443c988c10ece1a0c2358687028a01b41a9884100d22cd400d8219185a2e2c00b866d0cd60ac44598063135a17640d7858880db13240a2868704da284c027888b059e334402c80c3096e12d41e883d509ba38e40168d5105c6006c5ab844b024e0402003c00d099218743d887670f4e23043d787930f5201ac03682890d2a051403c883101a625a43438219000e322c03ecc97116501e64c78351028a168468b822100e719c4038406d801a132430e87a9123e01ac59e87b10ece1e9c46087af0f261c44036883101a621140548687059e013c4c7814519a20d4402c80c3096e0f6439b87330cf20f5c6458c9680db0034264861d0f5201ac3d887670f5e1e4c3b887a71aea16844ea806d104613ec0598071843a1a1c34e406d877a01ae00187f8802f086400b8295019a274a034c14705660c8200ec7110966012c1ea801d0d85012e48f804a80cf1dc42d6891f0a320c5c389821718de11bc1148d7080c31ea438987af0efe1e9c0728cd505220eaa025c71108da0ff425a4049872215a2015c26d1531008669084ad0c1d001e30f87b30d061ea448f8b3d0be22d2c19080f51425000e02d80070fe2221c001802b00420da40248bd702da187c3d486eb13861fd2024c003000e221c3f8802b004201ac3fa8213100639d4400402b800e00343f88887000600841b4806b009216e4636802b17ae1db43cc865702da2f8402584790e6a128c3f982ad00f9012e76782608093000c0108369000e1fc4443804908aa0e6c73381b702da11e432284a3055a01e468687f28093000c006802100d6001c26488871a2a18843d3897907362f1467380770092012c05787f280970da425182c8805716e42c04021801a001c4438bc500961fda00ec21503e9005e1738c3680170d3c459400380b6000c003800d0fe2132423488870016005c420888904260abc30f89090f521ebc3d387b30dd61bfc3c989790d06270c5cb8e57003a07544e781d7039e0b9c0a481f7052e1a4c3558c38803b270c264845510e2137c5e18668802f002c00388870c3e1ea400b801d0a2e200200bc007001a1fc400188870016187c3d887670f4e25e44219043099211a410a821708aa20f426f870519ce005467d8016803b))) (q (q (ReplayFast.packedGroup 6 0x8441098215001e2fbc50989bd0d0e089c2358345002600740a2801f03d2082c66c831f05c607e42a988930fce00645eb809117c231c200ec687105e05142f4801e8027003400087f1099209cc00886210f521ebc3c9877f0f4e25e43d88767001e284c1138687123e2fbc10a821304221ecc3418647003a138400f820b0bb223ba007c00d00021fc410982110c2e0024264800310ca209c41d8303001e219c2dc8c6d0026217c1db8ce700ee1bf2007c00d00021fc41088003104e084c41d83030992233c0c38dbd04c201dc673800f10bd004e75481bd097600cc2e889c519e90046009801080431c4c5c585270ce219ac0318070802f1ac445980870125004600684c900021fc413986210f52247c0358bef0f621d9c3d78793001214ac3238a130d0e015c2358345002e0044418814500422e2c38985270cda19ac45980630416176448a861108922d5a010c00d099200043f882730c421ec43b381450f52247c2358a1300ae1a1c5f787b30d061ebc3c987850e22191c30b8dfb0426085465f801d003e082c2ec8327063e1434171861100ea169c273401f974e0bf422340119426015c31087a9123e2fbc3d887670f4e25e4460852b0422001c00840178012000400685b90bda3e1c5eb40118c421ea448f846b0f621d9c34387a711821ebc3c98549028a00541a28c091a42155c30786b310ad001e1088687123e26f45c582910e2619b433880f10d621b0c04389df04a2001c025400980b600243ff400b828a11ac26f8ce7136e347c5e68a8903162d5a002c5210a4619b400283db0e3630242ab835c8013005c001800910ca1e0400088870c421ecc34187b10ece1ebc3bf8011048a00343f884c90c8e002c0a38789058214440a285e909ca395c17e400b8006003400087f1110e00240058620801f0244051400b8f521ec43b3886309921dc443286eb001e1e043898e57042e1a1c3d483170f621d9c3d787930ee2007c2d884410bbe002a00fc7af0efe1ea4388868d0cde1afc33583db019e255c19884b6801300441228001110e0034264854900d6007c31087a90f4e1ec448f871112f21d9c3438009166221c200fc06b002f00043f8888704010046000800d0006004444387f1099218843d487a70f6223043b38017003e008478c882d11121a1c0a280c5174a1a7445380fb0e250086100801f8c421ea441387811fe5005e3f884c90c8e005c3fc401b828a11ac26f87051926347c5e686b8802f221c2a486210f52247c5f787b30d061ec43b387a711821c443d7857b04023c6441686870e262e942358145002a0cbc3c98c091a42155c119861316ae047c0af816305da07ea00acaef0bd5004600684c9000600043f880150022005c240801a8023221c00888870c421ea477587131e320844418813b133e34cc03387a8802b00342648015002e120400087f10037221c31087a9123e2fbc00d86210f621d9c3d388c10f52247c00f888b105a284c4de868717160a440a28ba50ce219b434e86b117a2024a00fc6210f521c4c375891f0a3a146c59e822f00ba284a00dc6210f523c6410880671061005e00088870fe2000c00840158a920004443800d0fe213240018011002a2e7444386210f521e9c3d88771123e1bac46089790ece2fbc0788519167a20c4368800f00a1005631087a90f4e1ec448f87110e2625e43b38211002e20a2008c867104e2c8c431400789c20322000c05b0c3a000400387a9123e004403540078c3a00342648007048a01ac3d4891f08da1ec43b382250d0e1fec3d887670f4e25e426f8ce7002a18045e18e2c80331ec43b387a712f21ea4388891f10e6005e34380088027091400684c90a922cc4035861d0f521e9c3d889790ece247c38886870ff60026235846d09be1c146738df90c02347c1d18084800f00040358007015200244c74007801a13240358001000e16e4009861d0f521c444c7834501ba2052009c00d099201ac00080070b72089414482cf18da01bc39a88ab04621e64019862102fa284c2ca83e707be1ea401a804f079a008c388808d01da028402f86a70d7e0482003c00700d60004008891f00510046235846d00130d140278ea91b06286473e40078026001c00684c900d60004295822507d61ea448f846b0f621d9c3d389790f5e1e4c0048831104604ec414882f0a3e30b40228c051a3e025c03140098f621d9c34387a90f661a0c3d3897911821ebc3bf826d0022002443a88450032031c01540098f5230b40048768802701ac00684c9059e22ac5098621009e1ea4668871100b2030c4b687fa800f0034000806b000e132401485490a56089448f871108d60fac07987a70f621ecc46089790ece1a0c3438011027607cc4148945144e143c05684868023247c236846b00260b9410c8a9900d2006c3898bab02be004400f4013907a137c0a28c931a3e0092003c00d000e22ac5324007859e0ffc6688d8300b200b402680071aa1004610c8b8b0f0a1c4437f82910e26005c1588011019a032c5ad828b135a16942164011896e160c14c40098a3e0182003c0311db900063ff80070012003400084c900d618743d4891f08da013c00880d7005e190431f85c1117a090c5088d91111e33d404d817e802301ac00684c90002001c30e87a90f621d9c3d387af0efe1e4c00482450162004c0088695028a) (ReplayFast.packedGroup 3 0x1ebc3c980090a5605140028001001a1fc413986210f621d9c264806b00221ea400781451426015c48f8bef0f5e1e4c0108892800f000400687f104e618843d4891f099201ac23583451426015c3d887670d0e1bac5f7800f0f5e1e4c00880090a56191c003857b17ae05b411582bf028a001431087b10ece05143d4891f08d6284c02b89bd0f4e25e446087af0f2620bc00d8015002e302433740078c421ea448f846b1426015c3d887670d0e2fbc3d3897911821ebc3c98145000e00160028712800f224c003882e801f000400687f104e618843d986830f621d9c3d389790f5e1dfc3d4891f0022002426486470c2e)) (q (ReplayFast.packedGroup 2 0x2f74008800b002620f440a87db0122101406f81030212045c7c3401386062b147ad4011801e003400087f104e618843d486eb0012247c264806b08d60d140028bd702da08ac15689c30b72001c1228011003203f44214005801a00043f882730c421ea448f84c900d611ac50980570f621d9c3438bef001e) (q (ReplayFast.packedGroup 1 0x1fc413986210f621d9c3d389790f5e1dfc3d486eb123e002429584c9001e01ac50989bd0d0e015c2358345000e091400285b917ae05b44e1822b055a) (ReplayFast.packedGroup 0 0x4e016c0018001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4042 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R Z2856 u120 120)⟩,⟨⟨Z490,Z4135,Z490,Z490⟩,(R (R Z1422 u84 84) u96 96),Z2170,Z3337⟩,⟨(R u70 Z667 70),Z1572,Z2427,Z3596⟩,⟨(R (R Z892 u66 66) u84 84),Z1760,Z2716,Z3791⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4062,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1235 57),(R u7 Z1974 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,Z4165,Z527,Z527⟩,Z1468,Z2263,Z3388⟩,⟨(R u7 Z701 7),(R (R u32 Z1610 32) u64 64),(R u57 Z2502 57),Z3645⟩,⟨(R (R Z948 u67 67) u84 84),Z1799,(R u56 Z2754 56),Z3840⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4083,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1319 u89 89) u122 122),(R u48 Z2013 48),(R u128 Z3199 128)⟩,⟨Z579,(R u32 Z1493 32),(R u105 Z2313 105),Z3443⟩,⟨(R u48 Z746 48),(R u105 (R u65 Z1681 65) 105),(R (R Z2588 u113 113) u122 122),Z3712⟩,⟨Z1045,Z1846,Z2788,Z3877⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4114,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2106 105) 121),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨Z622,(R Z1533 u96 96),(R u48 Z2384 48),Z3522⟩,⟨(R u1 Z809 1),Z1725,(R (R Z2641 u113 113) u123 123),Z3759⟩,⟨(R u70 Z1095 70),Z1883,Z2817,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4047 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,(R u70 Z1944 70),(R u56 Z2869 56)⟩,⟨⟨Z501,Z4147,Z501,Z501⟩,Z1428,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3352⟩,⟨(R u70 Z674 70),Z1578,(R Z2432 u112 112),Z3614⟩,⟨Z909,Z1774,(R Z2724 u61 61),Z3823⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4067,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1277,(R u71 Z1988 71),(R u128 Z3096 128)⟩,⟨(R Z553 u44 44),(R (R Z1479 u89 89) u125 125),(R Z2270 u112 112),Z3413⟩,⟨(R u71 Z714 71),Z1640,Z2511,Z3654⟩,⟨Z1008,(R (R Z1824 u44 44) u52 52),Z2758,Z3859⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1336,(R u56 (R u48 Z2025 48) 56),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z593,Z1506,Z2361,Z3488⟩,⟨(R u48 (R u32 Z758 32) 48),Z1695,Z2594,Z3718⟩,⟨(R Z1054 u69 69),Z1850,(R Z2801 u120 120),Z3881⟩⟩,⟨⟨⟨Z459,Z4120,Z459,Z459⟩,Z1379,Z2117,Z3317⟩,⟨(R Z631 u69 69),(R u32 Z1537 32),(R u48 Z2388 48),Z3563⟩,⟨(R u65 Z830 65),Z1733,(R (R Z2646 u113 113) u123 123),Z3763⟩,⟨Z1110,Z1892,Z2824,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z4052,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u57 Z1220 57),(R u70 Z1951 70),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z510,Z4152,Z510,Z510⟩,Z1449,(R u105 Z2207 105),Z3375⟩,⟨Z682,(R Z1583 u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3620⟩,⟨(R (R Z919 u3 3) u20 20),Z1780,Z2730,Z3828⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4072,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z3158⟩,⟨Z563,(R u32 Z1483 32),Z2276,Z3424⟩,⟨(R u71 Z723 71),(R u1 Z1653 1),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨Z1022,Z1830,(R u56 Z2765 56),Z3863⟩⟩,⟨⟨⟨Z424,Z4104,Z424,Z424⟩,(R Z1346 u59 59),(R (R (R Z2062 u72 72) u112 112) u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z602 u5 5),Z1516,Z2374,Z3496⟩,⟨Z792,Z1701,(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨(R u6 Z1069 6),Z1860,Z2806,Z3885⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4125,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u32 Z1387 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3321⟩,⟨(R u6 Z638 6),(R u32 Z1541 32),Z2395,Z3570⟩,⟨Z854,(R Z1743 u66 66),Z2687,Z3776⟩,⟨(R u7 Z1122 7),(R Z1903 u69 69),Z2845,(R (R Z4032 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4057,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1229 57),(R u7 Z1965 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z521 u67 67),Z4157,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1454 u61 61),Z2252,Z3382⟩,⟨(R u7 Z694 7),(R u32 Z1595 32),(R u57 Z2493 57),Z3635⟩,⟨Z939,(R Z1794 u67 67),(R Z2750 u125 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4078,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1309,(R u71 Z2003 71),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨Z575,Z1488,(R (R Z2302 u41 41) u61 61),Z3432⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),Z2579,Z3675⟩,⟨Z1037,Z1839,Z2784,Z3873⟩⟩,⟨⟨⟨Z434,Z4110,Z434,Z434⟩,Z1365,(R u121 (R u105 Z2098 105) 121),(R u128 Z3247 128)⟩,⟨Z612,(R Z1528 u96 96),(R Z2379 u112 112),Z3505⟩,⟨(R u1 Z802 1),Z1710,(R Z2620 u59 59),Z3739⟩,⟨(R u6 Z1077 6),(R Z1875 u5 5),(R u56 Z2810 56),Z4017⟩⟩,⟨⟨⟨Z478,Z4130,Z478,Z478⟩,Z1404,(R u105 Z2150 105),Z3328⟩,⟨(R u6 Z650 6),Z1546,Z2420,Z3578⟩,⟨Z876,Z1751,(R (R Z2699 u84 84) u120 120),Z3784⟩,⟨(R u7 Z1130 7),(R u6 Z1918 6),Z2850,(R (R Z4037 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4043 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R Z2857 u120 120)⟩,⟨⟨Z493,Z4137,Z493,Z493⟩,(R (R Z1423 u84 84) u96 96),Z2188,Z3339⟩,⟨(R u70 Z668 70),Z1573,(R Z2429 u112 112),Z3602⟩,⟨(R (R Z894 u66 66) u84 84),Z1763,Z2719,Z3801⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4063,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1237,(R u7 Z1976 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z528,Z4166,Z528,Z528⟩,(R (R Z1476 u89 89) u125 125),Z2264,Z3390⟩,⟨(R u7 Z703 7),(R (R u32 Z1611 32) u64 64),(R u57 Z2503 57),Z3651⟩,⟨(R (R Z949 u67 67) u84 84),Z1800,(R u56 Z2755 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),(R u56 (R u48 Z2019 48) 56),(R u128 Z3200 128)⟩,⟨Z580,(R u32 Z1494 32),(R u105 Z2315 105),Z3445⟩,⟨(R u48 (R u32 Z749 32) 48),(R u105 (R u65 Z1684 65) 105),(R (R Z2589 u113 113) u122 122),Z3713⟩,⟨Z1048,Z1847,Z2796,Z3878⟩⟩,⟨⟨⟨Z450,Z4116,Z450,Z450⟩,Z1375,(R u121 (R u105 Z2107 105) 121),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨Z625,Z1534,(R u48 Z2385 48),Z3524⟩,⟨(R u1 Z811 1),Z1727,(R (R Z2642 u113 113) u123 123),Z3760⟩,⟨(R u70 Z1100 70),Z1884,Z2818,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1947 70),(R u56 Z2875 56)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1436,(R u105 Z2198 105),Z3353⟩,⟨(R u70 Z676 70),Z1579,(R Z2433 u112 112),Z3615⟩,⟨Z911,Z1775,(R Z2725 u61 61),Z3825⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4068,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1291 u58 58),(R u71 Z1991 71),(R u128 Z3097 128)⟩,⟨Z556,(R (R Z1480 u89 89) u125 125),(R Z2271 u112 112),Z3417⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),Z2541,Z3656⟩,⟨Z1013,(R (R Z1825 u44 44) u52 52),Z2759,Z3860⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4089,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1343,(R u56 (R u48 Z2028 48) 56),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z596,Z1512,Z2363,Z3489⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1696,Z2606,Z3719⟩,⟨Z1057,Z1851,(R Z2802 u120 120),Z3882⟩⟩,⟨⟨⟨Z460,Z4121,Z460,Z460⟩,(R u32 Z1381 32),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3318⟩,⟨(R Z632 u69 69),(R u32 Z1538 32),(R u48 Z2389 48),Z3564⟩,⟨(R (R Z840 u89 89) u113 113),Z1736,Z2675,Z3764⟩,⟨(R u7 Z1113 7),Z1895,Z2832,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z4053,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u57 Z1223 57),Z1952,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R Z1450 u61 61),(R u105 Z2209 105),Z3376⟩,⟨Z686,(R Z1584 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3629⟩,⟨(R (R Z921 u3 3) u20 20),Z1784,Z2742,Z3829⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4074,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1295 u58 58),(R u71 Z1999 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z567,(R u32 Z1484 32),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3425⟩,⟨(R u71 Z726 71),(R u1 Z1656 1),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨(R Z1025 u5 5),Z1833,(R u56 Z2766 56),Z3864⟩⟩,⟨⟨⟨Z425,Z4106,Z425,Z425⟩,(R Z1347 u59 59),(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z604 u5 5),Z1517,(R Z2376 u112 112),Z3498⟩,⟨(R u1 Z795 1),Z1704,(R (R Z2616 u52 52) u59 59),Z3733⟩,⟨(R u6 Z1073 6),Z1866,(R u56 Z2807 56),Z3886⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4126,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u32 Z1388 32),(R u105 Z2145 105),Z3323⟩,⟨(R u6 Z641 6),(R u32 Z1543 32),Z2399,Z3572⟩,⟨Z863,(R Z1744 u66 66),(R (R Z2695 u84 84) u120 120),Z3778⟩,⟨(R u7 Z1124 7),Z1905,Z2846,(R (R Z4033 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4058,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1231 57),(R u7 Z1967 7),Z3052⟩,⟨⟨(R Z522 u67 67),Z4159,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1456,Z2257,Z3384⟩,⟨(R u7 Z695 7),(R u32 Z1599 32),(R u57 Z2496 57),Z3641⟩,⟨Z942,(R Z1795 u67 67),(R (R Z2751 u113 113) u125 125),Z3835⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4079,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1312,(R u71 Z2004 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z576,Z1490,(R u105 Z2307 105),Z3434⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),Z2580,Z3707⟩,⟨Z1039,Z1841,Z2785,Z3874⟩⟩,⟨⟨⟨Z437,Z4111,Z437,Z437⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2100 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨Z616,(R Z1529 u96 96),(R Z2381 u112 112),Z3517⟩,⟨(R u1 Z804 1),(R Z1715 u2 2),Z2627,Z3741⟩,⟨(R u70 Z1089 70),(R Z1876 u5 5),(R u56 Z2811 56),Z4018⟩⟩,⟨⟨⟨Z481,Z4131,Z481,Z481⟩,Z1405,(R u105 Z2152 105),Z3331⟩,⟨(R Z656 u46 46),Z1547,Z2422,Z3579⟩,⟨Z878,Z1752,Z2700,Z3786⟩,⟨Z1132,(R u6 Z1921 6),(R Z2853 u120 120),(R (R Z4038 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4045 u20 20) u84 84),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),(R u70 Z1940 70),(R u56 Z2862 56)⟩,⟨⟨(R Z495 u3 3),Z4138,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1426 u84 84) u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3341⟩,⟨(R u70 Z670 70),Z1575,(R Z2430 u112 112),Z3610⟩,⟨(R (R Z897 u66 66) u84 84),(R Z1768 u3 3),(R Z2721 u61 61),Z3803⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4065,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,(R u7 Z1977 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4167,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1477 u89 89) u125 125),Z2265,Z3410⟩,⟨(R u7 Z704 7),(R (R u32 Z1612 32) u64 64),(R u57 Z2505 57),Z3652⟩,⟨Z1004,Z1803,(R u56 Z2756 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R u48 Z2022 48),(R (R Z3209 u122 122) u125 125)⟩,⟨Z584,(R u32 Z1496 32),(R u105 Z2320 105),Z3446⟩,⟨(R u48 Z752 48),Z1693,(R (R Z2591 u113 113) u122 122),Z3715⟩,⟨(R Z1051 u69 69),Z1848,Z2797,Z3879⟩⟩,⟨⟨⟨Z453,Z4117,Z453,Z453⟩,(R u32 Z1376 32),(R u121 (R u105 Z2109 105) 121),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨(R Z627 u69 69),(R u32 Z1535 32),(R u48 Z2386 48),Z3540⟩,⟨(R u65 Z821 65),Z1730,(R (R Z2644 u113 113) u123 123),Z3761⟩,⟨(R u70 Z1102 70),Z1886,Z2819,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4049,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1949 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z506,Z4150,Z506,Z506⟩,Z1439,(R u105 Z2200 105),Z3372⟩,⟨(R u70 Z677 70),(R Z1581 u96 96),(R u48 Z2444 48),Z3616⟩,⟨Z913,Z1777,(R Z2726 u61 61),Z3826⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4070,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1292 u58 58),(R u71 Z1993 71),Z3098⟩,⟨Z557,Z1481,(R Z2272 u112 112),Z3420⟩,⟨(R u71 Z720 71),(R u1 Z1647 1),Z2547,Z3658⟩,⟨Z1015,Z1827,Z2760,Z3861⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4102,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1344 u59 59),Z2038,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z599,Z1513,Z2365,Z3491⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1698,Z2607,Z3721⟩,⟨(R u6 Z1060 6),Z1852,(R Z2803 u120 120),Z3883⟩⟩,⟨⟨⟨Z463,Z4122,Z463,Z463⟩,(R u32 Z1382 32),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3319⟩,⟨Z633,(R u32 Z1539 32),Z2393,Z3566⟩,⟨Z845,(R Z1741 u66 66),Z2676,Z3773⟩,⟨(R u7 Z1116 7),(R Z1900 u69 69),Z2843,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4054,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u57 Z1225 57),Z1958,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,(R Z1451 u61 61),Z2214,Z3378⟩,⟨(R u7 Z688 7),(R Z1585 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3632⟩,⟨Z935,Z1786,(R (R Z2747 u113 113) u125 125),Z3830⟩⟩,⟨⟨⟨Z368,Z4075,Z368,Z368⟩,Z1306,(R u71 Z2000 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z569,(R u32 Z1485 32),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3427⟩,⟨(R u71 Z727 71),(R u1 Z1659 1),(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨(R Z1027 u5 5),Z1835,(R u56 Z2767 56),Z3866⟩⟩,⟨⟨⟨Z428,Z4107,Z428,Z428⟩,Z1353,(R u121 (R u105 Z2093 105) 121),(R u128 Z3245 128)⟩,⟨Z609,Z1525,(R Z2377 u112 112),Z3500⟩,⟨(R u1 Z798 1),Z1705,(R (R Z2618 u52 52) u59 59),Z3735⟩,⟨(R u6 Z1074 6),Z1869,(R u56 Z2808 56),(R (R Z4015 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4127,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1391,(R u105 Z2147 105),Z3325⟩,⟨(R u6 Z644 6),(R u32 Z1544 32),Z2401,Z3574⟩,⟨(R (R Z866 u2 2) u20 20),Z1746,(R (R Z2696 u84 84) u120 120),Z3780⟩,⟨(R u7 Z1127 7),(R u6 Z1912 6),Z2847,(R (R Z4034 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4060,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1232 57),(R u7 Z1971 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z524 u67 67),Z4160,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1457,Z2258,Z3385⟩,⟨(R u7 Z697 7),(R u32 Z1601 32),(R u57 Z2497 57),Z3642⟩,⟨(R (R Z945 u67 67) u84 84),(R Z1796 u67 67),(R (R Z2752 u113 113) u125 125),Z3837⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4080,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),Z2005,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z577,Z1491,(R u105 Z2309 105),Z3437⟩,⟨Z735,(R u105 (R u65 Z1675 65) 105),Z2583,Z3708⟩,⟨Z1041,Z1842,Z2786,Z3875⟩⟩,⟨⟨⟨Z440,Z4112,Z440,Z440⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),(R u128 Z3291 128)⟩,⟨Z618,(R Z1530 u96 96),Z2382,Z3519⟩,⟨(R u1 Z806 1),(R Z1716 u2 2),Z2630,Z3756⟩,⟨(R u70 Z1091 70),Z1880,(R u56 Z2812 56),Z4020⟩⟩,⟨⟨⟨Z484,Z4133,Z484,Z484⟩,Z1411,Z2161,Z3333⟩,⟨(R u70 Z661 70),Z1560,Z2424,Z3589⟩,⟨Z880,Z1754,Z2701,Z3787⟩,⟨(R u71 Z1148 71),(R u6 Z1924 6),(R Z2854 u120 120),(R (R Z4039 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),(R u70 Z1941 70),(R u56 Z2863 56)⟩,⟨⟨(R Z496 u3 3),Z4139,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1427 u84 84) u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3351⟩,⟨(R u70 Z673 70),Z1576,(R Z2431 u112 112),Z3613⟩,⟨Z898,(R Z1769 u3 3),(R Z2722 u61 61),Z3806⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4066,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1275,(R u7 Z1978 7),(R u128 Z3095 128)⟩,⟨(R Z552 u44 44),(R Z1478 u125 125),Z2269,Z3412⟩,⟨(R u7 Z706 7),(R (R u32 Z1613 32) u64 64),(R u57 Z2506 57),Z3653⟩,⟨Z1006,(R (R Z1820 u44 44) u52 52),(R u56 Z2757 56),Z3858⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4087,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1334,(R u56 Z2023 56),Z3211⟩,⟨Z590,(R u32 Z1497 32),(R Z2326 u125 125),Z3456⟩,⟨(R u48 (R u32 Z755 32) 48),Z1694,(R (R Z2592 u113 113) u122 122),Z3716⟩,⟨(R Z1053 u69 69),Z1849,(R Z2800 u120 120),Z3880⟩⟩,⟨⟨⟨Z457,Z4118,Z457,Z457⟩,Z1378,(R u105 Z2112 105),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨(R Z628 u69 69),(R u32 Z1536 32),(R u48 Z2387 48),Z3557⟩,⟨(R u65 Z824 65),Z1731,(R Z2645 u123 123),Z3762⟩,⟨(R u70 Z1103 70),Z1890,Z2823,Z4026⟩⟩⟩,⟨⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R (R (R (R Z1215 u72 72) u84 84) u96 96) u120 120),(R u70 Z1950 70),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z507,Z4151,Z507,Z507⟩,Z1445,Z2201,Z3373⟩,⟨(R u70 Z679 70),(R Z1582 u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3619⟩,⟨Z916,Z1778,Z2729,Z3827⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4071,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1293 u58 58),(R u71 Z1994 71),(R (R Z3102 u122 122) u123 123)⟩,⟨Z561,(R u32 Z1482 32),(R Z2274 u112 112),Z3422⟩,⟨(R u71 Z721 71),(R u1 Z1650 1),Z2551,Z3661⟩,⟨Z1019,Z1828,(R u56 Z2764 56),Z3862⟩⟩,⟨⟨⟨Z421,Z4103,Z421,Z421⟩,(R Z1345 u59 59),(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z601 u5 5),Z1514,Z2372,Z3495⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1699,Z2613,Z3722⟩,⟨(R u6 Z1063 6),Z1854,(R Z2805 u120 120),Z3884⟩⟩,⟨⟨⟨Z466,Z4123,Z466,Z466⟩,Z1385,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3320⟩,⟨(R u6 Z635 6),(R u32 Z1540 32),Z2394,Z3569⟩,⟨Z852,(R Z1742 u66 66),Z2681,Z3775⟩,⟨(R u7 Z1118 7),(R Z1901 u69 69),Z2844,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4056,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u57 Z1226 57),(R u7 Z1962 7),(R u57 Z2927 57)⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,(R Z1453 u61 61),(R Z2221 u123 123),Z3380⟩,⟨(R u7 Z691 7),(R u32 Z1589 32),(R u57 Z2490 57),Z3633⟩,⟨Z937,Z1789,(R (R Z2748 u113 113) u125 125),Z3831⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4076,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1307,(R u71 Z2002 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z574,Z1487,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3430⟩,⟨(R u71 Z729 71),(R Z1661 u41 41),(R (R Z2567 u52 52) u58 58),Z3670⟩,⟨Z1035,Z1837,(R u56 Z2768 56),Z3868⟩⟩,⟨⟨⟨Z431,Z4108,Z431,Z431⟩,Z1356,(R u121 (R u105 Z2096 105) 121),(R u128 Z3246 128)⟩,⟨Z610,Z1526,(R Z2378 u112 112),Z3501⟩,⟨(R u1 Z800 1),Z1707,(R (R Z2619 u52 52) u59 59),Z3737⟩,⟨(R u6 Z1076 6),(R Z1874 u5 5),(R u56 Z2809 56),Z4016⟩⟩,⟨⟨⟨Z474,Z4129,Z474,Z474⟩,(R u32 Z1394 32),(R u105 Z2148 105),Z3327⟩,⟨(R u6 Z647 6),Z1545,Z2419,Z3575⟩,⟨(R (R Z868 u2 2) u20 20),Z1749,(R (R Z2698 u84 84) u120 120),Z3782⟩,⟨(R u7 Z1129 7),(R u6 Z1915 6),Z2849,(R (R Z4036 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4061,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1234 57),(R u7 Z1973 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z526 u67 67),Z4161,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1462,Z2259,Z3386⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),(R u57 Z2499 57),Z3644⟩,⟨(R (R Z947 u67 67) u84 84),(R Z1798 u67 67),Z2753,Z3839⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4081,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1318 u89 89) u122 122),Z2011,(R u128 Z3198 128)⟩,⟨Z578,(R u32 Z1492 32),Z2311,Z3441⟩,⟨Z739,(R u65 Z1679 65),Z2586,Z3710⟩,⟨Z1043,Z1844,Z2787,Z3876⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4113,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2104 105) 121),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨Z619,(R Z1531 u96 96),(R u48 Z2383 48),Z3521⟩,⟨(R u1 Z808 1),Z1722,Z2639,Z3758⟩,⟨(R u70 Z1093 70),Z1881,(R u56 Z2813 56),Z4021⟩⟩,⟨⟨⟨Z487,Z4134,Z487,Z487⟩,Z1417,(R Z2169 u122 122),Z3335⟩,⟨(R u70 Z664 70),Z1571,Z2425,Z3591⟩,⟨Z889,Z1757,Z2712,Z3789⟩,⟨(R u71 Z1150 71),(R Z1926 u46 46),(R Z2855 u120 120),(R (R Z4041 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
