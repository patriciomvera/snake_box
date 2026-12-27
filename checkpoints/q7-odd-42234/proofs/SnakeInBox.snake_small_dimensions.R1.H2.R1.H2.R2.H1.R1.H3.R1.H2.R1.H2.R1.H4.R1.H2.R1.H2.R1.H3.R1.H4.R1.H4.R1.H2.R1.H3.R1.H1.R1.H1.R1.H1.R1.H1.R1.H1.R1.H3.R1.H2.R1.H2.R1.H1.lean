import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 14362001415) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 53332555767837)) (node (node (lf 1187857) (lf 3195173) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 102265856147496) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 123710025212065)) (node (node (lf 10330428896601853558792) (lf 3178833) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 434227) (lf 128657088397396) (lf 434227) (lf 434227)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (lf 34638710399003) (lf 186923151433796) (lf 7449927727))) (node (node (node (lf 565253) (lf 1157564759124213952) (lf 565253) (lf 565253)) (node (lf 6912532515) (lf 2080775) (lf 6912532515) (lf 6912532515)) (lf 7121298999747529801888) (lf 123709890928845)) (node (node (lf 1220755) (lf 3211569) (lf 1220755) (lf 1220755)) (node (lf 4094042157) (lf 116560312827956) (lf 4094042157) (lf 4094042157)) (lf 8486466154191170060422) (lf 7181492323)) (node (node (lf 119307817394313) (lf 3342685) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363464596172608782372) (lf 16644784248) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 188022797295686) (lf 7449976881))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 1785873) (lf 31339370061861) (lf 31339370061861)) (lf 1630403) (lf 1576312652513787934)) (node (node (lf 99516071190675) (lf 3391803) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 119310502125705) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103820822) (lf 138553901154406) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 16040714439) (lf 7315742765)) (node (node (lf 8265006124671624773776) (lf 14228168788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 136903762043081) (lf 141303956185305))) (node (node (node (lf 1679517) (lf 3522835) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 5838675991) (lf 3342661) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 2080960) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 13208364209366475784230)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 941365585509941392) (lf 130307900350637)) (node (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 9150562459341049888920) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 98531217821735768159698950) (lf 141302345474257)) (node (node (lf 84122774184073) (lf 3391829) (lf 84122774184073) (lf 84122774184073)) (node (lf 483379) (lf 14631485526) (lf 483379) (lf 483379)) (lf 13758980293) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3506553) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 14832836821) (lf 131407411994831))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 11275477032) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933327044768) (lf 139103322218653)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 125356405981236) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 126458870415456) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 131407546245323)) (node (node (lf 10625756950164884652048) (lf 1089553) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860077) (lf 1540282755446259734) (lf 1657385143260282928))) (node (node (node (lf 6198790635083801870468) (lf 3195149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145828) (lf 15301640209) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 117108525703317) (lf 3178813) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 138550948364346) (lf 7449485359) (lf 7449485359)) (lf 114912455598217) (lf 129757943210180)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 17047568490) (lf 1515577) (lf 1515577)) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 2617548835) (lf 1785989) (lf 2617548835) (lf 2617548835)) (lf 106115557138589) (lf 136904298930389) (lf 140754200363224))) (node (node (node (lf 647215) (lf 3375385) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377215173) (lf 9371954918371161194654)) (node (node (lf 87421443301523) (lf 3293511) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 123158724870216) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3441009) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 1761493) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 1105937) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 122610379350219) (lf 139104127525053)))) (node (node (node (node (lf 1335443) (lf 141304358969537) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 15435874311) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744817) (lf 123709890977997)) (node (node (lf 1712273) (lf 3408169) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 126455112319016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 119307817394327) (lf 3539285) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 1049465172316979368)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 14832803989) (lf 140203773452495))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 1572881) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6644342851) (lf 8265136760400524181660)) (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 138550545711156) (lf 15906218155) (lf 15906218155)) (lf 1477224663142137864) (lf 59930162520101)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 17047486560) (lf 103366442524836) (lf 103366442524836)) (lf 14027448523) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 11275378728) (lf 123705863954585) (lf 123705863954585)) (lf 11658617006051033448476) (lf 14430036119) (lf 811059))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 15704342545) (lf 97318121824421) (lf 97318121824421)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 7822122132367603810436) (lf 3309887) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 14362869846) (lf 4228243495) (lf 4228243495)) (lf 128107132035209) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3359083) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 5436448841) (lf 7315693613)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 136903762026649) (lf 1153058409375531192))) (node (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 123155503644696) (lf 58827831877675) (lf 58827831877675)) (lf 8412670170696942895236) (lf 1843297)) (node (node (lf 963853893275631750) (lf 3424585) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3288703017) (lf 136352864600136) (lf 3288703017) (lf 3288703017)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 1794263) (lf 1135037413930401964)) (node (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 121510733373595) (lf 1153060608667254972)))) (node (node (node (node (lf 1089541) (lf 141304224555201) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 16643981319) (lf 3154452519) (lf 3154452519)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 17047027752) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3473751) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834773) (lf 15034171488) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 59930565173291)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 121510330671253) (lf 1076488969238724782))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 14227767313) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 46732801187861) (lf 3473719) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 1603340847750594596)) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 13893198023) (lf 1941613)) (node (node (lf 123708011454621) (lf 1572869) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 119311441764505) (lf 25233924152))) (node (node (node (lf 1286277) (lf 3260687) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 16912449553) (lf 128104447402121) (lf 128104447402121)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 1677910035) (lf 3178821) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 15436611686) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 56631493189671)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 136903761928345) (lf 208915598770268))) (node (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 136349643374616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 1585320401457348688)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 14631469140) (lf 106114751766697) (lf 106114751766697)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 1116998273120665752) (lf 1794195) (lf 7449960551)) (node (node (lf 99517145063587) (lf 1572999) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287689390) (lf 999920078253801626) (lf 141304358887615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754602934462) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 14362402902) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 68725987057741)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 12886278184) (lf 129204227498147) (lf 129204227498147)) (lf 56630687948871) (lf 123710025179297)) (node (node (lf 10330428900450345598984) (lf 3211601) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 128108608430249)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (lf 33539064487979) (lf 186923151433748) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 1157564758855778496) (lf 1122437) (lf 1122437)) (node (lf 6912598055) (lf 2080903) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595545776) (lf 139103322218709)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 117659824472116) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 119309428072601) (lf 3162463) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608782356) (lf 16913219708) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 53328528793625) (lf 1089543) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 1540282755446259734) (lf 7449747505))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 1786001) (lf 26940786647049) (lf 26940786647049)) (lf 1663171) (lf 1576312102153994270)) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396146674166186006) (lf 17047535718) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 8265006124671624741008) (lf 14362001413) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021037) (lf 119311441666201) (lf 141303956185273))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 3162439) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 116561655005256) (lf 16040452267) (lf 16040452267)) (lf 1486246156383649867) (lf 1612345298024710182)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 1008921229322190992) (lf 139104127639757)) (node (node (lf 29139809902627) (lf 2080773) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 9150593986187843141784) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389089) (lf 12839366271999003951132)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 14631108648) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 141302345441441)) (node (node (lf 101715094462613) (lf 3424597) (lf 101715094462613) (lf 101715094462613)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 14832738507) (lf 136904835670185)) (node (node (lf 10805829787) (lf 3539321) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 14564368581) (lf 131407411994799))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 12080783412) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154308) (lf 106993846205060452603936802)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 128657893703776) (lf 103916265447573) (lf 103916265447573)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 106113677910173) (lf 1187973) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 14967054551) (lf 1657385143260282928))) (node (node (node (lf 7379382255801213173892) (lf 3244301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 15302008932) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 117110136316053) (lf 3277117) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 17047175226) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 981886983952621714) (lf 3457383) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639465) (lf 138555109113976) (lf 3825639465) (lf 3825639465)) (lf 5436465225) (lf 68726792478765)) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 139101174472885) (lf 123709622493337) (lf 140754200363192))) (node (node (node (lf 9961593105864873607174) (lf 3424537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 118207768879251) (lf 3342663) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3457393) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 1794261) (lf 1135037413930598604)) (node (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 122610379350171) (lf 140754468831452)))) (node (node (node (node (lf 1597587) (lf 141304358772929) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 139103322218715)) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 128654135607336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 88520954912905) (lf 3359063) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 1117020816129196200)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 121510599237829) (lf 140203773452463))) (node (node (node (lf 581639) (lf 3326211) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 1573009) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033746499) (lf 9298167940976811344028)) (node (node (lf 29139004497941) (lf 3359031) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 17047126068) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 55531981545509)) (node (node (lf 32437539397651) (lf 3490145) (lf 32437539397651) (lf 32437539397651)) (node (lf 103366442524820) (lf 126459138850916) (lf 103366442524820) (lf 103366442524820)) (lf 14027448519) (lf 130857723322538)) (node (node (lf 123708011454623) (lf 12080685108) (lf 123708011454623) (lf 123708011454623)) (lf 11658900734477227884572) (lf 999917878962077846) (lf 24831082546))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 15704662122) (lf 101716168335525) (lf 101716168335525)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 7822230218758660702340) (lf 3350935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 1786048) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 6510223437) (lf 8389501005)) (node (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 136904298930377) (lf 1153058409375531192))) (node (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 125354526933016) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 963857191877664902) (lf 3457353) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11215841098488869093392) (lf 138551887888456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845361676440) (lf 1761475) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 12482723847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 14967070923) (lf 139104060407996)))) (node (node (node (node (lf 73733) (lf 141303956119745) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 16644104312) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 10109040946669330530323) (lf 3244331) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4094009387) (lf 102266661453876) (lf 4094009387) (lf 4094009387)) (lf 127008023109831) (lf 7181475939)) (node (node (lf 119307280490633) (lf 3490135) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 15302606948) (lf 29140480991253) (lf 29140480991253)) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 990910679573102740) (lf 1144045712696787118))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 14228267092) (lf 31338833174565) (lf 31338833174565)) (lf 13624713411) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3506487) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 128107132035271) (lf 1603336999258325028)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (node (lf 3422871575) (lf 17047519332) (lf 3422871575) (lf 3422871575)) (lf 14966972619) (lf 7315742821)) (node (node (lf 123708011454617) (lf 1572997) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 123709622509769) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3293455) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 16912621692) (lf 128104984289445) (lf 128104984289445)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 15705047146) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 123709085573325) (lf 110016824868412175078228012)) (node (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 9150593986187843240136) (lf 208915598770236))) (node (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 138548666662936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47834058006599) (lf 1585320401457348640)) (node (node (lf 18143619768329) (lf 3195211) (lf 18143619768329) (lf 18143619768329)) (node (lf 797232803100295312) (lf 123159530176596) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436448837) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 981902380739608722) (lf 7449960527)) (node (node (lf 125905424130211) (lf 13422878792) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689374) (lf 1810525) (lf 141304358756543))))) (node (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1785863) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 98530627489893313900199942) (lf 141302345474265)) (node (node (lf 10330428900450345582600) (lf 3342673) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187619) (lf 138552693194836) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 136904835899593)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 186922681532436) (lf 13503516619794991923246))) (node (node (node (lf 1220741) (lf 1157563659344150720) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 10201735192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595545760) (lf 123709890928797)) (node (node (lf 1237139) (lf 3326257) (lf 1237139) (lf 1237139)) (node (lf 4094009381) (lf 14631206964) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3211615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 2080986) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 53328528777241) (lf 1106053) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 188022797295638) (lf 202317522370640))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 15033171985) (lf 31338833158153) (lf 31338833158153)) (lf 1613893) (lf 123710025195735)) (node (node (lf 117110136283283) (lf 3506491) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396149973103722518) (lf 136355146301546) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 8265006124671490523280) (lf 14362386518) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021021) (lf 136903762043033) (lf 141303956054201))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747322053) (lf 9371954918371161194702)) (node (node (lf 5838659603) (lf 3211591) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 117661166649416) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 14832345243) (lf 3375473) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 1008921229322158224) (lf 139104127639725)) (node (node (lf 55528088969251) (lf 2080901) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 9150593986187708924056) (lf 141304224653533)))) (node (node (node (node (lf 1335431) (lf 141304359002305) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 15301640199) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744825) (lf 12839492374438441746460)) (node (node (lf 1319057) (lf 3309863) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 123156577386536) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 9445746397716005191888)) (node (node (lf 119307280507029) (lf 3473749) (lf 119307280507029) (lf 119307280507029)) (node (lf 417811) (lf 125358687682646) (lf 417811) (lf 417811)) (lf 15906480331) (lf 1117020816129425608)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 14564368533) (lf 140203773485263))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 12482723857) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3473717) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (lf 1477220814650114056) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 136354475212896) (lf 101716973625493) (lf 101716973625493)) (lf 7449731143) (lf 130307900137643)) (node (node (lf 123705863954589) (lf 10200743941) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810925) (lf 14564384967) (lf 202317522141232))) (node (node (node (lf 7379454313395251101828) (lf 3260685) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 15435874321) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55530505150531) (lf 123710025162959)) (node (node (lf 117110136348821) (lf 3211583) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 13423345736) (lf 4228243499) (lf 4228243499)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 17047683192) (lf 3825639449) (lf 3825639449)) (lf 6510223439) (lf 8389501029)) (node (node (lf 3422855203) (lf 15033475168) (lf 3422855203) (lf 3422855203)) (lf 139101174472877) (lf 136903762026697) (lf 140754200232120))) (node (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 117657945423896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 118208171548823) (lf 3375433) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 1745091) (lf 1135037413930598572)) (node (node (lf 55528357437477) (lf 10201653272) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 14832853195) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 141304224751841) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 15704342535) (lf 2751782947) (lf 2751782947)) (lf 106115557171361) (lf 123709890977949)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 9445746397715736690848)) (node (node (lf 101715631349909) (lf 3408215) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579237) (lf 138552827412566) (lf 31339638579237) (lf 31339638579237)) (lf 14832738501) (lf 1117020815994978472)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 121510599237781) (lf 1144045712696983758))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 13422362641) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644359235) (lf 9298167940976811278492)) (node (node (lf 46731190542357) (lf 3408183) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 12886425658) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 32437673615379) (lf 3514795) (lf 32437673615379) (lf 32437673615379)) (node (lf 101167217803412) (lf 128658162139236) (lf 101167217803412) (lf 101167217803412)) (lf 14966989007) (lf 129758144315562)) (node (node (lf 106113677893785) (lf 12482723845) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 123709622509781) (lf 2039929))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 16643981329) (lf 128104447402149) (lf 128104447402149)) (lf 55531042054213) (lf 140202833862815)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 15033958496) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 4093911069) (lf 3441003) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 6510223433) (lf 8389500973)) (node (node (lf 6644129827) (lf 15436128358) (lf 6644129827) (lf 6644129827)) (lf 7084401006900703232156) (lf 123709622395033) (lf 2072701))) (node (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 126454038577176) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172896167501956) (lf 53332690051105)) (node (node (lf 963857191810515078) (lf 3490121) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751783085) (lf 17047289928) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 127558852591782)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (lf 1116998273120764072) (lf 1761427) (lf 1135037413527748780)) (node (node (lf 88255274378863047984037892) (lf 12483354682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 14967070875) (lf 1153060608667254972)))) (node (node (node (node (lf 172037) (lf 1157564759124410592) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 16912449543) (lf 6912548903) (lf 6912548903)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 12886376500) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 6778806339)) (node (node (lf 119309428007061) (lf 3539287) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286629) (lf 15436824678) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 61030076801067)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 1761367) (lf 1144045712428351662))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 14362001425) (lf 22542605918217) (lf 22542605918217)) (lf 1614019) (lf 53332690001999)) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 14631256122) (lf 15906349229) (lf 15906349229)) (lf 114912455614601) (lf 13134568224772871192612)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228177943) (lf 128658296356966) (lf 4228177943) (lf 4228177943)) (lf 16040714443) (lf 8389501035)) (node (node (lf 7084274890716363292816) (lf 13422862408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665325) (lf 136904298930391) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3326223) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 2080785) (lf 128105521160357) (lf 128105521160357)) (lf 97926681115943859833552900) (lf 140202699612367)) (node (node (lf 2080579607) (lf 3227973) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 16644571256) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 1612349146651181126)) (node (node (lf 6241624093) (lf 3162479) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 123709085573321) (lf 139104127639781)) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 8265118743802991411352) (lf 208915598639164))) (node (node (node (lf 1695919) (lf 3522851) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 17046896664) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 1585320401457250336)) (node (node (lf 18143619751945) (lf 3293515) (lf 18143619751945) (lf 18143619751945)) (node (lf 864788446912544912) (lf 125358553464916) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241787981) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 34638710399027) (lf 1744981) (lf 7449960495)) (node (node (lf 99517413499043) (lf 14227767303) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751483038) (lf 53332555767885) (lf 140203773386943))))) (node (node (node (node (node (lf 1335429) (lf 140203706269886) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 1785991) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 401425) (lf 3162407) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 98531217785703672605851654) (lf 123709890961569)) (node (node (lf 88520954929301) (lf 3375445) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 17047388244) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 6375596055) (lf 3473785) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595480224) (lf 139103322218701)) (node (node (lf 1269907) (lf 3375413) (lf 1269907) (lf 1269907)) (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3244383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 13355938164155175485482)) (node (node (lf 10625473221738958618640) (lf 1187845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860085) (lf 188022327394326) (lf 202317522370608))) (node (node (node (lf 110512261243017) (lf 3178765) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 15033573472) (lf 31339370061833) (lf 31339370061833)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 99516339658901) (lf 3522875) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 981886983952629915) (lf 3408231) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1396149972701069334) (lf 138554169589866) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1712209) (lf 59930565189677)) (node (node (lf 1335331) (lf 1785861) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 123709622493385) (lf 136904835801273))) (node (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 12886147096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840344261) (lf 8265145767599913156766)) (node (node (lf 5838725143) (lf 3227975) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 14631370824) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3408241) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 1008921229187940496) (lf 139104127590605)) (node (node (lf 55528357404707) (lf 1187847) (lf 55528357404707) (lf 55528357404707)) (lf 1432179320012783646) (lf 14967087323) (lf 141304224653501)))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691323553) (lf 123709890978005)) (node (node (lf 1450129) (lf 3375401) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 125355600674856) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 101715631349911) (lf 3490133) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 1117020816129425576)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 14832804037) (lf 140203773485231))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 12483436602) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033730115) (lf 9298167940976811344076)) (node (node (lf 46731190509587) (lf 3506485) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 1477224663142154248) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 3408225) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (lf 7449862223) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 10201636888) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 14967038151) (lf 202317387923504))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 10920724719606218129416) (lf 15436226662) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042021443) (lf 140202833862871)) (node (node (lf 6641530511650192507012) (lf 3277119) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 14228652116) (lf 7449468971) (lf 7449468971)) (lf 128107668971721) (lf 127558718357668)) (node (node (lf 1946378261) (lf 3539303) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 17047715964) (lf 8120639541) (lf 8120639541)) (lf 53331750395977) (lf 7315693645)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 119311307448473) (lf 136904768684216))) (node (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 14630977560) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 711652314142883974) (lf 3408201) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288719401) (lf 128656283091016) (lf 3288719401) (lf 3288719401)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 14832345237) (lf 3506545) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 1745043) (lf 1067481769849749676)) (node (node (lf 55528894308389) (lf 11275395112) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 14832853147) (lf 140754468700348)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751809) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 15704580202) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 121510733455565)) (node (node (lf 1812111379) (lf 3522857) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 138549740404776) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 9445746396616225063072)) (node (node (lf 119307817394325) (lf 3424599) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661834789) (lf 17047404630) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 1925227)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 119311307415701) (lf 1144045712696983726))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 13422960712) (lf 1384489) (lf 1384489)) (lf 11880144576919061954627) (lf 9298154428528259072156)) (node (node (lf 46732801155093) (lf 3424567) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 1603340847750594628)) (node (node (lf 1270031589472165906) (lf 3342691) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103366241058964) (lf 136354743648356) (lf 103366241058964) (lf 103366241058964)) (lf 16040730831) (lf 130857655943338)) (node (node (lf 123705863938201) (lf 12483338298) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 136903762043093) (lf 3080313))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 1237015) (lf 3490115) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 15302393956) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3457387) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 101553310987325458780586000) (lf 68726792429645)) (node (node (lf 87650737709102135901454371) (lf 15704342533) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697964) (lf 136904298930329) (lf 68726792364093))) (node (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 53332555735073)) (node (node (lf 1253401) (lf 3539273) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 117661971955796) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 1794243) (lf 1957999)) (node (node (lf 95119098552483) (lf 1572871) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299262110) (lf 14698504347) (lf 141304358887647)))) (node (node (node (node (lf 303109) (lf 1157564759124410560) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 16912539772) (lf 56628003266595) (lf 56628003266595)) (lf 141300197630113) (lf 139103053766813)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 109963242962996) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 6778806307)) (node (node (lf 101715631349897) (lf 3277149) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661720085) (lf 15705260138) (lf 33538661720085) (lf 33538661720085)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 52232641372183) (lf 7449976913))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 14362484822) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 86321931657363) (lf 3359035) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 1603340847750348836)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973103820838) (lf 136354877866086) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14966972615) (lf 7315742797)) (node (node (lf 8264866511433774596240) (lf 14227767301) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 123709622509721) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3391763) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 2080913) (lf 128104447385737) (lf 128104447385737)) (lf 112713432342723) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3293509) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 16913006716) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 1612349146651181094)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 93469629776035) (lf 16912449541) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808193998979228) (lf 9150593986187843240088) (lf 1711436585126035516))) (node (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 98967321215016) (lf 129204361732267) (lf 129204361732267)) (lf 47834057990211) (lf 1585320401323032608)) (node (node (lf 10330428900450345598996) (lf 3342667) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864788446912512144) (lf 126458065109076) (lf 864788446912512144) (lf 864788446912512144)) (lf 7315529805) (lf 136904835915977)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 51132995510293) (lf 7449927759)) (node (node (lf 125905692565667) (lf 14228185172) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287591070) (lf 68725987057749) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14422c8307015e0c8c0ae85829adb0b1404088a105e535ae18083409ad30d9c1364d679476359630c8a429ac702cc1914d61816e16125b8cb711289357e4f389a701020cfc1a281cd061a03745b24d5d94560d7c5194d5b93ce269c04080d901ba2eda6acc235002a128a6abc2130dbd35563098a429aa71cec6a04d51908e01426a7c63b0d2535361a787ba9a9732143ee4d49811e023421083490f761cf45b0cb611305351e1f684269a8b17645128d43816e160a6a0c4550d6d34fe67d86b69a7b0d6c3dd4d3b859e09da69ccc3b0d6d34de349864914852e2e4148b8a9a6b11f42d04d3396c2242a698c7b7016e34b669689889a5f266c696cc430b05321664289969a5702dc1914d298d6e2d8449e4d278e7a34963ec8d2399ea264a690c4550d6e347e61c85809a3b110c68a85ed0fd523e64c688f887b310ec284847287af0f6402f83d698930f3c6244d1b8a26143c3644d179a2e346631387670fd5345e63787eb0fda18a46244d15978e13c2689c7ff10060fc45e647738a32019431487729a2314542364d0f8a2a11ca686cd090ece1da45cc80651a170f3c3f74d098fd61fb41e68b989a0f0d5c01f81049733187c5cc4d0586d606ec0964d0387960cca680c4930ddd33fe4d389a10f261e4403f4cfd840e0cd267dcbc30f6d33e6113826899ef16144848cf5906e33ce4c087b699e3321c3db4cef92da23ca676c7390d9133ae23b86f699d31eec63b8ce7985a2602672c2b900c9338e10986f099c30da43e64cdf86d21f2a66ecc2d0b0d336e42089130b4133662e287ce99af267c49c4917930a245a66ac99f1225334e5f6893899a306840964ccf90b225844674ccd8ab6146a665c6a1199311f436e4923931a248a663c397051a2d62634c021003a31a2662c3a10661330e1da833090bb24ac41ac06b106a2172660c3a7070d32fe2aa867c997b25144cf88ec9977274c60889ce8cef19dc2584cb986020c9265bc63b0cf932d61e087f2996705041cf489787961fba41fc83f112d224e4c28892996332ac3ee4caf98762fa2608c021003e3042656c4690d9132ae5af88aa99532d7c4854ca78d321b72652cc77137d2246647889099471984650c7910ffd327e24a86ee993b0b9403f4c9b907224c264cc90f0fba20f44cd48c991920eca64bc3630f9932564ca88a8992715542584c9186c63172647c995127532364c48c8b926a21b2644c64f1005321e41c898290e326344384c859072260c3dc4c838e1630aa640c5fb18ff0e843f74c1381c2304a63ec74d17cd31ee32384ed0bf131e61e0839898ef008400e858498eb261c5dc86de98e722b4125889590762252638c7b3114e267c4b84c6f8ed20192636c70118d70db43e54c698bfe161a633c98118cb26544c94c638b7a318640d87c898bf16dc3e74c5d8b6e1f3262dc6f90f9d31661b187ca98af17043e44c5596f2229a629c3ed16d1314641b89469807300c1254c4f97ee0c82458c83f116131364848837189726043dd4c49879a0192623c7bd188b26044ca88a90649310e41e890e9883205c3e64c3f927230f642089710f6530ee2c28c39927e25b44864c378b0a30d61928c33921e30c649a88ae985f23bc616c995121130ae1b387ce98532eb44564c2786be081c1324c2586be308e1da8c21840e0cc260fc709183b1d344e74c139826270a60dc6dd18332fb44bf4c1797861ef260ac983130a25a2609c571138d304634c86ba981f23cc4b68986911725f444548bf908222fa601cc031129303640687ea98170c0c604c01f003a0c92603c46909b9301637c87c8980720ec4c387be98031d743f64bff8b9a1f225fec4830b4214bc36e4bfb892a1bd2473c97d11cd2fe640985bb0c9e1a525fbc7bd17832f044544bf5879610aa5f9c3cb0fd92fc637f86f497df0c0c1d3832097db267c4a24beb8a2a01925f4c4550d752f9e34c86b897cb203c2eb87cc97c71d4c3aa8050978f142c5e34be1858609da5efc42f09ee138422d8bdd91f2263446c4bdb8d9e1b2c28b846c979b15045e64bd98f26150403f4bd7851a1cda5eac69b0e761c825e9c2290e021bd25e8c69b0e861c7a5e7c99112a3267c4a84bcd85d201fa5e5c7791651223e4a2899f111d2f262d280e114e12f1e28687ea978b09f41cd4bc392762f064ca8980977f039c0728bb6977b29c405b8aa6977722e45dcc96d12952ede110822316cb2d940014bb583c21b425d9c3f50cc6201a5d8cba1100d2ebe23b8544975b20ec49f4bab81c20d025d4c4550b012e9e10e833e974b11f453885d915d12e765ce891297471cac3fb87ec9743197c32e807e973f20dc4548322973b21044834b81800607c45c04b9b8af215dc00b4b998c3a01925cbc3c516d52e563998737057a14340324b938f1e1e3403f485590aa2e460288b8f905a21225c6c7790dbd2e2e4138002971313bc39a4b8781622e1605c8b8380062e06028882716ff26344234b7d8f7a0cfc5bdc97f16f3267c4594b7790121ffa5bac80910012dce2d0891316e321045b7c97f0f6d240647c898d12012db64a286dc96d71d943b1806496d30ed41cc4b6788aa2ba25b2c06b1056263c42a4b6390aa01aa5b0c7d916bf20e44cb4b5d92e2267c4bf4b5b88761cc25acc5730aea005a5abc1f906692d565a88b5306a6081c5414b5386920cc45a8c34f1539) (q (ReplayFast.packedGroup 6 0x1af20e6c1cd146535be65487e092e321044b88d589a932d7c6bb41cd8b8e295c0e6836d06c628a40f78a2a839b171c52b81cd048b1f2c4088a5e839b294c0f0869b039a20dc4a385c714ae352451481ef1456330c517896711de22d4047808d0f8210ac21483cb07c2296c3a18d6f0dfe28dc1848245067e0d0411c87df148e16f42eb8a3f01c22892122c24506a228942e885d71476291c22a8c929adf073441b8967128e35bc5294d75843a1b7a6b7ca4f0e8628a434d87790dbe356e11c87a69a93023c045826304da084c3808b8d149d33d63f08b5f96be24f241eca47104f15543d247df8aaa1eba2e3ccf5039908f623e86e2839b294c34d8973039a28a40f78a2b047a28cc1da8d5a847b0734514882703de28ac11e8d93144908f60e68a2903de28ac0f083371ade295c6c581cd1452209c1a487bd131220f4436897f1082244c45987df14a602a40708349011e023408080ff007e08f451b85c7148e28cc1a283e10b4a109c33a8a5f101a352452d4827839a28a40f78a2b03c20cc41d081cd145207bc51589931af6209a6afc0cb0669209e6bc8a528fbf35bc6c581cd145207bc51581e503da264c4b9893b121207845298a3b0e8a1f7c4138d750661209e529890912e6264c0e68a2903da07940f78a2b1ade362c49d8a3b0e8a1f7c34d81e100a626ac4138a5b1abe35fc6c683369aff294c0f089091276264c0e68a2903da07940f78a2b1ade362c4b98a3b0e8a1f7c6bac8271af6296a413ca4714761d1434d89e7134e020402989ab0e861adc6a0844f146e17545128d730b06182402888471052209c001809301a20cdc1d08d768fbf1a6c51d859d03c219c42ef8d750b02160c35a80a9066a0cdc6af83a10fbe296a6bac69b13ce269c04085ff0c02296c02888471052209c6af8d7f089e35d26afc11d1abe0cda6c9c361146536465238d8f8bfe1f626c6c0a101a1362e51f8d898ae2290a6c3c569147d361639c87f29b0708743714d7b879628ca3a2c69b0e8a115c35b4d6f927635bc6bd4d818bf616026bfc5851afb02a419a4d7b8b96294a6bcca5b1aef1d0c3ed4d7580060c343d94d7393ce269c04080ad016a2e0a6b8c6050fb135be0e68a290d6a07bc515899312e60784529869b105a33141988a5b1abf0f046adca2f1ab30c243d94cc5998a1f6a5bfc8090fd52d663f58a5a905b0d8c51941cd83c2023c045882d149e073452b870104da1e8e1b68a328bc717042db8a3708aa28ea0e6c1cd14a624ec2e5c69b0b6b1cec35b41cd905a073452944a98b4e12a408041cd8d6a1114527823712761a6c4f389a70f6e260c41c89690b6a291c2e581cd0bc60d245ac8a371a8211242aa8a3b0f5e1e942dc87a30efa28940e4822501b2000c444882b931e20aa5acc09101161c0c24a84d68f470a7c3db8983107225a4498897f108222cc35a869b13ce269c0408d4108a611242aa8a3b0f4a16e43bd877d144a297c6af80dd07c201ac4298829108e01440d287a28bc70784047808b13d626ac131822916b107362da8a470f6e262441e886d130620e44b4897f108222cc35a8a4f046e254c49d81e10d36279c4d3808f0116178c5bf826d0e0628dc6a0855514761ebc2dc829f144a0d541a1830103992dfe1a48d588bc71ad4527823703c2279c4d3808f0116020410981c904ce098c3818349146e3504229855514761ebc3d285b9053e0b245128225110e20a4423887f00a207cc05981a501fd172e2da87b5149e0784047808b0b96084c13382630e0635b42f145cb947e1edc4bf8841122622cc22287b503c2023c046808b0b96035c0708a2516fe0d241a7826d024a28ac38180cb0bb52dfe51f81e1088a1edc4bf88411166244c2e580e1144a035c3da88a916fe0cfc6ad8d6d86d628ca3d1c7770f4632dc403485590aa01aa6adc3e1011e0234045826d024a1c0c05485db019628ac19183a1084228ca5bfc1e106120c045178a2b06ca330c51945cb8b9628945218b7f06920d941a1830114552dfe047808b13d626ac13182291735172e51f87b50122022c07b85e30e06135c23b85a68b6b1edc4c4883d10da260c41c896912fe210448988b30d6a293c11b895312761a6c4f389a71ab61c0c51b8d4108a628ec2e585b5144a28fc1aa80e116fe0d0c18085a7039a129c14f87ae96ff03844f389a7010207242d384a709521ebc3d2810102060a7c1648153044a01445bf88869ab711140f08091011e022c133826d0426356c22a8a370baa16ec26b8a25147e357623b8d3b81c2169a0e6c1cd06120c340f9887f1052209c44c8003085e1c7c69d87249ab728ec1a485cb0b6a289451f80e11ab30d0c1808d5c91bf03841a1482d94a61a6c39d8779105920c665e84aa905b08dc49d81e113ce269c047808b01021adc6ac8a570f6e25fc4c18989108220e441e894512d221b436f86dd0f4a1e9c10981c9085a13ec2538521053e098c6b68349145607cc1b2887f110222145128829105a20c46ad8827108a237c001804508b202b40804d59888a1b546ac8a3708aa28ec2db85c9147e291c5b6c47d0aaa1e944b2899f16d93566048808f011601c403789eb0b821c2c1338d5909ad35b611b89091152279c4d3808f011602043db897f1306210441c894512d21b7c36e87a50f4e084c21684fb094e098c1a48d6d105a20ac42488db0006) (ReplayFast.packedGroup 6 0x1be437f8a4b146e1a6c39d893d0c32348451d493d8e761a6c52d8a430bf61f644cb8985127a1adc22a890f8ad628ea414c8291b461f2241dcd790fb120a64148da3121e294c6de805500ae1f2c3b88a5f0ffe290c52d8dbd00aa014c4d589eb00ae35fc51d86390ba620ec52586c90d9611b45cd80150872082c12986f49077365461c883a9aff17ec2c986c9149638845af8d949a8b261449e490f9afe17ec6de8a430c3228ec4148dcb14961f2c1a489ab13d6243c1b48d450d9e2e6e1008b9a9a8b28946c580e10b3a290c30986190bba28ec0378053135601c42fd8445096a160437789070f3615e44cf8e5301a222cc4898e2e921f17ec6de8d8b1486184c30c8a3b1052372c52587cb069216740378071145637546e08a250bba02dc6a2890f126a22bc6f986cf096a1bbc3cd880307c238c26f9ca43135627ac0f08325060628bc5cd85ef03b60e726eac3491486186451d85fb07421fa436486cb088a07842c0890f126a22bc6f94dcb94a6015402b86ad039a1af439d876f0fda372c51580b7144a17646ea8a369b9701bc03683c117ea0fdc4018a5e90531be44148a4a90d7261443548f59b9623d272dc8110f9939661b987ce9caf206c51948f1930a23c270ac3e11c2939560aa867a917b235445e4e5387c236f46ce88029ca302dc2c34e4f981e12aa726c6990e9a3502725c4550b0d3926051839899af168436e882d977224623d1ca4f0f921f3452587a30e1628a44168a2b19ae28ca3d1c7a30e21379e1af8de69c8f1be43784c078e0a301a722cdbf0f7d301e048808b180d390e4b6896a9c8311f469bc5550955347602a805300e220243f687cd1006100c69b83d5071e347439a4e3f80de01c43f2875d180a1e6271ec7b719cf339c2c04e3b840e1bf43674c31921e30c41914e3988fa329a6cac7871b2938de39d8d969c6b0d347184bf5811e02341b18bf49c67004400a857a9c63038405b83010b060d045bc89068b8f294c39d85c71b2d38be02a80570b4e0d141a0847704260c041848a2b145e0f043f683370ede1b0c37a4e2d867a1b92715c341177e0cfa6e8c34f1ba228aa42bc85700d538a60708e2788fa169a60dcc1b0f6d38961f084209c4719fc499c9351265388639e87d89c3f135451b4bcf979e1c8270ec5fb16c1386e3718bbf0b4d38664098a329c2f319c3f14e1581ae0d02709c74d0d6d3846046808b06d217446fe4cb199620c82420c913108226443ee4e0f8c7636da706c3a70fb9382e1a78a2a906f20dc4c987d89c130d246424e078f721d345b04e058d32360a701cbed132138063d886de9bff267c4b24dfd819604ba6fdcb610f7137e6632892e9bef24ec5f34df58e0228a26f7c7790d421b7266bc6990692202420187ed043a0c0439c8def19ae37aa6f9c301064137c639c87ec9bdf22cc4a2833f0dbe0f846f6c777100137ae0f78be69bd3111426a4de7840e09b264dcddf19361eda6f2c0910116125437f85c109b5378e2e087ce9bc302dc1924ddf8aaa19e26eec21d1bb71ecc6ecc6df18a331444b94dd7930a22da4a4c9851291375622a8d1f0d7d374e05b8d2c9ba3023c046834917ea28ca6e7c1530cf524b623e85550b42244c420892d0cf1373648d8dcb926a22ea6e4c97f060230f26e3c915132a25ca6e2c47d08aa2e762d08b9d0b01370e6db8a249b730d543dd8db912fd34b669687ba9937326c4c14d91816e36442c14dc186de28ca6dfccd512fd36f62f38a42814f029c0a24db180a626ac05080d49b2336e44834d8d9b7a0c8a6b3c0711a3a1cc269bc7cd080601bc036893f87820fda41dc091011a203c2e98693146e17ec5d448299052297a41cc5fb0d2520a60e68a530d36359c52d87430d7224f441c8997105228dc2e685d31b2228ea414ca530d3607346b38a5b0e861ae449f883b121a1f04048808d105228ec22a85810bf617fc69b8a469ae3192434948298f82294c34d81cd14b61d0c35c893d1072265c49d883712ce24bc2e885c9144a291c6b88d770fb2180c4144d67839a294c34d8dab127e20ec48687c10d5a015c02a876f0fd617ec6b38a470ba6172451b8ba91475359e3e080550d5a015c3b787eb0ce2359c2fd893f107624343e0807100de015c029857d0b0218c422a8a370dfe1e642f387fe8d7b36c42ec8a2514a6297c6c6880914b61d0c35e4d8d9b62173451d85d3148e0734529869b0d5a015c02a873b0d7224fc41d890d0b0617ec2ff8d8d14b536f666a88a69b6328dc52981cd1b6228ec356805700aa1dbc52f8a530e76174451286bd101235943f54dbb927236e642089131b6f03842d24db58c7636ce3bb87fe9b631a6c22a8cae9b5f33ec5f44dad8f6e260441b893b1b571cec35c4da987421fca6d3c8391216160a6d2c3670f951af6529869b039a1af45238a5b0d7224ec49e8837107224bc4b389971aee1f640ae85ff0c0628ec2e68a371052368e52f8847902228ca414ca5313ce269c04085550fbe1e9416482a10eee1dec0288a5f108e20a43ff88530c7601ac0d1867c9b43014427088f9108d367e67d86b89b3b20345194d9b8f7e2f0c35c4b5d8f662d743de4d998c261fba6cacd95039a294c6cbc69b0d71365639d8a529b2724e435c4d8d8ede1faa6bfc80914bd35e64cb8839127a1ae26b7c5ff1ade160a35ec5d30b9228dc51d84551876))) (q (q (ReplayFast.packedGroup 6 0x2c144e0874d103a3a7c079818d0f6e10844c083a11db326544c987da9d3f011c2ea81bb025e108404e8e9e9daf0eec2108e49031a03d2766cafd01ae27fc4e08817160a1d347658a6b01e203cc00880a3031a2da42108aa107420edc180834d0fb6083c4cb8265130a084c45b83429d9717643e74e8f95fa098406b8eb90b3a27fc408880d16062c143a687b7130225fc4ca899f127622cc4898e8f15fe3b2c35c81e104ca09b4109804714d603c41aa80a306862da41808aa09d971a6c2d28b010c763a6e3c388069d1f3ae44088b030b3a1edc4c0899512762bf44068b050e9a09844ff86d50d323a6c02380f101e63b340088eca84c33ae42ce87030e162bfc747841b04c22c1c58189ff101a392458280f50e9a1edc0cd8eb30eee201a747c70b16061c0c57f869901ae3ae42ce837b046e27fc51c89fd160e20344098b0515f61d343db8981130e25fc4ca896d133e24ec4b588b30d7207846618aa106020d3c1a183410426088c131804701e605d47678e8e9d371a644c0899512761ae40f0898712da252c2ce89ff1d66098c3bb8213100e066c07a8e9b01460b7c1cf4ed584260d0a769c2210d4a1b7a366ca3b13820e841dd83b9076e0c843668b049da3157c34746cd80ca078423387db0e721b32767c77f0f02333e0358ccf07cd3b3657e8a3b04ca078435c874d160a0eec40c8eac9d9701e411a4ec9851a0e5a756c3991d5a1082763c2df072d3b1604f83989d8721244408be303ea02cc1924ec1874207841904ebf83260e6275dc3a108363aea75ec73d16013aee19081e104c93ae657b8eb78ae22be275ac76d10053ace34c8981130e26544b6893b12d6252c35c87a70dbe07841768eb18426098a757c7771d253ab60c5815f037d3aae222854709a93aa638387ca9d4f1d343ed4ea58d4239fc6ff86de9d471e946ffcdff1289378e3858de29d431c2c3e84e9f876a0ee406a4e9d9002200c2a1819b00fd3a6e4ff8a3b00fe3a6c403877717261b7c3508b009d37197457c4e998f4e3a5e3ed8c6512cd2e561cf839702c62e5274ac349069e2a84748c3b5084123ce5838a8704562bfc3df897f133e244c459898712da252c47982df05ce0b041098a39137e27f4748877f1d2a2bdc23e86e3095e1ec42d38d3b067e0614020806b10a6210a74ac2e705ca3a4e3b688069d23252c4b587a50dbe1ce4350873316011db632c8af88ed71dac031876c9d1f1d343d287a717ce153414f82f300d6214c44f48e3931a238a746c2390d713a2e030805f0edd0fee24986f487f30fec03c83f89cab265c49886051caa1f72744c62d0c560192743c6270c520192742c63d0cfa3a0e29085a09d03018403183d49cff15543bc873d0f4939f63dc8c190dc5376619a833102da03425edcbdb00521b3a690c6991a4124fe1e5893e92e725cc3d94d59843a37646ac4c9d8072327273dc3ef15a539e6503807e9cef0d2c735c1ef1cd637aa73aca1b00fd39ce2fc844309e539c634c869b1679371e6ac8dc71b6d2246448824a9cdf0c0c628c47d0f66314436e4853931a214a736c58b0f9139ae61483209c7f10ec2794e1f964217345734cd38dba334c35b4d7f8f66371c2d04d1d9052296c3d18a4b0bf61d3452d8d2514ad257640387ff07da2092484c98d12b920a652588290f46295c52186131b16186451d859d0122022c2fd87b71c7a24244bf844508aa28942ef899f146e13544898d5c9213293c6c58a430c3228ec3d18a570122023404585fb0f6e38f44c0897f088a11544ca899f146e24ec48489130b0602a452f8d1d09aa049c23b8d7e9a3b290c3d18a571b7a171c3c387ff0fca17b439848299b16290c30c8a3b0f46295c52589e70102269c2fd86991a3a1edc71e898712fe113c4b6899f105137de4ca8df69a3b11dc5198a430c321e8c6c5859d0c2617ec52b8d1d0bb6177c51d8a5f14ae1b54048808f011a022c4068dd10f7a26044bf8995133e242445985830b0202a422284d70e1e0dac2158429024a0f2c1f080d71ad628aa70dc303064137464068dd09bab160461c86ba9a3b292c68e8a3a9aff035c2d34d1d8d32279c04089a70f6e38f44c3897f088a113c4b6899f1c3e20a64a5891317fa386a3d1c8291a3a35fc6ea8dbd14be20243d188029c6b20b42d04d1d94be35fc6ea88291b7a01bc0388b770f3238fc68e4d7f9b16290c6ea86191476184c5238829149e36f42fd8a5f1012200c6bf83e114662fd41f68a2b145e0c0c71a8a250bb20dbc51b87cb0aaa11f47348a4b0e0e28a410e834b0dca2eec19f4e6988aa12ac61785809ccf1d4435c4e65874e265c3f04e6386022eaa730c7430fb1397e39c87d89c3f0244045847708fa387a709c6991c25397619686ce9caf08743724dd59baa394e2b58a429bab296c6c58829149e36f4048808d00a6015c2fd8a3b0c72395c34a85d70ba6289451b847d173635fc36e86a30d4a37544ca89151a7534be05b8d2e9bab24244c985810b061f6422887551ae535fe3bb87ff14bd2e6e4a5896d123234ea414c8291b7a2e6c6ea8a4300a6015c6bf4e3190220fda603c5cd180d242e4c2890b0b0137566de88291baa297a6e5c74d1b9538be65485809be726144854dd5901e24f26e5c4551b4734cc2c04d7f8ad618e26bcc7a5106e259a5cdca5f101224f63c387fe9053290c2fd8a531052) (ReplayFast.packedGroup 6 0x18140a9867e928b27fc4e08cc6916f251445b8c6a928b0db445b8eb715ee03cc57187070e022bf457f8b0708fa1a644e08a3b1d722c143a6880110061ddc36e8945133e25943d2855515f6192457c4ebd860203841a683431b9a16a275dcc6512293ae61dd87ed0fde108c21282b70a3205ac0324e979d2e1e92707c0d70685315638387ce92eb26144ba87b281e703cc1b68b0306d629ac62a83491c1e2c1a75ac7b70d3239264c08973932a25ca707ce490f7a25fc4cf89131c1d3a4e422882b9056000a707ce0f1005392675a8af698ab2c1c079834906da2c0c1af8aa106021ee44bf899f11660dac5358eb901c20d041a18c5515fa244c1bd880d10262c1457d8ebb06021ee44bf899f116603841a0834305a2084c57e8709130e25b44b58981132a264c11b8e9315fe1bc43c38ebd1c913a4e18087b912fe267c45980e106820d0c1688913130e25b44a5896b130226544548993046e3b4c6db8a39137e18fc1f38e49119a263c7494ebb84261c2451c89fd0eee3aec3788afe9d5b3a4c179898f11413a764bf899f1166261c4b6894b06861b9406b84770b653a4e3aa8ec29c9328e44df8e4898ab03cc1a4836d16060d7c55087b912fe267c48988b3130e25b44b58981132a264c180836b14d608dc75c80e106860d041688c55160e28e44df880d10262c1457d874d1c931e9c3d287db0aa60ebc1d68b8f85e601445c788a098ab1ddc5838e0f100d23764be88dc90db0d241b68b0306be2a843dc897f133e22cc4c3896d12d626044ca8993060208dc51c89bf101a204c5828afb0e9a3a4c3bb87db0f4e1e941d783ad0aa60144424898f11420bcc366c2c7058a0cfa079c86d18462a8474e8a6b069a0c0438480f31d723aa458187bd130226544c988a918aa39240d086cd0849315674e8a6b1d7221b40798ea91606308c550834d0f7a03841808981132a22a4384897f133e22cc1a1821304d2078419083a1084a0d04489898712da25ac62a82f905ee0bb45838ea90b3a200c75686830bbd31564368c2315423a74535834d1d72038438480f3084610a41d081a118aa39247548b029c931ef46468e489d3b2704079804710da308c55083010e1227fc51d8ea916060d3c3de8981132a22a476082f705f23a7476381b5035e019403f84670ab2135c2a08801160d3b1e2128261074202a41914ec188463b0413648db931e236a49dc9ff14761ddc49d88049d7f2c14758c3bb0fd921b60798ebf10d93a9e1dd8e870fe121b675c8ea714d60384079842308520e841da81a115420c041a68ec516061ef44c0897f131226544cf8935115222cc4368321068639240f08eb09d8b1c2c3e54ea781e63a9c75fc2f7160e27fc51d893b10053a7607989ff14763a7458347d18e1617643e84ea7808e2bf40798eb906f628e44fe842307420ed4550830117622c0c1a787b71302261c4bf899512da267c454894b11660c840f0826d04c61c0c1098aff06860cfc34c80e71d9e1b7a5d8c70b1d95234604f816101a914960ed820e84c3011c09240f3960e3ae4079826117622bf417b82f9083622dc581859d0f6e262449a886d12fe267c48988b3130e25b44b58981132a22a46118aa1069e0c0420f82ed06f628e44df89fd101a204c5828afb1d4e29ac2ef80e106860d041688ead1c9206940d183e7119a23444c789291092216c5f1806b0f4e14943d74ead84261c241bd8a3913fa09a40fd8ebf15fe1bc43c38eac9d7f3aec3d685a70a8e11dc26d4ebb9d9e1b6c0c485a89d4f2a84180870913fe28ec4e08047024a02a419281e104d23acc11a8ea70026118424780d509ae1bbc03085370ac53ace0ee83969d5b0a441cb4bb184c222dc58187b705ee0bb45d84ea79d8a005a74fc4770ddd3a3e02385d902592ec6583898712da25ac4ff8a3b101a2c143a687a70eee2ec249dcba115f1098675c82610e12308c55083011d1e0e8420e88b712753156180826d04d60784109832118aa0d0a747c26118462a8418087091d7228e44df8a3b138210840d088b716060d3c3db898112fe26244ca899f126a22a4459886d1c9209b413581e1040a084c19083250686056407080e514d602f40da886500ca25f427a884b00a20eb4582880d160d22de4088b0684c33ae457e8e8f04c20e841da83bb083a2a845828301116e24ee5818e950f6e26044bf8995133e22a445983211d760784109826d0686011c0708a6a916f0c0457e8ecb14d61d34070834d0fb6265c4c288ab116e0c841a181e104260992130cafd1d1e3ae421081a11d3e2c0c3db8989126a21b4724826d04d607845838981132a24ec4ff8a3b101a2c14130874d15fe1ae4115869b16021e1c5d8cbb115f13a7e57e8e8f1476206c7658eac9d1f1c2c58187b7130226544c98e8f07420eec7538b049d1f3ae43858b030f6e262449a886d0e062bfc21081a11c922c1c130c80d04c22c12724c03d008e29ac0708355020509864c0899512761d345f381e113fe28ec1318eb30eee201c57c8ec7174103ce75c859d13fe03cc20d8e4881e709846118aa106021c2406b8eb90b3a27fc7478b03069e1ee44c0897f132a267c45488b30686084c1358ebb008e10840c680f29d1f27fc2ce87cf0bb20294078426184c2106c4ff8eb90b3a39267248ebf01e9098657e82611d7216747478ecd160627fc75c859d1dae)) (q (ReplayFast.packedGroup 6 0x5e5018016934327fc00b499593f2005a4c7ca1f002d2636505801692fb286c00b497b9446005a4bcca17002d25de4fd801692c327c400b493793da005a49aca13002d24a65078016923727bc00b48fd93ea005a47dca07002d23a64f5801691af27a400b407580ea005a039c073002d00ee01d8016807300e400b4035806a005a015c02b002d234e4d0801680ef01dc00b4037806e005a028c8d300a1000e4698002914b234c452406b925201aa46ac92911f9231e49488e8909b2584426483392c220ca417c97d105d220e4be888290cb25f443248c1931e23ea440c98f1101218e4c788629133263444c4887931a221a04dc995013521f64ca88c083af23540eb485191aa2142437c8d5118d218646a886e886f24d421b485f926a246a3d9c97b0f65216e4bc87b290b325dc3d946ab926e1aaa21bc8d7086d075e43e81d68137217c04d485190c2026a035c85b00d5213642c806a80a32144028484b90960142419c84d00a1000e4198002905f20bc001483b8e9a20ea669c69919a52efe0178bbe976f00c45db4d138076344a73ec6991cf9359e4048d669d871de466547d186e21f421fdc6fb07f531ae3838c6a9d1f0dc47474bd980762f620d3c085034d06a604281a8817b007405e42f3810e0bca0f9c01f03e507d600f81f4844b00c4112448580661212244c0330911121e019848688b7008422d4bdf80422f7a22cc02108b1155e04485568087006c021404180360102022c01b008902ee00e80ba8a4b0ab42924eb1902e3ac2688c36319852fd640b8bf49a1f00a46884be18052343a2b2c0910ac9128e01d84a2893b00ec24e44a18076128224fc03b093d11c60148470809b00d402645678122159a2b1c0910ac515860488560819f009406740d3804a034a068c02501a1035601280d485f7023c17d42ff811e0bfa0dec08d0379070e04681c2809300d402441c5811a0712025c03500950a5e14b8be0837f02340df4bcd80762f32077c03701dd03c601b80f0846700e4119422f807208ba07ac03701e911b6014846c85fb023c17e4211804e08420e0c08d038108c601c8230846b00e411a4473805211ca237c02908dd11d60148474841f009c107420d804e0832105c0270415234601288d09c7f142471f43d980520f62760c1f904060a4275fc1710c723abe03183de9d5b011c0964ea789da1cd274ec5330ddd03ce07983ed160d333e24d86f6996f1a4c34681bb0bc12f8e276873097270adc215499f89da1e24398499389da15124c2c2850e6925b61a68baa92af25b44ab498392261eea4b5c047025d254e102826c91572614455494b840a1b2a4a2c99512a524ee3af87310a121b22489ced9130122de0cb839891672dac3f648a9850a0e5a429c85300d51796158829081e72c1c2f280f315f62be4424c649100503ce45b8b0301e62b8c583891306d629ac1af8aa11a7a25fc4cf88b3130e25b44b58981132a22a41a485e51bda08dc1808a6b147226fc2aa87a50f5a1ce415186cd05e622844c788491d7e1db45f149138bca22dc58180f31d3a2a841a787b91302261c4bf899512da267c454896b1166244c57d8c8915ee251417682f705f20c0451d89c112761eb43d385470e72252c7538b0492971ce44ff8a3b13821d3439e8afd1602252c0d9807f1726194c402494b884a0e841dc832100ca07846678b930caa1a4c28a86d0928b0c044ff8a3b1382108c21483a103760c84535804b03c2038476a8262922703cc57188b71606179465b83bb160a260c39c8e9d15420c041a787b91302265445483a1064207841db8a3b13820ee4032867112fe267c489898712da252c4b589450e9a1cf457b8afd1602264c667c7310a121b4265bc423084a0bb40d08cce930703cc57188b716063a74550834f0f72260c4c28931130e25b44b585e50aaa1f7c3d282ed0eee10a440281a1196d3a7645b8b030bca03cc57189ff14760ed45b48423084a062c17682f7034201fc6678afb0ca6200a667c5550f6e261c4c1896d130a25ac49887ad0cfa1ddc479c63b1009117625784b1085a1172436c605075e1f7216ac2d505a60cfa3b6c0b3075e0c8a2f2c8b7160603cc57188f306d629ac1af8aa11a7a25fc4cf89131166260c4c2893106020d241bd8a3913fa2c1c4098afb0aaa179457b80e106820d0c168876d0c7e18f4667476d8cfa16a40d1847b199d17960798ae310262bec2aa88f306d622dc2f2880d160a2c0c535835f154234f44c3896d129625ac4c0899511520c041a48237147226fc4368eaf0eda1eb43d2880705461cf4580878715fe3a7476982231d5923ce4798b069d73056c1914eb783b60e5a427c0511252213a74accf112d123ce45b8b0301e62b8c4068813160a2bec3db898712fe25b44cf896b1296244c4a28af7132623ca5d0c7390da1264e2aa8a39137e27f43bb87a50e7a2c043c38aff08fa1b9436e85a70d46168431e8bbe91e722dc58180f315c61edc4c18985126226044ca89930aaa08dc4ff8a3b100e18ec33e81a115f22e8417b84211d2a0e8447982eb0516331e5808c238e7a1f6a4a2c8b7160603cc5718afb0f6e260c4c28931130e25b44a5896b130226544548555046e28e44df876d100e1ddc3d2873d0e9a1d543a98b0115fa1e1c6118aff15423b4c180834f128a0e84190832303ea2214494884f00a2) (ReplayFast.packedGroup 6 0x1bec64f50118eba1fca1d2c3a51d71403e7ba8b62a01b078c192500b8eba1b426b1c303074a358a11fc23f0dc9302e05b8357060634f47e88981131230b464a8c8b18160c940f1844b005e00b40805009834e21e42a98b90a00f0d643dd8bc11f153f461ac8fd09f6f3edc55950058eb226925bec21d16f9400e515800b001e00344b04fb79f6e2c92800cc651c193ffe2ff8af89ffb1eec5904fb79f6e3dda04cc17f013204da642cc851c193fee01f81029ff30b1c1264ff78a9211ec2574ff583123fce31e8b629fe3182c419891e9fdf056c5fbcbf706453fb61a68a609fd7003448d4fe9801a25f27f3c99b126619ea2a7c6030a9d3f965af87da9fc702542d24fe18a9219f27efc6031e2a19f27eec87b034d3f6e38c82789827007400d8c1302013f662588a349faf386c7aa8fd583c62e0a7e9c3031eaa0c8c419809710ea04da7e8cbf71ee53ede7db8b3115320d2c2ff8e0d132e321c4558df314ba28844f18303074e1eec70d8f8b1eaa0c8c4fa8b4d03c2078c0588b3b0b0225d422284310d9e2e2c3828d511f9f114457a4fcd8162160a7e5cbb910b13f263e687050bb93f1e29685a09f6f3edc5594fc58fde1fb43b48b988897214c5b18f751a5a02d40568d51089620aa460c4e111822d8a7e1c69f0d3a20aa7dbcfb7169d2ea67ba8d428cef22bc6458c43115a33bc05b803f08aa2ea433b8d069f833ce424c8bda9f7f07741474fbd8ae22c527dbcfb716493eee2ec8f9a9f6f0c0c7db8ae09f7330c42c14fb79532297c4f28d0d1a16342459d873916d607bc5a4869b1b2730f46c94fb58ce612aa7d9c4550b093ec62b88b129f5f0b2416982489f531eec4c08c2d1f513eb621889729f57214c5b18d511eea115c2c34fa990a6215c5b18d511eea112c4178fa7816234b2225c44b0b013e9664388c29f47160422286d09f43115435f4f9f8b823cb27cec0b7064622bc6218d429f371c143e44d0b8c3e342a7ccca731ece2c327cbc5d91e593e563d387a505de3bf27c9c6a712e93e4614187329f1f18047c6c0b90b053e2e18183a501720c8a7c4c191084d3e1e007800b00713d5e36786c903b23d5a7c2c097026d3e0e3b086d09f0300fc2584f7f8e9e154c3d24f7d991e3dee0f786be9ef32c947bbc56b160d3c9e78c861d0c3e3c9a787c1ef1e1d3dd630085fd17213dce1ac8f5586063d52619cc330b0d0e061c083229ee30d5c61ac0b7186a350a7b7c1db0da13db635089729ed717ec6ef4f698bfa153a7b3c5c51e353d9656b86f915b13d8e2db87c89ec3086c10b8b649ebf151c33c4f5d8f6e2c822a7c54f0cf13d6e0f086ca9eb31b3c3648f578576082a7aac3a303d60c8268ac75d1a2a3a243f54f538aaa2bba68ac7690fda0ae415786d10e661cd4231853d1a293d4647c8d509e9f155479f4f4d99b625fa7a5c585064a3d2622281e10d9d3d1e3ae87eb0fda1b2428a81710c613d16117801503b22f6a7a1c6a11e8311f466b4f3f8df21c145764f3d86de1f4a79dc54109393ce637c86ee9e6f0bbc3d64f3586b21ee2799c34906453cc62e88f1a9e5f279452f8b491e522b82796c6ff0f913cae04480850cf93ca678c862d0c563c9e5b58c490fd93c9634c869b15861e1c5624e79948639e2791c45b0006238278bc4350a42160c2c080b1094e13ec78b4f218d321a6c57f878716013c7e34c869b163a1e1c58f4f1d860625ca78dc36f0f993c663f587ef079e2daa78bc45b11b2238c5c586a5090d3c560d38f13906621ea788c0330a4e121c00188ea9e1f0c0c6168c9512e60c9470d869d0d3e02e405883a317163544786c5fd1e17115c2c04f0995060d6454e4f078f723c161a9834f14fd3c0e184833e9e0314d429f84da9dff0a345ca4efd8aa6153442a4efb8b4a038453b4ef9819a0f241994ef781c216a277ac35506a62982779c35d007e093a778c191037d3bbe23586d09ddb0b8c17381de9dd708b437b4ee980fa14ec39b89e1051d3b9e29f84a29dbf3b7c772cb490e862cea771cb4916863b863bc871e9dbf2d2476c8b3a9dbb39c43a186b69db725e44948ed98d361ada76bc555007e12ba702cb3b153238145a14ed58a861e74766c0790cd919a6013802506691996334807b0cc93b2e03b80730cd93b1e0cd80f497972f2c595404d8116013268bc73d0e9a2cd25adc74d1635288e0708a6e943f2af450dc7db074e2a9250bc2fb056e0aac3994a139c1a1f643a68aa8941f1bc437b84bf0e29282e1d3874d13ea281e65587da940701840a149ff807600e437b49fb8d3225ca4fcc73113c21dd24eac1db13a927d60f78bee93e30cd419982b9041927be2e689ed8dfe1f3a4f5c5cd13d31c143e749e18e620ac439b49d5855a082a4d5cb5b08d613c439849a583da2f9a4d1c8191a2d005e4e28016934327044d04995937626524c7c9e1131d26364e6898c92fb27744be497b93ca25ea4bcc9d912f125de4de897692c326cc4b04937935e24da49ac9d5126924a64e88928923726c448d48fd936e23f247dc9c911f501fe4d5807e91d326ac47448d79352235a01ac023006900ae4d1802a91a700644694525804e1492026c0230099012601180488097008c02540438106010a020c083008101160418044808700b40214041805a0102022c02d008901fe4d2807e801f003c03f400d801a01fa005c00b00fd)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc03f4d078d3a1a7c5c148ad88fa00fc05b88ad114e22bc6778cd51886322c2578d350b06341c2a3863b0bf60684880c6930f821a3a503ca07064543fe42d885f1a75363605b8d8d1b6d43f630988faa1f7136481384dca1f324546db50f788aa43d60f78dd4a1e7197c47d50f18cba23ea877c6f10dee43b637f849ca1d70fb440888029bf337e46ef50e99f9a07c40f480b921cf115c2278b82a1cb17fc3ee50e3987a2642870c2dd0851437e0ca83f6a1bb03841a088bb10be169286dc9a121b315ac47d50d7838a06f4341818f1005365e0f88d96a1ab239424350d38ec21d7c03250d1843a1a8c1a190cf81ca20ba866c0cb0665432e1d08336a193169c41686e2a18f32f4257503788fa00fc69d9037095d4316240848316c9430e1e883d300c92fae3f687eb07a20f4c5f54ce58fda1fac365817119c9430645e87b2a17f265c3ed4c31816e30c42c250bd8872128a85dc63d1ded42e64a386de973f2e7c45a50b786da2b8285ac399055e0e7a859c3010d3237ac10e893917da2de436f8343067e061476742cb8f4a30543dc41d18596074413b45e587320e7417085e4a163081c36550af991e259a61fc69b187e38da856c6b921571ec419050a9832206f2853c4f708b1429661f86b6a147081c3b0875f06620cd40b68064a143291c006800b13192e060f48b80a13f0eb43ac87daa13b1a7c1828972a12300cc5c89090a1370d8466150998f22201a84bc8111ecd42564098c88a127064c07750918a5606245b142d186820b441a1508f81560c1c191508d8e12011c26c4b8d8d422e327ecc00d001e00da4e4c61314862722743c08901063f624e4c9c91d0d422e05b8d3d17832f04191508983960a6413c41cf839e07d2722ce450b49421e05b8100a10b206c79850838ce23fc2840c74d0f493d367a687b8a0ff21bc4ce507d9886216a83dc2bd07a941e61d08e1aa0ef18a43f750758d5220ba71bc1ef1c6d30de22a8c369f37174c7cd506d9e3218a48365073816e341a81ec089207931be3b38c6ea0e311542e5505fa0be2c7c4ec8d0ca0df05e40d4505fa0be1d7401380290da141ae835808d012236f434b506d9e3222cc1e68e86a0d702340488694a0d315c44e45067806600bc2d350659086010a831c6130c8a1a42830c4570e9e3dea82fcc01079e268a82ec3591895416e78487b8a0b3414482b8d510c061d4c3ec50578c0a41561d587dca05315546ef854f0cfa1814814505385e21eba828c3a9209f1d543ed504d8e721b24817c4450b0137e66fc87d8a00f0b24169824c9fb70a9c3ed4fd187521f6a21ac43515653f3e10e8f02842f1a9410b86de9f6b1bec6564435953210d41a58a991f6a282c59d4fb59f6a22c44ce8e0d166217fc7bc4fb595323ed45a68b31202a2c1c2ff8e0d132e0e9c54c8bef03c237cc181832301623e2c52e8a2113c616044ba844508621b3c7eb87051f9d3ede7f38e0c9f6b2cc41ac8c851ef110d67db8b4f086a3c3e40b8ae0981740dc25544359532297451089e316622d341ac9015160e3cd44c084351e1e2cea4acc67902fa19fa21acb4f202a302c5988a99169a3cd44c4893312fe261c6778e43130232546168b07200e3f441818fb7104610d42fd87e51f9a297451089e3205e1ab452e89e3169230f42c08431088a1b444ea87330eee1224425884f11ba256422d875b104d12262a985030f4910d65a78a99200e3f441ac8a5d1442278c1818489086a2d247da80b11fb640be61e85810d521a9c3508445105e2d0c364884b0df63f3a7dacda9064510d61ac8a5f14ba28844f189e5060640441d08c4906420c8c27a81e101623f5c3688c3d086a111423385811f6a2bd2244ca9914ba28844f183030e721d745a48489016e02c47ed8c3d0d521a9c415882f10f2212c2a9867f02fa069a7edcfdb0d5230f2244cb490d5a297451089e3064a16142c185fd0ce63dd442587a50f5e239461e88dd0a5e1df43bc82430d4e116c5b184af0c7e1222605cfb71816408e2b88b249fb717f44258c3d19a31a9c4174c0b90462cc454c8b4d160e3cd44bf8981185a32544c38e431312322c4998c0b14fa1ab466a90071fa20d6452f8a5d1442278c4f28303162e169406b9009204617ec2fe887910963f6c5a4875d20220e846248417064233440f08af508ce1b427edc8dd19aa16941818c3d0d4e1aa441780b101c61614817845a98171ab48038fd114ba278c18180b7208a0e842c28d310bf617f4808884b169223743f98c3d0e721a9c22d85551a0e1e940d1877b0efa302a23cc4790b4107560ea8fdaa09717644f4504998ca22d2823c6cb0da21c142364cab99563832822c3571a55410e6558322a0830bc43aa87a6a07f1d4c3d2503d810e1eb281dce0d1bf219e277ec0891df940e6054834b064540de66a88eca06b0dbc4f6503388ee16824f6c5d913d940c621a8486a05f155433e8157034d40b62aa87aca057205c569502983462152813c5330ac536161d08d850f4d32162ff8c84a04b1b444ea8734a0473dd48044cd1894a155402685db19a219f2810c1790681402633d867902f240220abc5551bbe055c33e501f8aa21cfc3d2501d84de0e12675c21319d512b601f84aca037069c426887aa033069c33e84fd0cf5405e0b0809f019d2dee10e87b916f63c0a80ac56b16490e9618183a4a027) (ReplayFast.packedGroup 6 0x43a42c14b7196e23b0a7a1c7791e8545b62e78126a2d702545c551698a1213c215ac2b505f9459e0b18142a1fb43f4406897aa2cb05bc31885990b2a13528b1c2ad051d45661aa87b8a1fb00141e5807521fa45641af82fb056e1fb28acc00521fa0f2c03a88e9112e1fb48a882b70a320bec032876f02de081c19c50fd87961fbc00283cb21fa23a48ac88b30fda31bc28c91618ede457e15d8330a1fb00141e588e922b222cc4bc90fd06920d8c4be87ed18de24a44bd83ed11fa0c248aec69b16b9456e1e5816b0fdd43f61e58423084e0d8487e91599a1623ea87ec005079601cc87e81bea2af05ac0df515582ca0512627c34f0602313a8a8c00511d22dac1e991510fde25ec4068994a2a30014474876522a1454e199833706ce08328a8cb9911f541b6002906ca29f202c3f54b8188ae113c5c0514d97fa12042718436a293169c29585a4934b2f9c4d291489f5f086c7d786de81bf037c2d2817d01fd353e2d28d4f01fd41b640c906ca29707b48a4c1e51705451e0f483050649450e07080fea27b174c7964c37816e30da655ccab17dd44763c5911c98771e1c4004c3788aa30ec61b513b8ba61f22893c2e71001440e40e842498ff31fc1914c3783de30dc3d88be8a1e7172440787cca1e320443e550dd902e1f2a86dc6a30d4a20ba86cc5430e6142e63c6865d100d41a62f984f0a09f0c1c4b94fe183661a3a0e9c1d303920c827eac30d12e5353e0d08d4e93770f0419b4005800a26ea7e9c3f3072d3af644181f49b7f0ba41ff4c8585160fcc1cf49e581ce0d024eec1eb1fa9247e419891f0c19276631d87fe938b1c043e749c18c7a3f82457c2e3073d12a605b8c310646229c4578cd5191612a24dec7cd0f921c1c1b94677816e19da4dbc21d217126c610e847d1d7926be2ff85808cd308bc37b457b8a721bda0bfc7571ef614043ec407f875a413a02dc0dd068100a63dd80279b7e169a011cba10fb100661d98833119500265b18fc312e5001e30387d8800b27940048007000a00644db8022804b10bc2704023800a001c00488fb003200140038009004e263c014805b12fa19a403f8813137a25843dc817f11fa25fc66a863b004a008c32c85f5138a3b1c1cc8db7083a105c893407f8052200202dc8111001009e014880d10020064002802913823b1c03f866913ba001c004914912c20d344d7805b101a451c4d88c6d0692008c01383ef046a103c131407f805200644e089c5000a3b1c406863b0012001c8a48961060220041f083ef07e201fc32e857b13b2437449b49d9804a008c4ec87ef0b1204ac205812693b300940118405080604924e6c4050fdd27064069102936f0fbc1f890f100fd006601480189367102c348405986de2f9200cc7ff000e0014004805912c220444be86690f7226044bf8c65192a21f45bc8019100d26a607385a482ff27340048007000a321486d40198012001c002880d131e204c4e683011352008c00c802707c20fb42068411067e0d044db8213074e383482b8263070e180c48d817f1fa501660128027066a0cdc4de8403100900a601480590012001c00283f121e626f44d943b19066232c1d849bd804a009c19a805d882e0cda02cc009000e001402c9069002d016601489d9000e002400289bd12fa16741a787bd1302319486c89c1139a0fc402c8009000e0174002857b0cbe200c406898f0c7217fc6428e2111fa25e409f85f90e5e0e7a86cc009000e001486c51398dba1b943518bbe93b300a44e8c3f11026195440149bd87e200240038005102243ca02dc02500460dbc092402980b60b8c3c787930052016c171879305ce1e3c4ec89bd0eee27440048005000e24d489d914313b931d610e835318ea1ee202dc05b000e01fc3c8878d052244f4014c009000e001449a89d9005226f489c5149804a009c1e583368cd30d241a78668a28f0d241a586698cd226ca8a2cbbb1e0544e63508009000e00148a089dd18d644e28a0cc3d16dd26f60048007000a0c248a083ed11f900a64ec86a10012001c002805b005201740138813101a1fe44e6898f0ee245043698ddd12ea26c44b487091cfe26f289ec07f0f1a27640038791046a002400289350a861ddc4e8913d13ba204440183ed136e0c248a1c73b0d42008c0138ddd12ea25cc85289b112d2251c1b686dd04d21c2c13189bd05da129c3d4513d80fe1e344ec8009000e00144e88791126a016c14882350eee44f48a151418012001c0029140a2870024003800522764506184830111fa26cc89fc3b5072d44f603f878d0f22002400389d113b208d400289350eee0fb44db830922771cec3508023004e25d461e8ddd12d225fc4d887a70f720bb41a48262a273246c6eec7790d42377289bc2dd05f5422e1ad908aa26b203468951338d9a1eb2898c8191b3144be40587fe89fb13ec27e8580a25b054c2c1512b82ba05642c15129889e2d92893c125135d449684885a6a24720643f75121874e260a88fcd230fb544761458732a1e743cc40146af98ca1abc3ec511b842a3c0a88cc6b30b09445e2bf83248d5f30b44b986af0b01445619286b50b0d444e0f78d9aa22306740cb839aa21f16f4886c81b192d43f687e87eea2171a7434f8b8a8cef07bc33b8324a21309a413682d905f930de0f78c36a20f1714882c3710f99440e40086630cc2)) (q (ReplayFast.packedGroup 6 0x294c2aa873b0f4a25a434d806f00da01c46a28d5317d537a60f78a5f13ea386c52d83a1101a1fba6adca5f0122022c37b878714a6171c6f485ca9117297c10992311ab6222c45d88bd10be262c3dd8a570dfe48d437a4d5b94be48c410980e1147e12546f286f50dee295c38187770f0e1efc5148a53130e1cec6d68e431ab5222e52f923104260244045888b0f6236ac52b87bf130225fc6478cd5246a1bdc3c38a530b8e37a48c5523588ee12542d38a3e9b57297c048808b1bca1bfc51f86f10dea1e1c23b8a530b4e1cec48a8c8f1b561adc919c44509b948c61a88355146628a48c88a569117297c10986d505a20d0472983e1147648cc52b92310f7e26044c3897f185a390c66a888b147e125437a86f70e061ddc3c38a2914a608e439d87a6911707240828a4713ce02044d385a5229218fc42b844b111607b4112523394be379437f8a3f0de21bd43c3847714a6169c34d8973122948c652f87bf12fe33546d68a530f0e201c37b863b08ee125477b8a3e9b5b1a6c6d6522f81c2361a916c5ff241548ae69187dca45307846cf522786c24332237c46f0b3525b6180896c88df15b423752259ece03ba911c4db087211ca910c6990dbd487e3a1869b1aee1ae41d081e1066148760ec820ca437041421a52198ea2354290bc5790aee23a2906c08f011609b40ec826a841f09b413581d9041d475621f849e9aaf355c0ef490f80e2015c2b5856f0ada13c45eb88e8820b01bc03680711cf2243c0828a5ea2b318243ee506b8c0e11442c04e19811a022c0298d73825e04b404e80d4820b38646b9810514b60234045906b1b16175c2ea8a57146e45646938e3d0f6e294c2228455130225fc5258c2d18ca33542c180a923aa293c23e85a701ae049472f91dd8d921b4412e8712a3ab01bc03680710f0e47728b8c7390e6145660828a5b012202342fd91d50d2535ce5128d7322e2456452b517194be4834037806d00e245c26e1c6f90f9535ce9068091011a370c31d86930f46041452d920d130231946e1863b0122023434985fb1b1630b4512858112fe335407085a7085a160c05a906b0b3a15f404089a70bc212943ee87d90a060aa40288d7311c20c2c357845a9b8725fc66a8dc31b1548561ff81dd073d484e41a892b0c8148463aa87db05421e9a7e3c52f1f8d483e1008336a41b386452f520b8e9a3492904cc65238e1602676c44519d9481e22a8d411f661f6c3ec86bf0d3a1a7c30382a51ae548162ba920381a20cda88cc5230a5e1e926aad1191bc104166aa8a5e808b01140825201927e30ea6b8c357186135566aa806f00da01c46b851ff80de01b40388e78a3fb110c278857911d147ee41491f6a3f3202c3f74bc38f6e2f0c35d51f78e7236743f551f5a2f620028b9d1730ffd47ce0a0839c84f71d0c35c41d793ce02044d3884b1aa220bc44c830504f6075a8f8c7b714ad2d863db85ff16c14756037806d00e217fc8ea8a469a531d3469451ef8bfe47b639e8da2a3d72fd45194dab94a607346d551e99c061f8a8f3c5ff1c41479673f85ff12ce319471050af8aaa11543d290af0d6d478e2ff91e188aa34a26a3c08f011a351a8efcc8f122947768ea87fe9ae335c473c51718f4645c28edc973116a2eaa8ecc42907da0f728ebceb3045d47563248e78a3a7029407a51d18bfe47228e7c08d011601b48e2500d860a40328e6c56d0939472e24e86eea393394c51d51c7888a33b43ec4beb97d628ea8e2c12d025e027407a51c399aa34d28e0c43d08e546fe1148266a37b1aec3d88324a377136c85e84dc9d23023c0468e90a3731bf43ba51b787820e5a8dac73b0e3d46ce1468734a35b0cd4198816d235946c619883bd877a0efc03251af866a0cc436586cf02da145c8d6c2bd00c9258e41a8962a3571f643ee8753075635428d4c36706d201228d3c5dd0092135a8d2c2e9080201ec3cd51a38a3205c403251a182be05128cfcb6b07a61fba8cec22b0de1466e24786f4a333198c8cbc3f11005465640691938f260fbc4005191902231b28c7c021003e1afa8c6cfd5061620ba8c5c7b91786172a8c4c0c5019a05128c3ca25001a003c0058936814302840695185953e2a8c23e8cd70ef22ab28c1d181067e0d0410e80e114e946065878fcf157541a62658d0e907b084c3838a4b0e02293c3858a370f8e20f402a80570e0e1dbc3ba870100de01c45bb8235002a07748348736907b1ce434c8777107945fe19a80a11bb120f636f89471292323c4b486b708aa28ec879883ca2fb023c04582670f8e098a8bdc3a107c2023c04583bb080628bc1808e1b067e07840f791798426098c5144d71901635c28bbc42d0b412fae2b58e78800b00145f550c3800a430a7ecc0051fb131be0028c6ea1a7001486948b3800a22ca794c0051e51428e00290a299cb00146724fc5800a3f12793c0051e4d34260028d089f0f00147c34f19800a3c6268ac0051a293bfe0028efe80eb001403a4ecb800a3b2a039c00500e500de002803680ef001403b4039800a00e201dc005007527fe00289fe9d1300147444b95800a2e526ecc0051bb11dce00287729a1b001468649a3800a268a624c00518912e660028b9880cb00140324b6b800a2daa5cbc005172d45d634c8c3ca2e7196473c51719cf235c6048808d1ae145be0b88165073542ce1a590b2a1d3) (ReplayFast.packedGroup 6 0x1ce42e3404581f6293c0828a470f6e261c5dc92211c861a646a087a50f4e153416280448b8f1edc4c08c95185a1ab44148da9016e358435a83268897075c3bb8a5f0d5a20a418991f701f6293c0828a470f6e261c5dc86990dba11dc9108a3b1c861ed407b809101162f9c6a086b70f4a1e9c7e88a37088a113c2a6829f047207cc26a887f0bbe238c2ce848483af28ec08280fb149e1ed434c80f70122022c02981d7089628ac2e386bd17ce1adc0f0844509aa177c6bd92048d7b297c35691fa8b8f041452380fb149e1edc4c38cef0f6a1ab44148699011e022c0378055146e1c346a98d4117d2155422a8a530e7207847c087330fe628a41e08fbf04cd112e51d87b7130230b405b844b1f6628da225c10501f6293c0eb87b514be1a6407b8091011601bc036807108961adc2228a3309aa20348b985de88971edc4bf8b791302325452f86ad10521ce4519880d23ea1fc20ebca3b01f6293c3db898717721a6423b86dd0ef2294c0eb85c70d79011607d8a4f020a291c3db8981192a02dc8a38989191630b44f38081134e37ac5f381f11752112c42281a300891af6527869900e228dc8ea91711a81171e52f806f00da01c402b848d0ae215d42d784f111d21ffc4038bd71125075e03881cd8882128a07dc0f7039a28dc72981d7145603ec52b86bd0e0628a41ae87bb130225fc6478c9516f2335441b8d8714b6171c24a8a3f01c248d22e3c6f7110e295c048808b0dee13546ad85c69b0f041452380fb14ae073451b86bd0e0628a41ae87bb130231947298a3b0bfe359e3a687d89ab701bc8e68379045e347600881d91bb1305e2ba857311d1221e356806f00ae221a41bc6e90dce356a35ec0fb14ae394c0e68a3714be03dc356809101160d5460b878714a61eec4c08c8f0b8e48cc2e540fb839a28dc7298a5f01f61e1c529869b1bca28fc35686bd106e1bb40708daa906f1bfc048808b00de015c41b86f4910f11cc00a822e8d7b073451b86ff1ca61ab4048808b00ae1af48e084d6906f08bc26b801508e503ee72981cd146e1bfc0eb8a2b01f6297c35680910116015c377848f08e6137435e92310dfe1bbc3788de5147e03dc037822f01c200440ec92351bb224743e288bd10020f841a246bd94be221c7298a3b039a28dc6f28a3f03ae28ac37f8105148e0d9c3e580e1101248d452d89150bfe20da0ebc1cd146e03ec52f86bd0f0e075c52b8de50dfe28fc377923101c20c041a18dcd2469075e52f86bd0f0e1c5c7298a3b016e041452381cd146e03ec07b86ad0f6a0d6c60b8703145207bc3dd8981130e262c6478c2d192a225483091bd064e3784124844f05421ec4181830705de160c30081d6982f0414048808b00ae1bbc64f848f0bbe11cc26e46bd9ca628ec05b81cd146e02440458a530d361af452b835b182e28a438187bb0e76260464786b70b8e48ca35ec6ad0122022c02b86ff0d7a488c26e4c1786ae305c71b495f86020d0a449c80d07ed07360e68a3291231154445c5ff1a51221e52f87390e9a1cec52d8a530f0e359a0e6c88714ae03ec52f92311b0e28a401f889107da0734517874d1116296a448cd871452297c408808f011a01bc0368071187610a45298363200607bc4488e36839b221c52b8d871452297c918881101f61ab468e808f011a0f841f68a2f1116296c4af8de914560d8c64b842b07421f6c4cb8d45112623c46ca81cc9b0f464452f41cd945e222c356805500ae1dd452f888714ae48c44088105148e155407d8d1d00de00fc6f4824b095e28ac23b8c970dee07347df873292bf229c5bc8f029117297c4438a57246203ec3568d1d00de01b40388bf52322400c514803f03de31cc6f44887820a291c2aa80fb14be221c5198dd1101a1efc4c0898712fe32547218b7911161e943bb880107c20fb47818a2e911701c4037806d14be1ab468e880d112e400c6e887390e761fd4529917b1875221e52d874d14be48c43dd8981191e30b46329207239103ee1098a5f246e1bc49188105148e222c51b86d50d5a15546fa89691d1a295c38a87bb046e260464780fb14a61cec6d682cb0f5e3f4414f82d3044a221c44f82f281f7222c51b8105148e15541098a5f246e1bdc23b92311d1a295c3dd898719de12ac22a8a3b00e203ec39c8731087e15a424e40fb94be1c5c4458a37020a291c2aa8213246e1bdc23b92311d1a295c3dd898719de12ac22a8a3b12fe335436a82cb05a603ec0d1895f2176361a7e8c69f03921ae24afc9e70102258a07dc6d5020a291c4458a370aaa37d449889691d1a295c1098a5f246e1bdc23b92310f76261c67784af0e2e0b2c16980fb0956114c51989891916265c04089a70cfa19fc07f863b2232056c3ff88070f0a20341f6895f14b628bc7e88b9081f7041452389e70102037407d867d2232258e4b18784a39b297c3568d1d00de01b4038880d1876225c3f7917b20053a366fa8969020a291c4458a370aaa084c91b86f708ee1bc43808a29007e12bc4778c8f1d1a473452f87390e9a359c52d51cd84261bc43808a29020a291c51b85550dee01c43d782391f4228ec2b491cc9d1b04145238555007e12bc4778c8f14a61a6c39d8e8d0f5d37d60828a47111628dc2aa821314be48dc37b84770de248c44788c87095e1eec01f8df514ad48de52f888b146e041452387770f0e))) (q (q (ReplayFast.packedGroup 6 0x269c4068245145e0c0c4b9843108de0e841d18c010856109c529836b07c21aa45148f03068220ac10c80e71fe64022237c431060611140228a4b13ce02044d3832103c21b3c368875d14a61a8452786fd0df628a451b84511fad091640683bb1a8d08ee6f48245047628da122ca3308de0d8c0228a4b0e0a091211dc105148e394c51d8a330bfe155411d893112d2377c3d2863b14be1ddc6d8423b820a291c2aa846f1ad228a411d8a3f14660d8c7298a3b0bfe279c04089a71be6245c2c1906b01520ccc1d087e31332266c72189330fbe1e946ef867f05e20b247e3863f02a6215211dce5314760414523823b14ae11bc51983630bfe20dc4cb8df3008a292c60b8583040235f2237cb5914663844038806f00da400c3ea834b145211bc52f4e1180e201bc0369003069e295a5accb591ca628ec0828a471b5717fc6994b5996b2295c038806f00da400c7298a3b020a291c2ff8d43144a47fc2bc8daa9beb41ac2238fd69bd3295c11dce53047628ea6f2c3a7140d370605b834d064536c640887fe9b5728cc1b7891380a60354046808b00da244a6cec34d1bc111be6b4881106da11ba489ce19122604926cac26b241a08d26b4c04514961c1c047808b1ad1361e0658d7b86ca0cd26b6c04514961bf4047808b03f646fa6b4c2071ad1357e1d387da9ab70d3c8014d53840e31fe1af833097d70a94150824896b31ee44c08c65106d211e0ec822e81f72044798404594be03ec42380448d7b1a648f1404581f601145128beb0d7a296c07d8c7f16b201145128dc11c3131fe07d8045144a041452385d10bb228ec51b8ba98bfe372a5acc6bd14b62d6407d8045144a04145238e1119be338451d85d90bfe28dc6908455149e22942c0870111de259c4868a29175a1f7c2aa8fa1048612c235ec0fb008a289435e8ba91b622fae7988a32975303ec0228a251b8203ec0228a25011a022c03687cd024a17148e94b5981f61e8c39c8ba90e9a2d625d4c0fb14be20243a68a5a9227171407a482983b6083207dca5f01f6367452b8a5b10520d242f18e06905303ec082882514b61d3452f808f011a20a41f684210742244c8f8482980e201bc03688292006296c3a68a57145e0e9c3ed89d9932e321c6a6482981f604144128a5b0e9a295c0228a2506c21edc4c08c651051112e1f68e9081f7295c0228a25011e023407d8a5b0e9a112c51983610856224e1d0911e905301145128105148e1f6c3ec83a10bfe433451d444b9466297c038806f00da400c1a78a5b008a2894237836b1452112c625446f811e023402a805323b210aa225cc9518ca1d3452f89f508de1f6a07dca5701f628dc038806f00da1af4801889314521ab441487eb0fde1ce41d0844a912701145128d6d112522966168580912701c4037806d0d7a400c1a786ad1052224c054807100de01b480183010f72260464a8c7e912701c4037806d008a2894046808b04c204bc2e18e790af203d235eca5f0d5a20a435e4887a42e39e241ec3650b9e032c4b540fb94ae297c35688290fd61fbc39c83a101f628a441e844b869e07bc3df8981191e325485640fb8d5a20a452b87ef00aa015c3f5876f0e720414523855500de01b4029807101f628ec4439003069e1efc4c0898712fe32547218b790f4a1ddc225890f07a9221e07d8a3b14be1ab441487eb0e720114512808d01160d94065812f024a16e406b8a3f1abe07843db8d9f130225fc34c8c8f19aa16945278d9513b103ee67d8a5f0d5a20a43f5873901f628ac02a80570ede1fbc037806d1a821a649008a4e81f711540828a470aaa0d3c3df8981130e323c6168cef0962115402289e7134e35047bd8fb30d3e1a7402080b11d25011607d8a5b0e9a01145d68999106f178c3ec47f18e9a42ca07dc045175a261c3db8a571466297c44386ad10521fac3f787f107421ce40228943116203ec527806f00da01c41e583bb200628bc1808e1b1cd60784514836d106d221e0228bad130e297c3db884714ad21fe1f68800907b1af4515423b820a2d845234045946608ec0228a5b14be204452b920b008a296c2f1c10523a2291a11dc04514b60414523806f00da01c411d8a57241617fc5f5446f945e0e846a3423b81f6293c34c804514b61d3435b8c7d03c2041407b806f00da01c43d1823b200637ac514846f107a1f2c3e6870b0bc6394c2ee423b81f6293c34c804514b61d3435b8c7d14660784047808d01160d8c6888c97085210ac51785e307c20c241d08a3f0fb603844cb8dd706820d1c11d9178808b297c3568829008a295c40487eb0d7a1ce407d8a4f0d3203dc52f806f00da01c48018deb17ce1adc51481e1106e20f4237c6ad011e022c029805704ce45f43858a3708aa28ec237856f019d20f622280fb149e1a64048808b00de01c4109823504ae00543e485e3147e128c07084d7219211f451b4837811e022c3e587cd107a098a3f8ca3300de01b403883cb069a400a022ca5f008a3744519404594be1ab441480450d7b28cc2e3c80d112d0116038806f00da400c02287770f6e25fc5bc8981192a28cc225ca5f0d5a20a440691f50fdd0116022857d020a291c07d8a4f0f6e261c5dc8e430d32488436e8f7f0d7a37ac5f386b70f4a1e9c0f8842d0aaa0b1422c81d791c22294179404580de01b40388a3b03ae1ddc2259003008a) (ReplayFast.packedGroup 6 0xf9a048c07100de01b402b90030bc63832029ca3314be0114525823f146e01c4037806d00ae400c1ac86fb149e1ee44bf8b79130232544f3808f011a022c040805500a6269c10e830106860cfc06b83e1030a108421483a1101a0c8c1908a5b07ba02a404a81eb03c608ec1bd81250ea63b3c5128c750eda1a8c5c140578122295c02b844b00ae0d2411f8a37008a292c047808b040e1c24136444b86a628a2048c045149608fc0488a3680af0114525823f146e015c048c70514662fd452d823b0e72221c36540579b12015c0228a4b047e28dc37d8a4f00de015451f80910eee1de45298a430e66112c23486d10402243c147444b947e02443bb8a3300ae295c0828a47008a292c11f8a370f7e26044bf8a5f0df6293c3bc8a5314861ccc3c0877f19aa2de43848a2913ce02044d3821d08960d845128db701c218fc2d3834310ae120436b918c88970114525823f146e01bc02a844b051e08045ac86d10996473a048ca3300ae295c0228a4b047e28dc3df8987177225fc52f8b790df6293c3848a2913ce02044d38217043a31d437287b121a2120c1a1833f030a038442b8a2507c60d842258a2e80af297c52b8d8914660114525823f146e0414048808f011a022c02a80571ada13743648a430ee2171c1e58d65101a177c1b0842a9adb28cc60b85c714b631345b74c17808a292c11f8a3708d21114082805300ae305c31c4d4786123db25b7c23b0e7208fc51b804514961b245b7846914752dbe0228a4b020a291c11d85ff20992d6600882011bb126ae05485868b2f2d643f9423f9466297c11f843d047e015c252846d1356204473689ab00e201bc036823f00ae1294236859720060c040228a4b102231ac51480fb144a0d440828a47088a1be45278555043a3e044768b79245e0d0a2cbc811008a292c1b18c970f96165c3628334935708fc222804514960414523807114ae297c5b78a5b04761ce46a385550e7a294c3db898719de12ac2b48a3f08fa293c3c3856b1355351e11f84a500ae10f42364b6f94be295c0228a4b020a291c11f84451ba2305c60686c116de1ddc2aa87bf130e33bc25584771486294c3bc86ef149d305e2fd8d650f76339c51d4b6f820a291c39c8555059523a605583248b5b0784627423f91d228fc5b78a4f008a292c11f86c90b5a295c0828a470aaa1ce436787b7130e390c3d287770de2076460b4b6f808a292c11f86c90b5a295c0828a470aaa290c52987390ef228ae74a87a48b5b0114525823f0d92015402b8a430ee223a451f806f00e216b43cc8a5f10122ddc2d587c88b5b23a451f823f145616b46b68c168b5b015402b804514961b2452187710d9e01bc0388f5903b21bd4378879b101216b43e44a2b80aa015c0228a4b047e28ac36448e9847e12940228a4b020a015402b859d16de293c3648a430ee236c46a38a5f101223a43e48cdf0bb9351e252823f0b3a2dbc527804514961b3c6d88dbd00aa015c3648a430ee201c47ac8d47008a292c03780710dea3ce4129879b10123aa26dec071002a076424e86f49b6304145238045149608fc364855516de293c2528db091d3011452586cf00e215bc2b6849d11d2076437a4db194ae1ce42ce80710f6e261c72187a50eee1bbc6a3c44109392dbe11f80451496041452386c90e72290c52988378aaa1de47518ec2847f0114525883714ae08fc5b788870da12dbe02a80571457290c8f58770847f20dc52b8d89147e011452586f9149e297c23e806f00aa01c402b823f0da2290c52987710f321de43508b770c76335a11fc04514961c1c51486f9149e11f436189d5047e2fb47618a530e661ddc72b423f820a291c0228a4b0df2293c23e8707145201c4037806d0d860154105801113aa1554046808b00a623b4257803f144a08fc4a6885f0b4e035c73c856b01aa04943e38126847f0414523847d0aaa23b425789651d86294c3998777047e1eb241bcd89008a292c41b86fd14561b0c5b78a5314be01c402b87870e661cc40ed91fc8887110c2784b6f83c228a40828a470aaa1294037806d00aa01c45b7900304160d6479a801503b226044c3849d192a390c52f86f70eee1e94519873d14b609144068a2f20f21fb25b7c0451496221e037806d00e208044434a2b9b1220dc0228a4b0dfa28a451f805500ae1b4439c8a4314a61dc45b78a2b1d2a041452385550f4a1ddc5198a5f0b8e20346de87fe96df0414523855513ce02041ac8f35059625fc4c487770efa1dec5bc893314be28cc122880d145e20043ff830307c218ec0ab867d1cc60d040bc901a906f362451f80451496293c41b8b6f17da3b0c52986d11487011452587390eba351a41bc7b5094a1c4c0228a4b040e382c0828a471b1228fc527847d0aaa011452587b5094a1c4c10387b7130e33bc2578b7114a6097436181e114be01c4037806d20061edc4c48933130232543da808f011a313c18083a1064a20dc52d8bef145e28cc1f68420906f01145258105148e40442fd8a430c3219fc41b80fd144935f68e1897e819f00440674c73807e31cc6f04d698f02403a6a3c23b14b52d661d08c4e88df297c11d8a5b00e201bc0369003126211bc5194837808a292c08286c90da21c2412e85db1c3111be0828a47130230b42c180b90b02350c5128fcd12fe2de464a80451496279c047808d0102)) (q (ReplayFast.packedGroup 6 0x22c491086e3067e0d0c7d7824906420c9429681850542056442988c89fa30b9c1174625808a188431280649f831ae458d4fbf808a002c00791509f0f1cd439882e3051d3d86022800d0016003c47e4f5585c20a3a788c0450c3a187c86188b29dd301148cf87ea9dbb011440b8f269d4711f4761882d0b513a5629c843f09e1214638086f082672e4441580af026621425fdc70317f53a4e0fd8eec9d231e4c4034d37832634da746c73d155939b637d86f09cc704f41ce4221843a08840f94e5383761a52728c1d111323542724c0470bbd38661f883ef200538561848e489c230dc44b54e0f8ac21a326f4c6991bd1382e1148268918317fc730899912ae2f545e88e43132e35143a1869b1a521d143d287a7089e153416188c09bd30dbc1b68a6314fe08746db882d0dbd374607090c89b7b13bc24e4db188aa334e23e8cd29b2f0c246c44d9586122a6a6c6cad915aa2b5c56786991b1717fc3a68d89a1c61f626b6cac115022b0c51689f30fe135960cc83f69ab7017c31c4d4f8e9a2b0269bc0a30285340622a8d36993b01140058fd898671a6435b44bd9ffe2c6225cc4b9097a146a60bc1e104260bb413248878c7e221a605c5310a0e158a603cfcb1bdd2fd63308b9f8f1a1ffa5c0c78f10012dbe23e84550aaa302c69a4a5f85d21e6252dc30101c202dc1a68bab116a22ec6168c8b10be160c2fd8d4e94af2e7c5d54a53808a0034007800b131d293e2518a4b89b2136c2878472948f479459a4a438e721cc468b4a3f85b609aa51dc80f0ffd28de0f78c349467011c1364a2f85ce01b6022806c94533ffc3ec467786ae19da3d1c3010f4511be37c846e944b1c5c76e47978e8e365a3cac04502c20192319c79500fa1e5a317c62f00c218ca4f3cf2b2011269e3d8918c92271a648f0490f803e452a475c01f1701233601990c4910f00c47b0486186b2444a3d1c34d1b191b4e042901a88df404c7e0442f8d3646d214ec4331e2109162a18ee8847f1e1c37b423b885e429a0eac29d03a9078e16f8fbe820b076c8b140ff8146424a047c045001a002c0078934811b0114006800b001e2652040cd0100e30114005800f001a27fa037c045193901b60068f8680af17fc6a5405581fe014e4308910808b01c4037806d00ae400c02a8045069a2892022c05506920114525823f146e014c8258a5680ab01c4037806d00ae400c0228a4b047e28dc0298a57180e28ec3828a33020a291c02a836f144a0c0405b808114b608ec2ff87390d961b240f0844518663782040c07100de01b402b900300a6295c519805506020dbc5128081008a292c11f8a37180e28ec38287a3102e022c517808d0742100c12288030f9218ec2e08d8d147d02360298a571466205c3d187ee81170eec3f7405581020114525823f146e014c52b87051466015486e8a5a80ab01c4037806d00ae400c1808045149608fc51b8c0714761c1402a823b16de1ce448886cb116207841058de10022244c5124081808a292c11f8a3700a6295c6038a3b14660db40478705011609b40f0807100de01b402b9003020a291c0f1830118da205c8258a5b144a17fc61a4053a39201c4037806d00ae400c1a78a33008a292c11f8a3700a628a4384808114b601c4037806d00ae400c047808b011a17ec3dd8981185a325423781e104da1b3c1b584451ac22892237c07100de01b402b900306020c841d087ef101a297a046c045149608fc51b870900e201bc03680572006023c04587bb130225fc6168b79011a078413686cf06d611147288a24811b3254038806f00da015c8018301047e28dc047808d08de0c941908a2501520e841b582611c2a1082040c105148e0114525823f146e1c24038806f00da015c801808f011a022c11d85ff0e721edc4c0897f185a32545bc808106021b4c512836b04da09ac0f08213064a02a470782608da701c4037806d00ae400c0228a4b016e37842c381e10bc7111436941e3808a292c11f8a370e12023c045806f1b290206038806f00da015c6ad405380a602040f18a5a88df30b4038806f00da015c6a1900283c70414523823b0e72078c51d85ff008a292c364844519ce01c4037806d00ae3cd480141e3847e28dc0228cad14950206029807100de01b402b900306b208dc519823f146e011452581e3145e0914406808108d2359436787ef03c21efc1d08981192a386a040c07100de01b402b900306b208dc12285e31486294c39c880d008a292c51d87bf1302325423787ef0742386c0f086cf088a01c4037806d00ae400c64a8303064602c47c58c2d020a291c4f38081134e16042fe89730d4e3f5a237cc8700ae17ec2378d8a8bc7011452586c9182e3032122c0572435078e519824514bd02463508c7480a7297c0298045149608fc51b807100de01b402b900306b21bec5278105148e1ee44bf8cd516f2260464a82370f6a28cc4f3808f011a022c04089a706ee08741808343067e035c1f081850122296c4068245084e28bc1d08f5507c6313c19181e301520254093916d0b8628ec51f80b91f524314225c63d0b4102460228a4b047e28dc038806f00da015c80183590df6293c0828a470f7225fc5bc8301043a0d0c19f8185130e2ee44c08c6513ce02044d3823b0eaa02443a98ecf042e31d437286a310da01444258b9111d64344466848500d2) (ReplayFast.packedGroup 6 0xe3c94f87050d8a1be438382330ad6077c23683950a1217e294fc56b002a1974960838f07da111423983d908e2143c8d992ad09961bfc94f8adf159e4b2695992c7a3da2b6a961cb0b15ee47bc58852c1a55613948df52ab8bf20e443f9438f8ad64aac362865d00fa0e3c65092c10e1208cc0ef83950bf214f43ff52c18d8a0fb400a846d0e2614248d985f90ae20e541c881df04ae0cc496092c3167e2bc45a28b13258b0c0423e8c06a5872b445668ad916e22b6a960caab15462abc5568b71153d4afe180833ea57317fc693438f8d8a19741f6807d0ff220942b892b1099612dc26386fb0e12119c34785450466068427681df071e0a040328167036e0cdc54e92b9167e2d1454a92bd8602377295ccf090f7226246458acf15a2299c05b9142a5631b1400a846d0a12143c2fc8545072a1284957c6eb03bd4aae32e92af07224aac2fc52af8cba0fb403d83e1255e3284387870d099a131c2b584cb0d1a4ac400a8011088a11cc1ec8061236615c40e080d501ea049c95492bb15be345c95c52bb916a26043db8a7912da2c4a95ccc65256f1f6495acacf256717fc56a52a9a5522aba958c1f907b217e41ca833104ae077a957c65d002a1fe495592ad8ad611cc238850f096e1512955c56b07b14aa65568aa916a2462a953c4e5002a4a962b584730e0a46fc40f52a3878a0192950c64b031e1a3a94fc2e924b61a3c346818f0ff2003431984ed23651316262850f08d94a761f6808ca5372edc19f5299877a398a94bc193014603d294ac73b25271a6c85243dd80c2018c1ee5291825e31540265285a50a4882947c3e307ca2d8a946c20706be0ce283bc721128a251a4d1c81920ee268a945c1a30cf6061c081525d801a4972603c6a1180d4a263a68d9ea46301949179230a50f07e4705528598321ef2941c6ef0dee1bf411752818f0e327a93fc6fd24fb07ec5ed527b888a38ea93cc2070dfa2f6a676ce4319de1e9467684aa9257080c19c4643906a24ac321527782a61b4a93ac6fd0de149ce172822ea4e30f6426b526f9302261c6328e4310da01fc7ca526d952e29ec76b8b2ea0ff0e9c6af907f070d49ae60687ef079e31ba934c3a71845499e3819260a4cb194c897526385ee098a930c79122d9497e51786f48feb31243fa525d8016003c4bd525b8a860674174800ca4b30eac5c75257815a243a92ac8831095494e2778f86a4a3003c005800d002d493e1e481bea49b05bc068524b8f1a201a924c06102ce158434752479bb2034402f820c991b0d7401f87bf191a0402922c2b305f5490e1008334a4831e443c98c9ca47f01342ed812aa47b08248c686d0a47712442d9468b809a04ac092868b0bb548e66c88de10f4617fc30085fd03e2006291bc2d905f548d628c8817246a109c0b5806505620e5a91ac519056e01940b28398a4670fc44004027804e1eda918c0c7066548be1e483c700c938ae6eb89750d4638aa911c73713c2078a90dc5770af224d290bccdf19c2176438848a9878622a28fcc62323f148361aa8a66a1531a5c854868ca40f1fb43f5862b218530a671b8c2913e94816157829287130e341c4830f06220eac1d48b82a4031bfc86e51ff83f61b3a8fec8171e5147ee0fc83309e771bc479d86f4a3ef080436851f587061c828f8c04909a947ae144800ca3c71ffc400819d0ca60fbc00651e18d422d728ecc1dd052601f477691d58dee1bc437d849ca3a71e4c4004eefa3a60f441e98eeea3a70cdc8e6859118de1fca8e8c5690ad62c228e7c39d032a05128e6c0cd066d47261dc83b700c9470637d8080a37f1fcc8dec3c5078601928dac7ef0fd60f146374eef80ca31bc77751b197ae1ccc5cb82bd0a1a1dd25e7c69b1aee1d0c5e751af8f22201c29f86f6a133194c84c51ad88fa35fa8d4caab15fe2a4453a883d15d9469e0a28065032a0f0c8d1c281072d011602291a2a33f01148d4518d808a46b28bec045236145ee02291a6a2f301148d75135808a44d2836c04520d900160228004a18701148614fd9808a3f62637c04518dd417e022905ea1a7011486948b3808a22ca794c0451e51428e02290a299cb01146724fc5808a3f12793c0451e4d34260228d089e33011478c4d15808a345277fc0451dfd0036022800c80170114005400f808a003a744c0451d112e560228b948ee701143b94d0d808a34324d1c0451345344e0228d12989301146244b99808a2e625ecc04517b101260228048809701140254bcd808a2f32032c04500c92dae0228b6a972f01145cb517385520ec28aac39d072e06548aa517183e22f9c1548320a2db124c379461b808a01b4005800f001a00ec3794617808a186c30b8064a2c715b42b7914b866a07e401b511382d2433213dc69b04f5431602290c30fda0aec19b4fe9808a003c7f44e75808a197432f8e7492271d0c48950bb808a3a243b850b3808a081c85886cf0a2e46b2856c21d1651429e34886950a221582849cdef17760d0283cc64f19121ffc17483f71aca063c2d984bb0d2941362ba80ee877b01141de501b857a0aec19c500f818e0d8419950098bfe39827ffc0450dfe135c26985d900913fce0228b6b0e653fae02283c507860e440328b9909d217e27d7c045001e3faa464c3f3072e0b8c40348b7833a22da296c34b043a1a640f786bb1272250c5f68b79107e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c340a1806102c6057c23683370996131c37d81270d1e4c1a83ed07d0b01304e5788b2d23ca2cfa256c47d095926b660989aca4db49b457953658e7a2b129b1c73d16914c9e5808af715c62bfc9938a6aa6c3479456a535f8aee15e44c78979134247bc4c6535d957636dc532535b95b62b445668ec315b14d662bb857926af263c4d0898d25c225f29aac07b1c7e4c4a9a9c38f0aee4d462bc933700e60fda9a7c07d07ed280e2b58a02a69b4d14046534b9c7e10ec03b5349869e2aca9a3c4b7267710e424e5311930e4c42955cac51582462c5634edb86ca0cca501c3d92626280c99d8edb25561fac3fd9347102e0ffa9a3ca0307b23b6c22292ab0fd61fec9a046698e0219a276dc38f26760f649898445268a003c0058a5308e225e449487431db624e45d68bed130e1edc7f486ff0e163ebc047933d843a2e32999cb5115b9347e5a49333162e2d0c57a893917da3b0a501c3d926260e3c99d8d1f08020f64989934514064cf42fc4d1f87b24c4c997840107b24d142228a031a3d4d162bb857900ed347e97985f9001e002c0378a530ffa19244d090a112f224a437b85ff1a3e2892501c00f0016280c239534396762c1c5a48af5169e2cc434d8890a6832d3467d933f9676172c5a4533d8ff61faa99dc38f266d4ce60f08262a6472d349918ab2a61b027c98652f786123772971c0ff0f6e260464792f681ff4b8c5a540a3814603fc986812ea66f15dc2bc8074a5ef31942da8d1725ed16d659c85b5168d4cd668b87daa6673b7c5a74475898e143c23a533180c2018c1ed532f896e10e4238532d9a8a1adc56b532b83fa0afa994c6bf15ad0e3e2b5838ea64f0384751532396762d24964c34f23150fe668b932316710e3e1c7801507f24b24362931d264e003409f819d0bf238fc274828d08da1ccc37d879ca64f0b94992c28703bd4c761f983f500194b261fc838f002a11141ec8471096e4c7496453238e762d1a98ec19d001a0fcc1f48ae0a62b48343dc53118f6e2b72964d1b3255617e409f8395001a01bc17483f303be3bac0f0931d25431c2c54c8b4f16862d2476f821d12722fb45c643f9871e4c5426384b7099a132c22292c90d8a1bec38484670e0a4c4471f931f001a4a840ce931f001a06642d9932307f24bf49735323a63e00340c7819907c20fc411981df05061cbc03287ff104a1fcc86183a102da2a7409392bb185a32549918b031ac229e2991c3011e120c8c56c9323016e2df4543532396fa2982990cac71572422c532531f85d20b8439952c9871e4c5425b84cb002a111423983d9262601849888063002200340a182e90bf21cc496485711dd619b498f870b042244341fc531f83c24c767388b4d17862cea98dc7b916994b2600881430bf2003417483ef0ff6192477587eb1ce24b245648b39168e4c6639d9316a59339c468b92c9262e2ad2964d2c915f94c5e18490a4a62b0054238846d0d8a1424988d311262706740ca85f8a623003403782e103bd4c3e21a8acaa61b05840a1423d962e2d0c11e8af4871f15ac1c752ffa5fe2ce2660c30319814bfe2e58b46a5f7345c6af8a811ef62b026ffcec31bfe39fa97ccaab15462ab47618a9e871f0e3c03e807b002a111497c86c525f6137c27284ed0a6214ec823846d09961bec384840125fe1a3440983f6a5ff4bfc60683f6a61704ac096816701a94c2635086dea5ff08cc97f9302a60f4b8c3db8981185a25cc98292cb177b2ef42c2530596021a8457f52ff83be09bc97f530396962d1c54b8b4126031de404852ffa5c61edc4c0894526024b2c59592ff16514c065808aff25ff1a8439e8724a59717fc96550ada15a2a3297dc38f00fa01ec97d8400a5d74bac58b52fd98921fca97dd2f90d8a0e3c03e807b002a004432e92f30286018402f846d096e131c37d87090a8a1e3414992aca5f30e3c03e807b002a004423983d900c2050c9798400a5ef1adc3ec92dba5b62bf297ac7f3080e1faa979c65d0bf14bc603e807b07fd4b9e5a692e7169d4bbe3db8b3e871f15ac1c752c186ce47ea958c367066114b6180852ca54f29745108a9916762d0c3f88ab2871f4a9c1c7801525821c1437c846d2562142431d865723664b3a976c47d16214b3e9678b16a5d72cc457a8b07168617fc49652cf95ea2d247a18b42a5834a9c1c78015088a11cc1ec84710a1e46cc25b86ff25a6191c9608b4f1d622b82738ce71166a1a8459952c1a59e4b92956c23303bd4a9e2b5838f088a4a9c29d864723664b6497452a7a55a0e3c22292c12562132c25b84c70df64b4c27692a725d32d3c97192e78f6e260461692e5966226bc58352e3968a2c0c8f78b2ca5c317fc71e52d3a36618cc2a252b18ae21b141c7801508da4ac428491b30bf218cc1ca86e903bd4a9e346868f08264a9a956c56b071e11141ec91b3255a191c96992d98fe61fac1dd8822a5a72d3c96c8edea55b11141c783d9002a11c42398063099646cc28792c10bf24ab41ca83910c661c0c37481df03c20844969868d0d1e104c40f52d3a5a64b7e5a592dd968e36b459c52db8bfe2c9a96ccbad130e4b5e3db8b4ca5ab0cc419b836501a14b4e58392cf259b16142c080a90bfe0ccc1a492cca5a31a6c5e152cf921a2eb476f52cd964e2cac8c58b2ca59738f48f68b44a53f2c342e58b10871f01f400a865d2582) (q (ReplayFast.packedGroup 6 0x501c3db898118ca5004a0192db1e421a64a07c5ff165150361af8334a81715ac3c392e6a813050c8f585430bf1384e39882e30e6933ee67d800b14a6023c0068e131251501e5828ab11ac229eaa01c7b7130221f4647940325b61adc6a787d707154e465a58b2d160617fc9c8540580f21e72a01c7b713023194a00ca1324162b0213fc78f04fe1cca9ffc74d1abd4ff674d899f1876197c3fb823f0e660b7c03852cd888a15ac2bc8be108e611c423a83d900c2132c96687031ce24b8c9fd92fb8bf21a3c0c58142a59b15e42b592fb259a4fee3249340a59b0fe496652fb87f217e40a1818b0d1e4b3607f92e90f6e26046478c2d18ca4bfc3ed92db25f60e8476c8b01259a2ab29fcc20306614fde40f8693031606f29facd5f154d38fe29e8e3ea7e710d455a53f1884e108c1b09156a7df2b2c5a78ab327db0e9c1c553eba3d61cca9f4c2830e694f9e9868336a7cb2c545a08d3515e54f8e1c5939f15bd36561808d94a7c3132c263868ca7bf0c244b953dd83de2ac29edc61917c14f663078be09f4b1edc7d2838aa7af2cdc57e92db1c794f3e56b8e6115b50bfe2bb82fea7634be470193c2871f191c2a242ff871e145417f93b10d8a4f3a9d8c38f0a2a15ac23942ff8aee0bfa9c4c2e105b60afa974d38725d22bf42e58b00a5d34e1c9c48e3d0b962d12834c34f15510bfe2b582fe989b4e3c9dc4993962a2ac44b68a7a8b2719743c6899285ff0e3c2c98c4d0a2a2f8468786c5096e131c37d870905fe4ba430a806520d245f698f82850e661cd4276879ca0d3184c2fd9069169a4ec498150698c260ef48be85e7066e4eb440f906906f14ba65f084450af217bc2f685e725d24c7c8d9873100ee1e72974c5fb0c664ba42a28b9907863f141ce882305c20a041f593d31fd14f560cc8c9ca7633c1c4c08c65274f4d8c3ec42ff871e2f8468787090df61b146268515088a4e9c17f861500ca0a142f6873485ff0fcc1f682ff27624f542f69359a3664d629eacb991fd60a1415f53a787da17ec22293a715b94f4e71e89a0a7532b74783898118ca4e3e7108adaa0d3045434a4c4d8aee31349d4938f263e0e3c2b585ed1a1e1cc437d938d0f3917a62f487310a861e722c9c59320d14f4601a8262989b4e3c362838f0a2a15dc62693cf8ad6411a9d8c5e90ffa1cc2626d3a9071e14542fd84450aee313430a860f00ca15e42f687350506268471e897c99cf2b1c7068aae989b15dc2b593a9271e4c7c362838f0a2a17ec2228d0f0e124f3c2bc85ed0e621e3467383f11c3200347f4834f189a2682673c445159e339c9d853cf8bda4eec39887350c7201943fc82af18014f361a98b7ca797205c68653c995322acc8228a7ca78f185403253c595ca2c2c58891e5161d4d969e293650fb14d9e03a9366a75315dc9d453c59c1a4f0e7108aaca7830d8419853bf8606422a9dece3d16094eee0b78171066d4ea62b593a8a71b01ec9c653b9968e2bcc58a8ec316814ede917928ca76b0384849539985d21ffa9cbd39727314ea69c786c5071e343c37d870927514ece71e8ab8a763416c56e53afa45e0cc29d6c40b081a1a529d5c1df00e94ea628a90470bf611149d093a78f6e38f44c38b0115fe2a1c5dc933ca74b20346864c4d989a16029d1ce3d159d394e4098e52a7432b1c5a28a9525ee2cfa9cbc7dd272e265a9c8cb37167e1a649c84ea785063a9c00652bb98ca4aec557539f874e2a729cec6991a514e6e7848adca7332b245a08b4b16f62a5a9cbcdd7190e1ee45638a951f9e2cfa9cad22f06654cb61fc87d9265a265a9c9c6f71ce14e3e2b5938ea7232cdc6948b4aa71f4e141c7538d80fa10029c5c8171ecd4e2657e8e3d166d4e1e4a08bad1886261c3db858116054e162bb8be087fb2c1471e8b4a871f0ff41c7934ca6a715e44bd52f5877a0cda1fec38f07fa15e42bb83ed1329280e37f879c87fb15ac50192f5263e0e3c2229353033a091400787fb08ce1c149c28a530fd64bf41fe5385833a002c007897b26cf002c7f4800f26ce26829a9ca0325ea4c7c1c784450aee1fec26584c708ce1c149c1857926a64bf44ca53838af201ca9a9c9a1131e01dc4be8e3d0bfe4284347868d082626523fdd36d26a611b21fec7fb07f94bd61c78a030ad64bd25e0cacb15661ee41818bc0a6ab0d5453952f587b24c4c97a934507b2003c239935380c63e1a97ac2e90e61280e1c78a0325ea4d362bc857712f54bd61f692f4a5c3294c85092e113414bd61f993552699280e9a992f5140549a65638b45169649a45575381969a4d243dc537f96922bd45a18b71162d4df65658b4f15322acc9b18359224112b65778a93167a2c442568a769407280c9aa838f266e1002663c7dd0bfe331a9bdcb49169e2c1c57a8b4323ca2cc29bccacb16922a645598b43060637729bbcac515863774540537595362ab453f92f7155541fe181907ea6e73c1c5a6530795964c1c5a74c1396062d146098b4aa6e32d3c5a48b07169a4ae4598536f8f3601c24d9c40d13654db6284843b08d9306660c8b8ca60f2d249348ab294074d4c501838f0ad60fbc9aa9306a3034604544536b96522cac99e8a8ca6d348bc19b53078aee15e49a2934b131e00d401b897911fa268418493070df21c1c0478ddd1f5d4c1e2228fe9260e4d9e32492e121414c1e36284450bf2) (ReplayFast.packedGroup 6 0x207c9f0864b0c8e17cc462ce1301190f6e27690d880af0ad419583db00ae1bec37e88c51a6e11ac917930e9a6f111497348c5933e15ac1d0844526da11b4606873500c2143c32581b31fc209bc2fc85710d2617840988d37082e1a2c054935d158e2c0c184838b0b0a310c462535d8f6e33dc4c08ab910fa4e4202bc2b500ae4bee2b58c7ba6da11b43fd87310e6a384c0308011281201ec3ce405787b60ad419584cb098e015c7f086c50af2459c63d92fa87b74cc41ed856b08d90f6e15a881f065611142349341098e132c9f0869702d20f6c15785f30e69015e1d084690e12119c9178b07086a2d345a78a81157e2a6c1ac8056a5f74bb48f582af26cd4bb63998a2f27561e727f0c64b1fc147663db8f53930230b47a1cacf25f62b7a727cb3d15de3d4c97684aa99270e140c081368eb72adc55f8e4115851c6654f8aa71c822aaa15ac32b0e321fac3f993a50d8a0bfc222856b0ae215e415a875b22ce219c31d865d0fee4d1ca058c9308da1c4c7408e4f168a2bc459f8f431625393e3db898112fe3354a0b8cf7015235ec9ae83091c9e25cc3508efb961e36dc53a4e4f9df62c42649c3a109961334384846721862b7407a8a9d1b2a0dd49858acf2116256e53b8a751bba2982433c8071c7e17e23adc32b274a1b1417f90b90eb61cc42f988068eb74fec04642b586561c648a785710ad615e43f993a50d8a1ab417f844500f2197c8ec8073056a201c38b8e9b0eee256c236871326da13d4740873503ba2b743db898712fe26247218cef19aa322c56a875b1af60d94054826319ee00f46498ae28eb70c4c3ea920d135a2b44743875b15c62bfc7148a6a8eb738f43ad82a30aaa19cc6db8a688eb733dc95588330eb6219c6db8fe30175256e03c86c5284d0a8e3d682a30f491d6e81e92ab1c7a17f433980510f4a256c3ad4bbd977a2bea38cc32b0d8a0bfc38c80790cbe476474d856b0ae215e4401880700e6393c409942727c550b61c58387059a09e29f1c32b0d8a11b4389936d00c24cc439a85f925aa09bc0988add0f6e260443e8d9527c62ad2727c07906561b144128e4f284f1c2423392ad0e5f1cbc14185f902720192727c32b0d8a1114236871326da018439a85f91a6e09bc098818b284e2d2c5978b41162a393c57954278bb6509c5788b2d167e2c4c581942b8aaa11f44d78c2f0955509e3db8981130e30b443e8cef284e3654a1193ed157e26bc55c542995764b34706542786be50345ac80a9025a33dc01e8ae319262beaa12caf1165a2cfc589855508fa20c641886e4a8472a844d78aa6a3b3197c03c807b0d8a15ac2b88579100e01cc3cc86fb0dd211b40ef806323b11c662b58718a8434e7c55a4e4f8f6e155423e8e4e9afb30ec40188010c7619643c7800b1cea0034928808f12ee35f43db541fa73e50766118adaa8331cf48904b6582be109a13ac38707160f8c1f28275137227dc5b2471986561b1417f87190c9215e4401880710264feca0a85f90a7a0232a0ac14300c2057c23684cb098e1a3a38cc32b05fe11142bc871921724b843c793eba7d64cda970cfe9001a4b8238cc5710af21b1422294150c7619749a380ff0e321edc0068981130e3bb47758c2d17725064384930326d626bc5808aff28374cf4543541981fe1edc4c489331e5625fc66a89871772260461682c1038e4ee4a0b92c319ee31dc2d285a1135e3f8c07388cd1651505e57f8af71a6a2b8aa0ac5790d8a201c71f85f90286018402f846d0df61c249fd879905264ab49a2541396562e3459453fb9dda4cda9b3c075051d3cae7958a44a6832b7c56e87b7130230b456792fb935e2b52966cb0b0bfe2bda606d36d0ff6384c00647198cba4d9c4c7432ba59a4f6c2b585790fd61fcc239847108ea0f641d0806109961334195807b00f24bec38c8731181a208c3ce83cb082e107438180d5025e365421a9321153530361958079259a15ac1ec87190e6a04142bc807303ba09bc39893db08ea11cc030847109964bec0e384cd09ea1fcc1d0932f05fe111432f93fd181a17e43878e81056a04c411b831304c60d241b28add0f6e262464589ad26823e961848fa4a6831edc4c08c8f145a2b0455f8ab91e4a4ecc3008bc30d6e1d44994d25503e54aae67b815b1c791c6696693db0af215ac2398471065601cc222934100f2018c149807b099a132c3f983a107b20bfc222865f181a17e44038e810262062c3cc86e903be0784194832f025e4fec3db920d13024aac64783090e324ca29fdcac7166e2d1498cc69b26311c6643e897307161c6456d432b8ad611cc031806107b215e496693db06561cc439a94091f0d0cae966856b07b24f6c2bc847300c2050c2fc844527f611149a092cd0ad60f649ed857908e601840a185f90c7611c426684cb0fe61fac9978571088a197460687f703823a04a058e71282a504c068832b238950565638b3726322d12a09c7b7130225fc6478cd5253e169406b812726ba504673893dea81701c477589fea807039446654019b6e29f204ec09d006d4e46184838aa59b0bfc22292cd0ad615e45f0847308e211d41ec806100c6132c26687310e6a384c7c3940927224bee32592faa72301ec082826f0af215aca05870f0f3a4e4432f88030bf22094098818b0326500406a80d106be04b2a00c7b7130230b4093940d1b2a))) (q (q (ReplayFast.packedGroup 6 0x4884977540f966e33dc57e4fd98b26384c8d98fd91fd226840958f53815233da0d9c05705fe0f3c2bc8cb50d8a06cc37c87070e0a411c030832b1ea6503c854937aa81f32d4222857126b24d7ca04d3b32812077a9d9c393050e219c97993b2a81308cc0ee8eed073e17d440353598af246cc39a89a112ee24d44c7898d002e0e4c2ff85f90c7624b27a9cd11056a2b820d9c6c500ae0bfc1e78579196a11147a986fb08da0184287920327c623149ac84450df611b42bc86c500c2480c0d953538ae21b149a393f6918b1b1440f857926a61a3469b8647268e23149fb5325a64a00329fbd40b27f64dba9f1d099104a30ec400880323a64d7c3c893b38cbe003284cc649213217e4748813f01194e760068287269717d41cf530183be2652901c3b52136480a7a9c057196a1b1417f83cf0af211143ca871308da3094030850f25aa0e849808f532152304c5a787b7130230b46328c23238542a68d9807726593d4e40f93530d1a42a431d8d7b01523d4a996c7311c261e72980c05705fe0f3c2bc8cb50f2a1c4c362846d00c24b541d0850f00c611142b884a126024cb460987b71302261c6168c6519de470c611937ea65b164c70991b300e64b82980c2ff079e15e438986c525aa0e846128cb5088a19242fc868f027e0e4c0de88070e6a0d946bd93fb0152044c17e8263042643d497ad2f5169633dc58252f59846265c4a48b8d15b143d65a28cf716011e56362870908ce0ef497a839707321e54142828112fa246c4bc930112690f3e28483d9077a1b141cb839925ea05043ca828505024d2a02bc3cf18f64f6c02b87eb102e43d2766c07d1d990f3e2b5805718f611c437f83cf088a4cb2445c69911154cb659d8acb169e2d0c34c874d262d31ee2b58c7a9c07380c71052b59aea29fa87ac3cf15c131ee02b87050df20f3c6878c7b0df21c143838571047938be2bc832a879f015c71783cf0df21bfc2b584709c5f015c404856b0fd61fb428a8be117320ae482343cf8ad60f3a6b6cd6d153530365948aab1e9e40ea1eecaef267a2a121e7c2ff00ae0ad42228c0d08e611c41ec806100c6132c38583cf1022325c401880107ba197c89b8423084e0dbc0df43cfa56a0f3c7178afd160a4e7457f4e2f9baa2ce45a08a9715621a6487a4dd59c5e4df21e7d2b500c615e41e781e1041a076c39a8e71265a2ce46ea8b04a6e72b54966c5ff15bd303602b82ff0d8a1c1496688111006200432f865d27f630343cc52cd888a0bfc02b82b50e0a1b1482385710e0e15e41e792cd26e54e4655b8ac9157e2b0c55c942b15754dce7a1890d1be633bc4cb937d26fd4cc638c8afea59b0bfc02b92b5856a21226bed2cd1629212695a8ade8e33503c5a043cf80c60184195933110220d8c64b8801066a376408b913708510cae19b833106d2034215ac80f1091015e02b83cf056a2d3430c85fb088a1c6215ac32b00ae0f3c22293a5056a2b72626c78110a50ad69d2861905690f3e02b83cf06561bec626475b9a4e25e21e7c3cf169a0f3c02b832b0eb631362b58d0e8eb717ec22284690e3338f458343cf80ae0cac1e7937308d215c42cc85150bf6111438c8b13167e2bc423e8b2d16961c4c2aa84ab11de319467393b715b91c6617f805706560f3c9b984690ae2166428a84450e26159c2fd8c4d276e1edc4c0898718ca33bc9bf87dd0e322aec7068aa28e331c641d3875a989b209425085fb0f6e26044c38c65177231342c988030cbe35f29bfcb41162a2cbc7208af2a6fb50843ee53738a2a17ec36284450c724dcc5a58b030b0237cc4cb93bb19cd4dce2fd93b30f6e4ef44c08c2d18ca38349dd9422879f015c17f83cf0c922b74990c81310050f3e32484451006183c40982b58bf64e8a02bc32b056a015c3f587f3079e1bf4990882307964c3a990c2b526fa015a1e7c2b5169a0ad41e7832b00ae1fcc9b992fb8ae24dfa1e7d2fb133e0cac37e82b500ae1fac3f9937307424df441192fd07960f341e784170a1211ac7c38c0d086a00446ca8b65153603542b8923f26414df63f5881915c14bee19582b500ae1fcc97d937388ce3124570423d95962d245a18a9906120874350823d10b1050e2fc85790285470e5a38b2b135e2c027a9cb43160e2bd458b85852386241a02bc057056a3d4c19553678f6e303e6078f809ea715c47a9535d8e7a1e9a9a9c81f0c8a17e434685bf27ed3d4e2b593531ea61b142228b4d169e2c1c54c936326fa0d4c4c18cf7074202a419b4f538dfa3d4a9a9c6fb26831c24976cb4d16922d0c9808a98847b2ee411e51d995922afc2ff8ab896cb066c5b250d98ae23d4e9bf8b4c96cb064c2fc47fb8742308a0d9d1d901fd015e15a832b05fe015c5b286fb0dfa267c2b5844526da11b43fd8c0d0e621cd49f4850f226e09bc7a981b3103a109c0c8818b0bf106ce2b88fe10c9606cc2f085f9084204c41b08d9526e6260443e93ee9ea7207c69b8add16aa3d4c3dc4d378c9617e40c5869296cb0ad497d8057056a0cac36282ff0e12119c69b92ed103a4d045b24ea785ea0afa5b2c57926a6436403e84ed07b63a9c3988735281217e417d8b64a68301ec03c879d142e109c0d580651f224d4a976cd37098e132c7f0832b08d20ad4362857926a643642768647282a17e269bc32b08d2111469b9340a1b347ac9764d37856a) (ReplayFast.packedGroup 6 0x2c5c4c38cef1d0e25fc66a90670b4e16840c386410efa2172609c7b7130e33bc7438e431302251463287951fb1231666888568f2b33a44df41238ad60154265936d0ae215e408d8445024625f44b0897711a6235c90d8017069e11f43de8981130e25fc1808cef177233547b684ab1a6a389c4bc85230e621ddc89c412380ae1b1402a84cb0ad613149b685710bb6048ca0b856b26da015c8d9811b0ae21284236806300c20bfc38992f50c8e0e3c96987771826200a091c5710942505c2bc914f0f2901562bc856b0236111409186fd0df60134236806101aa1a2c02a897d1342258401b807500ee01cc67b8c1925c1015608d81230d1615ac37d846d0a1e01849b686fd0d8a15e42b8805705fe11148d982591ea6505c46293530c8e1a3c0d081bb23462a545818b13155e29e41a58d61016e038402a51a38f6e43d64c08c2d15662c1c83bcd6114f93f666118e210e7a05743d387210e460a843538da09ea715ac9b84e4f9c9e17e42a28393255d393e374854303be38fe1c985f884b3219c12c8eb3235e4c92345c56b023615e437d846d00c2035437e857100ae11143f587f3077638fc4be89a112c200dc67b8375016e1a2c49b4e3f80ae1fcc2b586fb08da143c9b686c50af20bfc8d9825925b2505c9a98bbd8c8e17e41c981df0dd61ba41c74259a7660e7c0ef85f50dd2201a091c6c50af215ac08d8445024611b403080d504b22ef471f897d006a26844b08037069e1ef44c08c2d1ac224dc09381bb132938fe2b5936d00ae46cca0b811b08da143c03180610ae2128417f871325ea191c1c7868d25a61ddc609c81307be0e5c1378c1316962bc45898b3f168a1a84761873d20ed304e3db8981130e25145dc93b915b62b64350873d0e412ef612c85790ad611149ab85710ad60964091936d00ae11148d98c130f6e26044c38c2d19de470c9bf92c3177a2bfc5b88ae2977b1edc4c08c2d1c7a26bc38c8b7115d109662b5812308da143c2b884a126da1b142bc805704b2453ca0b87958e2642a4319838f25ea25f44bb93e32435096602b87f3077615ac08d8579024611b403080d5088a09644be80351342258401b807319ee02dc0e08127126d096609186c50ad64db402b91b30ae21fcc1dd811b0af211b403080d505fe111438992d910ce4ecc0e0839f03be17d4109825704b2201c0978777284a1edc4c08987185a33bc5dc8bbd25f2393c9848aff1ac229d2091c56b00ae119c8df857900ae0bfc22284670f2a048c71f897d1ea626823cac579088a4d5c22292e70f2a17cc2fa91b307324ecc1cf47959006257441287950bf204f403283b7234538fe38484cd0af2046c222812312fa26844b0803719ee306605b8937024e06ec1ba930a8247119c38486c50236015c17f8c190246191c325939c8247131c02b82ff0d1e1a34952841d0372048a60cc6491006201c4098795236617e409e806505020e5c0ef83a1042638fc5a58b41168e30643db4e3f95ba3c243dc898118ca50723cace3f0bee0f3e146839e823715ac08d41b3876a489a091d1a300c9046e02b82ff023614545f08d0f077a1bec382839902821e5208dc2ff00ae0f3c65a85790366132c262847108da1b1403092030ae2046c37c85db0bc2505c84c881f132a048c34986472739048e08b81232485046e02b82ff079e06cc26584710ae215e423680610d8a32d4222811b0bb61c1c195935926be50249bd411b8366132c23886c50af2046c3e385d71bb1046e17f8057079e06cc265847108da01843628063098a111408d4d7b866e0474198411b8ae2178465a84a10af2480c38992d506ca35ec054811b1fb243d44be8977126a4f8e00b8b7112f143d6a0b90f5281d4bd60068227264943d61d086490bf20e4c87a81df04264bd27ecd1b31c2600e417e82628367015c17f83cf0af232d422281b308e611c423a932f00c23f6437f93e3111646cca1783a1076a39c41fc8ad70d6e2eb44cc933515bd50be1cb81db0655508e2ff8b0090cf04fc32f88669117268449a8929131e222c4c653e38af20ad4a0b897b236618cc1c7925d050e0e5c1da8ae0a7c3319499a4fd9836611cc0318061265e11c402b82ff079e15e465a84451fb21c0c9f093e3103a508c8d99427285e0ed41cb828705f6108c2138361037d50be56b942b81fe4b8c3db869b130230b48e1542780f601e409f879b073e077437b542392fa2684494898f245a26329f1c1b31fb2015c65a93e108e6018499782ff079e15e422293fd01fe0fe43db93d713024f8c9018c8f03c21afa9f0c1b308e23f64239806300c2015c65a847505fe0f3c2bc94172846509c9f083b5072e50ac03a8290a8570ed41cb857903b6480a9f0c81f27c2191c9ce8994a84f192434688132131508e02b82ff079e4cbc2bc93fd236625ea6a4cd4914494e1e9eb86bb17864e1c5818b4b0bfe2cb29ebd3d716713f667ec81b300ae32d417f83cf0af21114a1191b31ce24b8aa11c97d00ea01dc67dc07319f53f6602b82ff079e505c0d98471099a11cc0318061265e11d42bc84450e1e3f644bd91b303f2503e319838f281d505e09f864b0bf1503e992822724b93f662bc8cb50c9217e4347868d027e204c40381bd06ca3f64a0781f9282b4cdc9a28798a81f39c41fc83650eee4fec6bd82fd0152098c109940f0d6e24e45d68bed130e)) (q (ReplayFast.packedGroup 6 0x15dc9ed4c7b95ea40b459840558ad631ec02a529187f2349263dc56b02361bec9484055a70a015208dc0550a2a15ac08d857708e5179e0c690a6899718f45df411b823615dc63d44c795122c3c58882ff843a4c2208dc6c50ad6015428a92a505fe015408d82ab973217bc85a427d95f61554571411b84fa15ac2f380550a2a0bfc22292a10996131c230870902360aac95792a90c714abe30a90f500c90aae2fd92af1c7e472430a80651026394c1cb83770556108a957d3a315b909f6362856b00aa145413e92a58aee411a8dfca8d1bba2caa6b8c3bd0655208e4cb83fd92924d6a13ec6c50ad6179c02a85150bf60bfc1fe8b990c3e184c1e18fc5104609f48df84b7098e43d431992a508c211142bc8d7087fb015428a82ff07fa0194954c13d02e20e621fec5e700aa0bfc95084b7098e43d431983fd254b17b42a243fd85fe0154950846121ea046c384805f0ad61b1428a85fb088a15e41fe93a904fa35c6952813f1ae201ca952cfe9001a4f4a950c56b2523015428a91bf8aee11b28d7c21d150d468e98486e508fa2bba89cc6a10dc543d64c285f1216942663db898118ca4f3a157c2af0e693f668e4839a9efb2bbc595892d16793d4e40b8d089d4f2604647933e9d0f0b8c16f86f69c9f197432f91d3001d2f161e18bc49c7f03fc9de87b7130230b46328e21238537462aa8af08bcf179c02a4d7185020e7a02ac57700a935864088427226e200267dccc719d3308c5954cbd8a861e6a617c6470c96003a609d42316552ef61da836316ff0e5c16b842284fb472413e806491bf459c9f3488b91be29aa433c0e112bd09f613e8ea690630d4c541439387261cd2296cb451696352459b4525827e0e7a266cb45166a2ab45de8a92871f1edc60a87de85d714fc2a186f684ab4c9406ac22d0019015e14081de80ab015c1bd811b088a15ac2bc80550246035423883d90e1609548d98961125200ac46b921b12361fc4296425581aa15ac08d805508e21c2c091805706f6111412a82eb0faa3ac456c8a5d14422cec54c852d15650bae222856b00aa0354238825502464a8212ac0550ad60354238870b08e6018c030812300ae046c17f844516fe0ad473882110ad615e41fc888b05d620441ef8ad7072e0e6435b826f0bea24e44a0880712a2310c3bb8bd5238503562b58055024615e42b8805705fe1114383870526da03548d98731215225dc90d801712361ddc15a847d131a155410e883081ab015402b80d51d621fac4048ae081ab01542b586c5208e143c03180610ae2048c38284a126da1c1c02b811b05fe111412a80d5071d12b695e8a98871f18cc2b5937b0ae215aca0b838f001a4c9414382131d660e7c1d083df0bea206c34981bb095a2a7c5558aad1546298c23e86a11ba112b62568b01152629dc1a58cfa895b0c04256885b12ea310c4cb8c23280d12b618093050d422a446b88a7481ab15ac2bc80d50e0a1c1c3628571088a0ad443382eb0f821f0c40881c12522149426684ad185e470a292d37f197a4ee2266c7050d5a3d945669361159d0bae40188010cba3bb43cc42558af215c44b089772436005c962897882471be437f847080ab015c26687f30fd6048c2b5805507b215e412a87310e6a42a43fb8e3e84ab048c02a870f00ae13342b5932f07b211d42bc811b05fe11146098ce925b218cca0b838f25ea0034292825b04aa0baa674c445023615e402a812300ae1334609870f0fe60eec1d0856b08e6018406a847109960f6417f914f2766219c0e0839f0bea201c3bb8ce903be078412e896b25524ccc6278d6099d31c3c109825712d64aa49998ce91ac32c0c53c8cfb860230c2674ce710f6e261c5dc86df1666462c59e4c1392fa258449492c912f121769ee8a96899b048c2b5805508e21334265932f07b211d42bc811b00ae0bfc222870f10ba25ec85486331826505c1c7925d25ea0a1c113825b05d521762b583d90af2111442e91b31c26164c67d897c90bb15ac239806300c2111443382591ce215ac42e92f500fa19744018ce901fe34fe4098adc99d30fe46748d3f27ad33a640983df05fa3acc13183490f7237249544cd1860225ca42ec56b03c214949c383970c920f7c409868c84b315e44be896124360c044bc834f23c1048e2b5805508e6018c99783d908ea11c42bc805702361c0c10881230fe60e841dd825925b2505c42e899f236644747d7897d12c224a45dec1ef189d2176a0b85790d162ef49fb42598ad611cc031811b08e21c0c108932f07b215e402b82ff27fa09644ca412380aa15ac2398063023611c4381821109964cbc1ec84750af2015c17f8445024621748d9897d12c224a44c7891b0f6e1d347be898090bb15e4345942727ee217454a8b37155e2d1460cc301187d21762b5885d182750ac9eb485d8ad6191c347868d103e06ec87a8f068d1701d403b807326dd048e02a811b0ad611cc03184710e06084499783d90af2015c17f844527fa217412c898d13424b2c4c740558af215c42b5805705fe0154265936d0bb6048c345897b10bb192499090988d17048c34586fd00ae15ac02a84cb26da15c42ed941708da13d403185e1098a1b142bc82ff088a46cc12c935300fa191c17d8e4f072e09bc57081bb08420d245a68b490f6e14742b5885d18262d3a42ec51d0ce215c43bb838f08ee) (ReplayFast.packedGroup 6 0x288452e8cc520c62acc0fb873916d605347bb89fb8d321edc4c08c8f209d133e5dc8e430f02488416287a683ef15ac8318ab30fea2d346628b0703ee29f405b835b099e4b644fd44cf956629f458385fb1a6107de8318ae10b2e2d34662870d0e1e3c9c0fb836b008e015497e87f300c2456420e84cf1ae527ee6d48bc083ef2d0c30e8b9918920be40fb922913f62b2a4acc9e70b491e7e3c0879f12b22d8a4fdcab306061edc4c089fb167548a61429485171225ea831cae10b2e2cec5a18699169a3314914870e9aab02c447547f58b2e2cec5a18b4d1442278c52e8cc50faa1c3438786710c262b848318819112e29f42b88ab3162e0d6c3dc8981130e25fc4c48c2d192a390c5dc8cd5191615ac58380b71a86037c8a387f516921cec3bc8def171a35543d3815d058a423c46647f58ce21f543fa873916d605346aa504fa09e521a3fac8190c260154a3887f4a913009446ac8d51145521e34c9486972f2dac30f8b970fdd521e5f388eb0d6d35561ad87b91302325461680b70c1a1ec46aa460d8f7226046168c8f1b361adc0f8845711d601443068fcca77f29dc58093bf1589521614291f2a90718748de87eca9032e643f282f9084551fe2408bbea0c70dac0238613103206ec2ea92d320c6192c8e2547d8c3a1faaa3dc6991b3d51e65b587f2a8ef0d7c1e5833103f215dc2bc90fca4530f2c1af922928eb0d7c1e593f9173151ce2bb8061284a0f4c198833704ae030c0b091510bf21cb40ef52298fe61ce491454718abe456276dc7f31db6031c5b54f119e223ba2662cb4d0f6e165c59d8b4f16861a643878ae1198a2acc3a68981191e0c5c63e4cc596762d3c3a68b430d322d341af87b7251226040f08c651989517663287db0fb20a940ae850128ba3fc218bcc65062e1f6aa2ecc650fb61f641528609076251746a846bb86361aeaa37c34f1b9151b62a3868ea4c7089c931460d92421832a35cfd5176d35ae1a78d6aa8d30a340ef546795fe1c64905546582ce05a419954638c22157c346546186aa29f28a6c69912e60c3c1888c8f0eae18246a888f928ba2e2c512914ca45348a4198545f841a076ca1a545d889e25cc188830f17153e260ce8f88a8b722f41a25459801e4282a2bd1c907d2109aa2ac01101a1337666e8980a8a70d7c101826281130c6c67b40858112021433f545184ee138439240838112020c51e944f88fa12baa26c3032281512e1da8c7ea893088c91054478fb60c746e4544584064b52a21c7d91abe4762929c01524a551060fc92d4a87f2ac4a1ec303187907de0fb8283057d50ee1b581bb0855258647e8e0d12c14d0609e92cb268205a4349543989d246caa1bc9a10bfe2632a1ad29909d21cd294cd29900c936066168d80a86746cc76484e9239150c68bb8458a6570a0c995542fa392508aa15c00d1251509e0058faea547148436e48a9a84622a49515425a1861fca82ac60920a9508e1cc8397027a5022a0ec5050d6d503e03281b925f150261428064806300cc01886e2a2b313a428d4829875e4562156c2ad1051501e304912b0fb91d5e22b87570d6d487e6478c65243d4ff60af81bc9b9337243dc4317862e25ca9fbc1ef04f54bee246803aa1b3018c91e4597a5f6046c5708d0d103243643ae85970da24f8c987820503f62e647c393e789d24bf29f1d3e304122e6480853e385721d7410090c309d23e1a9e9c349277a3bd29acc07b0c9639ca97dcb4f26b22b2c5a6811b15c24f4c97d90a3169a2acc9a493812746260297dc70925f533c66788954a7a74d645658309169a2d3c5a18a2113c6297454c83530f722df44c083e507c6319482893d30efe214c8d5856b160e4f7630486071aa14f4e5a1821d06a62b2c18487b912fe2de41a1898717722df41f183e513c6297476986e50ae2500c58b50a386be081c85186d0a78f1b0c3af918ca77b031c19c53b38d461b729d4c3530e7a2a4a048cac31502024456253a3992a31946af8bef176b1ce45da4e2d88fa38b4713539d869e2a829c3c3a706060e127fcc6a521a1086e10d8ff8a6f72ed4192537186a62a0208dc6c102354d662cb90d921a61d7c9ac535f8fb22b7a9acc13d15c247242bc8577073a0a344bd53418bf21cb41ce50d9a68243629abcaf315c617fc5745353869e4bb618091e0a1eb15dc728c5791329165e02a8e510b2e1b442bb90f5173240441e2806509d215e485450f5857245f487a90108b2f2d3472880550da207849998ab325da08145cc8596a66732d41048b989ca339449a691b3051a3b8c27484ed0e6607fc032879d027a4c7c1e74ee3a3660a340ef84ed0e660b9c3ce4e51969e0dec5a6933315660154368820715321edc5a48b430ef21a849b189e314ba26044c38c65128a390c5dc8e2118463b8c39090410dbe057427c8e50a6672d245a187790d424d8c4f18a5d19e631944a28e21184601fc771872102ba13e4427889d114607445c68bb91292261c4b487b90f4e0d6416182f2a64b15dc4be532184de0e5a97cd2cb25a54bd602a86d0a5cf319461152e1876e3acc02b52d38d26133c348523186c248c27f4c00b1fd145be2bb93828c7345bc31c52cb8c224f1a275c4eb001d356e0318d5aa58b0e641ce82e105214b0e417889a98e70d2c180821d18e54abe3688577040225f2954c2090da14a961b189f0a543)))) (q (q (q (ReplayFast.packedGroup 6 0x3ebc46b802b20ae1f6482082170ea60c241a98c7521a2212a51ad4291545008e21887130ad608dc2c98571146a046c0fb878d0f1e1c4c2b585770f6e2604632802312c21b440fd938292c31ce486987290fb204e42fd85f8804700340058961286e081c0114c1f840a3e0a2c9c593183e2a5c1a98b41043a2b241848b2f14b228744ef87b70ae22df44bf8b1507ca0f8c5bc8cd50686039461e8d738d461a9441588cd1fea168260fc593086208dc38485710ad628d65798b41162a11f4597855514b228744ef8b050f6e009c4c3897f01ce03840728cef177233549bf84af1ae6111c020863d176e210c37186a51715164e218856b1b1e1c242c980910ae21edc4c0898712fe31945dc8b7926d6506c66390571c7e1f6460f83a90042140c9d4837d1c422cf45288a1515262c4451a8ff91095506e9b59331182617fca0d4c1f81221f649d483092936388459e409181222b0c3bc8ac48b2707dc218856b0f6e2604a618c650236164c40383f107de5254007800d00161ce460f45938ad61edc4c08c65086207dc08d8592a98713b439b873104de1ce4a6183e1100d530e43e8c650fb217ec8ec85f9061204c41c64d8f9b1e15ac38984310ae21edc4c08c65130e2ee4a5f811b297952fe9ab8d7d26623b0c60954bd8fb21ce4368820726c9363e218811b03ee12842bb856b0e264f446c74961801a002ca1b8960a7a31ffc40383f107de1044206949500de003400586c327a1363e3db898118ca164e4128805292a1ce495b45679b1e2b52250c07d09da519c39b8731051e1d7c00a85670b2615c425054b1840201ca770c6a11dc1523e3ec87390da208249b2546789da2782512d0d3292910c621894b08e1b523c3db443183ee1c342188a25297a52fc3db897f28ce200ca60c2e907e245d67b0808f001e45d2a5fc07b0f1a14f41fc87b7130231943ec85fb25a64bcc0afc15f028545d6006800b12520c248ba4a25944a52c2a2ed45d16c552f621887ff03ed52ee9718adea7af13b44fc4a25886207dc40187ff05d215ac3db898118ca52ec3c68a2507e2003c9eb4a259302319451294a8a9773194a5483f90fb247646a38c12a8ff120ca3f54af90262b7a218c1f70862204c3db946795b228964c08ad70d32227e9ef8ab4886315ac3878237086239c41fc889f16822ce45648b47160a1edc3bc8981130e323c4a28e43099e4bfc3a2871f0e421e943d3851f004a09c446ac8d505e5227e2188e710ad6227c3878a250f3252bca338b32a95f4cdc9fd8a350f6e07e44c08d951ed910c62b5889f03ee52bc3bb878f0f6e261c4c58e43177210c44ef8a1d14b22d0459c8ac9160a2cbc529869924423dfc0ba86dd06123b4c1118571162a120c2408b63177e517609987511b3e0a7c3d34baf8d3225c2218c70d113e15ac0fb94af0f1e1edc4c38bb91c8626046328c8f0eee1c3ca54857727ae05d45d7843125b6414481e869918221d3463e80310fb6357c61984cf0f4a51740ae8efc8863319425284310fb92ebe8ec8baea7af002c00694b7183f50dc3ec443187560ea43ec8c1f297229249eb87531096237422d8431085a1b72a5cc69927bd52de005800d0e9a24a2a5ac35f03f20ce2a59c2a5076152bea5794b196822ce43db8699291d4e561af9394a95f227c51254a996664cc46b3533986be0cca512c70f03ee289440352e387de0fc4529509985f210825d7cd4f0fb1289641283ef07e21044206800f0016023c036800d125200d434c93392511227ea548e710f6e25fc4b894a9113e07dc5d787b713022514632877710260fe4738938f0fb62b6c4b9872107062b04516830114492ebe0fb870d113e157440994a907f239c45d7909925c652b62ae807b0a8a4bcc0a184bf02be1a3a5d7cb4116722d1c3db87791302261c4a28bb9085e37bc26f8baea5c7137c3db898115b225147708adaa13317ec84c489f8ad652a41fc8e710ae24b8c3db80211302261c4bf898918ca2ee466a8a3512e21f643ed91d925b635f49988501075205741d38dad171a227c1108a3924a952a603d81f70f1a13b4a5489f92957018428c8142a95313b40fb878d0e61529e9d28adca94b0fb469854a3864a2a72a50cb4115922d1ca4fc7b70d423852a4dc9811eda526aa4ec6a115b546be55c91af1e05526e51a8a930f622df22cbcb550b2d222e57f91af1115526680183a71ec1525e8ec93a3154217fc5535495a63e524e39981050da152466db81790da539de18483a71ced523e70a8ac8946b1edc70a8ac492e325c45644a2598ca323c6bb874304f628948c7948e810729340418a34a91f1404152815d07615236006800f1251522e6d98e38a90b52145754c1398262d1aa42cb331a6a2c32a38d43d153d4f3e57f8af71c722b8a804d3cf25b6304c567900915a94566324861503721a4a8a6c36b0851418e1f98eff00e9413e3db8adf1eef26046328ab51b534e7c3ed4d739a6a2d02698c3f307ea0232662c365025e097c19c4bc18cb21ffa5bdc3f10cbe201244fd06725b61c642ff91d9148a45323fac3f5263a003c00589a08b2f2ad45bd8a8283ef165c5a1870f046e1fd459881f71eee2d243bc8b3b0e762d3451089e314ba1edc4c089871b5a323c6168e431772133c99f87a7171a113c14f82f30392227c4508b8b11023dd47e681f283ef165c59d8b43169a) (ReplayFast.packedGroup 6 0x37c45d0820127f61e624ecc76903fe1b42389c5710ad6008c0fb825711fa227c9d2811b0ffe201c6f88e091d261c4c7838c6f0d861d9c3f389d9066e17e473980c7181614e45be4f078aee1b4410093509d271ffc7048807274a081c5f186d10ece1f9c4ec8e729c132e643f292a89be307dc0118257113e4e943db897f156a2b6456d86a1287a2a7265bc6a115b12a6e29e84f293b31fcc63786c313b128961818a9c93b3058419b48fd9016184c8978ff50af23664401916713b2297a44fc70f04ae008c0fb889f101a342c3ff88031fea23f452f853d0285276629e85f8913f1edc4c08e71113d23f6406856b046e17ec5cc92e9079a51d414a87b7130230b43bb88fd1be21edc4c38e43130225146168c8f1ce228944ec8aac944b1c7c39087a70f4a13dc28f827313f7522417949d980422cd459e8a51142a2c048748be6936b1de458748fd80422b044f98a2d15722b1454d90e91b59095e01182570e1e1d740fb811b0da24f8c4ea8735274a3c240f085ed2022416c1d08981192a3654397c3211539095e01181f704ae046c3ae8c1f274a1b4492981fb1ca110c6394914e84af008c0fb837d03ee095c3c7878d004615dc2b585710af21edc4c0898717722764218872f11fa01cc0fc947316d64b54a1283a109d217e439a813104de3e9247ec00d1f7e1fcca1283d309d2050a397c777158226d45618a2d1e4a3d8455d88fd24421b740ba81c704463f54466443183ee008c12b878d0f1e27642bc857716a2023403984310fe63fe45b544319b2a1edc4c08c950eee0e84740872f12e610c485581e103be084c56b928515b127662bc8577173217b43b293e91329095e01181f704ae0df64068f2684af07dc011856b0aee15e4403825904ae0df45b5915103f251ca1bed42509d21cc212bc2590f6e260443e83e11b2a2d4412b89d90e722dac0a6837c93b31fcc39983a12039165e280941c86fb2b5c56c89f714620df2218caa90d322aaa1becacf13f62a7212ccb990bda278212bcac115861a645ae409181ce2d8a011c25704b24c0c218802304b2095c08d81f713b23fd4512809110261edc4c08c6506fa200c5d08a5e86fb17eca4792ca812302443db89810b2e319456d8c2307420df456c8b5523c12e862bc853d268a17e410088de944b008c12c87130ad6095c0fb8091144a02444098f07130231949b285fb26ea4b4c1d381bb1846413a512d05b13023194a0f49d98862008c12c825703ee1ffc403881307c21edc2cbc98118ca2b6c61183a10b2e2b621fed33d14fd096621882570e123ef412b8f771fea10c43848023023607dc2bc8259040e382446f93fb0bf214f43cc42598ad615c4512857704b20ff474988130f3214dc65b85fb297a27649d843fd8ae215dc12c83fd03f62e82827d3bf15593fd603d80790f313dde218870904ae3ddc7decb41168e2bcc5b88fbc9c1317ec96594bd1c1243627bbc4310e12095c011811b03ee1ffc40388130ad63ddc7fa81950aee15c42bc8a2500e607ec368873907fa413c989850d1ce5413e9658615057a4b521fec3fd132e36a27fac431004607dc4098f7700de0fdc170933703f6077a7bbc1f70046204c5f1c07b269d28965618ab715762dc4562472d9026465a12bc1f70e5a1e3c011843104ae1c4c5f1811b144a15dc2bc80731f9e1b441008f769f9f434c39486151fe93dde2bb857900e61e3c36881e1020a07fc39a92cb09d217dc03281ad25f2204c784905b07ae26040b98c9501523654a514a259ec2023c0058faf0f6e25fc5bc808d1026200c1f083531f9d1cb60fb80230862095c3968a25295e1ffa396c11b00f2524c36190d30c2a04e42bb85f90af21cb49568072944b07dc011843104ae1c4c5f1811b0ffe201c4099495144a01bc39c86c30c2a15dc6c7857911be17e439693009b1f3ddc82d4be38f1a13b4a3392cb29592e0e3a98b8297131e345f1425788621c24011811b03ee307c9658577171215c412b8b4115e62c543db847d130e2ee46c787770dca084c2bc898f03f6077c39586d09b1f4f4456f425783ee008c218811b183e4b2c2bb8b890af2095c3c78d8f00e607ec36890d31ff31ca47fac1390bf1363e7b087b71302363c80190a30119363e1a793a284af15e40fb80230862046c60f92cb0aee2e249e8880707c2525436187b712fe2de46c7931300e61cb40ef821304ae4f1c6ca8b51067d363e03783f705c24eaa5c4c11b00f601f43c684ed292615e43ff85f90e721b0c40988df209d164e9dc94bf26c9008e01185930862046c5c48ff50f3215ac98187b7130e2ee44c08c65266e506c6c74ff59712008c2c984310ad61edc4c093031c7f2514632877702364d146c791d92662304c61186a11eda1cf48fa4d8f8fb21ce4368820126c92e2621887090046046c2b8856b0f6e26044c38c6517724ee4a5f94bc96fb177c8f840238b261ddc5c48b410862008c3848a970f6e261c5dc821712fe2de40fb878d0f1e294c0ba8ac914b2277c2b88b1506120d4c10e8b7d06861b941f19402971315ac21880230e12164c0fb878f0f1a1ddc08d85710f6e26044c3897f18ca390c5dc8b791b1e25843688105248a2e2439a84e90af217b42fb807303fe08040328f05292e4df43ee83f103560e840cf842102e6042c0784d8f9ec2023c007800d24a2002c85088d3286e)) (q (ReplayFast.packedGroup 6 0x4f1471f8947234608741ee8ec3152537fe5808dff15c5394611e80230d7a1c1c382811b1ca215c415a880f0ffe1e3c3c685771f5e0fdc7e786d10af252c27d7c2b507c20164396800d001649447d7918712ee43fe23e821d21fd39462b8823d0d7a45ac3bb802302361c1c38290a1159e2b547288acca2d7008c3ff87c322d539462bb85550bfe35e439c86d1040239427e5cad108fa24b47e5863d0d4631dc2d38bbf0dc945ae08d8807278e5252850c811255a200c3ff857707e20fbc3bb878d2142003400592511f5e235ca1b89a112ee234c015847d061208742aa86e51af2251c4a68755185a31944b9885f2356160c35186a522d6169a887cadb159a4d846ffcafb1bfe2bda11ec5710479431e8878ae09c73431c36e423d9c72008c35e87070e0a08f28f8c5310a0e158271cc0230d7a046c71c8ae106c64f1a416cabb1502299423e821d1a7620b4372500986c62d6271cc6d1041208047c384ed266e1e74a494d6988aa2bd235ec57100461af43388d6913be296459c8b05162a2d3c40787ff0eee056c8048af282b7115471c8cd3128e1d443a7815aa01328b456f4d698d7a40243b58055203a35a459d501d80460ad440787ff1fea297c5e68ff90a6e14f480e83670f9a2f8c917915900ca050c17c86870855407638892170ba647c26b4d009004635a43858d1f960e2bd422a8d1ea013008c804934f1675402635e802320121c2c80e82b5101e1ffc3bb878f0f1a413c9698acea5f336c455b52d3959a1d3422a8cd315a1413e39694c1001e0034005893912ee39344d0501d9596008c804870b0d321d345838d7315e9402635e80230e22174c6b482b5101e44343ff87770f1e0fdc0c792d30d2a17ec2a3874d1af135a601186bd0e222b84516c5d322191af601186bd15922ce45828d590e162a5c51692f7168d35665978b150d32296450e89df15e6115423e855516de4dfc734863d0c7e23bc4768c8f17da2fa435b8e39054e35a2516c6bd00462d3c4f9cadf136f204440187ff0f1a4b8a35ecd5907f21af45168ac515762ae44f98ac1157e47643bc88c10fb218fc4cb899b122e24cc2d281790cf51af66ac8023136e1c2c35e8aeb15fa2cd48f28b268d7b008c4db870b06ce4aa46ac83f91ce240245678df117961af2804c8110ffe1ddc35ed0090d7a37c4595904f15d140265808ae3209e2bda4dbcd5907f239c44db8afd1be22c9a4dbc023255235644db9009113f227c4cb49b787f239c440883630ffe1ddc4db8df1165640749b549b796022a1c90f89b69ab3008c6ac870b25f22ae455b8ac108aa4e4297cd2a925f24d3e56b93179022200c3ff83ef07e21e34980c00b29194be69578d8c8d7b2c2c5728af70e9a1af2957c81110061ffc1f783f10f1a002c006800f296e50dc4bb8d2113414aa69548b3a9ab3008c6ac8acb156a4ab640888030ffe0fbc1f8878d1ec135660118d5916762b5c40888030ffe0fbc1f8878d0aee002ca154d5980461a649548d591b19227e34c889e9b1b0c246c64d599022200c3ff83ef07e21ddc3c6800b1ab23eba954c699160e2cc4942c74d1be147d66db8958a2a322b482250ff9a7603841a8945b1239436618490fea1a306ec2eb812d238a06642124caf88aa0ccc19880a903c232ba851c1d9007125565468b0b08fa2552827ccc9203b487c4a3415b985a16040ad85849ff301ec030861109ca050a7e5c859177233245664fbf8f1a1c4a159c2b30572109a7dec3090d3221643d990a51772115c22786dd0dbe3b4c2418223177e04cc5b1491f8ece51f20adc15b123d35ce22a931696f73fd45bd4ccb86962aba4aac30909433f2c6c14023804625542508ac7168a35cc7de870915e215c45a5873d167e1de43508b13199611f44a38c65128a1c845a58c230706301a7dec02309424e827d2c0e11eef0d441a14d7380462554a5381f693f71cfc6a844a192aa008c0fb94a712aa046c01181f7169615dc2b58579160625f42508a9513f61ddc3c6878f1fd22b743968b2d0bfe35cc11992af04023c1e39581de93f7008c2508a950ae22c4c2b58b031696255408d8b3f03ee3ddc3ff880710261034a4a8b2d278e17fc6b9878113f5128601185770af225f42b88b131696255408d8b3f03ee1c240fd8af10da211f425087770f1a1e3c3958fe903be2584109899712921b92250c9550236008c2bb870903ee1ffc56e84a127a13a4e1a58caa9ae72b1c59f8a551432276c5578ce70606265c4cc8df3129225d472185811f9a160c10b86a3208212245c249fb958e0c2454a8b4b167e295450c89db155e339c1d3834b132e3ee49cb891712ea02c41f28d728943204c250495580462cdc7498b450e762b1c7838777167e1a6438782370ad615c45818b13061230f44ba8c0710b2429449c896512aa120c267845717ce1e9c770829f13f53a4e7bb8f0700462cfc59b8699158e07dc3c6878f1fd20df45a5874d0ad61cb47498b029e4b2e642f6876527d13c1e01181f71e4a3ddc783880d0ffd3c1e59b8b450e762b1c59f8699169615ac3ff8f071605355605c8d549e4b07dc792837d1eef008c56e4f2580462cfc59b8699158e07dc5a5874d0ad61ffc5818add1e0f204c749cb2d1be30c2412b4ba1932e227e18489748e270fbc1f88fe884af17fc6c440238046095c44f811b0e263fd4a0a89d91732) (ReplayFast.packedGroup 6 0x202478885930d7945ae40488030fd63a2c6a451518c3a2e6486182bb0fd914c60b181691ce617e4298869299a7020c0118cd3228b4f2c57050a19f8a247c8615093818e31ba822cd990c26342c6248bc70a2634dc0a14fcb88564e340c7806e99a715c46694e6f95662bd454c867714f9334e669808300463f2c3858b43167639bc5704fcb99a6020c0118b3b1bea3f2a737c699102e3c9c559824715962c5c7378af4a073272c5228ae902b62c2a80ec43515853f2e5658ab315322d2479fc303187d3a4e40a86131b321fac861850d0a2634dca554df59dba2b826a4d3130285334e0118083144f2b842c9cf53102e0d8c1e5889722be2e62041c56b01062b0c0118aff0b26334c5558a270e0e3cfc2b88a91161e0d2c6a482b5101e0f843ff82e91bea297c29b8ad900b2296c53a4df58f1a3f2a6a4caff16820e9c1818a4d1422274c9988e0d1f72265c05880b91be622ac6fa8580944f020c5618b4119a62aac1d3859300462bfc5998a27056a203c3ff8e930e162bb422a901d0f1a352459e501d901e1ffc1748fcb811e1cb456c4e938b26008c51382b5101e1ffc174808316662b0c6698aab06062a4456c872d011e30fc3c68b3c9ccb2ccc55591a31521334e2c980230106334c08d8e93056a203c3ff82e91cca297c7fc853715b20d8c8ac923d00c939963c6808f1f9e3992749c0830046334c79f859316822ca499885551d262cf439e8d790eee1ffc4088ad89d27008c0418cd31e7e2ca42aa8b412662164c08d916b0eee35e439c8e658da2080490d4cd38046164c0418b3319a61c2c5768e65056a203c749876b00aa4072749c7ff05d21e3404783f115b1399657f8b412662372a669c0830b26008c3888a27101e174c64b8ad8944f020c2c98b4116661d340118ac32662289c7388d96944f4cc45a08b330e9a1f644c88ad91022200c3ff878d298122b60588d068b27020c5a143dd802208f60fc8dd8810715ac01185930e0a22b42b88707047a020c15a880f07c21ffc3bb83dd15922bcc54b8b15156211f41a5821d228a1b921eec0230b261c144568571047a1c1c0418d95056a203c3ff82e90eee0f841ee86bd0f323fd451380590a7a14dc8ac81430bf64dd41a58bbb19a60e9c416c82d156d2eee2638bbb2301334e1a58db31f3a334c5344db395c629ac580847d27690f7601187050ae20ad440787ff05d21ddc383811b0f1a15dc1ee8ab71ec220b40c785d7214d0f7638382b5101e1ffc3c68db31b2a0ba41f08705074e0f741fb8fcf031e1b4485381e113aa175c39a84e90ac21a4c2fd8acf1d262a2452d8a6087bb1cb402c9251001a002c1ee91869b67386454e4a27950a2a245138a9299a7454423e8c0714ed0f764d0897722a2246a041c23d0046164c38288ad0ae236540418af3162a11f456f89b719a5020e01185930e0a22b42b8823d1b2a1c1c1ee8db321422ad41d385710046428456a8acf0bfe38344cb899b1be622ac4788917129224cc56680830aaa19fc0d08a83208a299c0268e650f861f0481c812e9ccb1ffc3bb8fca9b6715c401190a11539334e6038b46915b15c42b58b4f047a008c2c987070e0a013498788ad14762b82456cd9515662b2c58388ad162d28ee40d85d703760dbc853807b2389289e3508c50915b0e9c9e48af5153222b453e45938ad6164a512c34b150527ce6ca8a7f256a2eec8c148c3869a424a2c9c571047a36549b080230b261c2c4618b39152e2ac44f98c3f168d230e011870b1b2a230c5478ddd1475230e011870b1ada36543a68cd3144a200c3ff83e10eee230c9d84a2590222892461c74d0d321c2c7328db3214a25d461e89730ba6518c01088c3132e24e44a3940f18fa00c414a92b5074e33046f587e1144e18247de813511d539965518e77151136ce4b989470dbe095c8564cd395722a8473b8a868b274d84011859313be296459c8b0515e62c546ac8671101e36cc0ad4593847a36549b080230b262bac586847d180e28ee9a78b348b274d84011823d0b261d347328abb15722adc22a93911476334a732d3a1159d28ee3bb8a3a8b274d8401188110ffe1ddc3a6859315764be455c4593847a4d8401188110ffe1ddc3a6880307e20fbc6ca8593209e14f429b9159028617ec690d1e90d3234844ba8e65153d47a655093cf074e47a22c9c699255e25d44b98997128e164a9d8cab51b534e7c3a686991b523a644cb8d45129225d463e86df060608e453f53ab801624a2512c74d1b52265c34c8a2512e94e863a686991b52265c4c88d451c9a51c29b0c02326c21c2c11e8b4f1b2a4e5e59d86990e9a2c1c57a937f88aa42929b0c23d169e4d465658b3b15324ab655991a38696282a68fcd1f1675443e17282349f5f01eca024e518a321dd271fcb3b1b962bd271cc74d1ced08f62b5823c97270d8c35ec8030ffe2f8c52f468786c6396a123c779169108f601186bd02361c14383823d0d0e2b245798a9713e615c45a38b1527721a843bc847d129a253c4a4885f117a25a456f8309043a34ec4088c9714f6200c3ff85d707c22cbc19f85551c72091c3d487390da20804a0a4687847a008c35e811b1ca215c41ee82b5101e1ffc52f8ff50a6e14f45f18ff922b20d8c886922f00ca050c104868717261b421eec0230e0a0f74408910e87bb008c38287070ffe1ddc6ff880314be))) (q (q (ReplayFast.packedGroup 6 0x111453e80a917161b2442190d3008206d461b8af50aaa513a61bc5d91c2130c66ca8b43160e2eee598936316921a8412b495b9b2a028442e80831022200c3ff87c90f9631ac68983e107de0fc41a4836f0bba256c3c68c3692b70dbc02483490eee36543cc93750a6e135c2228bbb12b60e9c9bb495b86de0d2467d8c3112b533ee57d888b2092331a676cb07156635b453e4c5186de1f2a61bd499001e3864006800b230e50dc7ce89a0986b2b645688a67159a43fc541488f840e0d9c8bc41c396862d24350888e81432b8405081c310b9267634993fd0bf1070e041880f0f92174c15a87ff05d21af41fb8fcf0d921b2c9b6899c81432b7c56c8ae1156a2b3c0e180a115aa03dc56885ff137228c44fb8acd08fa24b42aa83090c7a18fc615cc071262265c33f87d920ae41440d387531e25301e6f98917129225d42c185a70d461a9404a8bbf10561b943c08b6281432b5404180a1038617746158ad114ce2b345418555206d028655a8acf0386217404180a101ee301c56a8ad10bfe4df44cb8df3133624cc48b8999135e419c22286c921a605345668ddf08fa155431e863f0cfe33b43c086d2980f4e7c4118cfa81432b3c0e1885d0bba02844de4a2584022f6a509d36d1367384c4cec1050e69242e1b887ca8387070c57045ed86d2412a0e1cab510ba020c56781c313d20d2448585ed233e2a749598cab1e923752485cd1b0ac614dc1eb45ed89b6137485e854107af2f8c40341c390ba2b3c48585d90f8a02842bc857716b22652050c083273e15e42bb80f1136602841f08a67100e42e43c7808d00e6070c36590d30e5204e42fc816b033d070e6ca81e103f62a7456a85ff144a30d2050d39f136602842bc899d1b2a0f5c1c2838704de04c40e1880721721e3c0468d95133a4e7c1c3813101e2020c0cf81c502d617e439486c9088a2b542ff89af19524df20e1c7f90e6e1ccc2f690d302e6063c0e149b39b2a33ec4cb949d12e92676437899d25664df24b0c3712095242e42e80830f96200c3ff8fbb0d7a0ba456783f7031e06544858367046615e42bb807304023c1c365490b87ae0dcc2bc8577014201cc0fd86cb0d9e434c4b0844502e6265c2fd890a90bb020c42e8a131366318c56f49b394262d0442e8083162a301c5a7881b16721a643ff89b318b21ddc5798d9518a1301e56f8a1390ba020c6038c6310ba29fc603885d0b7a284a603c85d010630dc6908b331a922c34575847d15820c249cb8c07262e2cd26a4c9b31675348642e8c371036020c6908ac31572353c5658abb0ffe26cc3bb92f89a43348457f885d186e35245768455010636346d4c81b0bae3cf26c6caff1036020c53a8d6d18b22aaa6b6c309074e0d346184d49810626cc5a14d2190ba30dc40d80831ada34843e983631b2a4e5c15a87ff07de4eb429b904e9a431a6440d80830bae1d3444782b50ffe0fbc3bb904f0a7a14dc8ac8d490bf631646ca8d209adb217461b881b0106174c3e9836306da4d444d9c81b0ba61f4c1b7836d00920ad4689872d07de26cc9d684d90aba003c9ec4c3795ae2b3c42e8083186e2b0c6a78acb1576203c3ff87771b622adc2e98d2b159530de56c885d14fe30dc567885d010636342eb8d6c9b1b1a6444787ff0eee4b4a6b6c7d306e20da457087ff0eee36a2695c80f0f9130de42e85d3142629fe4078ae09427020c3e449f381c20874864497186ae30da447caf5162e29f423e90d890bb020c83e8d8d1022200c3ff83e10eee223c5648b41160a2ce434c87cb0f9235642b8830906920d8c1b68a7b12e227cc42e88a71bc1223e83e8d8d1022200c1f0888f06920d8c1b6836f1ada4e14509933125b617fc3a68aa71cee2a32509cd6d1b2a284c4cb88ab1bae3994781821d14fe29841d38d2aa70b2bf45508a0b150d223e83e8d8d1022223a6c6cd8d15bd35665a085c50bb2356244fc89f1acd36366c68ab4a55f438c70651e98c7e2d8a83ed07d168545ae181834d1bc941f65a792a91595244e566891315b540e615c806481a3027c0b080d099a70dc43e7488f8f96020e2b580238106008c669888f2072202448f8fc510062ddc3f585770eba31bc54d8a5f02c64bca81cc023111e334c04188091f8a4e9408d8b9905723e0c35e4ddb86063e746288a68911f008c0418cd3101247a444786131b32453c15e904507aa23f40b19360911f020c0118cd316ee202440182e90eee1f54447870b0ae2376c35e83f7032a4d842fd8ad915ae2b3c81c8f71959a2b44734c47d0aaa39a26edc023111e334c385857123d2020c404880316ee1ddc7a9836d1e4e36543e68e7114be177429e916b0bf62e643f482f9057610ac09082630426376c57f8b3315da115483e488fa3d2020c0118cd316ee202440182e90e224abc6ca86bd07ee06549b085fb111e2a742ec8ad7159e2a0c53381ef1ee1223e041802319a64abc40486bd10062ddc17483f7032a223c9b0c80916ee1fac39485f8911f008c0418cd310121f341a491e9255e2ddc388857110062f8c3bb861d0aee158c25193db09aa00f454e8ad915ae2a0c34c821d03de092c4478d74a69f0c0c95acad7187e2a0a957c71119a6020c011880910062ddc7a98d131a163c9c1f88a5f0a7a14dc8b58b990fd20adc91e87c706de01249c284d4a47b1f3421585d9037d47a6041802319a6) (ReplayFast.packedGroup 6 0x281e8d68acc924f371c53347578a26158a297cab5159e360c56a42b38142008c59f8f1d1a421d5c34c8b370d4237d45a58b450d4a1a8c5a68ac7074e19c45898a1913b6204c50380f7037641144cb88f1122e252415986910d2617542a38af108fa34d42d384af030e03944178b8b124e210c32080410a5e395a159c8130c2a4b2c8698b890e260acc3654a07874e0c0c5898b0314aa276c53c80b71b821cb4070834d0f46295c45386070c12281c1f18cd50eaa4492437c5fb2596160c7e6829517091d5e6908f1d01421d5c59b89a30142348478e8ac706062d2c61e899110de2d345638303187a26441d39044a0930be41028a32a08b204c3ed873917121c4c401486f862649a23abcd211e3a0284563875710321ece8228d088eaf0c0c5898b03167e286452a89db16960e9c61e87b310b225cc49c8991117a21bc5dc89150e9a1d5c85e87e10c122e44a438bfd251e03941a38223198204d45b141b18baa06c43484f1d81422c0c5638b3f1626008c1898f1d0d321a8459b8b451a4215243ea93a50eba34bc82484350d92119c1028b9925f942be5c5887711b2353c27d855508b515265968a1914aa276c5a585ff074e1a9435186990fba265c4c8899b1be6245c45f8933135e3e3c7e68b8b105e20ac43b88d910e6353c27d8f1708b6169c2a48099251e330278ec0a116062b1c6908b2d16262cfc52a89db1b062d2ca1e8939120e3c744a38b4d274a2cdc8578f8d9e1a42f45c88f751f1942be50c8a55122a36cc5fe90af16c542f63a881f117cd42be3c082230dbd41265a58a13166d403e82891aa9d6300448244a578602295a3f4c7e91d6134661e4900e9a2b15ac68a4bc18f0e2f0461d8ca30ffe198c85749a39032268c68c8c48a1771e1c40787ff0c92194c400819d215f01bc37b807105c21cdc98f850d1d2941f61a080e701ca4a6a83cc34d247126968c789a49f2b40f47ca4275861209d2831c02121d1417e2dd90789bd30d8c6f44f1780663c5a827c05f268141268d3814896ff0fa45bf40a38326028a81bc28d236140360b792488fd31fa491a4fcf80c6431210fc6a5043d3f2e00794b69eef192c7e74e099c1242825dec3e917793dc69e98f049e93005493f4de5860637927a3cd151e8d3cf640991589e271e3c8314f0785f2514a749c30327d939de40991e29cdf146485d4e6586b24032708c41322b537d640c905e89ef1924897402589ee00920c5c18b2341376e21d9168808b0af40224dd7972235445b1821f171536ce48a8d8d8c7e26a26c1c3030bfe4aba519c36b1465353e6a186790cfe18fc0d34d498912116a697c75d0d9534860508adc843f1e0410f86de89c71dfc5b1443790be10dc2d0863d09c51e0e3c182232611025e04b942c9a1b2d7456e4a138eba1b2435eca130d95050e3ae93e30d95028635e80a11bea050a67dc37106d24fca66fce7112e530de2bb8bda82871af40508f0f0285289e286876e92170824365485d944e2c1a298cad515b62e4c56641438142050c1eac6131d2636643f582bd208a3a0429883d482871af4050885d228a028404187c90f961fac3f782bd0aee15c4745876f178e145c289814300f6128c4858e8106d20d9c8bd490b86de0db48bd485d8142020c30e861f10ba31bc672485d81421af4041885d19be30dc48593f2944f2cec58b8b43166239a457a485d81421af451385fb0d7a0284041885d186f30dc9bc4ced9cde2cea61bcb991ea60adc15d861d18920db4a408fcb04c9217673886bd10b92e4e39d90ae90bb36545678c3d120e160c53e80b715651af6050808310121f2c35e8f1117251af6050808310121f242b88b7710060ba41f086bd1dba0fdc0ca93610bf6187430f861311662dac1d08ce510ba17645678ad915ae3dc456a485d9b2a2b445678a9d14ae299a35ec0a1010620243e485710f96200c5bb88fd0d7a297c686836d06de344c2018537009217743f792a109ad02862b880a08387256c103826d04d20bdc11a40a1810602840e1885d1857206c62c49b78a1a1b2242ec083038602841b190f1169e020c05081c306c643c442e8b1692b708048bc485d8106217405081c306c643c45a18acb16622c1c4ad8a7d20960c245838b310bfe297451089e316864bac57a863d0c7e155423e8c2a92b70c2452e8a2113c6038441c88b521662a6410e8f76907317fc6168c6512e6160c82c86a30d4a02b45c5482da66229d4396cd2f1c1912a65a18c371775070e050885d1b2a256c4db80831b5236540e18af715762a8c53683a7016e0d3419188a716f22c5c40d82b518d60f848c041c38e5a070c5658ab301062c1c6ca83a71b52206c6768a7d088a02dc1a680e10d923ee425490d30bf62bd40dc85d30d21070e3968acb0e5a020c6d4881b26f2070c1b685d30fa51cb60418da91036365415a872d0ffe1f243e58c6b07c20fbc20585d3069220b43c68e19001a002ca4c800f230e295c4d0482d8eee20b41f08d9514be4dd429b883919f520b64168ac299f70e9c67d8f9d14ea29dc3508dda99f736cc57f4c319b06298252bc0b7069a295a4adcd95014221744ad89b796822d3c40889b718d62d1c6ee8a9692b7256c565895b162e256c5a1885d12b630c46ca80a1010630de21a82371662278c5108b07156617fc70689971be623c44ba92e51a86160c7e686a30d4a)) (q (ReplayFast.packedGroup 6 0x29b62ff892d150a34841848ddd07de2e047be4a07940e0c246e38ba51afd281e5038b391ab237da503c5ff125a4a145758dc70bb229ca493c8110d0e0d8c4d08b0507de20043c782dd1bfe10a421185d9249d22e618491ac8a5f2acc0508aa3154e18ec32e865f1022386480188010eee1e3c55691851b2a14bc9e58d0b1cae2aa40df8de90bb2396a297caa1156230f42ff89911c410ace56c8ab5056602445708a9d0a5e202478890a11ce114be050863b15a21ec42978acf15aa26e44fb8a3115be17fc4968acd0bda299c44fcdb710722452159cad905662ad22f4d33d15050ace0488acf15c2028431d82b310122b443ea85e9139629145538f1121420c245e58b2702b646fc574884186ce3b122f4ca9d1e2242842f48a8325ee2b6a2f4c3670f961c2c5668b6f15ad152648a89470b4a10565df8b8c8567028431d8adf05662a749598ad1124e0da4825889f15ad0ace5688309140d02461598121012219245a643db885e1d14270409182422b1c59f8b1316060acc04886990d422cdc5a2841510823b342a4875d07b64cb42f493e690832cdc5968ac713b618ec18993a5169617fc673903b14da265a048c121165a2b1c58182b3082a2d341818b130c7639d442093a5166e0b0459f8a1914aa276c42d8c3d1afe310c42f8939090616947c680909083360c5a5441595ba048615981210c92105456586490c8e192c31d84a910822d0a437c36d1d4121067998b070d4a1a8c350869910362c5c51089e314ba2d3c92e8b3b16920e9c7cd8af51a6a24546168c9520d621bc420875f21a615840dc86970bae1e8e3d18a7c9083206c7cd87b10626384c2bb84e926da411c36481e10e0e42ac02693c9069220b60dd85d7238912a63248ae0882b0acc090864916860acc090864915960acc09086490c760c0c2548613102a1fac3f7873915c24f2c6248513160e10544208ae526fe2c3220ac5d30d2e10543e644a98566048432484a9169d1a0e0708a688953192c32386490c762b8458384a90d0620b445c8b16905b1c1459d4683903618ec6d4882d06da1f4c34185d3009622e492882f7085201bc13548b9860621066bf847d15e920b61d38303062631c49e444a9860630f44c893fe894f01348e241218566048425484a71e662b62253c4a9161e2bfc5948ac30c760c4c38c8b4115b2210480e882d2076383445c899715da37cc48b89af094e1682420cb4115fe1c6431d83130cba197c408808f07de20043c78e71105a303462844a999d237ac7998acb19d22c5c6748deb0d320c4c21a8b070f6218ec7db88b910821c1c2548b4e9f6f0c4c21a8fb70e0e2d3c18984a890832ce496d9485074e21027dbcb3925b61cb45394f998eba34bc08287329bd72b84674c6a10c76197432f8ce910223c5c78e8deb1e674f2c76e8e709e3b2b146fa8f609e2f2c446fa92509bd720446ea86a10d3237ac1f788010f1e39c45a38c13165624b43968aef1f7629da6f5c00b001e51640068a53286e24a4496872d1a423eec8c34dd5a60a37d44d04ce98cbe197467488090d421a640468adb15ae1d743c7931f100133a6567863b156a2b4456f869915aa0c4c2ff937d1baa40ec4cb802114db37cc48b8f170b4114be34c8ad682430acc0908b430cba197c0478ad910220fbc400878f167a2bfc5618b2914da360c2978b4127962cca297c303287a30fc49c8a9120e21f445764121856614bc0908b1702422b2c090863b06260c0c6748973122a34d421a88b915e933a61818973122a5002090c8110cbe197431d8deb02422aec55f8f6107de200416e878f19d20dbc21481a11a664f2c72d8ac10bb22dbc55b4d33958a2afc56491d90e7a3f9c3ec4ce990220fbc400878f062629946748e571a1606fa674cac51592476439e8d331a85048632e865f1bd6204431d830314da03dc1b7812124a20fbc40082dd0852068467493cb1ea6396c7cc87390bb24dfc5724ce996162c546be8fb682430dbc67493cb21ba396c2ec871102423c74a2c412186de396c2ec8f530e724f2c408831307de395c17b880102421ddc517826319ae078423e8aeb287a24e45f34f1d8016003c0068d2116de24a2674c30310223c745979459074e0fbc61e880113221e3c6744f1d86de20446c192e31cb620042ec877719ae11f45794df587de2e02536c8110cbe197431d831314da342c7788e571bea494272bd3cb10220fbc40082dd0852109c1b683cd04224fea6facb85230d29b618188111bea2c2c58a8d7d24a229b41d383ef016e38347db8801132e068416e88ab1e6610a26facdf51bef371c53d4df5860625cc48a8d83179137ae4088ab913420c0c1f788010eee28bc16e878f1bd64f2c7a98d0b15fa1ce46fa81bf06de437472d85d902424f3c3888263128e07846fb4df58852109c1a4836d074239ac5434deb86062bec58283a721c6331a640cd4314f92686005800f134114be55a852f15c122e62ec80470e163c04336819b03223a3a297c2b3159e14bc31d865d0cbe32045688adf15aa023440488b91f762b3423e892d19ae17ec3bc87eb0eba2b6a45ccad716de2b342ec87d10f9a2a0c9a7834903de087456d878f10020f8478188b51172323c44a8bb91bd609243d092209a43002c007800d12ed3206159852f159e18ec56f8ad11012299c5c2c7a3190236424d0c00d1341) (ReplayFast.packedGroup 6 0x305c3d3491392263a82523cb33164e2ce45238aea9a670f0440487ed0fde3a2c5cc9151056247cc19548238f6a008c69988229d5332d48b7808c996b2e94006931d18a1208e08d87b50046132c9a68011051a208c4108cb51dc6077c754823305ca0b9c5ca4ea9960e1ce4958836707420cd46ec80a919c22cc46b78d599ab22ce265ac7b50046132c08d934d10460a340f081f903fa517c94c87391ca214345eb8ed50bf204fc6df8ec907422b7c3ed89971a8a2d0c5f38b3a90470a3400883c1236e4b041ce813d16d60cac8be945e82371ed401184cb15c234cc65a857921ea080472b870502361b4439c8dff1c5e0cac56a88231d422d02717c0611c5d208e2ff83a110461f8a750caf3106e2d1a72bc6cb0d9e145c6b88e2f80be1dc26ffcaff1bfe2c12711c20128d138661de8065027a4b126fbcfc90f95339e383888e996b42841e08ce71bee32d43f2861f266638ba65ac3c1196a31bc3b38769027a4a6463c85e5050e0ffc0ce807b1ce537de3ae93331bd71b4402a86ca8997132c5684dd5974a42e46289250873717c41cd44cb89962b626d9cba51b160fd4047878d09da2f5c90d4d8b974a42e44b7cc51011d132e3da802309962b8469988bb8ef22b6a265cacf11761ed401184cb132e2b544b78adf0bfe2b849c78d339a662dbc6984a7989da29e2699cba521723144046496f99ce2b82443d0b50521132e56788bb0f6a008c6f9891712922b844218ad5153a28c44fb89b919ce2b7c7a185ff1a863f3453384cb1506085c5c5887711b225bc23e8d350dca18f4443496f9f9a210c7c786ad1a6635242a9896f1266353a265c843146226e44b08acd08fa34d471384cb0dc9210e24093b28087210c6a8804303d6093a6c1cb8b11b23c8c6a485531c4625ba6bfc7390e7a2cac5d28b89190a5162699c6ad1da63c8a684c65f07ea200a674c1d90469339e4048c399f8a247c8de48bb91762b82608cc7718723042603c47d1a012e5e6478c2d1f1922ee56b8a9d180e1ed4011880919a62e5c7388739159e2b645688adb11762a0c71b893917da17a245dcad915b61de46d88acd10121c2c3e887cb14ce0d2418080e1016e2e1469c863b088a2ddc4018ff5179a0f8452f83410a6e22ec26b8c8b007a0402669d4830fd5301e54e8c0715bd33265b78ba514a632161fa8c50980f301c56b4c7196de30366068c5126022e965d281411909314609f8c43879e45ba606c3f3263a0fd400793aa980f2b3c56c874d180e265c95b4c078e9a1a646a28df318fa1adc56a89f7146217fc8314bdf8bb21c2c6694ba58f1e0a2c78984ef0e6d2dbe276878d14f32f5c9a247f587e61fd236ec69919921b747bf848108b129b65ef8ee0945b356c72849e98bfe0c046c449558ba61c143e946e18142192431d86e1168522e621582db084920e607394028dc32c5c5168b3b15ea1a6445c46d78142192455944a98ba627a2159c4a90141008e1598b4d0dc20acc0488aaf16262b1c4aa93a5167e29b435286a30f622d2c5818b2d143229544ed86d70c7618fc011889f152a087441c8a7915462e0445a8915068e169c5b7836112b52e062ff8c2d18ca471c4d74b6f958e29544ed83e3119a024c9924aa38c7e18f42ff859f01ca301c5c5899720b120e610e835101c220e445a8342913f0d7c85946d78f6217fc3568a1914aa276c4968af1113e29e436b836115462a5236bc7b1113e1a9435185ff043a1b5c48a891d122e319445e89311caa41443ec867913ce1d4c2a6834702664a3a36bc5ff125a1a9435185a50b42039436b8b8b11b241644cb89991be6390c6a489ae95db200c7df87fe95471c248594a6d96062cb45638955274a2d2c2ff8b3f143229544ed830912e630f448a892f128e241c4c885830152095c3ee905120ae1d4c1d08b91251a2a545fe879f1ae928362e383cb22a20cc24aacb3f166e1a645818b2d143229544ed830912aa20342e38f271a122e645a28739052a1de47de89731b6525561848b370d322c0c5a58d8b16592466103895b098d050e3ae93e30286046c36846e185662b72263c26d04d20b6411a42b38122028415984c71e661b841b1891916522bfc38c8b4312773ccc5a0865d0cbe2044878808f07de20043bb878f167a39c439e8f4f1af1246615980910dc2131c7998919169e024415984c70dc22464350869912aa24ec560495592321a84954893b814218ec9758ed51d9a0d8c382895b169242cc50b8245127619b4917819d0322108248cc6a10d323ccc3d880a10cba197c4088dd512324b8c5a38b8114a5246634380a10cba197c1b190f110223c5c78e863b12323aa43828955140f46fc6fa945892ab17fc4968f7d1bea3482493d4951001246652489cf141a2c9c96d892d15d6176444f8a728dc3131c0508aab0d422ab4559852f8cba197c4088e191702400a263c0a1098e2ca457f8ac31556164c5a08b430cba197c408808f07de2004184878f04ae1cf459e44c78a5e131c5658593098e2d3c2638b17098e028431d92a925d617b46e38a7c898f164c1b180a10c76197432f8811098e3c747b0871707de34cc40081a121c1131e1b190f110221a1c49386e11e2e2c546be87170ef21cf49e287d91082265c4a484c68dc320445038ea90e0a1b84536895515d11b869718a9727ca2bcc400821d123211f43bb8bb90dc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b440d8a472392005c635804d147617cc52391c90c8e15e499680d30bea434c5cac1b902e528ee40d836f21a127ce14290d30e6924de2eb91050e221f2248dcb43162e2bd459d8d3523be3932256c0170c764b3c08d80170c9615dc2bc85f50be626545eb8dbf079d005e08d8bbb002e2e5468f401782362b8440d8c6b009a2e542bc8a3b002e40245a18b49095a2aca00bc577243625e44bb8017123624dc350847d13e52e566578b0715c215e42bb897b172a0fac1f4925d09da42a46648bd6972b15e42bb897b051a2c1ca198b9519931ce43bb8cc89a170c046e04caf82362b846858caf09da291c40d8c6b009a28eca1783e107d60fa49288d21011e509c87f9186995f15dc2bc90a9195e17e2685ca470c2a4b2c869828522fa26142f88fd899a708246b84cc996862c5c57a8db1167532d636782bb0d9131c65668dcb15ad305e7b7839e98230f8461a4bc986e231525ddc8150c263664669808b078a46f42898bc70d261a34a0b85d703792ec61f6880297071d3459d4a8f93ae2854528885494eb14643b84a37846a09aa503c57700e51fa640b87e88cef2b545668a6715062b5c54e83010ced27a602888e108b5263626d84d90a1e158a4a5c37119b124eea548b4092331c1c1b3891892272c9c5749071165514c62988ad69177187c5cc8c6f1295046e2b8811a90470ae410843df857a0f7a1fec70b0f910e6e1cd898482371ed4011811b07fa2bdc587882310220fb4401892d1a12200432e8d7d162a37543cc8f17278a0b74710899712924cf4544836d0fa210a42118169037d208e1fe8b168b27410c3ee452f9d820ab21fec11b0f6a008c1fe8d11076a0d8c297881107da43c45de842304b64912297c3fd02360d8c3da8023076a0ccc05488230b2614bc5838b3116662d04998874d1b56160a297c82302360ff45838b3106c61ed401183b5066602a468881e10a5e17fc2c1890d175a217663e8b3a8a5f046c1fe8593169d0ff6411811b0f6a008c1bd852f10ba20441f6880316f6200431d865d0eee1e6416e892d07f222ec1fe8b29154e28245228b2716562cbc6d887f106022ba45468f6d0fa224545e448bb86f62bfc51c89fd01e62a8457e8b050fe22a1a1fec3f910220fb4401863b1ce20ff455589e916810ff640883ed10021ddc1bd893b06de0db445d8de91822244c2ff83fd151d244e52c891314f524ee1fc881107da20043bb8e711cb6108c21483b9037e3d046ac85d913d22a7a496c3ed10221fa63f4808a90bb208c2978e7110ba0fe45988b07169e095c49685ff0fb2265c6a28ab316760c6c35c485d960e046c3da8023102e022c2fd882315662cec42e830112760d241b6836f153228dc53e493b902e022c7a98b99056e0eec685842307d648f2297c82302361ed40118edd127620441f6880316de2e946648d0918e2362c31d852f196a003ca2c89a1193a17fc0058dc51b2200d4690918706de1764985493b9046046c76e8b31160e2d3c2ff87b500460dec5598b4316764a9c4f18a2114ba217418086990e9a0db45d88a7d016e0d346c88d431a723ee431e863f121a115c1d783ad099e2152489c3011b6e245464a90789047046c41183630f6a008c1da83331a220824612891310221a1c1f68d61022e37da489cb0702364f2c3da802310463444100820906c60ed41998913258a05045a780a9125a15dc4c6492d8bfe160c6f98997274d244e1da8a47182d222e3e4836f0bb9208e08d93cb1046244c4088c6b125a2bfc5508b01150e37fc180834b267a17a44a788bd111524b63da80230236244c411881107da200c31d93cb125a2ca45558b3d16824cc41808d910e7a29d412b836f127524b63da80230236244c411881116f60fb4401865d18d624b45538301140d24b608d93cb1046244c40887b500460fb4401863b125a17fc6358b8307fb1a842ff873d1c42095c4cb830112920ff25c1caad1efa17a4547cd9114ed24b66358ab1168e4af454b491396862c1c08d93cb10462acc5a783011775208e08d93cb0f6a008c411881107da2e946d98d092172200c8018cb51342294c007800b28b218eca1b892d1b2225dc2f4893690472c1c5a1811b0f6a008c52391c92846244c411811b0f6a008c1f083eb07d22acc59889e31442297454c925d0bfe0c041a5821d0a3a0cfc71588b5132e30b44b987d9105201fc7e686a30d4a2e0a523ca47151d32be09e90d292271ed4011811b12262a3c8e48c17a8460fac1f4934524b9244e14681fb148e244c7714a8f8ebe13a49a2932c948f1d7ca1c4913a1a64724731482382364f2c5a745e986de412a08dc11b15a1132e65a916f24a10a5e700833e82372b3c14b882302361ed401184cb15c234cc56c8ad515be4b3456d8e21132e25242f448bb964e2a3c59c8b35267a17fc701429789962b3c45d8297258122ee26583671046046c3da802315c234cc738829725620ccc0f082031c324b14030813f252e03440e08e8f148e0ccc05488bb0b06241c4868df317da2eb44cb93b91c4231f459e48bb995e4d5a14bc82302361ed401184cb15c234cc1fc8e7106f60e8456b93731176272c5048bcb16562cbc6c48d29179e3a64186830b089e4b0c14b48bb8f6a008c265882302362b8469983f907422b5c9b98ad906ce244c38588bb15be1f8c4cb89991a8a25247218c7d2442) (q (ReplayFast.packedGroup 6 0x206c6368cd30df21bfc24e88a9001a09545de882317c922a600a801100f20fac3cd88a899a733243e485d309392f960ec81db0dee22bc1cb4a0384f6358248cccd307bf005c9a68011002a280c37f8571093a0f7c006878b28150f7e00b934d12320f7a501c017269a280c1ef499589661a3a1efcc51175108362bb857900e64cdc2b8804d132a50bc41680630f46083468842119d7e39cc0308eae838b071400b821107be285c5f286f91a512f9600b8a1700fa01ec1e3822903b235bc9a18493010214dc5f28ffe9adf2f943674a1789da1e245eb43df84220f7c6d985ef13390f7e1ef92f1038926de2fc899d8c3a2e648de828185020e72108d345038b071400b8d6f0df21bfc9a180171ade1bfc37c8701136e005400881c507be0a342b8899d027e0e7481b86e903be0ae41088a17286935be1ef80171407246431c49b7802e280c0e285770af215c403989b69a3f15dc2bc85648c731b5c0378bcd0de107161ef80170af2071400a85710c7222bc68f86ff093a2464a054d1f87be005c0e28639115e1bc4037891987d62b82457c2e90f3518e67f58f25051a1fcc1ce813d16d507162bc8577266e1a2c0398edd07fd03c607881c5033d159601c803b0de90f7e2b883de89732cac48c8b3487bf005c57087e90af20f7c25c85651ae24d1431c8d29078d18e600a8be10fd23acc11491c90a224d0c2498ffe8acb01f46ad86f9078e159453a86cb0d92076428a82910c7115963c48eff1e72125c4ff44b987be005c57087e91ab615e425c8a750aca347c4578d298dfe4d0a457c8af002d347e25c8cd3802e280e2bc85770d15159637c86cb0d92332421c85150076472475b44b987be005c57087e90af2314425c8a2d1a3e447437f8cd289731be468f875f285d0f7e57080170af236cc25c8d290aee1a2c1ef876b0aca280c37f861517cb11146d54a039b664d0a30ac3c71d66472428d85371d39159603e853d0a12139429c87012392475c37b43df8aee15e400b86f9078e428c75983df0d9e119c8e444b995c236cc2bc80170aee280c34586150ed6159437f8cc90c361bb43cd82dd27f60b8c37083970bee0ed48e483b7097208441b6826a8acb2b846d98a030c2a1dac2bb85790aca12745f24615802e15dc2bc8a030d162b846d986f9023e1854050861b0bd204f43cd93fb05c607fc1cb80650742119c3648739160e2cc45598b4f14fa02dc6b74a0395c236cc2bc801718a22ea44dbc577002e4cdc01d89ff136e280c37c899c9b67205c0454dab960e2cc45a491ef169d35c64cf839b145935867d08aee9ab30c045544d33960e2bd45598a9914fa25c459d4d298af21e242bb8eff00ed22be30d85ef115e1e6a68fc57918a24474007800d007626da669c00f1339332637a86ef05ce1e6a5f2c0170d1611c4454879b0dc2034c9fd813d0bee0e5c28d903897533bfc3c5800c936f497ca05499d893a502c3c589a11a4251645298ba92601186e378822d03ba149430d48a98dee502c0ee8524873718748de8b990c3e2dac142839a89831f3c260826a872722a43b184e90fe60e4c2fc4955959e14c656b8adb0d3614c248ccd0115dd1b5e37a8a2f0ddd015e380849d17a6015a30ac6f91cae0804345411f893a047c5ed45098a7a14e437743df8af215dc8518c36878f1bc42a086f485eb3d249a242ab8556028409e8c6f0d921fcc23391bc823f428c37a40a18bf239cc28489b680af127401c86f4802f005c08d864901420ad41fa880f0ffe2f348758bbb00ae174c3e487cd0e0a34c42ae878d0d1a1a543b5861500aa06f408f84d480af046c00b864901422eec02b880f056a43ac2b886490ffe1ddc698878d07f2246202bc057002e046c32480a1056a0fd41f990eb101e1ffc159808d0a7a14dc1e3899c85670da45f240578236005c32480a117760ad41fa90eb101e1ffc02b85d71a621e3429e8537133a4b2c2bb93450bde343c0ff82810da20f7c1ce40578c920ad41f990eb101e1ffc3e48707046634c429b868d25964d140ff8056802f15c400b41219c9a2cea00bc11b0f6a005c664812105661b5c40d836312aa0bd2664c11b15c2206c00b85d310de332468883b506c62ef4922895508560ccc15681bb01a20e72664c11b15c2206c00b85d319920fac1f4925d0c8e15749d687cc99932b8408d80170ba6206c43787e919920dec9538b4e9993046c570881b1f36005a657d0cf1095291e350872087bf38bc1ef4a3b8c8e192c3d14a17877a0e44022850d0bf1246e5828b3915e62ac454b897114f524665678ad915a22b346d88ad68f47461ca1393011a4226844b890028dc3034c1cf4681802a3d62256cb07162e1e8c55943c78c221854965857919a5034e2bc82870aee01d200bc11b0f6a005c09082b30dae034c17ac6e11595034e08d87b502420acc36b83631036028432586470c7628ec0258b5912324b3c06982f5078e0b6c98f842b0372434a1e3c425084606e416e82d721a61cca17ac4010f3a285c21140d3a45e0f1c274875f1f0d005e08d80170c8e192c256881b01a61a0430892cb24ba0bd4a2b40d38236005c256881b0c76022c0698b0712362d3a069c0170c76034c9674a3b9b520dbc0dd85d7238a1c1c026482d86de20b2069c11b095a206c52391c901a634441b18c25177a0824922833300ca059c21540d38236) (ReplayFast.packedGroup 6 0x335e3db89810d364f7a2a4c7790d42335c240848314aa276c2a441e983d22b62293cb2928fe504a13bc56b159d07a6a3f8b8c81c736b40f487b71302323c39d918f0e8a1e5c2e5837b12fe33544c38bb9128a30b483385a10b4a35544808f8f11d63544071889911f23eac13b877b0a4d24062e5844f0e8a2ca45e58bfd07b615ec48085569e2339b4784c22d266d36fe2d08ad09a231c0c6884bc587e617d2370c7ef1b7e1faa293c7230a4e3b622f5cb990bd62f122fac5f50dc1244e4898afa84cf011c1334ca79672329c5a04cf199e2201a771c70923fd3b5653d912114c93b2e5a08aab22422b0a762c34f06aa298a760c20504c93afe37d8cb49d5b0dac75640d381a63f4a75bc5fb24153abe1fa813f21692f765a38b3925922ac211dc23b17ba0092293c52700493a861fc8c8f18ca1f6497f4e9d8a0213ec33c4e8fa87e2b22740cb470d362ce2731ce810fe5396620b841d2389395e3bc8b8d0f4e0a7c1104c85990a3fa2727c2091f05393631f88529c57214c82c4e19901a3ca24a9c2f912a5178e10485e29c072cf47308b32824b01340924e0183fe1b2a6ffcc6f00ca1fcc15c86ca9bef0e8499a4de981960ce26eac365216537165558b411b830d3ca0c4dbf9d1641ea513c2bd144d36ce9f089809b570fc40384d719e12312a6b7cd2326c9015636080549ac31e4c7488cf18ffe0fbc4124bd18f264672515d3f5157d15ee39d8a2a89d713ac26f8bd10c3608a43c8857a97a34d144bc89ff0eee4c047f48a5319e22f42699cb451656326c5774d299506468c54e4d1184561bca67ac9991c86334e56a88271599333621f86ee99671e441eb40f1827e03c2640c65d0cbe003a5e4c5d1179128fe5f183f700de28fa638cc6521f1310e2e68c82986f1a645b64c2f8ba244121fec5cd07f92ffe32e8ca0979f1c145ff4bbb88fa2db477b87810efe245448b8c65126241448144ba99022197c8cb4a038f1646724f8c49d0dad26765ed8f590416018c2364977902a1f221eac81507a9246e284843f0dad125e92389f088132ae455b8ac1158a115494943bf8e721b241fc42118f161cda091c017041a048c03d865f07ea04fc68490eb100e3a6c15a88090eee15e4204801507320e7c2b883a1042209bc0ee83bf01e222a424e86f50df214c45808b05179e2bf2204c13f07ea11c2091c123041a005c40883ed125a43ac40091d3056a393c61d863b0cb21974920925128b22684006800b006a25e452985ff1c42265c4cd8df3122e24cc2c18db71bbe19ec054918712ee06842ec81268247083400b81230cb2197420486ff092e186e00a800d093a1e4c7754497841a048c32e93370119102610681230cba005c30d849700160fcc2048cb291530da44f6461b801a4c743c9861a89cb0fcc8e94497841a048c32e8017266e003c2b2412389ca083400b868b0af2125c38086f90dfe01344548015001a048c3c88ca1142e2ddc40387c10f860fe43b5857101ea267448d8ba9025a2b5c5018ace975351940e04a03802e285c10687911bb207840ec81db03fa1bdc1ce92990a6614e41d0851b15be17ec67a8a0292370134985891a933b013409e8391038204b406883331237246c56b8acf25662f92454c0170dfe1be42728579002e08343459345001e516403889a1260234843bb8787105b25e43f4c69b17251a2e1f98e90892f005c24b820d001a1e441e3808103b230dc24b800d002e08343c88081100e0f1c0ec8b770a121a2c3f485f90bf631c456f47e9827a0e44195468b892e003400b820d0f221bbc24d80f5078e08a4040804d03ba2ddc2848ca109ca1a2c416813d11a21fa40e087c5024920b62fc8ebf07391fa609e88d10382049a345c5dd1cb1125e10680170aca125c31c8e91001d125e3c884970ddd13961068017101e192415a8ca11a6111c603c84ee850f15c4336420d838a0a1c09f819d18860714143819d027e196c03c820d002e13bc03c807b0f36005445490ed0c350a1e10681c5002e1a2c2bb85790ae20a1c7658a170cd90a1e2fa85710af215dc00b8647103611c41438c6d0df21bfc99b8035105a1e8c68883b5055a0e72238c6470c721b5c5d4864709ca11c2345c20d038a005c34587e91b660fa42f5936f197a267429f866909711a2e0e2801717761be437f85770af215c42fa868b050e191c9a14bbd845e0baa5ddc1c5002e12e49b7863908124d2a25cc53f0a861bba12ac4b91601083612a81c5002e15dc2b885f5041a0a1c03c819d073e0f3c0ee879b21dd0a1e0068287073e18e417486ff110f1274775420d8ae215e42bb8255038a005c99b8d1f1d961a2c03987010df21bfc1ff820c89df221c1cf44e58f160a2c39b8cb309de00ea238c64b185e002c2b2440985be0b8c3784255838a005c175807d00f64d142fa9214838b005c0e2825507be01ec5dd8bbd002a15c4570881b18da102437c86ff02461dac026882d08e213946998d1103b607f494c461595522c344b68a728bdf2c5c559896d14f911c630892cb0bde472414044099036005400b83c70f961f240ec81dd0ba630dc238876b0c2a100c20482bf073a4b2c6404615878e076428492e125961852272c4e51999320609e85f7199a0192638cc71159d2f966e58acc977b4d1412a491999022c1a1efca17268909560e2801707be246400a857115c2))) (q (q (ReplayFast.packedGroup 6 0x4e9487e83ed2602400c400873b0d360d3c3bb82cb10c2462c5c98547284e1114690870309ad03e607c81770ad6005c13f8c3b1022196456885a30ad618ec32e865f01f22e943c78177002e09fc61d88110a922ad436a8ad50bfe0c2443184770b4224543578f6517022b5a431cf390dae2b5c37f8be48b4703e40bb856b002e09fc61d880910222b7a2a4c56b02ee005c07c827f18762044567427f8ad6005c3c7865f0cba196417282e10c7208fc39b86ff1b7905de07c8ba50cb215ac13f80230a920df43c782c10c76168c5858abb1afa2c541848a0113861edc4c08989190e319443e89331caa1f6482886790cf61ce477e873307ca05dc137838c8b47168c07c8ba50cb215ac13f80230a920df431d886311b70b0441c87b711ab17fc4c0897f1312321c6168cd5126639542c185a10b4a419c33c867b0a422f4241cca591682277c41c8ac881771edc4bf8cd50b4212044c38bb917fa16940f380ba90c703e45d286590ad609fc01182c10c762ca44e58a45157e20e618487b7130225fc4b98cd50d4a168441c85a48b4703e45d286590ad609fc011854906fa0b0431d89bf147227f457d8af715fe2c1455c82998f6e26044bf8989190e319466a89331caa414482c85a3090626a4429427f81f215241be8299165a2d2c2b58b030bfe19645898a19058218ec13f8915125e16946db86790cf6039c2a686d31caa054c6d3427f974a2b1c18486590ad62c0c3c7865d18ca1abc3ec8b370e723c44399827f05be494c24e823e8dbb17fc4c0897f1312321c6328cd51266395482891f4853315242b580f906fa19643c7863b05322c2c6be8b1519362b949058f1116190a6614c87b68b4716a477b80e713ce3bf47ef45498a92168a2f5c75d25ea34ba2d1c56b0c7603e45d2865900461edc4c489331e5625fc66a82c1156a168c56889b915b2169418480e501ce23343528c3c8b4715ac31d865901f22e940118bc50f6d152656e87b70cb22b4414cc0f912fe33543c7863b0b4211dc775933681f315ac43180f9002e20448c940f990c6196431d856b0b4603e459f80230bd605e65a28b4b16062c4c59691e718ca152207cc56b0cb203e457b8b111616168c5878863058226d43db8981130e323c63289451c862ee446d8b8d274a2c3494f873b1b5a15ec22787a7148e08e414c854d11aa0f6a07cc5a30ad6218c160863b0dba2b8c5748a1516562cf460987b7130225fc4c48c2d19aa24cc2c185a50b4219ec07c848302f249da574c7b71302261c4bf89891772335449985a50b423cac293cc2d18ee319429391e716821a8478e8b4095c7218c2d1863b05821b749d287b712fe33542d2898912663cac2d09067130230b463b8987177239c45718b2b167a2cd45fe8f0d03ce18046e7858295c7218c2d185eb274a39c420accd527be2b0c24084148bd720341f783bb0bd61fba36ec56b137e28e457d8b01260a2bfc3bc8b73090612040eb93a5160a1edc39e8981130e321c63289451c8639547108c230e3e4d7430182a11b41075e3bc8afd0f6e1cec6d68981130e323c7218bb90b961e9c5c686dd053e08e40eb45a38ad6196443191950b462c4c2facb111a46236a2d1c56b10c6465432f865d0c762b8c2fa8b45165a03fc5a5873d0bfe1f644cb899b1a8a37cc48b89330b06377c74e86790cf615340a985a320661b5a386c44f121e09ea2d1caf114aa28644ed86d50e061bec54a8b3704f6113c0f6890f1aa2025447184870b4517d62fa8ae90f6e218c32f865d0c7615ac4c0897f18ca33542d084770dae465437d83f90e1a1f6460991d919ae4b6a386ce810e192ba65718863232a15ac31d8ae90f6d2b8e43191950bea15ac1f782c10c762c0c57d8b0115722c1457187b7094a15ac51c89bf0f2618ec4c0897f190e323c6328cd51caa4144710860310963c4446e8afd2862172a571c73d15f627f451c89bf15c609f43db8981130e26246328e43126641446118d5f0fbe1e9433e83a115420bb43bd81a1084240a41b08a6a8beb218c1f785f495d32ba46098d3295d326244998f2b12fe335483385a50b42261c44a898118ca30b46478ae923ce25fc66a85a120ce16944c4893305822bcc0ab855508f6524433e4ae988ee31dc3c982c112262ba45978f171a4e41ac23d8c230dee2a34304821306a6039c5f58854996f36b471b94b297a305e407c86d28e331c647014bc592fe33546df486390c62f142b580170f261be478486f0978b2b6c431856b002e19640918277178a18ec5e888a9156a2b4456b8a670d36371a5e8cab5159a2b5c22a9318978b2f146ca92b515392f163808bd090c73c4c32c856b10c62f1401148638cb2218c56848db9afa388458a4863996e2b6a05dc7b7131224cc4bf8cd51b6e039c0728b6310c6236c05d8cf71d3a116a65bcf13196e3c4c13b863b0f6e26244998f2b0f6e25fc66a85a10b4a26046168c77130e2ee478e8ad89baf1edc4bf8cd50b4a03940738db720ce16845b1885710c6239c05d848722ee33da0f3c48101ce03946eb88cd0ea2079c6cf4f1d97fa3c7220acac317fa105278ec48108293c4e7898adc9e2f1bf45e84f1395b619645688bc504ee18ec3db898912663cac4bf8cd5130230b4160865f0cba31dc2d085a520ce11dc55a830901ce03944b9869b0d4e1aa436b8ad710561bec5b1847b1599) (ReplayFast.packedGroup 6 0x2c0413e857b15f90b0657d8b67164d08864d09459001e0034690882d260100262b880350ad6002400b8e9105ca15ac00b879300f201f499b86f10dfe186a05dcdf115bd002600480bb1f61079e110833e817700d40f3878f017633c20f3c56b0176002416040bb8ae2079c1be80ba8a3f0f6460580f91c92134a0f3c57103cd0cf6566907115ad079e0f3800915760cf4587949f16210cf68ca8ad083cf15ac0048ba503ce0b062b885f483cf15c401a833d01772b44004c2c10ad6167400480bb03ce2cfc0118ba502f32d2c5a28b03165a295450c859d02f203fc8f3873d0c7a18fc4cc883512ae23fc0128ee083cf00d4004851f03cd10565c08cf285330d4c1a78355152e2ac46ea8a7a83cf15ac01a80090176105404181e705321d6c35682c119e21ddc46a87b7130230b463b897f19aa261c7218c6512022cac8e18ac520ae363424490510dc61b72480cc6523ce236e7b68309157d23565a38a5913be28745978b710f6e261c5748e43177218f4421865e90c72e0455f8d4716551d6e5948b4117022604977429995f62c1455c8aff13fa28e44df82c10f6e26046329059053218f472641e783ce02ec20a856b00120b043db898112fe30b46328cd518ee24ec83385270e3217fc9168ac11492403c46d8d8d0c7a214a38ccabf29722c9a293c7b712fe2604632893b175e2ce20f3c56b017600245828afb006a079c28fc78f19e110562b5800901762e941f984150a3e1ab416087b7130230b4632859f0ce6149c6098b470fb21f7446a87530eaa44ac31f86e38c7a2a3a293c7b7130231942cf87b712fe33544c38bb90d422ff43bc8b711bde210c2934673928a31945978d7f16562f2c3398a4707424c82293c7b712fe33548338981185a31dc4c38bb91c8640f432f85270b4919ce5978d7f0fb5167e5948b4123ce2cf228fc2c10f6e260463284370cb2147c5a3922d1669147e3db8981185a31dc4c38bb918ca1de45c691e703e62ce221bc719168110560048ba5017615ac19dcafb03ce2c120f4c33b0dc5079e5808aff147226fc3db873d0ef226044c38c65128a390c5dc8e21198e3b843d387a51086180c30282a10a3e368205dc009006a3582004c56b0b3a00240f4802301764e944e1817795b22ad4a4f8ada817715ac2ce800902ee07a401180350f6e25fc66a9067130230b463b8b79130e2ee4677898901060b0403c81e70e2e1e3c1be8ad9156a2b545188ad70d32301c786830917fa2b3420a8313100e0f849e68a83017618fc41a88ff086e0d041a489a9241910de31f86990b3e03943718437176d02ee4bf8cd520ce26046168c77017618043ad4415861228c46168c77153a2d445cb8b63251e27920f3c035082a2b6c1f781e6882b39c42ce856b00461edc4bf8cd520ce26046168c77130e2ee472182c10ce6218c5fe877916e237bc5c6903d108607cc32f84150b4919ce9ef8abe83d300d4004817705822e94339833d15b22b5451889f713722b7456d80e30f6e1a843bc8b710d5a261c4bf8e43177233545fe8def108607a432ec65f0b490cf61f981e7901a200a071ce710f6e26044c3897f191e30b45dc8cd518ee419c0718bfd0cb20cf45288b35155a19747c785a503ce168219ec7b712fe33548338981185a31dc5bc89871772390c3bc8b71171a210c81e81f30cbe16946ac9069067a41f20f9c7b7130e390c81e8981185a323c6d6873b0e8a07243d38239053e0bcc5c788a11f1e22040f946598f6e25fc66a8987177226044a28c8f1ce22c9c59590711201038e3db897f19aa419c4c08c2d18ee323c7388a4d167a2ccc555865920e2038a4e1c07900fa1e3c3ae93ea9353011c51f4437889e10da431d411158519ce1e080d28cbf18fc41a8b6311c2352471e867305463dd232eca5116562cd4556863f1f1a2d8a32cca4d167a2ccc3a28b3d16522ccc555863f0c7a1e5c7c7885482ef00242b582c116062bec57f8acf06fa4e940eb8b0081f3302c93840098b3a0b0403e80351d221a2c3c9919505ca15dc8ea8ad715aa28c44fb89b9156a2b7418487b7130225fc66a80f908ee1684013863f0c7a039400440f9847e4e4c4b940358ad618ec32e865f01f22684640806d001651640068035007605dc00b823f12f2168c980865914a650dc7108dcb23da266c690844512661bfc43146598cbe197407c800d1902002c01d81770ad6005c2d1930102463d84036823f12f2023487e919120063cfca1345a38df21b5a0bbc65f0cba03e40068c810016516432c92510ad618ec73a81770b46294ca1b808f0ad62684006800b11ae234c015875a90c73d7c26b475b8f6e326c4c0898712fe262471e8c2d1772335449991771d3a160c2d285a11b6e3f8c33d80e70906054c36981e7043e3c8a2d1c0f90cba197c0bb808f1cea51642b5865d0cbe268432c9251001a320400588d711a600ac31d87b7130225fc6168cd50b4a168404693a521fa4c048018f8f03cf0394241848101ce2edc3db89871772260461686991e1a079c3c0922082ef03e473a856b0cba197ca2c800d1902002c01d806d047e05dc52994370a93002c006875a82ef320432f865d00160034036803b047e25e473a81771ec20c24046827f801a002c9d290fd2602400c34d834f16b905de32f865d1902002c006806d007608fc4bc856b134239d401a808d101a)) (q (ReplayFast.packedGroup 6 0x31947218b7920a241643d287af0efa2e3c429835313c911c634d914080bb15ac5828b01006a1cf400489a107e2201c401877708e22bf469385fb090a028468f895b04020d84068805c890b1bf437d8a8704fa0d4c16544718ad63c848a0444b806a00242b5895d076a1e440eb89a087b71cf4550939d0f76448455c89fd147226fc1f680f3100e2a1c3bb87910e7a26840ba926e8623479439e8a6c810f021c56e41d7827e0fd41cc40e38402347a043c0030ad6021c56740dfa4f647b2043c7b7130231940438c13271e2d1a043c7b713022b5463291e715bd000e043856b006a037c1ba8023274a39c4406800916f61edc4c08987191e32547218bb9062214740018a3d14022bdc5888b0f161a4a7c55d80e31b5a0d3c7c580319faa23aa001c56b0012021c01a80df274a39c44068b7b06ea008c3db898717720c4428e897f19aa2de44c080030062200c1f08375158a0c2452889d7101a1ffc3bb884320fa0d241a78a0d155900c63db8987177239c40188981038207cc3db898717721e0c0eb400395fe2ca40018ac286eb20345d84311a4a2023c4d09459001a002c007803103e625e2187c42d19ed0bd685085fb17321f942f18e3c800725146478b3d142229344e98b3319be172c8388311061e113c4158003105e239447f848707b616843be863f10ad037e56e80df15b509d6241844a81bf021c2b580df15a22b3c3db80f11302070456c81f38f6e261c7218779207a1a844bf8cd517722ff44218b8d16e226046168c771b1a088c5df8b630b4a220432f873b1b5a2e5c72b41c191b62ca206fc0df15a1038e6f78b0d253e1cec6d69071089e395c24288c71109037e07183c1010e15ac0e086ad16aa1efc3ca8981130e25fc4c48e43177233546458acf01e20bd41e08b29148a2f2c9b594130d42210c5fe8fd5040e2edc4dd833101520d9406f8a708383021c2b58acf0f6e07044c08987185a2ee463b8ad915ae1de45c6822303e5038e0438b510f7626044c3897f185a390c5dc8cd501c61ab413b8c77005e09d417acad914622dc43bc86a110862e345fe8223177e197213acb2925da2a9a071c56b16a21eec4c38bb9010e2b3c56c80e304ea2b5a13fc3f5100d09d63bc94488383196457d4087801200d4043880d100632841f683f10e263d84006800b001e0c2413f897880671df479b402f806600bc2d38a00810f2b7401a8009010e32cc0e0808d04ea2d4417a883084eb09dc01a8009010e32cc0e0808d02ea1eec4c3897f1312390c5bc8933099a2b444fb89b915aa2b6c5188309187a1a9c35482751e060d0410980e508e220bc5c5877706ea0bd454182190c36215c30a854d0c7a180433c437586ea14c410c8a8284eb2b6c18487bb12fe30f435486a7146226e44fb8989126633544c38e43130221f461681750d5a0f841f188070eee14c417a8a830af6236430d86150c024aac89585831a92053c0578153138209d230dc74105e21e9a30ac9fb1f2915ee4298b8b01ca4522298cadb06121eec4bf8c3d0d521a9c51889b913ee33544c38e4313023254616817506ea2a745418f8f1ee63ea47ca91490e7e32ba266c087156911c62bb91d485eb1bf445d90b105ea02821bac6fd1176028409c8c6f1cc637fa17ac13918dd070656e808702532b6c56b8cd7156903c6019802f004e280205fc73b0af61e5c3d382c71df9021e004856b01e20f841fa808718721fe403891c105ea04a405f8adc825315ac1e08577268a08045ed89bb066201541bc90930da102fe82d897f16f20dd402685db15a22a744b68d6b14ce035c91f91c5261602fc0e0408781e20fd4004861b010e03c41fa812908e215ac2668ad715ba1edc4c08c8f1a62124c56d83c11b5a15ec2e581e10a8e11144dd833116fa046408e84d4899b2b5c56e80f107ea04a423880090999021e56e8ad70a6203c41fa812908e215ac5678d3115b6124c28e83c10f6e261c7218981128a323c1bd877d0d361cec6d685cb0e8a463c0f08445089e2d4c4dd833101520de46bd811909aa4d142a381c70f5e021c14f8d2d15aa1804028884f11fe2274a28453181e20fd4094847100122b5c266c7b71302323c1f084cd16a21edc249897f16f21bdc10992bf153913361fa931d0016003c80194271c6e25e2238c0090e060202094c0f107ea00242b581290eee1e4419ec00b044104a656e856b159e04a456b87b71302323c489898719de1bbc23b8d011599095611483c6825315ac2ed80f107ea002438a812907822b3c12a839d0a5e26ec054833c878b115467b433d867a1edc5a28b370dc61a6c39d8d38867b260464782fd867a2b6a12ac13d0282070496a825d04be0ccc8e280d0825300d438a856b0bb603c41fa83e1001215dc2bc807101ea27fc11486f708ee14e44db813d11a20e540e081df03c209740948add0f6e261c4bf8cef16f209546d6861485571a6c6e4426788a22152078c035100e1e4429880f10df60aaa078c5310af200d440387770012186c09f84711d5e26dc63c839f07320bf426f826f03b607741d083c501e21d6c13384cc8eb71c0c266c4cd15ba1edc4c089450e461cec56b45318af215dc01a88070f22200c004856b0a62047c02a808d027e11c41cf839903b61f9c3684531806a201c3bb856b0a61186e3c8808c8a6314c430d46e395e2115459b461b9606) (ReplayFast.packedGroup 6 0x96476d414f861228c44dc89f71e060d045d5821301ca299c37b8477093a12fc26185a10e06049c31e8a830152085410c91290b0903fe00180e386fa09da043c259262501a601a880680bb000c004805d16de321202ec003001201745b784ca80bb000c5b794a500d200d42bc800318a215ac004805d1b1642e440388031342294c007800d28b21ddc469802b286e20943db8e3d1302261c2228c2d1c862ee42c1848910863b4c05480870d5a038c801942f076a0ccc3af836123ba461c25280ad1e45038e1a7844a810f15ac4d08a53245a3032034c003001200d45b7806924a20fd40714069806a000c043806918721fe4071c39b072501a600180870f1a1ddc0348035001201743db8981130e25fc5dc8cd501fe0fd4071808e81ff00d4004805d12de3144071c843185a31dca2c800b001e003498082751b1a235c34c946b2441021e01a827f000629e401a837500120232034c0090ad601a43c687f518a22682034c035001215ac13f8a791341017674d878707ea0f7c03840038ad6000c02e8b2d160601a40118ac701fe11145a585ff16262d148f389971be6160c4cd8933132222fc4cc8e43122e1cf452a8a1913b60c246c682570d362cdc0578aaf1c762a5405f86fb010e2bc43be877b0aaa41ac3ef8b630cfe0bc40a98b90817f038c36740af9be63e3c05740878df637446bc406980ba000c2b58087167e2d2c5a28b1316062cb407f81790e7a479c034899912ae133c1884087800600d404383ed00ba2d2c5a28b130ad62c0c59685ff1432276c004880701fe1ddc3c8873d23ce3fa44cb899b02ea04fc6f9893316d22abc1808d431f1e3f3412b8f930d521a6c5c58877034e353c2aa8d8280bb15ac00185f500ba00d405f8083000615ac0a7433b99d228ca13ece7115862e8421b41c192b608d20a7c33b2942053c1ed92b9167a1edc4318980829f2cac0e08cf2817f000c2b585f50ad6000c043805d017e053c1f68579001209f41ed8447076a2da41cb813d240608041048290888f1edc2ff898112fe26246168c6519aa24cc63485830b3e4f0c414807f0fb200bc04280b1069e0c043a98b5d21b6212a1edc5ff07f21edc9748981130e25fc6478c2d18ca33542c191e71c061f8c13a8b3502b236342678c7d08ae0a94547427d96521edc3398980829f28745978b4703e62d0205fc33b15ed02be6f98fcd010a3e4c35484851716154c43b8d4e80bb017405780bf04fa053c2ff83db1a4e2c421edc56b00ba02bc05f827d029e0f6c223835306aa4ae45498a77094f1bf46ea44478bfe482c36a87bb1a5a26044bf8989003a30b46328b8116f2335449989af23ce1f6466386fd0df600bc0428ac50ea61d541d58a931a662bbc1848b9100a218f42238b5d0d564a3c88d43db8bfe482c6938b34829f272c5048a4516162afc595830908e22c9c1c0834906a6053c54643818e7a0c243dd8b5d130626044bf86a70d520eac1d48c6516f2335471086070a620f944f2427d84fa17fc6b7427d957e2cac6e08aa6817f02bc02e8035010e000c004895d0f2202fc1da81d728b2003c2ff8548817f00d41f68579001215ac05f83810bfe129c55684ef069e04fc3dd827d1302356c53a8c2d140e0f6c4d744a78bfe129c78286fd23da111426f813f09df003c2a444df84fa13363648cb514e9129e2ff87bb1a5a26044bf8989003a319466a893327861f64017808506023e9c05c87490e962d7442586a720e90e06004803528b22a9c09f834f1afe09f470e87ba817f0fe45b08b2b164e2a9c34d946e815f01740018b15006a021c5a38b2f001202fc1c08ac90612133405785fb0bfa180425387770f22294c2f18175061228744ef8a590ad61eec5ae898112fe1a9c354887d128a2de466a853104e21d0439184df0bf215dc2bc8131131e0e2c10083a106620cdc1b080d0894f15ac0018035010e017458a80bf07022b2418484cd0012201c3ff83e107e2103420991c10aee176c3db897f16f2129c1a99279152d129e1848b151e062eac1098a7b24ea129a057c56b000600d4043805d162a02fc1c08ac9061213345a38b2f001213bc3bb879114a605d405785e386920d4c54b814f8dfa42ca057c309143a277c52c87bb16ba34b44c0898712fe262435386a9185a21f47218b7919aa24cc2c084451c762a5c30d84890a6244ac0a780af02a60e1c4158e85251d14c64258d51105e15ec07282d089df2c5440387ff07c20fc420684132382176c3db8e3d12fe11145bc8e3b152e01341a991c5175629ea266ce8122810e0601a800912ba0ed43c881d714a502fe5a38b2f143a277c52c8ab1069e0c043dd898112fe30b464a887d16f233547c78d8d017e2b24747869b0d4e1aa422585fd090a0394058809b070235aa242cb8b105e35444398271074604dc1c5444b8f7626046168f8f131224cc7d390af0b0102fe597856b15620d3c3dd897f19aa36344c08c2d1f1e2de44c38e43191e00d400483ed12ba15e43bb879114a604fc05f827d0bf6356c53a8581140e0f6e2228c1684fb02842fc8e7300aa143460b84ee817f2ac45a38a1d13be296459c8bdd25ba23ac05f80e51ad50176043856b00062bdc2b58b05160200d439e8afb13fa28e44df800907b6112c55c830900ba01ec28e8791100e0f842388afd1a4e4704301860504fa1edc4c0898712fe)))) (q (q (q (ReplayFast.packedGroup 6 0x15ac0018017010a1e1c05786f90de200d43ff881100e2002405d822f03ba076439986cf0e7211145678ad515be26bc6548566817f368c56740bb8ad6000c00b80850f0e02bc09180351d3615dc00487ff10220fdc37c86f104524e0a057c5710ad6000c0918009006a005c0428e9b0f0e1ffc408807107ee15dc05786ff0de202ec989938309d215e411481dd03b21ccc3ba805f057a0cac0918adf156a34a456b40bb9ab628b40f18732815f15ac0018035002e02143c387ff1022048c74d8577001205e46b283f7093a063c11f86ef0e021f043e18669009a04b400881d9159e376433b40858ae2047c2b58003002e02140388035001205e410f8ba9109215ac001801700e200d404286f9023e00240bc821f175202bc1df8445159e4b1c56f40af806a000c2b580170012021408f8179043e2ea40ba86f9024601c45678ad113ee26e456a8adf15b62ad405d8567061247b45c089971322111449788bf017e02bc54e421f8df202045ec85a2823f00d400181790ad6000c00b80850df215dc2bc811e82f315ac091801717fe204465941538e023692042c07100060fe40428ba90ad6048c078cacf15aa2b6c55a8ad70d3602ea043d3bb065502160438085000615ac00b8009006a32843ff8777067a1bfc31c4087810a000c2b58123001238c2042c0030ad6005c0048035100e1ddc3c8833d0016003c00686ff0ac901c62b58003002e00d44048b77100632843c38087032a01c437c8fc5123e02840228ce480e3021c038856b0006005c01a8b770f0e202465088030aee15e40398bd3010a18749ed85631ffe15ac0018017006a2ddc3c380870eee2ea44aa408780e215ac0018017006a2ddc3c3877710123284004800b00da168c5f8822080e315ac0018017006a2ddc3c388091942200c5ec86e70ae206543e48577093a12d40388ebf17320282038c56b0006048c01a91351012200c00b8b770f0e15c43738ca10aee12747cb83e100e22ad2042c7eb0fde289c989407194ce2b5c18487cb069201a65688adb17561a6c860405d90be169a001c5710005008e2228586800700d42b5800300ba01a45968b0300463a6c3c387ff07c201c403d84ed133e519c39b87392956078c7aa86f10dee004424985db010e2d2c4128775237217fc206841301ea01343ec93c7025a4aea038c00300ba00d42b58069004600240788adc80d300d4001805d00d201c4042878d00121ffc85c8411081a054c04183e109da15ac0bc821f28ce2e2439b8739020a078c7aa826512b63c143dd8ecb0d9e26044bf8445185a31945bc8a2b135e46ba10fc56b000601740348071006a02140a9878d21721ffc206841102f213b43db898118ca24ec10f87190bfe290c3ec421f8ad62ae4a5c8afc82f300d404180090f1a42e41f084ed16822b2418493cd152e519c39b810503c609920a9c035000601740348071010a13b43c6807b0ad6002474d899f17fe0f84a3387370e7252ac2068407082604140f18f5527ae019437886f71cda49d40088f7108ee176c02680f5278e1eec0968d951302261c4bf8c6519de2de49368a3517563b54531408597c642e2038c00300e215ac034805d001200d404280f10106050c0a98d7d162a1edc4c08c2d2411054e2b5800300ba01a4038808502f200d400480f10106050c0a9821f01e2020c20a421f939628245228abf28b20c240ba87b71302261c4bf8c6512e62ee45bc8cd50d461a9410a80ff0f0215ea10ad05127ba403a0bcc035001203c42b5814325c600d40418153165e1edc4bf8cd504ea2de44c38bb915920c244ef8a590d5a201c3bb884302f20a6483e41798f6e261c5dc8843165e25fc66a82751c862b2450e89df14b20f8c716865f1071054e59484151681050e4df8a3913fa2bec57b8b051572268457f81750f6e26044c3897f18ca2ee45bc8cd520b203fc3bf8c4c81ff0c2476988430af62e2c11183e301ca0d1a078ce9b0f0e36aa042c0710ad601a402e8035159e02140418adf082a2b52042c00300d200d43c388250ffd01c62b5805d00d201c43db898118ca24ec0428abb29722c32042c0710ad601a4004805d0f6e2604632893b131224cc4bf8cd516f2261c5dc8c2d01fe03c463b871904ea050c0a991750bfe26bc3ee905702ea02143ec83a90a062e445b186dd0f3e087c184928f0446210c551834682a715ac02e80690a4d053e3c0944882872b249168ac081ff15ac55c8aff15fa0c2475a407180d2000c00480351d361e1c03887ff07e22092071c1dd045d01a601a800300ba01a4043c78d06fa0f5a034c06900060df45684069800600d402e856b00d21e1c0418087274a1d740a18d2f0d9236545a881e1088a1eec4c08c2d192a2b3c2c085fb20220e84397408780060df400180690f0e017407180f10eee1edc4c08c2d18ee25fc66a89871772390c4c58ad51b1a2ad41848a3115b22b5c13a8ed3108648841118bbf0d323c34a2e406980ba000c004803500d215dc07f814f0106128c7cc856b000600d43db898719de0174041837d00120fdc04383e115aa2b6456b8ab5180e0c2456693cd0a3e2a0a0a7c05d000600240a7875d1f320154a49414f800603fc034837d001201741fb808709d2063c6b2857707c205d41be8ad515ae2ad43db898112fe30b45bc8cd502a63c0c0a78ce282a72d4490688312186) (ReplayFast.packedGroup 6 0xac0018649005e2bb456e402b80e200a601780030c9200a45cf802f005215ac0018649127a021404685710132024438b87ff100637d413a89d10eee0f842bb82771ec2002c006808f0f6e235c469802b061226044c3897f187a319443e8bb916f2335435186a520a20854003889901fe2e2c033813504f20e22048c0030c9202341104085800619245d88084811b000c32480911006034c836808c81a7000c30984f708624c4a014c02f0052000c409807d16de01ec1fb90b8805300bc014856b0006204c40580850ae2026656f8ad1156a28c456789f713722b6418487b7130225fc4c58c6512e62de466a9051042a001c35186a5171603940138133229205da014c5710ad6000c0178813101602143248e9b07c215dc56f87870daa1c5c5688ab5159e00a45a8883106a61edc4bf8b7901321ce43a68ad7015f1bf48584099861226e451887b7262226044bf8e4318ca21f466a821520a2001c3ed887112120eac5c888a1015e1e9c17982c505860262057c3091f8e1e1416782d301330e3404c834680532b4418489b913ee28c468687bb130225fc6328b79042a3c0c014821301ca47548858ad6810b2e94754402f805e02140578bff168a034c5a5873d167e1a84001864903822b1c1848d890bf604a20e0c02f015e000c3248bb115b9034e5ff80030c92034c47e415f8e7a1d143868ed8810b00bc0428fe90006274456e40af805e01c669f8002805f15c412c802f00e22ffc28e80af0ad6057c5808b11158a2cf41848a51142a275c3db898112fe262c632897316f2085482880070d461a945c580e5004e04cc0bbc6d9251e0d1a0afc15f000619240bb802f00e22ffc58786a104b2020c0578085136a087c63a8a8906be070413f417795a2057e04280af005e0964038815f17fe05dc35080030c92020c0f48349043e09fc2fd81c126e24ea46cb427f80061924094c1290ffd07063ea85fb25964a4417c81c11d8107a635080030c923fe42b587bb16ba07a46ca83090aba48bc3bc8c750af24d1479e9441150105de001864901061f542b589d3149a2bfc5088ac3061237141c0847106922ccc4ad934482bf0964017807117fe05da094c5370a7a01ec001864925e6057c34940718ae20214001812900e2274456d41298252021401780030c921e643ff4129810a000c0948275a4a2274456841298ad6000c04282770c9200bc40180af0ffe096409489d11ec2003c005800d19fe0c2446b802b070211c41a993010c721bf4a134129956a28c44fb89b902520e041a48b5104ea20c213bc9a113a22b3a12cc02f0006192412c8bb115b5096604280af005e0964001864906f615ac5d8873d159e28c44dc8ad90ef21edc4c08c65128a3db47108c23000e291c180815d05360ec212ccd09000619245ff929d100500be2b88003102600bc56d4071801e002c0068978805f000c4098ad1015e00bc0018813156a1cf40388ad90d421de43db93111302255c6328973148e0e0c6114071815e00bc12c83490006204c55a8b51061220c403882758dfa09964ad8d1e84b315ac0018813159e26e44fb8ab514620e02111c5570f49075e17788528177446474187a4805f00bc001881315b5001e3a98006805f000c4098ad1015e00bc05d851d0006204c2b58acf15b228c44dc873d0d421de43db8c1b1302120463289451c42308c7708a470c12181c270829b1ea100be001881315b6000c4098ad1015e00bc2fd8d26805f000c05d8813015e1f540178b511062021403d8579268a1e440018649100e095411481f90dfa1c0c0ef84eb072a4bca017c0bb0f7625fc66a802f010a02bc0eb87bb130230b463b897f19aa2de44c38e4318ca323c03d9345038e1e440018649100e0f841bd88130e7a308c71083a12256181c518802901ce0384533822304b22a741d8820105420cdc1988d7b0f5e0454a36425980fe0c045ae86a70a61088e5188ad705fa32dc0408703150500a60148ceb0689075e001881304ed02ee05780031026021405d8adb1a46308c1d081d68177000c409808c815f02bc05d8223294202bc05d80030c922ec456f4223800619245ff8221a976200a05dc0030c9202ec47e80030c92200c1ba8d3101a7000c32488030c2613dc29e92f30722366205dc0d30006184c042864917fe02ec0058d9922ce17e45e38e7281a7000c32488030c2606549898bc726b102ee001864917fe200c1ba8d308123000c32484f705d2200a042c0030c92021408f82230ad6034c05d8221168a2cfc0488ac70d422abc1848c3d13220c246ee8c23152a0e8456e82f706be0fbc2114223a73232220f4c6a11302261c4bf8f6d177233541848ab708fa07a47134221810a000c324811f017605dc1f78802843f36540bccf6d19e5034e0018649010a047c05d80d329422d2a08fc7930ffd034e001864909ee1e4c47e40bb810a000c32483f3100502162b8800310262b740428003102605dc00188131016021405d8649023e05e40578adb16a21eec4c08ad91eda034c1808e8c82f34cdc10093fa823f1edc4c08c6515be37dc46440d393060e8406940bb87e6000c3248806815f000c409880b15bd0216001881300fa192434587931d220b942bb91d502522b72038cadb08e22b5a01ac34f1a9a26044bf8c8f185a325466a91711f1e3c3413a8d8d10a900260d7914c8007)) (q (ReplayFast.packedGroup 6 0x1fca1a3c1990222066c3858709002a0bd41a3838909aa302c2888b6507af2c843db8981185a2be41c9c3810b050e2617a801507b22f845b2944107420f5a0a1c14316050df65968b2f164e12f490543478abe13545f0868e85eb07e41e592d483270e0c086836b008e0bd403d80ed035e070c41e8193002a293a0c9c10d06d60bd40d7896b018e20f40768383008e070c03d91bb0326066404e837d098e1364101832f087e01942af85110a262d941cc89b30fe60d1c8788b24868f2c8c25e929116410bd61c1810d06d6011c1c9896b068e0e6c64182f5193a1244780854101ea004468184c7046a0784135841f081e20141c442f5821a0d1c1c1836b008e0bdc519826b03f216c417a4393870604341b58047019603040638107072602741be84d9091a03d21c9c01503f2256c67c800d01ea1244525437d813a117c917806505f20df21c1c10d06d6011c381844b07063274249834709b6030429b8c9f01e90e0e381836b008e4a1c08680e9033206bc039896b091e031c26d84d90a1e0446917909900c904361b580470bb2175408685cf07261c0c9438411022201ec22383a107960f7a088c04706d60e4c381844b07b6043408885d50bb232742498383245e11c421b833888e348bc681881d08550e0e1c98703008e0e0c218444b84560bdc13543df81d201cc2bb83de888f04341c9870306d6011c943811106720dd464e80e9033201cc210848f086f094437a4431892610562ac84d687070e4c381836b008e4a1c1c1441188224eda1edc3930b9e04342ea85d906d6000c1ed833907420f2c91783df0823119c71d43df87aa10543db8b4a87b717641c9870306d6011c94385cf0baa078410383df0796104417b825107b51046001870304d608ac20883f103363a6c96f8415897a2c6c9058b208823490404043df821a0dac19943dba4c23274074919b00e50e4e1b5810d06660e4c00185cf0baa17641d083cb07af3d741eac98118ca2c8c1dfc4bd0fb90e564c0898718ca2ee449d87db24422ce21c9c36b021a173c2ea85d907260ce41d083cb07290e6e38481c2872b2c1c5988b4d0f6e260463290e5169d0e4e1b585d9021a07841038d0307110e361b58d0287132d343db8981191e2d3c42e8b428707117c0528036870312f4591437d946e0dd603e807905ee09ac0378420868f0dac023896b09b613640da850f067b48bc495806485eb08d403e807905e90cae5a68027162d0c46001866710090bd62518013802603d2167c36b008e1c0c94382cf05a725ec2bb8b24859f0dac38190b31676011c15a8d0306664e545a783a1059e08ac92e85590926136c26b85d50b9e11145988b0725ca17fc64c42cf969e1c0c13582ed05ee1d3474c925d0eee45b2161cb4f0e9a3f9463e42b581d20a6e0d7826085330d6c18388e884ff1bec36442798a6e150c34a42778ada15bc4bd427586c63be212ccbc9009a03341b485d1222604ba112c3cb102e1fb2110c6272185087e85b89c5002d07ce385888e83d32b845598acb0606205c9e5856b002e2c1c9008c6d19d907060918b2483470894444888d105601ac31e847f0b4105ee37c83c723a905de0018abc826b28145208e2b157904ce5638de5155d04a63fb87f9033d034e3c68787093d028686986d1041208047c3850b00c902468fc914f02da31ba038c071010b000c5a64071810a0164001807113462d3a038c003169e15ac042805901420f2c31d8091000628845a48b31160e2bd43db89871772034c03881f716861a8463a86df03e62a641098b17184e196c32b82f724b901c600187b712fe335403840d380062bd45a48a5d06261ddc123877b0efa2d0c37d9013162e0bd46eb87f3029a31ba050c63b0122000c5a4934915662bd49c0830112fe335405091e11685028600180718c761bec0388ecd162e32f474f85a080e3000c03840999b1a2c5a048c00301220f2c25287b7131224cc79589871c862d245988b07193615547b485fb0c0219f43f987390ed21d9c3d287af048e1dec3be8b4301320bb451089e301ee068c02588531aa20bc454c86fd1bcd02669188a7c812312943db898912663cac4bf8b79130e390c4c08c9513c628845a48b31160e4d245598c9b0aaa3da418085fb0c0219f40488c7b0f4a0a8c3668739171e4b6411b930e81230c0404782d50ef61b4c429908b1bc20a946a8408f82f64082046c6a712e502160018b4d00062d3c04280590ad6184c40c88970ce2000c4f18a2114ba2d2459d8b0726922acc991869b0e761edc6d6860d060226046aa8c2d22562fda042c0590ad6000c2b8863b0f6e26044bf8989191e30b466a89331e5628845a48b3b16622c1c58b933f1b5a1694a0081e101ca0214559909b19ae2b2a042cf8f11d501c632b8495199101660018ae0805f2c1c6b48b3a80571b8c58140299b5a2d32001c02b0052000c324880f0ffe15ac00b8bff023e2ea46898a2f001600342d186f52322016437f87a306c6125a015c56b0052005c001880f17fe192408f812321760ad486f8071005601c40018029056a15ac4078017005e0f8485d85710f961f241a485d700d32b5c533830900d101c62b580030052005c85d81230c920f5401786f9159e0fe437f86d515b63d94566869b1ae500be2b5802902462ad2015cc050142174c30892cb0aee11b465a40298052) (ReplayFast.packedGroup 6 0xfc440e41f78076173c0a185d5028e01bc1b580470e064a1c5198cc306620bb47c383a107f21eac4b489671be631941c983bf1609050e0e1814700ca01bc1b580470e064a1c0a1838d018243f4247845f09ad051e0378703040501be0e1803b0b9e17641b5804700de051c38481f7067a019406081171e0e0bd4887811083ef0dac68183cb06d6045c0fb82f708420b9417482e107de098c0f08ff304f907de06082f521fa045c07483cb06d607dc198818b00f61e740f0827d16d6139c398427d96922d346d68b3a83ef030417a811700c60f2c1b581451af6096c21080a907960dac12d842b101a100407992c51db617ec2c18c2d0711051e03781c30076173c023814705f201941c680c105ea43f40a1845f0882135a0c5c80d07e210920a3c06f06d6340c51981f906d6011c135806f079600ec08b83750469050e1e585110a261fca037c06f026b2c8c041c003169d01be023836b073600ec2ec85d50b9e01bc0018b07169a2cc43db85ff130231945c187d880df011c1b5814301520e6c01d85d90baa00dc2e785c30386007413081a1035e01bc0c5837d164212f43db8981130e26246328bb9126604d433d81470c762c941f683b51192200c20f8082831703a41be8b210f6e26044c3898918ca2ee44998b23097a04d433d81470c762c941f683b5072e0ce440388c900161e34297406f806e0dac0a180a904c20684023839b003a00ec2e785d90b86175403780e903160df459087b71302261c4c48c65177224cc5918135897a19ec33f8b250a462c6c5848b1d0c7e053c629813480df00dc1b58143015209840d781c3067a011c1cd803b0bb207dc0f081f900de09ac17b800f131e25f449a892900ee3f2ca3d400f88be0a3c007406f806e0dac0a180a904c206bc0e1833d008e00e422f827d00de0a3e245841484fb00ec2ec85d5006e0dac0a180a904c206bc0fb825104fa0a3c40e8422851f00ec2e185d5010601f417382e501d6201a13ec143015207dc12881e1006e0dac13081af008e0e6c01d85cf0bb2170c2ea83a1080a1074041807d05ce03ac4028b4d0f6e2604632893b05862cea0fbc03706d6098419c84191465070e01b836b018e06d413041438076173c2ea85d907ae000c5838b4d16621edc4c08c2d0b0604362ff8b4e81070dac023833b04d500ee01b836b008e04ac68280a90196020c086803b0386050c08d80e91319070e01d810d006e3ab40d7804706d604ac0658703094e112c0078a4a8287050c4c6403b806e011c1b5812b01823ab40d7810d0386110401d41438e160f5a086c10d006e48ec13e804706d600dc09580cb01520d1c68281430006046c074828f05f201942ac84dd088a07da147c27d006e011c682836b0256032c08d80e904d628cc0ec934484fb0d1c02387030926136c2ac80650407080c17c8a32828701f401b8ead035e0dac02381430e161f4472c841f258228da0a1c083006e011c1b5812b019602a468283d6821b020c01b8ead0342011c1b5812b019602a4682863b021a3c0438487030e1603a41be8f5d130226246168933072619ec25e8b04821b00dc75681af008e0dac09580c11a0a03ac0e192fb008e0dac01b8ead035e070c68280eb021a050a0e1c1f924c600320a1c04706d600dc09580c1019600e45fd81430e1603a447d41438386292a086c57301d7199c001866c8107020c01b804706d604ac06080cb068e0bd422090fc8107011c1b5803702560304065834705ea43f41e58d0501065114032408388be13542ac87570a221fca01bc10d010615a4075834702860bd42b980368327146431841438286064c04180ed01d60dac023827d01da03ac1b58573006e07e4931909b080109f61f78c9d17ea15cc20391fb006d064e0a1810d068e064c385838301061c242b480ed01d603a4189836b008e129407b82371ce20e5401b828f03f2111423a932f07b211cc9318063193a0f6c1f686610526394c2a292d50eee0e84202832b128e355c13e91a887b739c45a686330a8a19343db8981191e3a8425e85b4872b15cc041434786d6031c0da896a8287020c07680eb021a0dac02381430ae60a3a195cc8f18ca0efc2da428f806e07e49318c9d092213542ac93ae8287020c07680eb07060dac0238143020e06d41478c9d067a117c01b81f924c50a3e03e914b002a117c11a8f0700c9050e041856903261c241ec932f08ea1114385838301da04341b5804712d602a4063811100c6117c04e81f924c632740a181f7960e33dc5a641438ad22fe4330924b0a8a426c19883f905261ddc1d081df0a5a084c1ca87b681070dac04180cb22c5020e1c181930e1603a4384810d01ae0dac0238083238a06840dd81071a062be41be8b2116121edc4c48933130230b40138477164612f44d78eab0cfd03a600181f68107064c3858709252e0e0c08680d706d6011c03d80e9033206bc0cd896b0152031c1a38477096e12ec251843f002a050c0418e530655020e14780830aee31e431740838bf6020c31783cb0b061094616880d0713260496b428f81e6020c57c414383320444031819b00f201ec94b868f16ca146c39c838906fa1dac5b4828f0e6e1ddc1ed839302850f6e4838df317da265c5148ca687130f2c210825b25a90d1e0cc811101521c2c1a3809d08be13542af85110a26141c5b283d70796))) (q (q (ReplayFast.packedGroup 6 0x1cc2348ee28a3708b477686f089d71b2c364820908d601921bbcbbd088d08f637d84b90dad00e63c384eb047d00ae380802b00ee0d7c01c8579047a347a01cc70118b22044592402b805201dc39c800b0aca434c01c83a100561c0462c894b1b5220441698b230fb6265c6f9851a85a71c0419e402b80720e8403b800b00521594869802a856b463c4e7402b8e720b4c1bb82b50fb6265c6f98c870b0a1edc01543778e720b4c05485b516962bcc59c87b71302323c1bb45b58e720b4c3ed89971a8a321c3db8b3715e20dde7d081e128190b4e581911f160900e61af9339018200e48fd80728073110499c80c1015201dc00580290aca434c16986ef0dee1c0411480390aee2be4590837719ed0ad65a58b05056a33da169d3390f0e0d7c19880c103f20b4a2cfc3eb072d15ee1f584468acb018402f83c9018e4a343ba40298aca00a43b18765246100a61af83cb066601dc1e5852d0aca0d7c2cf880d018e31bc005833103c22d242bd87b700522cda12dc25b085516c6032863105f250ea2cfc59f0dfa0d7c1e585b48b3f15942d882bb040e167c3b745b187960d7c19c80c7112e146403282f904da044c21545658b6215922dac59f22c115962b283cb00ee0d7c44b924d066516c62b283cb06be340c19880c3057601942cfc519112d15ee0178ea68acf15cc0394565901a51dc59245598af2152e2bb80728a9329f46dc8b168a5b1c042a2407786be15bc03b83cb0a5a0cc22a2c81718b114be58d8dad163d01de03b85170ade38ec39c852f074201d411481f903be1dac39588510ad62c843db898118ca1f6c591452f86be0ccc19880c50a5b07e403ac56d00e701cc03a41c399aa0bda03bc35f1df248bc0e1407580ee01d422345278fb22c8a291c56b0219147e3ec8b4e8a3700bc972450f87f2287a284c21d1cf9141e0018b0889ef204c8c944f38cc2198c24a8d11088d13be18487a50f4e152c366928f00b62d8a1ebc3d70d1913ae0f1873689cf1c1c87844df8e1232b2265c9d1101e37d4263c4470ca62e7a261c70513d611a45e7919f09ba1a2472e859a896f1d743f586c9094f1454672449f8fde18a4459449797c620042a1880286eb0dd41e087ef093e125c00186190419127e1e087ed0fde14642408011093e22cc03285e5013e3f3a24fc05f02de454a24bc3c10fda1fbc28c848122aa0ac47448065010e05bc0ed915289170f042454375902e0dd4569448ba39e46da1bac8170ad60dd2242cf01131912061e087ed0fde3004637876902ca4eec10092c488eb20241b1822507961a1c2e3848108ea268c2e9871089030f2c11283631012485c23fcc6f0d864ef223ac475084a200c0b58ef088eb0fc41f7915708560adc17d4473968611c60018b1c887720446fa8bf5233210ea237c3d10fd9086e3ae9024842f25fc5bc821d06a6261c5dc86df0f620d0c19f81850d461b9410b8cd5112a38b407080e5119a2e2c832821a88bf30b47d144539c6a1b92223c43b24b910fe10e834b01c238a46e6895e8877000c73c44378df61bca218c5bb092a16ca20fc6211da104360868b06883b000c57344198b8e08947458192882b1d04829440f816a160a202caf916460e046e544019fa21bd21efc2070d8e012426e43db8a2a0cdc9dd85990c610f66346869507af05ac0de43c39c2e1eda1dfc0a901960e6e2c18b06872b206c2e9886e855f01140b886d10a2a10ec1578064871b29040018a5c87131f645af8f7a84a73ce424c90130df211bc0ec825313390e0e19d8ae086fb09cc1c2437795ce115458d437582462b4a1a3cccd0a12472a19ec5770af215941148f3a8677000c569432f802a3cea195c003163101a60348ab485ef34ec53742f59dca2d3a167cb1b16461d0c58f42c394462c2215acaf308aa2ce213bc7db15bd02fe2228b4f16622c1c2ff80be83874fe4032415994fa0d3418083131156351454c837306ee07bc6f08321064a2c1c1d080ab02b238dc5a481c3102e10345a789f515963b2413b41c39c6e07bc52e8a2113c6070c7978b43169e3cb41d6874d15ea3dec35c84531a0d0a6e3a79218808312940178b07167637cc6a28a5d1442278c0208b3105362d3c835874d0d6e1afc34f869d03e22e1c2c240419a8a2c1c4788df314ba28844f18555096201047d08be90e9e1d447c788ad0b0901066f98d4514ba28844f181ef03e2010435b8f8f0b0a3c344564041915637cc52e89e30e721d345a785810bf63dd43f988450742342c020429b9a8a2c1c59d907116920a4e8368ae0851f087c592427d802e2c92128cb43043a257a101c6ff0e0a2d0c59d81ef18f907de0e08aca838707bc71b8c7d1e5e2d3a0cdc64d2475051e3f687eb078627220a1c6a912e503e6022920680df1c043e5403b8a1213ca01bc19b01d5003e2c28b06801700dc037836b001e0304130803b080a10740058801059d002e023806f0e060dac225800f01820ad40058791059d00ee1b5800f01820cca007c1c3028e0194037836b008e1c0c943844b007610c4007848f01f100ee22f807701f1003e0e1814700ca01bc1b580470e064a1c2258037086203e4007803b053503e603988fb0006497201dc03b022e02a40e1814700ca011c037870309ae144c2a385cf0baa38ec07c814306d6112c2ec800f0aee1bbc37a877703ee0cbc12884210856) (ReplayFast.packedGroup 6 0xef42f285588b7706ec2ea868e8103111c3c48080833716ec0cd403993c200e234bc3cb00521fb233dc5c70a321fb233cc5a10b0219ec33c9177034e148443b88e3090d0b6e16d92448ca71a4434b86530ac11d962b6862b1d121d949f482830cda13c232ec77708a50636026865d06d217446fe818d0ade15a407a46e186de396a286c7ef0c5a22ca260c30103de364a204c3c908410dc60ce863885a7202c5a4425586024292106cfe50d7d015e2b5805681e317441b889c480af005c02b837113da005c02b80f106e2175c4e240f1800600ec9a140578af2015a043c81b18d9015e2bb801700760fe43808003041a01cc12a822917a61bc43cd82dd00ae021c078836d0981021e00180170e02095411486f10f360b743bb804b04d60db44aa40578ae2005c380807304aa000c02b85d3043d00ee0018ae1010e00ec30e861317323d4c40b8c49056e045c1b188170ad6005c63693cb000608346ca876e822f10ac211818f22ad021e01d861d0c262e642b580170006083428682d3010e4f2c7a988171882312439c82b70fea10ac08b901b0811021e01d8b990dc20f442b585770af2021c0fe80728dc300ec309850d0ad6005c001820d27e61c0445d851a85a700ec30980030ad608341b78cfa807715ac00b8003041a00ec16988150bae30143e68ce106de1b82169c57105a5146e5a48acb06121eca169c03b0ad6005c28d850d05a5146e001803b0a1a15ac1068b4915960c2428d87b3967600bc94a451b8006083498780170df21c5468f450d8ad6005c001820d206a22a45ef93f2807715e42b580170006083402c93cb1ea6205c63687390fde225c411857700e600ec37f850d0813365421a84088a1b15dc2b887b31476191c7768886807715ac00b803b0006083402c93cb1ea615dc03988170fde31242898c6d112e208c28d850d088e34dc987476f96922acc59d8c3f1531143603d84b929550af61b38b568077000c01d8f5315c100ee2b580170006143401d87010df21dbc15e87ef102a1f0c8af88170ad6000c10693f2807720b4666803a905b14f43cd8a9b00f2246a405caf5106e2d0a3fcc56b02451fd61b8806e823f200c650811f07ea111a34ac92d15a517162de8b088a830b9411942c19c7e2d3a069c7f501a63d9c84b881b1661034e160857116321b543fa85c50ae629fc3e68ae10c9e200c3ff80d314be09e42a0869481a7193c5fa80d3214e1a5608785b285831fd42b882c10d2a2c72160c2c10f810e2632787fe85831fd42b485711ece4e2c1b7881b07022cbc66c8aa716522a3437c82c1164e1d341c447f58b56408a133c2ef04ce3e021ebc2790a6e0f5a0dec1bd0eb7063c85341bda14e1d8c0de45ab8b561f02333c56723d6199a2bac5750ae616bc33187f7281516ae408875b102215a42b885670fea16ac33186611cb6111c1b683ef10023bb40f08a6f163a2be45738aa518e62a2a3fac81110060fc41f7844717ea1ffc5d887770ad215c458e8d9510221fd46358e71187a24e458f8b1b15f241c457347f58fea1a8458f47f592e6251c6ba8a8a8daf20442ba856713a242542de864f1cee489436b47d184522fea3e0c57115a51eae7818abc8f472c246488aa48f3303ac29d87308f0b15ac00b47758d362c6a253c801033a1ffa245caf9154a2c6c5378ae712e22a2a092c1250bb90f0625387ea82c3204443f409f878226ec1ce809f02c2122a373c80f0c9e1ffc37385b28ec7429c030816b1c1d1d6e8c98ca30e8618823a7c8030e870fc4223463380062a2a2f5c1bb0baa1a5a061c75d201617ac061440188021bba0c9c7ef03261fb21e9c3d30c651d0659d873f80062c6a157caa500062aca10dc21b055d1c660018aa484db054c02585dd10360d9c10380af04da0adc38c472f8b7a34aa38cc20722111216242898d0b6601ec8264715802a2892389c7071b491c361b192008de71bcc1e883d318de0f6a379c80b0de50f6e4e4914e81870f6c3f940a181860cda002c4810eba3ba4600800502e20282379c7ed0fde1da44e446e9818601ca371c76912151a36329868c8dbf202440186dd90023fd436cc54301d51b5e5e685b28d57109421582db05f50abe3ae8c010fd605c403282b9055e411a34ac7011295086e3b187eb178e145410d468d8caa111a02ec05d10b51a2640d8ae08d030f1c37a8f3b26761a0233ec0150022428c37486ca864f4f2c59242999a7a260464a80b70ea233dc05b835b228e1ad414c832702ba439a33bc77f25461e92339c94f117a2e9a336c7330a7a1cd2334c789199d199e2b985710cbf1ccc39b850d09e1159e2ba85668cbb17441b480cb0255196e58386598ba20dbc3e7449f86de31020f4c1e9160e1c2c2e68f0f0f9107a685b857d0e16196424f8b31164a005c10689ed03d1196638583671e1e1f2a24fc8152275088638087070f820d9c32c8ee90442127a32cc5d70f82196c32c89c907a2457c237465b95d62ccc5398b3508fa2e6c76146599ce216742e480170bae19c43e08ae70cb2453c2e387ef0e723a2c8618a6f21ae144c880863b264e11546dd86b68cb32c1c3ea89c714822c74123815a8caf101458d43ff873a0e5c0ca83fe8c932e8c88846339d161fb2310cca31006474c30ac663088d18366c88a6e8beb0c046ce45e5851a0e722f1c3f107de111a2dac56f0ada)) (q (ReplayFast.packedGroup 6 0xfc4223878d0ffe18ec29d873704de0a1c5588b41152e2c5453d843f15e50a1e5e78b0904ee245443e8287154a4e1c5618a6513622a02143ca9f270e2ada13bcefb0b4a34d434141cd979e01342a081b70ad20284006875d0e722c8c0e69421050d0736698878d0ffe14ec5eb8074836f434c06480fb0ba21f2436186c10ade166c2b68073008a05940b581df0bca049c1448d648027029412c84cb101e0034869875f092e07340db85d71f7601343b186530c9e1a3432a87fd02de0b8439b8127002613c20e6c0a104b20f84265880f137a16f42e98c3483330d8c40886aa82d343c4569416788762b4a05fca6706a22a0a050c0bf001a1d7c05083bd02ce058456941678f1e1e34395844707ea0e5a052c80f04b20fd41f984c68143029467380bf21a61d7c05087050d864f1c3e387c327760d8c0cc865302d2059c19b41998ebe003424b84430eba1ce413b82db10021ffc39b819d23d50286052800d21a61d7439c819906c602840e682db04021c548e6856907422b7c143c287217d0b6e2b3807507022c8c3ec8997050f245c5668ad115b211f417b4277801a1d7439c87770f1e1cac119826500ea0e045918cf50fb1099610081de839b02840cc80a5017e339c39781cd04b3203c40188010f1e1a320e6c3631821028605f80a10ba634aa050c19906c6339c0528049017e0034869875f0eba1ce412c826517c609dc2e085cd1c662b3c1c080a10d8e073426b427780921ce48dd84dd0ad211141c082750b022be213ac3811be6265c9af42658ebe02fc0cc836304b2339c0528049001a434c3ae873904ca09dc3e28f0104e909de1b187c9179e20042e08acf0c5e0e0436c8e33032e06440508329065a05ca050c6cf088a11842c080731be602844cb83a104ed09d63e287f72376198c333426599ce029402480bf1006492c40387c50f1e1cac8dd83df0466077c2b3419999ce029402480bf0ebe46343e790f112b61f2c3638567101e01d42ee825909ae11042518ee7033109662b1853503332f8c92540758ade01d2052c0bf19ce00343b090d30ebe1d7439c82b3018e48c41b485ed278e51943e78cd904b204941c080a515be03d476387d9033226644038e430eee334a111c68f0f8a1a4a0e2c00d164902fe86980bf04ea04ee0068ad2817f1d74006875f0e7202fc9e387cb15a648bc40d833301522d3c1c087d9132e37cc2c18af8817f0d8c569408388560b6c212400d801a020c05f856b023502fe041813b0df202fc1b18264817f04ec041856b0af21be4001875d001a1ce42bb8073040202fc36741ad821a2cc2041c08300062d3439c8d25001a000c598875d0a4504ee2b5813a830f17fc6a1417195962c1c53e8a9915660d5c05b8de482771d74001800d02e21ce408e813b169e05ee565810d160e29f43968ab282772afc5538b2f14e22bec05b916a810b000c0428f97206a208208ec11d001a05c4001930e823b04ec08e875d0ec21d7c8dc82af030e05ec5a541878eba03dc001800d02e2434c0a687392886265c4cd8df3126628845a68acb16620434583857117be2c5c57a8fcd0aaa377c6a7867f0c7e18f443b86d310e204dc1f1907e8103280c040417b8ae22f7c19e413b8eba003439c813b15622a9c5b08aa08277000c3ae8b4f0eba003439c81711a46510a08ec0030eba00340b8811d0ad61ce45a78acb1662043455983a7078504762b58003002e2d32006c56b02f6000c5a6811d02f60034074875d02e21ce41a4800315962d3c3db898118ca357c559835321662a6208ec57100062c1c58b87390eba434c0a6800302e205ec006811d0ce22d343dd8981130e25fc6168c651c86335463b8acb169e0e345a1800720a208545c88923120606b488c8641030e169c713813a835b168469a848302771b6c1114131827601ca08ec11d001a000c5a1411d80062c1c39c875d000605c40bd8acb169e28845a6838d13c61ee41848981130e04746328bb907ca0f8c10a88530efe0b2c29086e4823b0cfc45e898b263500362ac813109da1ca408e8571001a08b41a3411d82621ca4276856b0ab200540bd8761259605c400190d30ebe1d7439c8139035a192c2b891d5042608a40ec9237023a2f6c36786ef096612d4347411d8df61584349868f103e17849188b4f169a36543db8f0512fe260c5bc83a102e60cfc08e8e2482631564008875d000605ec3b092cb02e215c40e282870e6e09bc08281e3068e01ec32385f90262237c5a687b7130221f46ca93ee868f00548ea42878ab21e247bb800c838b0a24108417b8af2152c0bd817121a604e42b580170df217dc0e2878924460f1a0bdc7612596434c2b58571002e1be414385f909da1ca41a38e471e7205ec2e981d9001a1b3c0d68994850f192c32385f3038b111c8f5821082f70054116817a82e31fe40b890d3027a0a1c3258647088e17cc0e29336850f02142b5808300061d740b890d30e720a1c598810d07850a1e09e83a10bca000c262819d268a0a1a262c3a1073107161e7925b17ad020e3ae808282e3202c869813d00061d7c3ae87390ad607142ac85e5074247240b8882315bd05c6869813d0ab217940b885f909da000c3ae856b038a1d7c8e4881f02d20e842bb880b0e72413c3488561098a3b8c9cd8adf13062b72411cb4d26922cc43dd810d1c2d202e869813d0ebe) (ReplayFast.packedGroup 6 0x66c0a38254833711543618ae4817f203c03487cd1a560284388825d017d054e9938e7106f6365442c8bad05f90286050833a828f1ce40a383f8814f0e841d3839702ed0286407806910de443405281530d1a1e3c3c98e710e7e000c050892d1b2a2a9405387390fda0f341ed40a790b22eb435c81ef1515028605281530d1a01a4886878f05c61ff432a800301420e5c1cf83b9014d054e0528069101e0cec17087cd1e5a200c9d6855d14bd043e17493d481a70294034880f0c9e1f34069815300f615740cd8279021e1b5c1ec415381a6193c397880f0ace200c36b931d20bd034e4078069014a1cbc32780d30f261e4437385e7088d034e40780690e5e1f34338871106ce034a052c0a500d2443419d40bf83be01d2052c0bf101e01a43e68d2b014a0cec1b68710823f11f469d8c30817f203c00180bf16ea49942538e7b088d02fe2bc8069101e1f341a4811f014a1cfc001815304b21ffc34684e51516132c40780bf02ee088c56f83a71cd62b62111c0030e9a2c8a0a9c80f017e02862bc8069101e1f341a481770e7e000c55280a11515047e4078d95017f20043ff83f30d19029608f8177014a0c0c38c40a5814a01a469587010c6502960018aa521761cfc40787ff0d1a13dc61f8ada81432c8c6148b1e80d3203c050850700d20fbc34683f10ac101a640785bd0bae141c1f080a5014242ec1168153044602fc0344223814208b485d80a50a0e174c2e485bd101e370c37c86f306c618545f1863906e209dc99d818f099a088a2b0cca1088d08b6050822d0b92174c2eb880f00061a54245422d814216f42e485d30bae203c1168dc284ef346c2b040a18b7a000c58480a50a0e0f842de85d30bae203c00180a104ee22d448a862f18d61b1a317c62f150a29847148a908c5f05dc184800323060d44537427780062c7405080a502ee141c1f085bd0ba6175c407800304ee18bc573421b800a086a13bc30912e61a843418a77123a038445e834104ee0d446358a928c5f11f42de85d7000618bc28380a10b7a175c26583e10ba6203c001891d117a1b1e537827792da30d43898a9c814302940bb85d30bae02845758b3314e611f41848d3b122a337c2658ad68143000c58e80a502ee1a6418489730006203c2eb85d3014209dc31d894729162b9a050c915014a05dc00183090142337a052c11f0b7a174c2eb8003014a253442f8b09163a2b9c23e862f8586169a052c50707da029408f85d30b7a4d6a283c5bd0ba6175c40782590a0e18bc08f86c3900618ec238c00308e20b0c58f8ea315cd1b061a5835114c508b600187c7045a2a2c34acc6d15a508b600182370d2a1a0433b807d00f208b44f885a308723d6234ac237091519de7a286808c5f18bc0bb850704b2174c2eb80030cee1a0c6a389471d862b9a341caef1c5229da33bc9151a8e2c7a329caad0d424612317c5e108e118560a987150801178640791d3078d141e2de850689cb0fbc54e411f901e047c272868c8af3174c3858d2a8adf000c58f456d8cc218522a5c68d0ffd0e661f5813f0731148e0708ffa82870c2c0a1450d86120d4c8ae44eb8402159a0f8cd51053607c435f44c78f6e319c41444c586020d3c1d78eb91a9512ce3599116890b17047cf849510361214024836d1389082e2e48c608203173479640db83b2082a029c0db015a161402981008947175c40d8f1a893f1d5c65640f98a1a03e477444838bb2127a221c80f126d11067778429840201d2201c609016a34b21efc30701620c921e3c68d100505de0bb8aca8787434c27543938e461c943be877b11890da640985ea868f01dc858433da1e616dc075432d8a82449c119432980061a5216dc57d072509de2ce8276850f1a6433b4275800648a2122c003265900e63c38038843f005493e41cd8006087a0b6c14b0ec90246311809082cf1e1c398414b9e4a15620a4c0031e3d031676e803a80e7031403940c1818201ca0a0c14100e5024e0498072802300440a441458022051209dc011029503be00880ee824b12442e185b281eb206c56940a189962b4a009c013038900de2b48b088027049407a813b0f92204405087cf00261d7454e8adf28421ce4006803707020d2456782751b2a32c40f0902f0d9d04ee09280f50eba0034009803707021d8439c870515a620446fa8e5b05c210ec17d836f0c760b6c1d08b23161209dc75d87e0824b00340b38013001a1d843af812481eb00340b3813b006e004c006876121a61d7c07a812595a620446fa82fb039903d656985dd102237d40da836f05c20bec355842902da0fc4092844701ea0044122413b806e004c050800d0ec21d7c3ae87390e0a17642e08049027620446fa90f105f60734170863b05b60e8420188010f1a1d5c14384451eb2135c00a84a2850f0e041948b0515ee0a1c53543298b0224446f988b1132e1f6c5588d0b14f50b864088df50ffe200c3c6874285b737d47c484471c6609120e6c81121d605848e48f890db106de5528de5157900de00680370323204456940378026028400690d30eba1ce45e78569009a06dc40188010c761ddc3c6872b0db200dc0cb81911646049c584839f039a2a7c5348ab7074e0a1e63887da839b2c7423e8cdb08a6259441390ac824f03242e88126836f15a45e7804d014200343ae83e10a8206dc0e683ed1bea))))) (q (q (q (ReplayFast.packedGroup 6 0xc0408683951f361dba086c7b31e7231ac3788f570cee01f499d40df80ae01a4126405784f22b8413c82b301be04343ea832726c6094c1b689ef035a147c58389971be62c942c1812300ae02a420885e902f509e60c682b301be1ddc001827902190c9e08680df06520c9c12943298faa0acc0c687770e724d8c39e83f915b63ce413f8811096a1f22193c10d0faa037c11682b3064e000c5a4856b0006278c510838d035a048c28f8b0702ee4c3c4cb8999061222a46f9891712ae25d453e858301321aa438d871d015a0e4a193c10d01be0acc0c6877704f32c945698161102209540bb81011f2e2a9425e8af90e5a29ba12cc07d00f203ac345410d826a0432126cb25026b000c01d8b4e821b1ddc0c682b3045a2c8c0868b7716ea067425c80ea821b043406f818d169207a459d8a990d361cec2608ab30a8a2b82086c0df056606343bb8f3909262c945bb837116e9037e06f833b15c2037e11682b3031a1ddc09a80df049a2d245108b31160e2a6458b877d0ef6096457a8555064e3ce40868b4f170211dc71088ef125e265c2578ddf0cfe37cc01f863f225a1b4a12cc18d045a04d412683c726850936408888b21e1037e09a818d06da437413c80df056606341b690dd045a04d42738c5b1692288457a8b31035a2c1c5a78ab30bba1df43bd85551c422e0407b8997122a24bc6f980990cfe3e3c36940df856606341b690dd026a09545a49343035a2c1c06f8b4e826b0acc09a91912029092e02b8b24826b06341598659045a1ddc09a8f390de211dc109825906920d8c19480031632000c32c8a6f10223014001836306921ed470f88110eee05840bb8f390cb2000c545855500061ddc378821308ee00fc25788ef11da23dc6328b79107e092c12681e10f421b3c99d853f226a20141f08a1b13250ca657a8b3114fa2a6458b8ab30aaa00fc070895f11ea12ba12cc18d21e2405209ac259031a04d453e8a7114ee29cc001825506521a6c1e88a7a826b096409a832b8c662a6212cc41d15e904d6159818d0eee00fc09a825906562d245988ab30aaa15141b18b4f0dde11dc257921f11dd0dd67d28b168657000c12a8aa484b32cec12a8aa8826b1d041898253026a00ec1948b2484a70cac5984135845a0e3409a81ef06ae1ddc505817702c22d2451089e3162e1df43bd869b1c6e096441d422d831a0e0c1168f631022408a116c2b307060dd41b7818d090a094c1b68363045a122a1bac383056606343bb8c9f06ea206c2de87d286eb063462f838321ba094c13cd0f12685094e1c1818d04a60dbc66c42538eee0634159838304f23ce423b8c632026094c7b18c5f10220d8c1b68af5166229f454c8555007e12bc59288ef18ca1fe498342538eee0634159838304f21bc463190130b3a094c8788b491442297457a8b31169e06b43be877b0aaa38844cd89331bbe19fc0be864284a70d8c12942798de2205c86e85451ec6094a06ac5670dde1bc424d80d484ab0d8c878419985e21d543ef418d84aa00ec0c681991639045e4048069007611d41b387130832171c1128c2f022d066612a803b04f1063612a877707ae2ddc0c6856d232a095401d8ad2831b1bfc12a803b15ce0f5c034877704aa20242538b7701d61bfc37c8701007606641ec8375031a106424b43d984aa1c0437c803b163e2a2c58d8c191549066612a83d70eee2dd440484a716ee1c0437c806901d600ec0cc8b19065300ec58f8b1b00762a2c01d83290d821ddc5bb863b1012365455281ef1c6e25044a188b112660c841d08f6b0fdd045e7448045022d066603e880900d20dd41e9893f092e3bc43f787ed03320d8c08bc2b7022d0f5e12a83c780762c9212ac2b30df2095413bcb1f16460acc3808a8b05661be43ba827715ce2b4c59282b30df20f1c1e8c06916322c6c537889101f62be21e3c77702c205dc40880690df22c6c1e384050f460d4418491db1b8e0f8447943c786ae30a217ec5c922190ace12380030565091e1238b4285672c7413cc779163d09de13b856f169109de37f877908e5096630186050aaa2504647893312ce10545c891e920510956001824716861bfc2b5822d8006048c28d41e780062d3c56587b912fe2de44c08c65191e000c70390510e9a0ad43ed8d5f07562d0c1848c7d0efe1a645108a5d0b2e2e44425928f1106079a111cacb16761ee44c38e43207a2ee44c08c65191e278c5a78b431c0e41443a68699029e165c3d387db1aea49620dec987177238120cdc6f90d91054e1d68fdb2155051e4099193078d02f63d287af053e0b245c74097817a000404b40d388d21c142e684dd09b214cc24f40bf9d120f447448209066e3a24104862d18de166436840a18f82206c7b34069901e028403487cd06de0cea050c80f00d20cec05f80a1099630143278d2b0e0a18ec0018471161102fe265880f00d202843e68c050ffe200c52f840b04f102963c084e2814301a440780a5014202fc88682b301a61e4c3c8868d037a200a069c0bf101e01a43e683671a56028438840bf81420294034880f017e1e4c3c885e10d1a111c03d875a817f203c05f8803101e01a43e68d2b01420294221871106da06f403d83d6817f028406980a50c761a343fe878f05ce0b8c05f8653155502fe40780690f9a34ac050871106da110c73880d30e7e02fc993815302ee) (q (ReplayFast.packedGroup 6 0x269a108c1e114ba2884054833906be0d8454c925714f9010e5a780430e9a0842106c1ad0a3d05561d786050fc5010e59d821102aa010c5a68cf3185a08445a7815516761ce497284450d92083459241a787d2384c274942e834320cc0be8fdc82ab2d345988af50f6e261c677855515c220741088b4f0342111425889891266260461687550ea629744f1822d0fae326c33f817d02aa20cc43d81a701fa161c7bc422d84222d3c5a687b71302319459d8739164a37ac11681ad0fb908b60f08b4f04224d8c5988b4d15ea1edc5928b3b15c220740d08055130e33bc2aa844509621ce411681e1007e2a64858825a845b2b845a68a7d045a096e6278ab2845b0d841e183c9219906865a787550ea61ce41168b31169a2bd43db89891266261c6778895130231942aa8b3b169e29744f18c9b0cfe06840be87dd07420554425883311ba21ec0d3825d160e29744f18a210d921b440f0825b153200fc77984af0a56099a12ecb3b13c615f422e86c90da200fc54c825b84ba096a150c1ff04e90a4e3db8c150f5d09b63648cb50ee10846108822d964a15ac0d64211969e34945a6420d8df603a2021c7391f6a32b40748b24803307bc1ac80191cce0a84885804284072a640208acb15662d341ac8caa826b04d456541c1802a04320b8c3d3032502d62af846709b9014e3828c568083080c05a87050076010478784b6808302d410187050076070436581e10d921184233805302e22a645a781ad041a2acc4ea804114fa0d5c655817702460432020c03b02e20104592420d840602d438281c10d9608040e2c5591649070605a81c5007505c6382822d0eba32b205acae1038200ec05a91fd169d02d605a8ab302e22d0c54c8b3b03de1d3463e8bad1332357c953417182e22b820e0c053016a07020b8c2030dfe02d402981710cb207060e0930e82e329f40b8803b153202d455983571676080c5a78a0b02ee07044f78101081a105c7648074816b2cec1018053153229744f18a21037e1bfc4548a7d15c21c341b18b4f13de1d3458381ad0fb2265c4cc8df31c86160c97280a9016a02b495281c71a3a439c37887772081082e0508ae084074054570805301432c1c01d8171035a0b0413e86f9164a048c00680a0833711148054171818a2c920acc177074e164a09ace0d1565014e344805281431af40cd4053a02a014c59d81350b7a028209acae1026a2bd40ac8a7d0076014c59d8a9902e22d0c37c8c2b0d0219dc7ab82df26da08420b8cb1701c211f410e8d3b219224743d888bd06e905660298b3b0bae0286602827c80a700ec0298293169d014e09a8af515321d343568a5d13c628840ac817704062c1c01780a1162e372c304860702e229f401f830906a24294029869d0d3e2e2c4878d51075208320b8c4a315c1028605090c702e1080e57085c902b205dc54c910d2559056680a81c0826b1a242e981351566325c570413595c200ec83681351676080c5a18a99169e38e40ac4135840604d401d42038ba6080c3448c0484072a6459d826d03de0c4c2e986ff12ee2d3c3388a5d1442080c1a58ae102ee082c6d48485074e2fbc5838a7d162e12b452b88a701c206241f18cd52292484a136c6ff1566092e6158ae084071a2408081c082b32d3c189803b254e04d60098705195a09f2086c7330e6a14f4278408580fa01e433740418f6a021400b403b878e00ec559810d132e25246f98b49026a408c58b8159160e080c0208ec31686092c129cae1103631aa125c6f9094a2acc3408ae11eae36a42229076840704d401d8ab3021a265c6a28b4915ea2b841ca881b15323e6c71b8b3a82b304d401d8ab3169e04344cb8d450b92056457a8ae1072a206c54c82030f91056609a85c920462c5c01d8ab3021a265c4a48b491d862d0c570881b210a1f346028c6d02b22cea09acb49169e1cf408689991c86015c125813515e9092e1298a9904da08b4125426d84a62a6401d8ab3021a265c6f981ad0496258448c425380762acc5a4810d132e37cc6a28e37167608b40d68ae10bd22462116cbcf01a617a4410403b821a266c499899912ae390c4cb886b1a8a2d2402b822d153200ec59d873b085e0f1c5a78ae104f63b7c1b18253166204d49ae87a515ea090c120854d04da15f411d426d96622d3c52e8a21160e06b4460826d0f9e1bfc13e426d8bb24a2c53e425385fa44342e9802e8077015c5a4810d132e25244cc8e43045a2a6401d8af5078e2d3c39e8ae1026a094c6154135904e2cc201dc5ed0076173426183c701a500ee1168a99021a265c4a48b4900764cf45a1403b964a00ec1b18ae0807717b453e8571162e04d401d822d00921c140868997122e37cc25492e5088a066c65a87710a26357426b422d849607cc1258279164a00ec5a4810d132e25241369023162e04d439e8b311be608b4169927b25c909b638385c90ba6175c2de826d15ea2c5c7618b4284f30d9c62a42538df20bfc5a1424d88521b3a116cb49169e1cf459887070ad20d9c58b87cb05a60d1c41040d3979e27ac410836d0092034a0dfc785164904360868f7882f7205c1b183cb084610ac0c78e11037d0436592810d16622d248f38134821b09343ea857d164a005c0918ae1260e206c615913d0df2146a02bc05700d22b84116805700d22d24159818d0eee082c40d8c2b1566) (ReplayFast.packedGroup 6 0xc05081a1164107364098df503bd068604b8813069e068434681cd127a073a0efc813018a27443c68446839f32541818c0918ca01fc1c683a70fba357c28283a500a224841918bef012e19c40018a050c162c74058946f0d46277404341cd82b215ba0d0c15900062c7c04b88131be905661d392e6818b20041f7854a812f31946af873d018a000c63283a70fba2c6c58c886d138e028459087d5070215f46af8505071a21f464a830312e60d3c5f783232746054c043844508d2213c4258ae7113a21943dc8555181e025a050c0a118ca357c0ac8b5a810f0a9c92a808682fb42dc3e941598142319400193ff167502860ac8003014240040208707192a31943ea831306f605f42e88a7d069a2fbc0f09307001a1b2a0bec04104a606b20accc651c1a271c50283a701422c940348b190f6a0e3464a87d506060e0430286030b6e174470f8b0914de0d348478ad3102231ac5458fd7087e023458e8b1f0df204d661d82e1023b12e41b840a1992a319405087cf0692357c5f787391eb5028608e86f901422b4a091c42705f644dc03e80790621047664a83a7060603c40208e5b06920c8c5f781e118122044602806900060e3443e8c650faa357c3ee82a70a0a0e041d2883310ea01d419681df04de0e141c581811f0903c61b68c5481a70c4c3608fec818b31949ff406780ce04da043c6b1039d01ae0018a048057018c02f8636802f000c0158b3b16861a6400b806b0006184c02ccb4f000601560158b3b002e3adc5a640178ad6000c020802b167617ec4f18a21160e005c09186d50e022b2c0e6830900aa29f402c80c5169e1d340438b311b961f6457a89970b8237cc48b8b1725ca160ca0080e104ae113c056863d0b4e3f0c86a4087960e01041ca8c2b005e35b45594055800601040e685d70bb2082a015c003010e02840158055169d028600180e904f2010201dc445135500ae0018087014200ac00b803b0c2e00341028dea8057000c3ea802b0bf62d3402187b9259626041028c651cbe37aa050c0030faa00ac2fd8041169a010c3dc92cb130231947108e5f169237ac70081e104120ae413a820280ab2e6402a8cb4810f000c5708003010e034c08e80f100821c1c0f983470141047602a8e0881e3000c02180d3805617ec00192cb0c2608245a78deb0e72003401d8dfb1699021e00180f114fa2acc043811d0c32185c02180d300821c1c1b6804b12a504760018ab3060203c453e8087005617ec58380b7023a03140be411d80062d3c021812302b1021e01585fb0006183c08e8b4d010e010208ec0031ba62c1a08dd11d088d03c60018ab301e2010454c80f7060200ac2fd89e314420e349c08981130e25fc4c48c65192a390c5bc893302362cc4021930f0c322e6430f805518de0f344ec8b07052a09fc6f5827515ea07845a48ddf0aaa0c94019867f0172023c36981a10ef6407a08dc0030bf64b2c309860f169e04d471083b7169204741508dea81e3000c08d86190c1e03c4021411b8236000c37e88bb160e000c5a685fb008638f496584451969046e37e80031b520aca015c00300562acc08d9349069a2d3453e8ae10e0e36a432d857d002e0ace81a80a084f31c1c074411b80822a641ac8b4c80570d24001802b0236081c0208a9906a62d3208dc2b3067100ae1a4800305822d3402087070f9609e43428595023602bc45d803b00562082160c0030f6a0b041048b992596010a160c34906620ace0228dea853f0d4c54c425da1860cc419b8349015233743dd405580aa2e6400188bb0dc6010454c8ab3169a0d643dd8981185a000c30c8b070bf640ba12dc3190b0508b6907856682fb2b840be80a9160e02dc55980430796483c2ac417d969a0d543dd8981185a0e6a06ccb07169a1edc4c48c8b1302323c0218ae1166217ec2fe860101b20f2c3f9873900621a6434e869b16862d240149479153234641a9817d042308442bf86be82fb2c942b88a7d162e152433a914281b32c1c5a687b71302325455980d919ee01dc3d893490965052e0178cf681b32acc5838b310c0217f45a687b71302323c52e89e3144202c42bf81f1221601da035c06b00ef2d343db898119a22aca035c04300622b8439d8b490e720f2c3f9814b1649013e63a821d06860d141848ece80632d343db8981191e2cc435c81e10062013c0358ab3202a2d343db8ae10086260461683cb278229f42078b0680d72d343db8981185a2cc47c78f78809f18047bc4031969a1edc4c08c8f0d721adc4c4893312fe2de44c38e43166229744f18a210062013c280844d09f63dfc74e867f052644640be82c90da6215c03588a305e607941ae8239105e0c3406c834280632d343db8981191e1adc35c8a5d144201dc80a8031160d01de5a687b71302323c35c86b712fe33540218ae116622acc1e5822d00ee10b49138a7d0ad234ec58b40778afa1edc4bf8b79130e390c52e89e3144201dc1a4835f06c22a6453e81ed121e212c18680d911ba0d0c22c8239071d01de0f083cb0afa29744f18a21067202a4065807714fa212c46e84590aaa02f448780d9191901de1e581e1052a0a7c0f68e890f4e2a643f9807706be091c19c80cd28f108b60218ab315c20f2c5a687b71302323c35c81e1045a07b463f8a98845b1edc4c08c8f0d6e2c1c2278a5d13c6212c4b989e31442))) (q (q (ReplayFast.packedGroup 6 0x14447081aa8057000c038800b06c206ec2ea88130f7200ac4c083a1245e31942af83690bf61f74591402b80061aac04181a7084a00ac9c4868d0d2101c606583610b9e340c913922f08ca01d4921859b008a0cd40d9850b136617ec1d087b9130231940388309036101c663289730fba3a02006cb250ad600340c1807083730e34035830d06161ec44c08945042e0a7439341b187420ed43ee8ac8835730b42c086af1f5a140c22d40d987963464a3c407180e21ee44c08c2d07960d843da81ab0bf603643f98b3b08fe1b8c3b3923083570d841df8d0282bf02a41c08d2d15f101c63da804280b30e3463b81b880ab20640d5400d964a17540dd8071036248bc898856b0306015400684470aba0164347400da45e05d41cc87b912fe26045658cd516f20e34035830918ca278c5a78b07001a2c5c9b18b49000e2d7482887d90fb60234354815d0a6101562ea81bb00e206c4917913106c201e48e28361037617540d8922f037e002c54c8b4f001a01545658b490b76143426884c904da2cea038c7b502be01c48368b4e82bf060c0af41bf87d20e5c16b842082bf0e3403587b50c9618ec2b5800b15322c1c006931b162e4d8c5a48981130e3d3472289831bf6323c5dc847701ca057499e815f168608f459d41b9a25645ca0d5c3cb00160d840dd81aa83070d4c0c141b18abe184434741ad871a17fc3db8e3d1302319435790570fb21f7428182a913d106ae3f681a788560adc355418780561aaa0a8c1bb06c21a440a885eb0c9a157c223922f1171060e005832a8303203434b417d876a2ec45bf856c82a319440d8406b80d628820a5c6fb092a1bd436781d90acd04e6367843917b504c66ef8ae6805b181c785401b871a006c0168854820b000c1b486290b6103a63bc82ca8137000462540679b0e07e403a401790120f02006c0171596019c2ac809b001a07e41af804b169a15ac583917f1bd6503400580a90295026e0068055002e2b2c3ea804b169a2a6402180771566026c074810502a20d4c59d81e70445041604d8017001a015402587d500862d345658a9900ee2acc7d781050f3a0b741718577048a13a49178139057e3bb4098413980962d3400b8acb153201dc559809b001a01543ea80431f5e041412284e9245e1e7416e82e305d228bc0748b430aee07840be81391676242c098413983c2026c0258b4d02722d0a0bed22f00962d34132932b1676019434c874d037210241a48d9a82731a64944410589da191c2fc8ff9261a26cc9b4409b801a005c5658a99133e04e43c5844702ea026c3bb804b169a01dc55989e3144229742b585590ae22c1c58b87b71302261c4bf8c651c86335410a80bb0e9a2cec33e826481771e9c05d81d68137012c3ea8043001a04e43c58b4d002e2b2c54c8077156619c40828deb013504e6006804b169a005c5658a9900ee2acc3ea804300aa05f439884e90e66267c2ac85f31f2247ac0ed81dd00ca04e46f58a0f0dee403425d8fe082fb012c5a6801715962a6403b8ab3001a01543ea80430ce2054404dcb3b0e9a026a0a8c73109d248bc39985770d96242c0ed813180ca1ba40988b94827301949178139035605ca03bc00120b9019e0258067169900360068b3b0e72005c565804b0faa010c338807701370c240258b4d13c6288452e856b0ab215c458381c7162e1edc4c0897f241645046478c6519aa1824303869d0fb608541d089231716084407285a52292026c0c1864080ef012c5a680171596019e559800119e5005e0a8873900962d3400b828b07d2224c1cb40178ab205440068b3b00962d34146817d17ae1ddc0c0925d142e150c5a1869900ce31d454c80170bf20e4403b81f918fd019e0a8800d16761ce40258b4d072e0ed45598067251106061f5852482fb1ca4276857b1dfd05462ac94332366069c1f584ed24b901de025807680cf012c5a68067132e511a033cc8712ea0c543dd404b8082019c025839515c1012e0338689009640540a88dc304f9054685b80408097010485b8041037e1c04033804b026f20543e5404b826e012c559413780ce01040df87010495012e80a8b07169e2cec3a6815114fa012c0338041037e1c04017834d016e1614483890d15c22de45d6881b0d7e04dc0f085bd04d22c5c109886682a301040df870100ce36a4570413782fa0102033cb250ad6019c147804080cf4054020820b03d206b45a785d914fa2c1c5988067167604dc55981871be6265c6b34137808207a40d68b4f160e1d343ec89971be6160c05482bd0389019e020820b03d22d3c03381f31565028623e8cd51a75019e10587d50b9a176458381ad14fa1cb40fb4001800215f463283a7039e1f746af850500fe0e3464a83130142075400f8067046e0d6421a83a52105019e05081d518ca357c3a683a70fba01fc611887d00cd02860508136800302840008137839e2d32000c1cf00022c1a033c06702a23a4c0ef81cb1d7a226a033c01f18ca357c1d387dd0a0a0e34181808712e500060ea801f18ca357c3a683a70fba141403f8c23071a21f464a8303105208544278871113222140ef806706460d640fa80010396324a033cc651052357c43e8303016225cc09b818100cd07561d381cf192a0c4c9a48e1a80cf4e1c660806703a9073e00181cf15a5077e1d38303070e3a4c1669088839f) (ReplayFast.packedGroup 6 0x4e5698c6b15160c44034805315ce005c58e809700ba004c21d8b0908fa087406992330f31034e31d865c812f0c44170805d963e014c5738c6b1516005c58e831100d22c6402e821d154a095423a82771d4a2c8a00bc05315ce0c4403486f904aa2a9400b8b23026a034c5d88177012e259c07dcb1f1632015c39e882681a71be408e86f904aa301463591930c420c2c33b858b1ead017600b805315ce0c440348c6b15162c7410e805d00260b8421d863b161210fc23e8a6f01f62be41c08b9d08a611143bb8161124d017658f8017163a0c4c591830100a62b9c1888c6b01a63cc402e85ab1611034e0298ae7062201a458c91e515f1005e1898053062231ac3da80170435014e1888c6b15162f3c7dd80530e0a2be45378b0904aa2a940698301062a12dc58f8b851bba18ec58e8ca11006344c1f885a2862b0c0457c806916460e047ce8d91074e18ec5d8817686231ed40258b2084372c745458b2100d224b410d817725ee2c7a00bc6f9180a46541858f57045e005c00a87670b1611b2185c6f90d021bd42b68d1285ff2c84496804a8437345410d42fd80fa01e407540398a7614fc01c42fb9c660dda17ac8171e610b5e4738170804b23e401242d391f203ba15bc673267905ee40b8f3102f6225c15b8e88859b1e2439b42c1902e0dca15fc3cb22450af62cd8e8913b201d2095c0cb06ca173c023916302550ae6065836519f90ace03a8229065d0ab68fb8074855326cc36842a7819205ca150c1eb075a313a14ec15d03890a6e68b87d885333c146658a94851f080484d421b9e8e1c1c10d415b830e03ba05dc9c702b62c6a02ec47d00ba10fc25086a114ed017623e8a6115260384350805c80d701ac1c680ba810f0e34043404f80d60e34027428b871a3c5200cc38d00d6006205ec38d017907c61c681f0814b01ac1c680a484cf0e34035826684fb01ac1c6829884f30e3414d4275871a01ac4ee4257871a01ac277421780d60e3410b4253871a01ac4b1424b80d60e3487341a380d60e340d14245871a4ca207fc06b071a03fa11ec06b071a14c201ac06b071a00d210ac38d0429088e1c6806b177508461c68b8e82b70e340ad420d80d60e343cf420b871a0ec2102c38d00d64a3a101c06b221507f6035838d24dd07de1c6806b118107ce035838d121d07a61c6806b1349079e1c6905883bf0e3446641d780d60e343f841d5871a42420e5c06b071a3ea20e2c38d1fe106fe03586d2837b01ac77e41b180d620aa0d5c06b105d061e0358b8a830701ac1c68b6282e301ac1c6885682a30e340358852829701ac1c6884c82770e344194125871a213a028c38d00a104261c6884a820f0e345c840ef871a3542060c06b071a3b3a041c195027502060cb86d880c31cdc29d865e80632d0c59d8699006100460088495001a000c327856d0cc646543c9823d09e63bd474387b9130231942b4838100c21ccc39c85268023003481180110ad2125474d823f25022f04381840d1a3a49ca008d023002215a424a800d01021bec809889f0f261e4437d86f50006012420088470cfa1b3c3ab846726d24594a2a85c71c5d02068118003002200342b485670fa20184038c003079620340b840619dea1ef44c08c6507020fe429340558e060202008c00d0ae210c42b380ef13a22c92006c00d0ae200340088061245e01544098b2480ab01540dd85c30ad2002c1b0818702a10186008800d0376157c5fc8b24802300342b4818300e206c400883a10702352c5914011837e01840d88071001a15a40c1800b06c2159c2b98331066608040ed814b002206bc060814508ee1254248839d088e06ac1f788070f72041c3c79411130100460ec81db00c60184041810907e203b42cf8011033d04262e187b5038a1c3c08485e3037a1082084c5c3092204940848a4a838b125437b92410b65020e3da881d0105052e2b381db0f6a07140e5814b033a440a0e5c3810f6a198433180830fee15d4333930307f237ea0e2c5af0ae6170c3da81af0226292c0a586610ada0fbc387857523a5052e335853b0a861cdc0a541bf801a0d842b3833103fa48c20ded137100d06c62b8800c82971ee44c08c6505ea0832083cac31582142454040c18b8616cc083833280e300342b8814b079600342e1800b06c21ed468183310226041c060807d092204944238f010a6a150c26a86c500e103060a583611a06041c1e58331035e002c00685690056170c0c1866b0b6611dc24a848d018208040d5c1bd0f71052e0a5800b06c201643f280d90e7200342b4802b0796060c3da8d030662031c15d8c6f2462487428b8513035606fc24a81b10ded06fe0f08e710f7226046478fc08297002c006856900560f2c1b087b50fe6340c19880c70c62018c28885150a1606ac0a581e1001a002c3da932d037e123406082010a5d06fe2e184d309d61c3a0a5c3cb00160d840a58495243a0ab437b8735036344dc45784208357170c03e8491108e134c26a8109024a150c27580718dee1c3a02cc3cb0d56069c237402b87960d8402c400d8306002c1b0800d000601c401583cb00aa016640681930fda06d40d3402b8306003403884a500561eec00181ab00062c8c3dd898118ca30b4001838106262be43ee87d9000e01620d5c38d13023194616838106120f5459187d920a20eac3a98af918ee)) (q (ReplayFast.packedGroup 6 0x268c0488d95153a02a45a680f50649005e2c680a90b6a1bec23486cf02b627542b581e1195a1ce402080170092046482580c9021d01062c686fb02b616d465680b500d201044f5808506e6046408a810b024e434a05ac5b50df6056c2b580c9025102162c685b508d23afc37d86cf02b6036c73683fb0ad215ac03a8cad0f3638bc1368085019e02d4089841e825302a437d84690d9e27540f08cad0e72043e14c810f164204763dd898313020e846328397143d043e14c8b4b15622a5c1808c451e6903262c68591015216d42348ebf0df61b3c0ad80db1cda0fec14c8cad0e72047431c82e9021e137402480e30192434c3cd83f107ea2b7c6c78132821f063c0ca810f0eee0a6439c85471a36158c348812905962d320adc469049904de0fd86fd1c1504d61a382b9241904c67e3877d0305033639c90d3130603348654117837a19fa080c9ef0582040207dd06f191903e63aa8beb0fb503d664a8d7081e30c0416840e398de032415e40df846208cc2a082e71dfd034606885e481a7308471d8467245d02ce48388a71e9501462ab805112090106078804081570b7c07140a7816202e40ad40a18096000c00940978f06077a004c3f1001102061b08de880df386480a4029879600a43f9405d9676462c5a440578c563a2430c91bd1d620a02029c62b1d12186414181c0806f0d6401b4039824a228a01bc1ef188d00967ae801395a6012c0128b231012014c5458013163600e455280371c323c6421d82e115f217ec584863b00ae01146248bc70e62052487b8ae71b22120c5374057809600dc170863b08762c240128b2310123c642fd8e1915f2004c0298039154a01a43f6819302d6069c1b7860c806f014c54580131636012c0128b2300722a940f7805d02ee2c7c06f8e371272250c4a88b7911622f5402b82f514de0d5c70d837f12da00da02bc04b004a2c8c40480690026015c1d087ed1d16064a02bc0131636014c0258025164600e45528a8b163e38dc4a188b100ba05dc18181ef06960c8201cc069044a05ec0378070804b012c034801316361f543a6802515a610ec1708b090c7600e457c838100ae2a9434387d91b96265c57385d9026a29ba02bc04b00d21f5401c838115f22b4c0098b1b00ae05dc3968dcb14de2b9c2ec86e080af00940258ad300a62a2c0098b1b06f6015a01cc02500962b4c40880531516004c58d8f3114de00e45528357141605dc02bc1610f0e075c58e403985c2204412a83630d0e02042e6871118760fc401c833c804b2b4c04b8aa500ae2c7c0098b1b0e9a012c03487d51632014c5458687004a2be41c08a290fd207dc4cb899913362b9c6a2886b1c8624cc2ec827b26ba29bc1208243251500960258097154a02040bb868706c620440098b1b163e1a6c02b874d00d22c640298a8b0f6a271c7988e1f18ba29bc2aa80fb007e2c2474b8d7912d2259c1d583a90c063514478894501de3b647fb80250e3d02061b1881100d2314c5d8817d0102058204bc057163e004c58d804b0faa014c54583131c6e2b4c49c8bad12a226645ea850f184609bc1f680a680df205c1b183cb00b23ba40b5819280bb1ed417f405395a6025c0298af900ba17ec11b80131636271c1b68817188243740458f1900de1c2c0bb8b1f031a39c458e8ae720e21cec6d88939191e2c244a889670b7a1c7c5ea8b1909f209cc13885550c0208443d4409780a60174069838080a7012c0298a6f032230ba029c05d0bf6025c02983fd15ce03d458e80a106ce3174584804b015602cc3bb80571bda03e459187ff0c762b4c0098b1b0d32271c1f6822302ed02ce0098c37163502ae0098b1b0e721d343f58b228143004c5528b1b00a60ff457380f5163a1a6404b805d046e271c2aa85691612028449c8965114e21a447690bd0b2e39042248117015602cc0778075038e061a08bc34d0602450c19281a50d6a02f207ac0530d29025e58c80f5012d017602e8af900a6045c58c80978b92025c3e64117826e1c0458e805d15f2014c1fe8ae7185e29bc0988aa50ce22b4c1b68c5d161211f408b804b16463ca436f8b1f07c20c0416188c2826f014c04b87ca8263014c02e8af918862b9c1b380131636317403787cd16122c742e486991632045c59180f9163e015c39d8b6c822f004c58d8b1900961a643a68df91b6a2db202ec05d14de045c5ef8ae6822f034c08b857d0026195a08bd02b00ba29bc5ef8ae701a62c640098b1b0fea441c58e8e691611034e034804a80bb0174552836701a62c8c08b8b19102a04dc42087cd0442171208bc05d154a034c59181170a5a2b4a08bc04b00ba2a94098863b01a62c8c4048da515a60b8408b4131963a017455280d31646004c58d8131161239a457388411012012a098cb1d02d224c402e8aa506ce378c098416981a62c8c0098b1b00ba2a941b38d45026a2c246f18ae708aa30cc39c822515a504d648b8db681a70174552836701a62b9c38581691649034e0098dcb163501765698013163602dc0698ae71c9604d402e8b22826b004c58d80b701a62b9c725890d175a41c458f836d01ee15f4620906d0bba10ec02540d38e16034c5918ad306da4372069c05d1a85025e1b68ad280bb37cc4cb80131ace2c6a009c01300a72b4c408804a802f32d436484dd002e346c3b840178d92137426c875f204d) (ReplayFast.packedGroup 6 0x1b444c3844508d233bc7208ae68137004c5908ad31c322c8c012809a815b00540098b211d920f3c1d0816321a6043423580ad0da216b4552405380a60804a12846b2015020e76483cf032e058c0a240619c322b4a022c015164a1e1c0228e9b187601840ee8289050608fc37882eb0ada04cc24e91d5268e059c25f810b0b361f947284045964a1e1c00a812b07c22c943c3809100262c8449e8569024e11dc0998bd702ce2af439c8083164620940129121081a101c02290cd1549020e59287870ad20f8449e812702661cdc1448bd70106059c23b801316423864094816d16d61f9c1fb8045031e0a9a099cb250f0e005429c8e950cbe12746ed850b03ba005c378810b097e166a093cb2500262c8411f821304522a2c1a987bf12fe2de47818127157904a60098b2106aa0d4c1a78ad314de2a2c55283cb03f20202085c0a900262c8458d80150f0e049c55e830902523a6c31d806103ba0a2417586f70de215b423b849d16121c0c3db8a8b12fe00dc66a8aa5021616a2094c787002a04a4095c061033a077417591ea82530f84569893d024e2af418480a900262c8458d880d164600943a687b9036e25fc0658b7914de2eac8e841278f0e3bfc08cc3ed15a5032658d8b1f0d36004c59080911632271c59182cf004a1eec4c1898112fe321c1d08c65128a335472a83971cc209bc14886030e4a0a5407788f909c210cc2d040bd80260244591802516422c6c58c89c71dfe2c7c167869b10c22a2c11486f101921c0c4c38e071b362b9c72186050c06155405e411596362c7c68b8ed88123024456940bb830a06242d240ad877a11ac1564091815a2a940098b21069e004c5908b25017602b455287b91302024458d814919a102460098b210f72260459280ad154a268c591800101210436a04810c82270414591411185d206742a18446821f1c8439186a709f214a416984e0817702ec59288131001041601280c88177004c59080ad154a0d3c05d8b24818b0fa42bd40bb87c202b4552867110260fb41f883ef06022af4223810f0faa268c8368b1b0712031458f8b09163a1cec15b8779151604142ae855b15ce312405d91f915f104160628b1d10260e2458489a316360f840568aa50222188c4e4862715f236c452d83cd15ce0414537411187de1a3440989cd0d25043e0098b21015a2a9459181a113020322085c0cb058504065848db714dd03d61f083ed0f5502b60568b2481bb02a464640db9d92159a056c091039a2c7c05686a1018a2c72069c08f0351031640984f713a2034c06240ad861202b40098b21004a2d72069c791088d033e1af80d2815b2c8c83683cb10322c7c4d18b1b015a2c942e38bf313920ac404f8abd00262c848af835f0a1a2a2a056cb23134620648368bf3057e0aec3b9402580262c8406d80cf004a2be40098b2106aa019c537402580262c841aa8a6f019e2b4c0068ae70f6e26046478025163611543a680ad0d7d00960098b2115a600941aa8a6f0376033c0068353151603742be83490faa081c07a8b1d1c761bf405781390aca434c28b86ef245e019408882f9234a204ca1d40f581ba004c5908ad30f6e26046328007157a41444c38bb91c860d4c01289c7164a073458f8e210f061cf43bc860904221e9a06ec0cf01ba03d458d8c2515a503d606780dd00262c8407a8ae70f6e26043a680ad191e3e8206ec01301b62c82012c0131642009406dc353151500ee1d085ff2455009606787d501ba2be41c080db1636081c5698025130230b463287dd0fb20e8439c928d00761b4207ac01316420d54569800b14dd036e569801301ba2be459087b7130230b43ea8381019e160422a8ae70016036a06ec23700262c640678b21138e0374573835515a629bc15c81b316362af43db898118ca415c4c38e430aaa1d34905905121021f7c30182c90421038e2aa874d21021f7c16482f281bb033c0098b210256036e1aa8a6e819f004c590834f154902d655e80011302009202dc0dd02a1013e59286991632004c59083a1138e2b4c0678aa50f6e4a244c0898712fe07846328e431772133c5bc8287016a29bc06d8355009e2af40f3830902a20f9402d404f94de004c5908ad306aa512c62983371516462463a81750eee013c5d982c281b728a458c40b583c20e8405a808115f1033e34c80131642367c0098b210d320c743dc8317130103260098ffc816b004c59087b7130202b405a8ae6815b1d340098b21191e319461681e1138e41ac3ed84551f6635041d082a5255602a418f869f0d3a2a9412281f3067202b4569836114dd02d60068ad2816725fc66a89871c863f1c88c8e83059502460018abd07da051c2398813039a2ec44008b1f0d1a0b8c89f8aa50006004c9a98b20810b039c1a081891c8901a600b86fb094a2c1c592857114fa2c5c0708ab3016e012c5a683011d8a1b540598b7919aa17bc07894012292169c0c4817111ce0c3c243404187ce052c467401788d23afc37d86cf195a16d40ad856b01b62754736801700d20af42cd86251cde146431a8787008101a637d84690d9e16d40ad8ebf01b61bd42e682990b9e11dc03440458ad60112034c56b164201168e887bb038625fa020c625008a059421a839d1595005e2c685b508d21bec367815b13aa0784656801701c61d9c0808049202e43ec14c80c9073e)))) (q (q (q (ReplayFast.packedGroup 6 0x29bc5458403043a092460182ef05e203f408b4011964a0244002805707022c8c0098b21004a1eec4c4893312fe33545bc802b163e2c640088059042603d474d863b0202377c0068ae680b300145918013164200943dd8981185a015c57c80911632004416d80a9161200ac58f8787007625fc66a823f0de211dc7a6802705ee18ec06b800d06c23a6c49e85db247e104c66240118122001402b838100562c7c5918013164200943dd8989126625fc5bc8b1900222b9c6ef863b1d360fc407a83ef042619a4223405780562c7c020c04500e900165928091079600ac58f8013164238642e3880d15f2064c2fd800517e61edc0a6816f16361ce44c08c8f114a115c227845515ce010458e8be70d3207847ea833903d20d7c5454041901a38643c38011232a060449e84a705f500ae0098b21012201b4584871706262c644e3802b16361edc4c0897f191e31945bc8cd500822c8c012829b1aee09ec06a80cb070218141d081e10102082c1618309011a0d0c0e4809680830f2c0098b2100562c6c04887170a5e078459285c7101a01c43f68e890562027c02b402b80da0104591809b157a0c241e58013164202445848b250b8e203433d87ed017e18c43db876902de05ac4bf928d00b22de4091802b06920f845d58a6e813701045918481101a2c92020c013164202440368b091632271c0128105130225fc6328b7919aa032c0208c25157a0c240468143012f0c2404d404180262c840488b19004a032c082897f19aa2de44c08c6500da2c244e3814300822af4184808d01350106036801316420104573800d05862a2c048810512fe33545bc8981004a2c2458c8d8d05ee452459283ed227e09bc0558097011a3db416882d7090d025e23b8ae7002604144c38bb91642271c18681b90eee10dc04b8b1c80832a2c048810512fe33544c38bb913021c5c0368b09028601043d88309019a2c9455e820104120fb489f80dd0522047c12c8b1c8083004c048810512fe3354590806d16322c246c6802501962de44c08c65138e023404d8abd01ba29bc17b82c3175611ec168804081bb0ed401287d50122004c59083610366057c199409b9b1a415c04d823c81ab1d2c1528982819b004c5908309157a0ed484d833714de0b0c06e40cb8c061d246fd409b8e960ea44c1406d812201b404d83cb00262c8438b8b250ada203440183f10f6e111c4c38ca117722c7499e8a8b0ad2354c038409b8122004c5908b23004a1cf46fd8569070101b60488b1900262c8418989c701362c8c03680250e7a04141098dfb1302261c4bf8b250c0a180c6328e4317722de46118b8d163a00441158ae715160664413810704161dec1028f02813701e40488b2507de026a036c0911632004c590806d0e2e2c8c012873d020a37ec4c089870bfe323c63289451c862ee461183a1164a032c58e80e9267a37bc7708e7f0a422a2c11d835f18420452065c7930ded01b60368b248137203406682dd100101b62d7806d07de11dc89a8b23020a261c5dc809b100d01b623b8013164201b424a800d163a29bc1aa87bf130e2ee46f7406d95ce01b42b380d515160d7c06540d581222c640098b2100da11dc1a987bf130e33bc06583610215032e0098b210e2e035406583cb0662078429740d5840209941988cc32409032e0098b21164600943dd8981243e2c6a036c47700262c84065849b09321bb424a86eb15ce035403680ed15160d7c11490b316361a6c3db8981021a487c591410d80262c841e58d03066201cc0f08daf15f103b65738237045e01340098b2106a6024458c87bf130e33bc076810b9dae29ba076c01316420d4c0488b190f7e261c6778361035e03b44ad812d163616e46808af881ab01e406a40cb842611dc0488b1d22722ee44c380cb00f20b64172810516462c94066c3cb0b8e20349f840cb963a084c23b8235046607641af91391772261c19883cb0225026e3c78793163e37bc58e405395a6004c590809100a62c8c01287bb13022514632804523a22c7c58c89c7013618f431f80cb157a415c0f390511c421cf40a8877d04e6043a065c045163e014c5918b250136032c0098b21012200943dd89891916260463291d116320fb489f81b3076a076c53783370152450c33a8e20819718ec0098b21012200943dd8981128a319458c89c7154a05644368abd07da201c3bb8e210e7a01fc08e826f021d026e0098b210122014c59180250f7625fc66a804523a22c7c0e38b19138e169404d8aa50f7625fc66a85a5190e39544c4893316f2260464a8c651b1a36dc0728301187a02340a981b1047a21e480c409b808a004c5908569163e0b0c03380cb06c206cc5459243157a143458d4053964a0114569880d00a6022c02b8b1a811701842c885890b1e0af2030c80d24d5014e029808a80af2c7c0098b2119ae2af2029c62d00ad0116592806100262c8459180250f762c8c592805301362c6c0228119157901164bf8b79130200940098b21164a014c1f08045163a073c1848aa5279a0d041008a8b0ad2361c161409b808a2c7434c809b1c2a2af204dcb250232014e0098b2100a62c6c0228b1d01362c8c01287b913023194056c0910e9a013c3ed409b80c22c92029c045163a2c940568abd01362a941008569161203343ae8052819b024458c801316422c8c01280cd0f76) (ReplayFast.packedGroup 6 0x4d2401c407988c24232038c5f90009010e050804280630284018406d81424e02030c0a125b1016605085da80af02841bc40558142276a029c0a10bbd013e34e869f0479012e050920d15b901162b88004808300e4001c003000900ee0a08004802315ac008403980962d32015c1e120150096042818280271acc67b401180a601d2004c3070355001656980911632004c5908005154a004458e80091646009401587bb1302261c63280011c862af401c8b1f164a0fb440387770e7a209c5148ae7002e2c6c297869b062d00e60088b1d0056001455280091646004c59080250f7626040008abd164a0fb474d402b802602440048b23004a004458e8005154a2c6459089c70c7600ac03c8175032e067401c8b250cc62c243dd898112fe26240008cd512662af401d8a8b054201041e78787250608bc23b8e6d1dee2b9c0ab8cbf0a9e0a2a020c0091646004c5908005154a0244012802b0f7600ec54582a1190e05d431d8b19138e2c7c39e80cb1caa07f4083877d0ef6060a01dcb2500222c740048b230026024459080250056198c3dd898118ca00e458c86fd00762c7c39e8a29002e0aca01dc011163a00e40028aa500122c8c0098b21004a00ac59286630f7626040008abd12fe3354584819d032e01e431d83cf0f0e40cc9414039800a2a940048b23002604144c08001157a2c6c015802516421d344c183a1116d00ae5928011163a00ac2b6879307de19842ba8800805718ec009809100122c8c0128011163a2c840028aa51632271c584866505fa1b6407587bb0a3a14fc29d8981130e323c63280011c862af41f6803b163602f4015909f0e9a08dc0aa80c900aa27e457384f50072038a01dc53f00122c8c0088b1d25060bac0418eb30ff62c7a015c011163a2a2c1f68009164600145528b1b017a4fdc117823f163d00260088b1d005600245848b25232a15b2004c02b0076004458e80131642001455280910b3a1994406834f0f76261c4bf8e4319aa01141f0880118761ddc36c8b1f009e010458d873b0f4e2a2c17680090201010601580910b3a1994008880d008a0f8440086d902ea004c5908005154a2c641a787bb131224cc4bf8cd5130230b401d808b00c22be42fd8db71f1e0102027c09100561674332880d00222c7402283e118762c7c400877700262c840028aa516320d3c3dd8989126625fc66a89871c8626046168c8f0076271c30d8e371636022c0308af90bf636dc027404580262c840028aa50122004458e802b0b3a19941a787bb12fe2de4180833f042601141f882eb01d5011602280131642001455280911632004458e802b0b3a19941a787bb12fe2de44b68989126633544c38e43130230b4647880d0076271c4008c3b0eee2c7c30d8e371636022c0308af90bf6013e7c78958808b004458e8091005616743328005154a004c5908b19069e1eec4bf8b791ad60b0c07280e706020cfc66a898110fa3254406803b138e2a2c1b58045100230ec36c8b1f035e062c1d083bb03a62af41be81a2808b004458e80910b3a19940098b21000a2a9458c834f0f7625fc5bc8301067e084c6b580e712da26244998981191e271c1f8811101d649d429f9267163608fc5738b1f0b961e5c0ab8cbf1d3a0a2a015c01100562c72020cc9b0cf100ee0088b1d0c7600ae592880d232a32843a74011805600441f68b248023004c5908005154a01040088b23007600ac1dd80da80834d4c58f403b80222c8c01586d5012200ec592880d07da1b745d8403b812200ac0088b23164a0eec40683ed1762200432486d8806b1edc4c38bb9029e00d2015c02b16361a640098b21000a2a94a268abc805700445918b25101a01840158b1f0eba30046248bc70a2a0aa2015c013164200145528abd060605e2008c005154a02d40098b210122001455280250f7226046168c6500222be43ea83810056271c003807f185a25cc2c186a50d46029a015c25b0fb900460028aa50602001455280131642009404887b9130231940088237005600ec64a8b19138e01046a587db0642180c0438b5c8083001455280131642009404887b91302319403f8989126600ec3c0877f1632271c02287530fae0102022c005154a004c590802501221ee44c08c6500fe08dc4c38e431632271c6fd80450c062c6c10887df0b6a2b9a022c091009d0106083820c807702444368b188057004411b801316420014552802501221ee44bf8b79130e2ee4721898118ca2c64015804100fe21b401d40418aa640fa01dc025138e084416282c7052d00ae0488b190f4e40b439c874d15ce137c58d401186f62a2c0098b21000a2a9401280910f7225fc5bc89871772260464a8b19138e0c0499e821d03ae0a8419f8343163e2c6c0c2804501823b4c63a86a3098a07f439c8753021206ac049809508c64dea002c011163a00145918013164200943dd898118ca00ac58f80911632271c02b8abd061202b458d80590e7201044b98af907021a8c01d81ad1a5a38f425280a9088a4774199405981222c640208a2880af0ed40088b1d000a2c8c0098b21004a1eec4bf8cd51302323c0158b1f01222c640208af90702015c6968d8d01522c2419b822d03c231f458d4057876a004458e80051646004c59080250f7626244998987112a024458c89c715f20e0469680a9066e0ccc0f0836106be)) (q (ReplayFast.packedGroup 6 0x1ec03e8537238100ae3db898719de22542aa803f26ce02fc2228293176a093a014c0050706048c00c4023800a110400c400596760e0c00c83cb012e008c54c83530f72261c44a8011160e00145a180310d32087439c8c750fe61e842fd80a10492078435a825c800b025c0088b071676008c54c83530f7225fc66a8b79130230b4647801916620e0c014800d14fa00145a4805d1b5a1d1408c844f008a2cec0f28b0713c62c5c04c80cb047a0c340f9400587060064014800d14fa129436a809700222c1c59d802315320d4c3dc897f19aa2de44c08c2d191e2cc44f18005008a2b2c58b8099061236dc0708bab1e1a032c31e802705a205c40ea88e703da40c47334029812e0044583802315320d4c3dc898100322cc41c1802f15ea045c2aa936714fa360406c4023870600641e5809700460e0c1af83cb27f20352011c0290fe61ce4018401980322acc04b8b3113c60e0c040802b169200d401b8a99086a4c3c3dc83bb1302261c6168c9517724cf45a18011160e00cc37d8023015200f413f87f30d96118406a89d503fe00ea01ec0dd07060eec63787e5036a02b40b9402386021f5465c8bf703c207ac08780230d9d00ce04b8019005600d401b930f16922a640408ab30f72261c0088b07131224cc4bf8b7919de390c4c08c95185a0e0c1dd80f706022cc44f18af50aaa00cc20a803d0fe617ec6ef867f011e011c22284510da20a2c0f080b91971011e25585870a5602e40df403d8f72261c7218555082a00cc4bf8b791302325406e838307760c0439c8c6f0fca03ac149814d036a02b43bd8173015232e4732823903960cfc0c2895e806f00d40158b490102006455980971662278c1c1823706d6004458387bb1302261c6168e43177200dc5a182470f062e34109803d15ea020c384804701aa09a413581e105da3614627403d8aaa40b480f82a31f1e084201bc383006a0dac00c8037008e04dc0484037802203a400c403580562d2400c8ab3012e2cc44f187d514fa34f44c08987185a32547218bb9006a2a6421a933d168601a457a8555082a004458381291a1500d604b8b31156629f469e89871772390c4c08c95185a00ac00c86ad13c608dc0088b071a1602dc2fa82a5006a2d0c1238ed3021a07d44428f8f024900d603480e88057006404b802b00be4c3a015c03500322acc180808107060dac3dd8981130e32546778037010600ac09540378eba0e0c066805f012e01bc5988af51426155401e80b5202203540938c1e806b00645598a7d1a7a26046168c9500c201bc583401995662cec00c8b49012e01b44c08c2d166200445838f8f0239006659d8ab3012e01b44c388951302325464783010102278c3ea813301ee00445838035153210d40f7803720c20c841ef80b9003100d604b8b3b0266004458380f70e2e2acc0368989126625fc66a8b79130232546168c8f0602020459889e307060dac0888acb1f1602c457a8047008a2c5c04c80351e1a2d0c381844b027204f439c875104f2038c1458135088e3a1405481af02a2098406b82d0827b25fc5bc89871c8602cc08f87a6827308dc17686cd041e0a54108413599721ad467b40b1a2823c340584133812e2cc453e8b3b156601b44bf8cd516f2260464a8c2d191e0c0404089e302222b2c6b18011160e342c05b8de10746451c00981330d6e01142278457162e026411e4133816e09f488a4127887a343a015c3830742312419084670055017e3ae8383024e0354050805e807b00f412f819b0961030e1ad9086816b0e0c62483cd0836044c04981e31366098a030c0b71a1617d41d08060812b404406a82090185017e05a809500bd018680881e10bf6008c8054005824e0014030406f80de0e0a095c0d5202100668a080b1003101865b5838300c2038c05080b500c904a60878d4282230444093c38307760274a3c4111870600140508b6b00ca0a1408840978706268c04b41238796354a03cc36b00f102c622a83c503e202c41014097870641b404b808116922cec1558ab2812f025c15f8382823f0b54129411d991e1e5c616869b213a25cc18380210b0a0c6c96841198d361d1c0f686b881bb46d406e800518dd014627e80508193032402887ac811b023411e4117805e0172077c89901dd00261828008822b1bec24a840080e747ec039411381261cd2088c66d016900ee01d839c816b0a144c280c5016a3f62087c6010bfa0ecc09d88ca821b17f42448586821707ec082c22928d104060dd8101018a04141db9098820b03f404991c9013a0192080c09501fb46cc04840f58156067a071c78901c501e60dd85d500f1022e35b86bf0d3e0a94045409d815a17940484079808e25ac7568137013a123c03c40ed842610da040c003010103ae3db8c15104d03a637e821f0121021e37e808681c7025439840dd81ba46d206ac00501a903763f680a12379036ea2a920e81ab028403240cd8fda1fac0508c488197180420740c98f4e13fc3d640bf85e2099a05ec6fd0269017e02f89f2800b187c00240b58be20012056c13d000902ae09f8004814f17dc00240a18c3a001204fc64b0009026e3228004812f184c002409589da0012049c4e9000902462ac8004809f1ec4027401d803a029a00fc01f04e90086010824a8117007c12240878ad20aca041c709209101563ca80548103) (ReplayFast.packedGroup 6 0xbca03874d20d6008a00ac001001e006c00c801d017a4d543a683491a4600043ed83a100ea52d400a8072803b0084007801d004a00cc02287b71302261c4bf8c2d18ca2ee45bc8cd5194a2d0c5658b17160e2bd4a038e2720d60854828810701ce00a2019c001040e0d24006917e804b000400e8237001e2b2ca308b0700162bd401087b71302323c6329055024200243db898118ca323c599800708aa1d34011c08b223d007600794610037019c000401986aa00d2007c0030042000c57080030f722604632801100aa1ee44c48c8b12fe33545bc8987112a390c4c0801b0022010400787390fb217ec021801900661f6c074804d15960ea40ae867116922a6457a8b07042a001c184813b020e21ec069802314fa00940dd809b0b7e007434791f100e100ce0078739008219c400880190ec21d7c02287bb130225fc6168c6516f23354652803315962c1c53e8b17042a0c246db80b3010a248c3204033a4620002009c0010dfa227a007c9e300221ee44bf8b791302319400787d90fb605740098acb075233545a48b070c0e0c240228025807a2c5a011c03f04ae040c803877b00b5004e000800f0032010c05787b912fe33545bc89871c8626046328c2d00221b5438b8045194a2b2c54c8b07162e085418480b3010a008a007d3630ea61d54000801b0032010c05787b912fe2de44c48c8b1302319461680410ce200440228ca515962a6457a8b07162e41541848085027621ec0d4800f0a4629f2007c00106c2003c9218090801f000405480c7001e11148fb8e4f00260192011c11f00d5007e60e82b480330114001801b0f7225fc66a8b79130231946168c8f002232945658b3b160e00bc58b9051000e1d3482a86b70612006200ec00106c216fc0dd80a3003d006e0018ae10006000400d8739094a010c0088023006600ec067800d0f76260c4c0898712fe26241d08c651c862de466a8c8b0fb226b40ae8025022a00143388acb162e2a645a48b07075202cc3038309020e0214098801c804b036c00040238002004400d87390046434c3b0875f029a48c43dd8983130225fc4c48c6516f2322c3ec89ad008a2b2c58b8b0714fa0ea4059860701c20c24083808505a2060a00dc0010086008c37d801a8047016400887bb1312322c4d6897f16f2261c721898118ca30b425280050ce201145658b1716762c1c53e874d005a4144059840300a20c2408380230049017600083dd012101660068000809307b410540438006010a023cdb30f7100c6018820a8087008456589e316861ee44c0898712fe31945dc8b7919aa41441848011160e41540038215020e011458b80850053029407f401f800206ec1b085bf0259006e36582010121004e03190d301263e1a004c31300030e0c00180390006008404080410ce20024009800100362acc53e89e315321efc4c0898918ca322c0088b070092131c43c804700d22bd200dcab3008206ec00080450ce2278c58b8a990f7201dc4c0898712fe2b2c6168c65192a22545bc8cd5060213140148af500222c1c00d906b009202140c1892505a21b3410c8641003d00a60008a990f72260464a84c50602319403f897f16f2261c72180771596011458b89e30012004c0208671094a005c5838049010a006c0c182d50039006e0228b170f7225fc66a8041001214748a480b3018a035c39c93630056027c07a4001956600040048013008a29f458b87bf130225fc4c48c2d18ca32545bc8cd5191601fc03485ef15ea0c04070876d01e2004458b8b0720d602ec8a4801b018500065598009008a004c02083010f6e00a44c0897f18ca00045bc8cd500fe2b2c616807915ea2c5c4f18059008603cc5a4906b007b021401e405980f2021a029c75505e21f6c1528ef2809f1d4c2a88dfb0a024d9a023c0b701f641ca011c2d522650026011808100120aba00fc4790492039400f4009801211ca00ec18305de0322004c7b912fe2de4022804706f6000c0048a99162e278c1288301042e039c06093cc8013000c3dc898118ca01fc64a80130d5a08dc4f184c500222c1c003946f0d460494084888500122d74352801d03ea0c92024c07f000e20a40834047855e000c3dc898100022b2a021c36b0202434c1dc809c8083000c002403d82860232002c005008500ee0028e2e806f00141fc4035800a29ea019c0050ed500c63ac87db054a1ae2015c0e30235004e0088003002600e2011c0030041004e00180050086004c57e8aa1069e00145828aa1159e1d344df86711c0e1ee44c08c8f18ca000484f87db15720ebc0798a8702fe0712009c00301022cec55980210f7626046168c9518ca004a010c005169d004e84f80210026008a010c7bb13021ec401040138d3e1a74016801d00260c92010cc8f185a319484e8973213e20a418380210d761612014c3af1fde352a011c7bd130242743db898118ca427c2639141060e00840448bc28033021402740058082000c04b802915321edc4c38bb9000a0e0c00c83cb00462d0c99e80951691008e011809700521edc4c08b07000a0e0c00c83cb00560034026804500b200c463787f30bf60354104845e80630d840da80c7025d00ae002802915320d4c01180970f6e25fc66a8981185a2c1c59889e314fa01240228b170132014c6db80e1019618f4013847700562bd437d898d09b6))) (q (q (ReplayFast.packedGroup 4 0x390c4c0894518ca002c1bd89e316864d8c5a482471bf61f6c5c68a471dc248440ae81d109f203ba000c00f00160244000828d01be089c00c8023004a0ffa00cc75f0225003e001800f0041005600a800a801f000c0088b070f6e26040078c6505364cd40ae8c8f003e002c1bd860700120a9459d827b1691003e007800d0022002c00c80570036447c1d0809101a2007200dc02d001600ac055873901fa024404980250bc90066005802d002b006c048828d0bca3b2405382cd0189003e00c8015001d0066005802d01220064082400f95ae003498a898118ca323c68b804b001e011a016c003005e1edc4c08c2d18ca00445839407191e32ec005837b15322cec5a18b83200a00b400487da805f000c5708015801a004400a805c801b000c0068ae080571ce401580368003388c00040098012082a014cb59000100961de800080473094000401d8666000200dc3b5000100660fc8000802b0d7c000400f95b6002434d87d902ba002c1bd918f0b2e00c2006c001001a002c1478090801b000c0108b3b0002002c00681b3160e1edc4c08c8f003e2bd49058609001230b4647906b08aa002c1bd874d223e3e84024808a8017000c570800b053e003a005c00f28c2000400a801d046e002c009802100121edc4c08c8f185a319459d8b0715ea) (ReplayFast.packedGroup 2 0x2a640708005160e501c01384771846001c004904100a603e43bb80ed15e90016000800f00262a640088b49001a29f43dc8989191626b44c38895130231942be801715ea0014029804f0ce2308c14e8e208023003c0008015001a002c008801900ae00a404840198216024200ac015000300043dc89871772)) (q (ReplayFast.packedGroup 1 0x3c002800d00950016005800d00463bd2000cae10002003c0058045002200343dc8989191626b44c388951c8626046328c2d06f6004c53e8b49162e) (ReplayFast.packedGroup 0 0x600e400180210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h56 h58 h59 h61 h63 h64 h91 h105 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3959,Z880,Z880⟩,(R Z1586 u91 91),Z2342⟩,⟨⟨Z315,Z3489,Z315,Z315⟩,⟨Z1035,Z4034,Z1035,Z1035⟩,Z1760,Z2465⟩,⟨⟨(R Z551 u44 44),Z3689,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4118,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1431,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3314 u120 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z913 27),(R Z3977 u63 63),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1634,Z2366⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3546,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1071 6),Z4052,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1796,(R u57 Z2499 57)⟩,⟨⟨Z571,Z3749,Z571,Z571⟩,⟨(R Z1291 u58 58),(R Z4137 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,Z1481,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u56 Z2863 56)⟩⟩,⟨⟨⟨Z162,Z3341,Z162,Z162⟩,⟨Z962,(R Z3997 u45 45),Z962,Z962⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2406 u45 45) u63 63)⟩,⟨⟨Z450,Z3591,Z450,Z450⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1834,Z2579⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,⟨(R (R u27 Z1345 27) u59 59),Z4156,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z2003 71),(R u56 Z2757 56)⟩,⟨⟨Z789,Z3918,Z789,Z789⟩,Z1514,Z2257,Z3095⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3410,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z4015,Z996,Z996⟩,Z1722,Z2425⟩,⟨⟨(R u27 Z484 27),Z3641,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),(R (R Z4101 u32 32) u63 63),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1874 u5 5) u45 45),(R Z2617 u52 52)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R Z2060 u120 120),Z2786⟩,⟨⟨Z845,Z3936,Z845,Z845⟩,Z1534,Z2273,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3963,Z889,Z889⟩,Z1618,Z2348⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,Z1772,Z2475⟩,⟨⟨Z555,Z3708,Z555,Z555⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4123 u45 45),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1938 70),Z2689⟩,⟨⟨(R u7 Z706 7),Z3863,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),(R u105 Z2144 105),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3982,Z928,Z928⟩,Z1638,Z2371⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4056,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1803,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,⟨Z1306,Z4141,Z1306,Z1306⟩,(R u7 Z1973 7),Z2729⟩,⟨⟨(R Z763 u32 32),Z3901,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1490,(R (R Z2195 u44 44) u59 59),(R u56 (R Z2882 u52 52) 56)⟩⟩,⟨⟨⟨Z188,Z3373,Z188,Z188⟩,⟨(R Z973 u52 52),Z4001,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1696,Z2411⟩,⟨⟨Z460,Z3598,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4088,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1838,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,(R Z4161 u63 63),Z1375,Z1375⟩,Z2016,Z2761⟩,⟨⟨(R u1 Z795 1),(R Z3922 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1519,Z2261,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3432,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,Z1733,Z2431⟩,⟨⟨Z501,Z3649,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4105,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2627⟩,⟨⟨(R u70 Z673 70),Z3828,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R u121 (R u105 Z2093 105) 121),Z2797⟩,⟨⟨Z854,Z3941,Z854,Z854⟩,Z1562,Z2304,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3297,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3967,Z897,Z897⟩,Z1622,Z2357⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3509,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4042,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,Z2484⟩,⟨⟨Z560,Z3715,Z560,Z560⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R Z2696 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R u105 Z2150 105),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3326,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u91 91),(R Z3989 u32 32),(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1650 1),Z2377⟩,⟨⟨Z431,Z3570,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4061,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1825 u44 44) u52 52),Z2548⟩,⟨⟨Z580,Z3760,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4146 u63 63),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1988 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3906,Z772,Z772⟩,(R Z1502 u32 32),(R u105 Z2211 105),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4005,Z978,Z978⟩,Z1704,Z2415⟩,⟨⟨Z469,Z3611,Z469,Z469⟩,⟨(R u7 Z1127 7),(R Z4092 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1844,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3801,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),(R u56 Z2023 56),(R u56 Z2766 56)⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,Z2265,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4024,Z1013,Z1013⟩,Z1743,Z2435⟩,⟨⟨(R Z524 u91 91),Z3654,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u56 Z1176 56),Z4110,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R u121 (R u105 Z2102 105) 121),(R Z2803 u120 120)⟩,⟨⟨Z863,Z3948,Z863,Z863⟩,Z1570,Z2311,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3306,Z35,Z35⟩,⟨(R u27 Z903 27),Z3973,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1627,Z2361⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),(R Z4047 u63 63),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,(R u57 Z2490 57)⟩,⟨⟨Z567,Z3721,Z567,Z567⟩,⟨Z1275,(R Z4132 u45 45),Z1275,Z1275⟩,(R u70 Z1951 70),Z2707⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),Z2161,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3333,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3993,Z952,Z952⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨Z440,Z3577,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z610,Z3775,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1997 71),Z2753⟩,⟨⟨Z781,(R Z3913 u32 32),Z781,Z781⟩,Z1510,Z2253,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3386,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z4011,Z987,Z987⟩,Z1715,Z2420⟩,⟨⟨(R u27 Z477 27),Z3632,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1142 71),(R Z4096 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2610⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2038,Z2771⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,Z2269,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4029,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,⟨Z1200,(R Z4114 u45 45),Z1200,Z1200⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u91 91),(R u121 (R u105 Z2109 105) 121),(R u56 Z2807 56)⟩,⟨⟨Z873,(R Z3954 u32 32),Z873,Z873⟩,(R Z1582 u91 91),(R Z2326 u125 125),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3260 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3960,Z882,Z882⟩,Z1614,Z2343⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,(R Z4035 u32 32),Z1037,Z1037⟩,Z1763,Z2468⟩,⟨⟨(R Z552 u44 44),Z3690,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1223 57),Z4120,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2683⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1433,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3315 u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z916 27),(R Z3978 u63 63),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1635,Z2367⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4053,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨Z572,Z3750,Z572,Z572⟩,⟨(R Z1292 u58 58),(R Z4138 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨Z746,Z3897,Z746,Z746⟩,Z1486,(R (R Z2192 u41 41) u44 44),(R u56 Z2869 56)⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z963,(R Z3998 u45 45),Z963,Z963⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2408 u45 45) u63 63)⟩,⟨⟨Z453,Z3593,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1835,Z2580⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4157 u63 63),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨Z790,Z3919,Z790,Z790⟩,Z1516,Z2258,Z3096⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4016,Z998,Z998⟩,Z1727,Z2427⟩,⟨⟨Z487,Z3642,Z487,Z487⟩,⟨(R u71 Z1152 71),Z4102,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R Z2061 u120 120),Z2787⟩,⟨⟨Z847,(R Z3937 u63 63),Z847,Z847⟩,(R u27 Z1545 27),Z2274,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3964,Z892,Z892⟩,Z1619,(R Z2351 u45 45)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,(R Z4039 u45 45),Z1045,Z1045⟩,Z1773,Z2480⟩,⟨⟨Z556,Z3710,Z556,Z556⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4124,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1940 70),Z2693⟩,⟨⟨(R u71 Z714 71),Z3864,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R u105 Z2145 105),Z2845⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z931,Z3984,Z931,Z931⟩,Z1639,Z2372⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1820 u44 44) u52 52),Z2511⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,⟨Z1307,Z4142,Z1307,Z1307⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨Z768,Z3902,Z768,Z768⟩,Z1491,(R u105 Z2197 105),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨Z189,Z3375,Z189,Z189⟩,⟨(R Z975 u52 52),Z4002,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1698,Z2412⟩,⟨⟨Z463,Z3602,Z463,Z463⟩,⟨(R u7 Z1122 7),(R Z4089 u63 63),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3789,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u27 Z1377 27),Z4165,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u56 Z2017 56),Z2762⟩,⟨⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1520,Z2262,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3434,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,Z1736,Z2432⟩,⟨⟨Z504,Z3651,Z504,Z504⟩,⟨Z1158,Z4106,Z1158,Z1158⟩,Z1889,Z2630⟩,⟨⟨(R u70 Z674 70),Z3829,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R u121 (R u105 Z2096 105) 121),(R Z2800 u120 120)⟩,⟨⟨Z856,Z3942,Z856,Z856⟩,Z1563,Z2306,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3968,Z898,Z898⟩,Z1623,Z2358⟩,⟨⟨Z368,Z3510,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4043,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,Z2485⟩,⟨⟨Z564,Z3716,Z564,Z564⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u70 Z1947 70),(R Z2698 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2154,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3327,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u91 91),(R Z3990 u32 32),(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1653 1),Z2378⟩,⟨⟨Z433,Z3572,Z433,Z433⟩,⟨(R u70 Z1095 70),(R Z4062 u63 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2551⟩,⟨⟨Z586,Z3762,Z586,Z586⟩,⟨(R (R Z1318 u89 89) u122 122),Z4147,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1991 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z775,Z3908,Z775,Z775⟩,(R Z1505 u32 32),(R Z2221 u123 123),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z4006,Z979,Z979⟩,Z1705,Z2416⟩,⟨⟨Z471,Z3613,Z471,Z471⟩,⟨(R u7 Z1129 7),(R (R Z4093 u32 32) u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),(R u56 Z2025 56),(R u56 Z2767 56)⟩,⟨⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2266,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z4025,Z1019,Z1019⟩,Z1744,Z2437⟩,⟨⟨(R Z525 u91 91),Z3656,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1184 u32 32),Z4111,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,(R Z1422 u91 91),(R u121 (R u105 Z2104 105) 121),Z2804⟩,⟨⟨Z866,Z3951,Z866,Z866⟩,Z1575,(R u105 Z2313 105),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3309,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3974,Z905,Z905⟩,Z1628,Z2362⟩,⟨⟨(R Z391 u41 41),Z3521,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1065 6),Z4049,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1789,(R u57 Z2493 57)⟩,⟨⟨Z568,Z3722,Z568,Z568⟩,⟨Z1277,(R Z4133 u45 45),Z1277,Z1277⟩,Z1952,Z2712⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R Z2169 u122 122),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,Z3994,Z953,Z953⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z442,Z3578,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1831,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,⟨(R u27 Z1336 27),(R Z4152 u63 63),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1999 71),(R u56 Z2754 56)⟩,⟨⟨Z784,(R Z3914 u32 32),Z784,Z784⟩,Z1511,Z2254,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3388,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z4012,Z990,Z990⟩,Z1716,Z2421⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨(R u71 Z1144 71),(R Z4097 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,Z2613⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z2039,Z2778⟩,⟨⟨(R u65 Z824 65),Z3933,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2270,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4030,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1751,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z532,Z3663,Z532,Z532⟩,⟨(R Z1212 u120 120),Z4115,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1918 6),Z2676⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u105 Z2112 105),(R u56 Z2809 56)⟩,⟨⟨Z875,Z3956,Z875,Z875⟩,(R Z1583 u91 91),Z2329,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z3961 u45 45),Z884,Z884⟩,Z1616,Z2345⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,Z1768,Z2473⟩,⟨⟨(R Z553 u44 44),Z3696,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1225 57),Z4121,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2687⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3316 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3980,Z921,Z921⟩,Z1636,Z2368⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3551,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1074 6),(R Z4054 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3752,Z574,Z574⟩,⟨(R Z1293 u58 58),(R (R Z4139 u45 45) u63 63),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨Z752,Z3898,Z752,Z752⟩,Z1487,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z965,Z3999,Z965,Z965⟩,Z1693,Z2409⟩,⟨⟨Z457,Z3595,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,Z2583⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4159,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2005,Z2759⟩,⟨⟨Z791,Z3920,Z791,Z791⟩,Z1517,Z2259,Z3097⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1730,Z2429⟩,⟨⟨(R u27 Z490 27),Z3644,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),Z4103,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3826,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R Z2062 u120 120),Z2788⟩,⟨⟨Z849,(R Z3938 u63 63),Z849,Z849⟩,(R u27 Z1546 27),Z2275,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3965,Z894,Z894⟩,Z1620,(R Z2353 u45 45)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3505,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4040,Z1048,Z1048⟩,Z1774,Z2482⟩,⟨⟨Z557,Z3712,Z557,Z557⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4125,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1941 70),(R Z2694 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),(R u105 Z2147 105),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3987,Z937,Z937⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z425,Z3568,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4058,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1823 u44 44) u52 52),Z2541⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,⟨Z1309,Z4144,Z1309,Z1309⟩,(R u7 Z1977 7),Z2736⟩,⟨⟨Z769,Z3903,Z769,Z769⟩,Z1499,(R u105 Z2198 105),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z190,Z3376,Z190,Z190⟩,⟨(R Z976 u52 52),Z4003,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1699,Z2413⟩,⟨⟨Z466,Z3608,Z466,Z466⟩,⟨(R u7 Z1124 7),(R Z4090 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1841,(R Z2590 u113 113)⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,⟨(R u27 Z1378 27),(R Z4166 u63 63),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u56 Z2019 56),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z800 1),Z3924,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1522,Z2263,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4022,Z1003,Z1003⟩,Z1741,Z2433⟩,⟨⟨Z507,Z3652,Z507,Z507⟩,⟨Z1163,Z4107,Z1163,Z1163⟩,Z1892,Z2639⟩,⟨⟨(R u70 Z676 70),Z3830,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,(R u121 (R u105 Z2098 105) 121),(R Z2801 u120 120)⟩,⟨⟨Z858,Z3944,Z858,Z858⟩,Z1564,(R u105 Z2307 105),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3302,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z3969,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1625,Z2359⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1780,Z2486⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨Z1271,Z4130,Z1271,Z1271⟩,(R u70 Z1949 70),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2156,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u91 91),Z3991,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1656 1),Z2379⟩,⟨⟨Z434,Z3574,Z434,Z434⟩,⟨(R u70 Z1097 70),(R Z4077 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2560⟩,⟨⟨Z592,Z3763,Z592,Z592⟩,⟨(R (R Z1319 u89 89) u122 122),Z4148,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1993 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z777,Z3911,Z777,Z777⟩,Z1508,Z2250,Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4009,Z981,Z981⟩,Z1707,Z2418⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,⟨(R u7 Z1130 7),(R Z4094 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,Z2594⟩,⟨⟨(R u6 Z647 6),Z3805,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),(R u56 Z2028 56),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z811 1),Z3928,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1528,Z2267,Z3158⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z4026,Z1022,Z1022⟩,Z1745,Z2439⟩,⟨⟨(R Z526 u91 91),Z3658,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1191,(R Z4112 u63 63),Z1191,Z1191⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,(R Z1423 u91 91),(R u121 (R u105 Z2106 105) 121),(R Z2805 u120 120)⟩,⟨⟨Z868,Z3952,Z868,Z868⟩,Z1576,(R u105 Z2315 105),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3311 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z907 27),Z3975,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1629,Z2363⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R Z4050 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,(R u57 Z2496 57)⟩,⟨⟨Z569,Z3724,Z569,Z569⟩,⟨Z1280,(R Z4134 u45 45),Z1280,Z1280⟩,Z1958,Z2713⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),Z2170,(R Z2857 u120 120)⟩⟩,⟨⟨⟨Z141,Z3337,Z141,Z141⟩,⟨Z954,Z3995,Z954,Z954⟩,(R u105 (R u65 Z1675 65) 105),Z2387⟩,⟨⟨Z443,Z3579,Z443,Z443⟩,⟨(R u70 Z1103 70),(R Z4081 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1832,(R Z2566 u58 58)⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,⟨(R u27 Z1339 27),Z4153,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z2000 71),(R u56 Z2755 56)⟩,⟨⟨Z786,Z3916,Z786,Z786⟩,Z1512,Z2255,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3390,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,(R Z4013 u63 63),Z992,Z992⟩,Z1718,Z2422⟩,⟨⟨(R u27 Z480 27),Z3635,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),(R Z4099 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3818,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,Z2042,Z2784⟩,⟨⟨(R u65 Z830 65),Z3934,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2271,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3486,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,(R Z4031 u63 63),Z1032,Z1032⟩,Z1754,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z538,Z3668,Z538,Z538⟩,⟨(R Z1213 u120 120),Z4116,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u6 Z1920 6),Z2677⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1429,Z2117,(R u56 Z2810 56)⟩,⟨⟨Z876,Z3957,Z876,Z876⟩,Z1584,Z2340,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3263 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,(R Z3962 u45 45),Z886,Z886⟩,Z1617,Z2346⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3498,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,Z1769,Z2474⟩,⟨⟨Z554,Z3707,Z554,Z554⟩,⟨(R u57 Z1226 57),(R Z4122 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u7 Z704 7),Z3862,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R (R Z2143 u44 44) u58 58),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3981,Z925,Z925⟩,Z1637,Z2369⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3563,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3753,Z575,Z575⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),(R Z2726 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3900,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1488,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z187,Z3372,Z187,Z187⟩,⟨Z968,Z4000,Z968,Z968⟩,Z1695,Z2410⟩,⟨⟨Z459,Z3596,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2586⟩,⟨⟨(R Z630 u69 69),Z3786,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4160,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2011,Z2760⟩,⟨⟨Z792,(R Z3921 u45 45),Z792,Z792⟩,Z1518,Z2260,Z3098⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,(R Z4019 u32 32),Z1000,Z1000⟩,Z1731,Z2430⟩,⟨⟨(R u27 Z493 27),Z3645,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),(R Z4104 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2626⟩,⟨⟨(R u70 Z670 70),Z3827,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R Z2063 u120 120),Z2796⟩,⟨⟨Z852,Z3940,Z852,Z852⟩,(R (R Z1558 u32 32) u63 63),(R u105 Z2303 105),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3966,Z896,Z896⟩,Z1621,Z2356⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3508,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4041,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,Z2483⟩,⟨⟨Z559,Z3713,Z559,Z559⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R u105 Z2148 105),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u91 91),Z3988,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1647 1),Z2376⟩,⟨⟨Z428,Z3569,Z428,Z428⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1824 u44 44) u52 52),Z2547⟩,⟨⟨Z579,Z3759,Z579,Z579⟩,⟨Z1312,Z4145,Z1312,Z1312⟩,(R u7 Z1978 7),Z2742⟩,⟨⟨Z771,Z3904,Z771,Z771⟩,Z1500,(R u105 Z2207 105),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u52 52),Z4004,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1701,Z2414⟩,⟨⟨Z468,Z3610,Z468,Z468⟩,⟨(R u7 Z1126 7),(R Z4091 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1842,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3792,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1379 27),(R Z4167 u63 63),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2022,(R u56 Z2765 56)⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,Z2264,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,(R Z4023 u45 45),Z1004,Z1004⟩,Z1742,Z2434⟩,⟨⟨(R Z521 u91 91),Z3653,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u56 Z1170 56),Z4108,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3831,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,(R u121 (R u105 Z2100 105) 121),(R Z2802 u120 120)⟩,⟨⟨Z860,Z3946,Z860,Z860⟩,Z1569,(R u105 Z2309 105),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3303,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3970,Z902,Z902⟩,Z1626,Z2360⟩,⟨⟨(R u1 Z373 1),Z3515,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4046,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,Z2487⟩,⟨⟨Z566,Z3719,Z566,Z566⟩,⟨Z1274,(R Z4131 u63 63),Z1274,Z1274⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),Z2158,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3331,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3992,Z951,Z951⟩,(R Z1661 u41 41),Z2380⟩,⟨⟨Z437,Z3575,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3774,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4150,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1994 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z778,Z3912,Z778,Z778⟩,Z1509,Z2252,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4010,Z986,Z986⟩,Z1710,Z2419⟩,⟨⟨Z474,Z3629,Z474,Z474⟩,⟨(R u71 Z1139 71),(R Z4095 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,Z2606⟩,⟨⟨(R u6 Z648 6),Z3806,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,Z2033,Z2770⟩,⟨⟨Z814,Z3929,Z814,Z814⟩,Z1529,Z2268,Z3178⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2450⟩,⟨⟨Z527,Z3660,Z527,Z527⟩,⟨Z1194,Z4113,Z1194,Z1194⟩,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1425 u91 91),(R u121 (R u105 Z2107 105) 121),Z2806⟩,⟨⟨Z872,(R Z3953 u32 32),Z872,Z872⟩,(R Z1581 u91 91),(R u105 Z2320 105),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3312 u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3976,Z911,Z911⟩,Z1633,Z2365⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4051,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,(R u57 Z2497 57)⟩,⟨⟨Z570,Z3746,Z570,Z570⟩,⟨Z1286,(R Z4135 u45 45),Z1286,Z1286⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),Z2188,(R u56 Z2862 56)⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨Z957,Z3996,Z957,Z957⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z448,Z3589,Z448,Z448⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1833,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,⟨(R (R u27 Z1344 27) u59 59),Z4155,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2002 71),(R u56 Z2756 56)⟩,⟨⟨Z787,Z3917,Z787,Z787⟩,Z1513,Z2256,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3403,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,(R Z4014 u63 63),Z993,Z993⟩,Z1720,Z2424⟩,⟨⟨Z481,Z3639,Z481,Z481⟩,⟨(R u71 Z1148 71),(R Z4100 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,Z2048,Z2785⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3935,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1533,Z2272,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4032,Z1034,Z1034⟩,Z1757,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3670,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1214 u120 120),Z4117,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u6 Z1921 6),Z2681⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,Z2135,(R u56 Z2812 56)⟩,⟨⟨Z878,Z3958,Z878,Z878⟩,(R Z1585 u91 91),Z2341,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
