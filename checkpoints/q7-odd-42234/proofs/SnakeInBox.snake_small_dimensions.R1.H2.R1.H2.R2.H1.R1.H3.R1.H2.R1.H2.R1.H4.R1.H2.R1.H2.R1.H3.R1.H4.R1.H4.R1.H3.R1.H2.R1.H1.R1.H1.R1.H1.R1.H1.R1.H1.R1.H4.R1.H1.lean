import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 113812943986883) (lf 130857454854342)) (node (node (lf 3422740499) (lf 1966215) (lf 3422740499) (lf 3422740499)) (lf 3557187619) (lf 15906611405) (lf 139104127590573)) (node (node (lf 50031738724379) (lf 139650191573046) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280873) (lf 14430036119) (lf 2072801)) (node (node (lf 6644080675) (lf 138554169589866) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 53332690001951) (lf 3408183))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 83417800140907063963435012) (lf 2031761) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339638464533) (lf 13893198023) (lf 132507192058063)) (node (node (lf 1946378261) (lf 138551887888456) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 9150593986187843240136) (lf 3383707)) (node (lf 88253503491431971867082756) (lf 1597507) (lf 9371954918370892693662) (lf 3277119))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 1663051) (lf 61030076801099)) (node (node (lf 30238247673875) (lf 102265856147496) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947558) (lf 8265082710607389065360) (lf 16175177961)) (node (node (lf 8117414157133615939732) (lf 16107880534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900734477227884572) (lf 53332555817045) (lf 3277077)) (node (lf 56627600613411) (lf 46734412128323) (lf 6913024067) (lf 3342667))) (node (node (node (lf 1695879) (lf 15704342533) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 5436448843) (lf 68726792478765)) (node (node (lf 7895918115861830975622) (lf 16107601972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638497305) (lf 186922681532436) (lf 2089087)) (node (node (lf 10671579287) (lf 16644833376) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 121510733455565) (lf 3375401)) (node (lf 127005875364007) (lf 125908377247941) (lf 129757943210180) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 127007486189767) (lf 130857387475110)) (node (node (lf 1220755) (lf 16912539772) (lf 1220755) (lf 1220755)) (lf 3691405331) (lf 5436465223) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 136903762043081) (lf 1144052860462170336)) (node (node (lf 11208532131) (lf 17047617662) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 69825364451407) (lf 3178809))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 119311039013063) (lf 136905372803273)) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 16040714439) (lf 131407411994831)) (node (node (lf 4093878293) (lf 123159530176596) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 1794139) (lf 3244301)) (node (lf 99517413499043) (lf 6644359235) (lf 12986944728738600452128) (lf 3391811))) (node (node (node (lf 368669) (lf 3441023) (lf 368669) (lf 368669)) (lf 7449485359) (lf 12175328513094859710530) (lf 13355929156955920744490)) (node (node (lf 47832447049751) (lf 128654135607336) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 1794261) (lf 811059)) (node (node (lf 4228128799) (lf 123159932829786) (lf 4228128799) (lf 4228128799)) (lf 16980091067) (lf 68725718605909) (lf 3522841)) (node (lf 56628540137507) (lf 55531042054213) (lf 1876069) (lf 3342673))) (node (node (node (lf 927837191354318982) (lf 2031749) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 7315529805) (lf 132507057873125)) (node (node (lf 31338296188949) (lf 102266795671606) (lf 31338296188949) (lf 31338296188949)) (lf 101717107974297) (lf 14832804037) (lf 1720444884026638398)) (node (node (lf 14966841503) (lf 128658162139236) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 123709890928845) (lf 3162411)) (node (lf 8486322024707295297670) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (lf 10994736874783114616866) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 1220629) (lf 14630469649) (lf 1220629) (lf 1220629)) (lf 33538930286643) (lf 7449731147) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 136904298930389) (lf 3219847)) (node (lf 1351717) (lf 1564849) (lf 123710025195679) (lf 3391803))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 7315365933) (lf 128107668906181) (lf 9150634525732254580904)) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (lf 103366442524820) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 10537361557) (lf 16107864148) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 1558297154224209946) (lf 3162383)) (node (lf 125905692598437) (lf 13624713411) (lf 15101304993) (lf 3162439))) (node (node (node (lf 1679517) (lf 12214255621) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 118207768879251) (lf 139649252048936) (lf 118207768879251) (lf 118207768879251)) (lf 104465954168982) (lf 1761475) (lf 136904768684216)) (node (node (lf 6375596059) (lf 16107913306) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 68725987057749) (lf 3178785)) (node (lf 100616656707747) (lf 112713432342723) (lf 1603340847750594628) (lf 3473749))) (node (node (node (lf 663569) (lf 14362001415) (lf 663569) (lf 663569)) (lf 16174686383) (lf 14027432139) (lf 130307900350669)) (node (node (lf 119307817394327) (lf 119858981978166) (lf 119307817394327) (lf 119307817394327)) (lf 16711622839) (lf 1761367) (lf 2089213)) (node (node (lf 53328528777241) (lf 139653278580836) (lf 53328528777241) (lf 53328528777241)) (lf 11732412989545260630046) (lf 9298167940976811344076) (lf 3211569)) (node (lf 10920724719606218129416) (lf 56629748359235) (lf 1612349146651181094) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 1646665) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 15704342545) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 14027448523) (lf 13503516619794991923246)) (node (node (lf 837756402579759250) (lf 126457259802696) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 136904298930377) (lf 3449251)) (node (lf 29140078370853) (lf 1548449) (lf 140202699612319) (lf 3178813))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 8560226109437932765320) (lf 61030211084363)) (node (node (lf 7822122132367603810436) (lf 16644243480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 132505178595529) (lf 9372026984762097385646)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 14967070875) (lf 3293455)) (node (lf 8412490009117514285188) (lf 1663171) (lf 7181475939) (lf 3490121))) (node (node (node (lf 647199) (lf 15033171973) (lf 647199) (lf 647199)) (lf 11879702695) (lf 129207314768067) (lf 1941613)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 1515577) (lf 981902380739608722) (lf 208915598639164)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 16980091061) (lf 68725718556749) (lf 3293473)) (node (lf 127005875314855) (lf 125908377182403) (lf 1603340847750348836) (lf 3408215))) (node (node (node (lf 1712273) (lf 15033491552) (lf 1712273) (lf 1712273)) (lf 16174686377) (lf 14832771277) (lf 139104396091621)) (node (node (lf 7969822186296669536392) (lf 128655075131446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622761) (lf 1540282755446259734) (lf 2089185)) (node (node (lf 15100813471) (lf 138553901154406) (lf 15100813471) (lf 15100813471)) (lf 17114325179) (lf 1826911) (lf 3473717)) (node (lf 128105521160359) (lf 56630687883331) (lf 131407277777095) (lf 3391845))))) (node (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (lf 8560118005452542083208) (lf 118210990497987) (lf 130857454854310)) (node (node (lf 3422773267) (lf 2031623) (lf 3422773267) (lf 3422773267)) (lf 3557187603) (lf 8707854109071898132676) (lf 9298240007368016167116)) (node (node (lf 50031738707987) (lf 116560715481146) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 999917878962077846) (lf 2040049)) (node (node (lf 2886000675) (lf 139653681234026) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 69825498701903) (lf 3424567))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 119310502125765) (lf 136904835899593)) (node (node (lf 83418980732527781374738436) (lf 16912449553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608782372) (lf 14966972619) (lf 132507192058031)) (node (node (lf 4093878299) (lf 139651399532616) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 8265118743802991411352) (lf 3227913)) (node (lf 88255274378863047984037892) (lf 4765294659) (lf 1843297) (lf 3309887))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 47830433718291) (lf 116559507521576) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947542) (lf 8855446076609906966672) (lf 16175177937)) (node (node (lf 1302559) (lf 16644751446) (lf 1302559) (lf 1302559)) (lf 12685107381) (lf 53332555817037) (lf 3211543)) (node (lf 56628003282983) (lf 55531042021443) (lf 6913024035) (lf 3178833))) (node (node (node (lf 1433759) (lf 1966085) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 5167996997) (lf 68726792429645)) (node (node (lf 7896026205551422750854) (lf 16644472884) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1405154423445192728) (lf 1531274456545656852) (lf 210015244632158)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 121510733455517) (lf 3408169)) (node (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 129757943210148) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 58827026554915) (lf 127008023060679) (lf 132506789404901)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 6376005711) (lf 1957999)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 119311441666201) (lf 3162371)) (node (node (lf 11476967587) (lf 16913465468) (lf 11476967587) (lf 11476967587)) (lf 9371806279240076607646) (lf 69825364418639) (lf 3211577))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 4094042157) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608667668) (lf 16040845519) (lf 131407411994799)) (node (node (lf 6241361941) (lf 125358553464916) (lf 6241361941) (lf 6241361941)) (lf 103366643761306) (lf 1558297154291458122) (lf 3260685)) (node (lf 125905692565667) (lf 6644392003) (lf 1585320401457250336) (lf 3178821))) (node (node (node (lf 630813) (lf 3473791) (lf 630813) (lf 630813)) (lf 3154468903) (lf 12175328519692063703115) (lf 13355938164155175485482)) (node (node (lf 84022336846697872777953286) (lf 16107503656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107859607) (lf 1745091) (lf 24831082546)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 51133398294557) (lf 3195163)) (node (lf 56628540203047) (lf 55531042086981) (lf 59930162520133) (lf 3375445))) (node (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 1369121227842879504) (lf 6241755205) (lf 132507057873101)) (node (node (lf 10330428896601853558792) (lf 109963377180726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614297269) (lf 119311307415701) (lf 1720444884026638398)) (node (node (lf 8191210140627843104918) (lf 16107995236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 123709890928797) (lf 3195179)) (node (lf 1384489) (lf 8412670172896167501956) (lf 1892455) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 29138736029715) (lf 15033171985) (lf 29138736029715) (lf 29138736029715)) (lf 31339638579237) (lf 6375989319) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 136903762026697) (lf 3227907)) (node (lf 29139809902627) (lf 1564833) (lf 122610245099727) (lf 3440955))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 128106595131529) (lf 9150666052579047833768)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 101167217803412) (lf 53331750395977) (lf 9372026984762366017742)) (node (node (lf 12684861595) (lf 16644735060) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 14832853147) (lf 3211535)) (node (lf 125906229469349) (lf 1614019) (lf 15101272225) (lf 3342663))) (node (node (node (lf 1679533) (lf 13422362629) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 1761427) (lf 2072701)) (node (node (lf 4228112407) (lf 16644784218) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 53332555767837) (lf 3211553)) (node (lf 127004935774371) (lf 117111478853827) (lf 1603340847750594596) (lf 3490133))) (node (node (node (lf 1187977) (lf 14362402902) (lf 1187977) (lf 1187977)) (lf 11879686313) (lf 13758980293) (lf 130307900350637)) (node (node (lf 119307817394325) (lf 123157516910646) (lf 119307817394325) (lf 119307817394325)) (lf 101717107875993) (lf 188022797295686) (lf 17114800353)) (node (node (lf 10625473221738958618640) (lf 128658296356966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325111) (lf 9298167940976811344028) (lf 3375413)) (node (lf 97318121824421) (lf 47834058006599) (lf 1612345298024710182) (lf 3490145)))) (node (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 129204361715875) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 46731190542357) (lf 1966097) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 14027448519) (lf 132507192090855)) (node (node (lf 981871590655615122) (lf 128656283091016) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 123709622395033) (lf 3482023)) (node (lf 55528357437477) (lf 1515681) (lf 9371954918371161194702) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 8560262138234951729288) (lf 61030211084331)) (node (node (lf 7822230218758660702340) (lf 138548666662936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 34638441930791) (lf 123709085556937) (lf 16175194349)) (node (node (lf 12684861589) (lf 123159664394326) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 14698504347) (lf 3326223)) (node (lf 8412526040113556504708) (lf 1613893) (lf 6778806339) (lf 3162443))) (node (node (node (lf 9961593105864873607174) (lf 15033475168) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 981897982156300482) (lf 68726792478821)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813353) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 68725718556701) (lf 3424547)) (node (lf 100617059360931) (lf 117111747322053) (lf 130307766132933) (lf 3424599))) (node (node (node (lf 1812111379) (lf 15435874311) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 15906513101) (lf 132507057823949)) (node (node (lf 7969822190145161576584) (lf 16107618358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622745) (lf 1540282755446259734) (lf 16980582625)) (node (node (lf 10805813401) (lf 139653412798566) (lf 10805813401) (lf 10805813401)) (lf 12819292335) (lf 53332690034775) (lf 3506485)) (node (lf 128104984289445) (lf 56630687948871) (lf 131407277777063) (lf 3424613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 2031751) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 1695823) (lf 9298240007368016167084)) (node (node (lf 10404224882845128286226) (lf 117660227125306) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 136903762043093) (lf 2040033)) (node (node (lf 6644129827) (lf 2031856) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 69825498701855) (lf 3506487))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608782356) (lf 16040714443) (lf 140203907735759)) (node (node (lf 2214830101) (lf 117661971955796) (lf 2214830101) (lf 2214830101)) (lf 104466222637226) (lf 9150593986187843240088) (lf 3178765)) (node (lf 99517145063587) (lf 5033730115) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 11437233557518980268054) (lf 8855446076609906933904) (lf 16175177905)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 12685107373) (lf 68725987057755) (lf 3277079)) (node (lf 56628540153895) (lf 46734412161093) (lf 7181459523) (lf 3211601))) (node (node (node (lf 1695903) (lf 1966213) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 7315497035) (lf 68726792429613)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 12416639157) (lf 14564368581) (lf 210015244632126)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 139103053766861) (lf 3424553)) (node (lf 8486285992611741450374) (lf 8412634141899923931268) (lf 127558718357668) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (lf 58827831861283) (lf 127007486173379) (lf 136904835916005)) (node (node (lf 1237139) (lf 14227767313) (lf 1237139) (lf 1237139)) (lf 3959840787) (lf 7449747535) (lf 69826438324327)) (node (node (lf 102814874558611) (lf 16107651130) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 136903762043033) (lf 3187075)) (node (node (lf 11476983971) (lf 17047683198) (lf 11476983971) (lf 11476983971)) (lf 1564861) (lf 69825364418591) (lf 3227961))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 4094009381) (lf 119310502125705) (lf 136904835670185)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 6241624093) (lf 126458065109076) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 1558297154291458074) (lf 3293453)) (node (lf 125906229436579) (lf 11880144576919061954627) (lf 1585320401323032608) (lf 3227973))) (node (node (node (lf 9887797121271134814212) (lf 3506559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243499) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 87421443301523) (lf 16644374568) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 1745043) (lf 16712016089)) (node (node (lf 2080595991) (lf 126458467762266) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 68725718605853) (lf 3244315)) (node (lf 88858040197222780681601030) (lf 97926090784102505085681668) (lf 59930162520101) (lf 3391829))) (node (node (node (lf 270353) (lf 17046741118) (lf 270353) (lf 270353)) (lf 11879702697) (lf 7315497029) (lf 132507057873069)) (node (node (lf 88520954929301) (lf 116560447045686) (lf 88520954929301) (lf 88520954929301)) (lf 12416639145) (lf 121510330671253) (lf 17114587327)) (node (node (lf 1318945) (lf 16644866148) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 139103053717709) (lf 3309867)) (node (lf 10920724719606218145828) (lf 1630279) (lf 61029808365639) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 8486466154191170060422) (lf 132506789404841)) (node (node (lf 46730922074131) (lf 15033573472) (lf 46730922074131) (lf 46730922074131)) (lf 31339638579221) (lf 7449731143) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 119311307448473) (lf 3326211)) (node (lf 55528088969251) (lf 1548473) (lf 122610245099679) (lf 3506491))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 117110136348821) (lf 125354526933016) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 12396576851988690042896) (lf 9372026984762366017710)) (node (node (lf 14832345243) (lf 138552693194836) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 121510733373595) (lf 3244303)) (node (lf 125906229502117) (lf 13624729795) (lf 8302034753247350751392) (lf 3375433))) (node (node (node (lf 918828892453732484) (lf 14228168788) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 118208171548823) (lf 102266661453876) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 1794243) (lf 208915598770268)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 68725987057741) (lf 3244321)) (node (lf 100617059377319) (lf 125907571876035) (lf 1603336999258325028) (lf 3539285))) (node (node (node (lf 1319057) (lf 14630469639) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 15906480331) (lf 139104127639757)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297257) (lf 188022797295638) (lf 2089209)) (node (node (lf 123705863954589) (lf 16108011622) (lf 123705863954589) (lf 123705863954589)) (lf 12819325103) (lf 9298167940976811278492) (lf 3391797)) (node (lf 101716168335525) (lf 56630151028807) (lf 1612349146650951718) (lf 3514795)))) (node (node (node (node (lf 172037) (lf 3342703) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 1477220814650114056) (lf 136905372803301)) (node (node (lf 46732801155093) (lf 1966225) (lf 46732801155093) (lf 46732801155093)) (lf 33538930286629) (lf 14966989007) (lf 132507192090831)) (node (node (lf 1286173) (lf 16107765832) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 136904298930329) (lf 3514795)) (node (lf 55528894308389) (lf 1450145) (lf 9371954918371161194654) (lf 3309885))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 8560262142083443769480) (lf 59930565173323)) (node (node (lf 7822230220957683957892) (lf 139648178307096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638441930775) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 14832345237) (lf 126458199326806) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 999920078253801626) (lf 3195157)) (node (lf 8412526040113757855876) (lf 46734143692867) (lf 6778806307) (lf 3195211))) (node (node (node (lf 1302663) (lf 15301640197) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 118209782210711) (lf 126455917625396) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 186923151433796) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 128657893703776) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 123709890977997) (lf 3227941)) (node (lf 127005338427555) (lf 125907840344261) (lf 130307766132901) (lf 3473751))) (node (node (node (lf 3422724115) (lf 15704342535) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 14832738501) (lf 132507057823917)) (node (node (lf 7969822190145161560200) (lf 16644489270) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622837) (lf 14564384967) (lf 2072825)) (node (node (lf 15100813465) (lf 16108044394) (lf 15100813465) (lf 15100813465)) (lf 12819292319) (lf 69825498701915) (lf 3522869)) (node (lf 6789194545579406164104) (lf 98530627489893313900199942) (lf 128108608413863) (lf 3457381))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 118211393167559) (lf 127558852591782)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 5436465227) (lf 9298240007368015970476)) (node (node (lf 10404368998033204142098) (lf 123157785346106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 136904298930391) (lf 1974497)) (node (node (lf 87650737709102135901454371) (lf 16913399932) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 69825364451415) (lf 3522871))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 110514274869385) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 11363446580124630417428) (lf 14966972615) (lf 140203773485287)) (node (node (lf 4093911069) (lf 119860995244116) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 9150562459341049888920) (lf 3195149)) (node (lf 125905424130211) (lf 5033746499) (lf 1585320401457348640) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835849238) (lf 1761493) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (lf 12685107357) (lf 53332555816989) (lf 3490073)) (node (lf 30239724199971) (lf 55530505183301) (lf 7181459491) (lf 3244369))) (node (node (node (lf 1695919) (lf 2031621) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 18143619768341) (lf 139650057355316) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974313) (lf 14564368533) (lf 210015244501054)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 139103053766813) (lf 3522857)) (node (lf 8486322024707362447494) (lf 8412670170696942895236) (lf 129757741613220) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 127008023044291) (lf 128108608659657)) (node (node (lf 1269907) (lf 14362001425) (lf 1269907) (lf 1269907)) (lf 1482805) (lf 5302214727) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 16644522042) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399027) (lf 123709622493385) (lf 3195139)) (node (node (lf 93469629776035) (lf 139654889193596) (lf 93469629776035) (lf 93469629776035)) (lf 1564857) (lf 123710025195727) (lf 3359035))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 7315234853) (lf 128107132035269) (lf 8855486620552901755048)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524836) (lf 1712209) (lf 140203773452495)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 1558296054712582170) (lf 3326221)) (node (lf 99517413531813) (lf 13356277955) (lf 15101321377) (lf 3342661))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 129206509478091) (lf 131407546245291)) (node (node (lf 100615582834835) (lf 138549740404776) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168998) (lf 1794263) (lf 16712016057)) (node (node (lf 4228112411) (lf 128657491050586) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 53332555767885) (lf 3277083)) (node (lf 96218610196643) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3424597))) (node (node (node (lf 401425) (lf 14228185172) (lf 401425) (lf 401425)) (lf 132503030849705) (lf 7315628109) (lf 139104127639781)) (node (node (lf 119307280507029) (lf 117659958689846) (lf 119307280507029) (lf 119307280507029)) (lf 12416639129) (lf 990910679573102740) (lf 140203706269886)) (node (node (lf 53328528793625) (lf 138553766936676) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 139103053717661) (lf 3178801)) (node (lf 10920724715757726105608) (lf 47833655337027) (lf 1612349146651181126) (lf 3408225)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 46732801122323) (lf 15301640209) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 7449862223) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 123158724870216) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115755) (lf 136903762026649) (lf 3350935)) (node (lf 55528894275619) (lf 1548465) (lf 140202699612367) (lf 3522875))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 7969930299079227113608) (lf 61030211084387)) (node (node (lf 6641530511650192507012) (lf 16107372568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 114912858317001) (lf 9372026984762365821102)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 14967070923) (lf 3260687)) (node (lf 6641602578041397330052) (lf 1630403) (lf 6913040483) (lf 3457353))) (node (node (node (lf 385055) (lf 14362386518) (lf 385055) (lf 385055)) (lf 11879702699) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 1794195) (lf 208915598770236)) (node (node (lf 6375858207) (lf 139652607492186) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 68725987057693) (lf 3277089)) (node (lf 127005338443943) (lf 125907840311491) (lf 13134568224772871192612) (lf 3359063))) (node (node (node (lf 1450129) (lf 15033171975) (lf 1450129) (lf 1450129)) (lf 16174686381) (lf 14027432133) (lf 139104127639725)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 188022327394326) (lf 2089201)) (node (node (lf 10805829785) (lf 16644882534) (lf 10805829785) (lf 10805829785)) (lf 12819325087) (lf 9298167940976408625308) (lf 3424565)) (node (lf 128104447402149) (lf 56630687899719) (lf 13208364209366475784230) (lf 3375461)))) (node (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 1477224663142154248) (lf 132506789388489)) (node (node (lf 46732801187861) (lf 2031633) (lf 46732801187861) (lf 46732801187861)) (lf 33538930286613) (lf 16040730831) (lf 132507192090799)) (node (node (lf 2214830107) (lf 16644636744) (lf 2214830107) (lf 2214830107)) (lf 11584825526706189451290) (lf 136903761928345) (lf 3547567)) (node (lf 55528894341157) (lf 855787295642878112) (lf 9371954918371161129118) (lf 3162431))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 132506252353737) (lf 16175194345)) (node (node (lf 14832607389) (lf 128657222615126) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 1810525) (lf 3227925)) (node (lf 1368103) (lf 55530236715075) (lf 7181492323) (lf 3244363))) (node (node (node (lf 1433735) (lf 15435874309) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 1679437) (lf 68726792478797)) (node (node (lf 6715326495144419672198) (lf 128654940913716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772715033) (lf 186923151433748) (lf 139104060407996)) (node (node (lf 14966595743) (lf 16107962464) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 123709890977949) (lf 3227943)) (node (lf 127005875298467) (lf 125908377215173) (lf 128108474179749) (lf 3490135))) (node (node (node (lf 1812127763) (lf 1966087) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 15906480325) (lf 139104127590605)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 14564384919) (lf 2072817)) (node (node (lf 8264866511433774596240) (lf 16644915306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17114325175) (lf 69825498701911) (lf 3359031)) (node (lf 8560118009301034123428) (lf 98531217785703672605851654) (lf 131407143297191) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9259ac3ed0c012cce020851f01f52cc62a286d4965f27543eb4b2d949a1b5a595c51f0da12ca62be8b278d1a1b8a592c21f06492c8e31686d096430564097817e963f2c6c4994b1d8c5a2ae23b3c32d064a04cc4d246858cfa1d9a341c68300a61a123d8c8310f612c6e3818930963307641674b1783be0b5a58ac4090c0d2bc641d87f10aae2bc436c4b1386de16343734b118826126c25486c68adb15bc2b68054961f0e541c682ce961b0acc157813b01712c2e1be80d305a127164e280290bc929f62db8a7c9047208c3654b09834e178a4d5c03713552c1e36585d10e36209a582c19d0ef2201a4b9c5b70b7225ca398c8310e611de63bc82a288bb0ec422e4aaf8d962abc2794725809a1a643928815906220523a2c05b01961cdc40c8744960709fc1514b0189ba2bfe3fe85d495fb1f742794afb84fa26ca57cca4f15392bde32d86d4933317443fdc9990ff52bd650f84dc8f9f20bc3e74af3905e1fea576caed10952bc609385a695df16fc3468ab48f0f1e9c3c34aed901217ba575c305073d2ba61fb8ae789e617bc3eec8090fb92b9636a87db10752b8e0e9860295c31a2c3284adf86c20b3a56ec60d0c051f6e41787db09e52b6e3078a228fa706cc30885e48ef71f4c3bd82a489b3004c00b84d883930b0c0e482c08e6b1cd402d4ad98c16178256bc05b0e6e20643ab81728fe71fd43f94a27944e0a8a56acacd0b4d2b4e19a86d895a302fc27a4acf865e1b62566ca3f0fd92b2e4018834959302cc07e4ac7949a1b62562ca4d0dc52b0e2d386d9106e1fba560c2f10da12afe17b80fa957b03fc2964807833a272a38cc8070e322aee42486e2957314243684ab7813a0a9a55ac1c50be12ace4248783905e1e0a558c8490fbf20bc40347858fbe1fd43c24aaf8fb220e44114aad87ee0f24555c4f3135a1372520ca4109bd1f5e06284f48e431f2c06287210fae13d23b9c77305492aa634586c68ee728fc3b94aa786c21b9a552c1df0c112a8e0ef8606954316e42e94a9f8d1a17ba54ec57f0dc52a6e2a884df1533287c36e489d8e0622724cbc9970ff52a5e17582ae952b0fdc2f94a938d1a17c2548c3c70ba12a3e1df83ef08392a362a886d49517196c36b470f90661c3a4d1c9a300b52a26325864708ca111a543c09d09c12a16392804c9507027426f470d93de1742385c70d0e152a061fb84f294ff20fc38e84de94fb0f242e887fd09b9206e02d86990e721fac40d47bb90621eea53dc3b108e60fa2165c18905960aca53cc5b70b7225dc34d897e94ef0bb40ec820494eb11ec23b85e094e71a8c0ee860294e30bb41674a5b8822296a537c47d07c529b623e83e894d7251c282893694d315f44a949a78ace269a0bec30502fa03ea533c35905612996204860094c70694530c1cf0405297e0e882d28f6f207c3db4a5d880e140a52dc6a10c01296632c85e094af077c1694a5587be13ba529c367142d202e40585ee94a31c843eb84f2949f1b54526c9e51069292e28686d094930fdc523c57f142e29164ea84f2948720bc3ed4a41935a13ca51fc8450fad28f640187f68f43016c1b8873710321e8251dc1b30c42178a51cc5bf146f0fdc2f74a358cd2178a246c48b09192826010801d141128ce1a182ae8e770be413c839e8e2f016c38b873a94630cd418e4a2f86c20b423e6c7cd10721fba516c6950dc528ae17586d08ecf19ec02a471f8e3e1d9a3b2c82f0ec928a64f287f6944f275c36c4a25837e07ba511c3df0bc128861bf89f693af265c3bb480b93ae202a50fc9970f9d28762db85f294370dcc1684a1983b2180a50bc57f0dcd28562058600942727943f649ab84c601a2421c9ab1085123624686e28f331e641a0477590721dd23fcc8390ff11d1e3fa874693cf18b44f3474b90661d2a508c349064d283e27984950dc5283617582d094171a0402a4a098aa2138a503c72110861b8a41bc839106d281628286d094070624500c38d055d27fe010801d09c127f628289fb8c1a1b424fcc379133d27de17282d08ec31d840f7477d8e3e1df24fac849104b1b2c38c88248e3b1c743e949f38fee2086390882093e317544f7c4e10ffb1ff440f87d093db0a9c4f5c7d30ef71fd43bd49e990721f324f3c3010da11de638d877893cb211442149e385f20d0c4f0c1b3055d277e2a286d893bb16dc2ea482190421b2a3afc82d0ebd1e3e390878e93b7007c00e82a693b3219c381886293af10743dcc71d0f7127563ed882f1091274e205860693a30bac16949cf84fe0cd41514803908a200a4e6c3c90ba9272e2db85d293930d5402a49c78bca178c23f867d00a927162f285e308fe0f8a4ddc4a91375270e35884a900d1270610f8656937f074c30c8606937b16e432d8644901b211440649bb84ce01a24dcc2190659072606480c7039126de459809d11b5202640f8808936b024426f471b8e361ff24d9c0c5058526c61e484dc935f071416049ad8fae26ae39087ca9353179c2f08625036d1dfe002819f0efd269e2b28054934b194c32b824108ea01524d1c7330e23013438887268e171c2c00249a1800a1dfe026870b10621c9233bc8450efd19d633b867500a9267e1a1832683970d9c37241c98392072c4cec00500b61c3c419873293371ccc02d49998daa265e38c883a932b0bcc07d499383b2181a4c8c1a50565) (q (ReplayFast.packedGroup 6 0x265c36b4bd98e222f444cd4bd78d1a25da5eac19905512f4e25885aa97a3160c5d7848d0aaa2db42d54bcf8c7e08425e6c4cf12492f2e2bf84c712852f262648932978f01fc27a4bc58292169a024c27f107620d43bb88250f1e0c7418d81850c8608440248199020e025c1544bc38b061614294855115a620ec3e78883113e266c3a58bbf020e2f0604f84de977f025c26f4a0f8b16283a5dec49509e52eee2c58a4514592ee62bf89db899e250a199c55115a620fc3f9883513ca20ec3bb87cf06d20dac13f833516060ccc5c789db054a064c04b8883113e0f045d7c583175d0f0639883c113352ede3098a1487832a141e0870e976b16f42dd870e976715fc27a4bb1831a08823bdc77b09bd0926124825303d90f061e084dc975f12342d24bad879217625d5c48916da169a5d4c5c510490cce13f8333013e0a925d3c011001a00da325c64708ca192a5d2c66917412e8e3428ba18c16178a5cfc19d0bb12e7634d8600971f09fc5c749ed813a27b45414b9b8a9e12ca5ccc41b0b492e5e2df87a88a87150c259c4b30b492e562f285e1047e06da5c9ca7502fd2e4606b82d0971f0cc40cc82a2971b1eec54243ff909221343e78a4307fe20925c5c7cd09b92e261dd81910bc92e1e4ea86e295d316fc5744b8585b626ba5c1c36705852e062df868d0f52211c3714b7f89520f9a5bec7d711f52dee306860096f302c42774b77893605fa5bac36b06d2268a5b9c10313412dc6387874301951226038806d0b550ffe3f984f307521692002c3cf000a1eba1d4c3a90912137c26e80970836119c1ff47b1828e01fc08f810487ff0f3c3d587b10e16170c1ff4b6f93ea215a5b6c1730e2a1d5a5b5c54f16d30f2c26e4b638b762d8a5b3c75102e52d963a5899a96c716f44ce495792ae2d8c4a4858712752d8e2be857f1271255e4b289470af6255a5b0c28505812d7e4b0854512a5127624e84a708791d9e10f8766967702d41ab82b09667215c4a34b15818a13e2588c8f90cb623d2585c68500aa0f842f34a9384c209940c74a1183ba18224a7c21f16aa194a445cb550ca122263098600910b22ac42b88a8910316fc549487992ba15144a7486d90da21ce4c1865b12e121be42b88fa90db260c432897090d725cc32d85d090cb16e42e8485b92fa196c4b5485786ce1b9a2cec4ab0d72018c2d0459b8b3a01942cd485580c201742d048458d7e1b04328407382ce0382011c073004520e64ac8545129520ce06d82d09057004c415483193ae1b5a417c039006e18223f4c18b0fd120b65218a80905702b4414c2b3056208f40dc48278a26208e30b86d09033144c3fac6230da11fae32882390cad1fa611a81b68fcb066c4e5401990ca00623f1c8570fe91e9642a87ea898321ac3f4406b90b61f92034c8690fc5011643687a480670dcc5084027804e1302011c0230065010e0118042807f008c022402b80d600aa01ec06b007d00ae015803c807f00ac01f4011802201a2007c00f00d1003600680688033220400c47f590e600623f5c86f00311fa644480188fcb21e400c47e3910a00623d2c88b0031017e02f801880bb017400c40398072006201bc037003101860308018806b00d400c404d8f4a0132002c7a50009016e3f5805a8eb31fac3ac472b90321caa38ac8190e291c4e41687128f1b20b43c6475d905a1d7239fc82d0e7d1c8e41687228f7b20cc3de476b90661daa39ec8330e791e7e418879e8ed320c43b44187905e061a3d4c83910450eb641c83ac8f4f20e43f2479190721e423cbc8450fc51d6e3d387968e931e9c3a447398fea1fa2365c82b0d951cde41486ca8e5f209c36543ad8f520eb20c3c75b030d016e39c805a8e571cdc02d404d8e5e0132394c72900991c56395804c800b1c5400247138e260012537c039162129b63078b1493870c2c59944c585de2c2a135c03913850736037826a82e701b40b940a3803a028a0d0c01f0341068e00f81a2819700b4065402f805e07321fec03107f90ffe01883fe879f00841e743cd80420f3201ec01b007912d603884b4807f006c01f40a1803a0282261c6231571130611a8b3a882f0bf45194029805229ba20ac02914d901e603c84c4882700e420b43e78072104a13dc0390829011e01483e6806700cc023417f80f2130205bc0790985009601280b68177009405d40b9804a02e205ec025017901de03b827a808700cc02140458066011203ac07502fd26ee01c89ba81bf00d406f40e1806a03820f3c03703cd078e01b81e281c700d407143e380520f8a0dec027037907a601b81e883cb00dc0f243e980520fa21f2c02907c90fae01483ea8377009c0dd41b9804e06e20dbc027036d2c8603a8b2088bb11cc22e4a7b805229ea5aec04101f52d6e208860896b3115c3548650969b1f5c457481f842e1952408c81f1021203e02080fc8eef20bc3bb47339072203a393cb510d22016c39988330e4e2d34330865f00992d5e338865108e617825aac66b0cda0152398c73100b52d4e227865096a3155c5a7c33d0db12d3636b86d5067a0cec2aa804c96970dbc5a4c5850dcd026604c833d05492d1e0c583248e5b01343f5872c968b161c2794b438a8a249a5a0c27d018a0b74162878509f12cfe41b87d8967b1894368470f8e1e00123d6c82d0f592cee0c581ba9673010407b4b37831a) (ReplayFast.packedGroup 6 0x1b9a377c6bf0ddd31ae17780d7143531a603180e098cf098c0f24c6582ae1e82631c1790b69318630585e498bf0a243d4448b8b5a122c25a4c5d8a921b6262dc54909bd31662a88ad298af124c2f74c5584ba194a081c58b0205314e07c80fd18a3056c0714c4f8c321b42626c57b0fad1c8654185870e412d060e283f71681312e2a884dc93d706744f54a7f94fe1b52161c36f0586055437348698cc62e7c23586d48f3715f4373852d06c20d0607f832680170d0438a879a801316dc557400780160024003886918931c0c00c4c47874a111a5e2c5811789311606484f498871c543cd833e98830e5c0fe4c3f84b601da5a4c36b169130f60eb826d04d130ee10e86528b9720dc2e586d4976f1a6c5db45cb93d21ea42e584dc987316ec2de870a93d70f244f582a68ef31de45cf483190620a9261bc83b0dad1dce04e87730fad30d621d8331087d1f363e685a69867185c1f34c318dea223a617c3cb07862682616c7d7135a2a0a615c5bf15cd2a860cf8aa0985319cc3388054984f07142e082c5018e1c4a612c303184702cc15847dd8fba17ca610c3b70936104a60fc3f907f6267260ec35b06ba0152125c3af0825083e19382370659060e1258183041d306e0d985e298332bcc3bb85d308c71b2415143cd88c60f3260bc1b30ce619c415782b30276015244ac895001e00340354c158b7a0a04412477f832e1dfa609c1bf15bd304619d8c0f8cca1b5a606c5bd05021ea2605c2eb059d302617d8a32980f076417a820293932cec4e44c05801e004401a4be58d36180a56cc3e115b12f8e3c98707111d068e0c081a28f27223c38289848c771e4c424831b0c761b92420c8350f2e14aa3adc75b10812f7638e873694171c1444749eb93d61382123c67f141507c6018802d09ed07be0f881ef048e07325e0c04d0f91223e5e08703111d2f562ab83390db1223e44788e097a31fc457884b31509039e52187cf09ea039c26f4b43909221343e78a430fe6137c5a184f4979f187c5114bcd8cc21b5a5e1c5c3038217c25e0c88f11c50f961d8847307c9223e02483ee90e32f7456943ef931a0cce3818988849f1fcc2d441938e461ca208ec3ef09e5012608e87030092257a0c2c185179d040e1f984f28133147c3fa40498092047438188ca80930ccc08e809902061c0c5f08335178216142c1857f03261544569883513ca1b94438888f04fe20d43c7831b049e016c395876d0e9e01220c9cbc10afe2f840c94bc18dce211c41b8bc293af178c2f3862307c521d64eb8ad282071c0c5e0810290e321c443a488f911e22425e0c57d0afe25445c7c4cf1281064e5e68926824b275c152410397aa21fc5e1883f0fe620d44f2883b0eee0da41b5810303262e8c0924103978620fc3f98103106a279441d87cf174624c45e0827f066a1ddc5c7836906d62f4456b85a6820722342a8810297ab0cd413f82e1178620ec3bb82a5013a24c25e1cad3174715444984aed8d2a0fd45768a2c81332fe404c4b8f803a007c154410380e201b42d44099823a0ccc26480990e0621fc431889b116e254428b83090a8a2f84569836b06d220ec41a89e5098e1b8c36889411746040c48e896b105a2f0a04cc70304fe0b8404c887f10c6226c4a8854517c22b4c1b58369107620d441f87770f2e27943f98b8f17c52f0e30689749747145c44d88630dce0da41b5827f10461fd44ba896b145a16dc3988ba31773209441d4ba3866a2b4c5a886d70aaa19945424abf8dfa0662534c3091047147c411476b81ae143455f43338666066408e43ab8f2e1fb2199c6fd02390cc624d80b683331c0c4c3419384fe0cc45ea411d97de23344b0833305c20474499819312a60eac5f0419392c21544569883f0fe620d44f2878f10761f3c19a827f1786220c4b0836b06d22ee409284de823b23345f786d306660b844b08709066a2f2c2648b5f15a620ec41a883f0eee1e3c4f2811c823f19a42f0411d8fe61b9c1b4836b0dc6227c44188a110d209fc0928baf0b4e0aa45f487310322064c0cc819d0ed61d444b68173023a047c18f82110d1a2e8c4bb433392c2233419a827f17ca0ccc4998a690aa22b4c41a878f13ca2f0e18e831b0dca2f0c3734be5913e220c4338961119a0cd413f8c0512a62d7c2be8be115a60dac1b4883b106a20fc3bb879713ca1fcc1528b8f17ca04925e1c24f1785301626d8bc89807154c5e04bff8a8e2ffa600c97f0b7225b25ffc1010a592ff601d841c97f7076c16740258262021c0124bf989922fde263895697eb131c4a04bf38a82254a5f8c66f0dbd223e267888e90e3133c4384bef93162fb637f898497d70cdc36b822906352fa61b5836913352f9e33287e497070a145c14b638dce0da41b586d90daa16945d7833708d2268a081c83b106a1e5c296852b02060c642488b6310492d9e238817e9687039c2d347578aa22d0a1d5c36906d609fc4a98b5f1106227c2be8ad3107620d441f88250f2e27943f9852b0a5a1b8c24886410756040438b872b0f821d5c224817308c216a2092c489175e169c398812516cd2f9604c8be38afa2ebc2d2899b0e2211842954be18a8a15f45698a4d0dcd29a62a88ad3106a279453486e686670ccc499407f829a01fc0834bdf801e01a2321c643104902665a889d701312f7641f87f30b4d12ce2aa84b297b7))) (q (q (ReplayFast.packedGroup 6 0x222a007c89d001d003644e800c80232274008456d913a15b2342c89d0d092d5644e8b54934f22744d3426b913a09aa4e3c89d138d010e44e8042807f227401f49bb913a26ea02ac89d00a9269644e89a48ceb227433a4d558462310a690c89d15f60034008800f00721812003c2e9000d330e2dc8cc2994308f40dd4bdf8266046a401c89d00222f7a400c89d0ada1a1a3ccc89d0366306c2f2847f1939037e26980de8e3f22746504007913a001c6114677815e0bec15844358aa22bda20fc89d0c2e10e421a851f00850fd644e82d30c0e348430142c587ea12c420f422b85b607142db819d0baa1fdc40088030cee1c7c3be8ce30be60b04162824903da0a8c153849502a608ac09487310f31354e13281e28ad322742b4856b00a9088632a865104c208826a8c70311c1353e00b84550445274e30d89d29a9b036c16b4d4b834e2a4a6a4c01501c125260b089489a8f182c3014d458c1e180a6a1c10f065535061b08a1697c718ac5f14bc18aa215fc5568849108e21343e78a43106e1fcc26e84df09e61b5436c89cb079604a41fd8665178134fe185880e96cf12645b34d3d908e072a164c367050a0b2269dcac50da934e60ea8a708107020c0824d3781ce169a69ac2090c8d34ce0e982029a6307843014d2f958a2bda27dc6e702a613ea40dc9e50f2e1b9c371852b04aa124440d4d2d97721b52602c04f0aed252604581188eaf22740068c0488571d5c49485491291109e213842b090534ae24c8471016d34a60ea82ce898322740078011001a1302693c4131a4b10ec21e847707d1348e32c865110b534860b289ba9a3f01041034be3808208125d3c26515f722745d34aa1851e2f8a3c9c6e10f251dce13e877290d718d443546b585ba2bea32ec65d15411ace44e813100a915ce35980670d6915c62b880510ae51e7e19e879e97c707ac5f149998b6e26623bfc01f0efd307e0188c1e8f270a3c3c940498dc201223b9c2dd0ee52b5e0368ad695b319ec56c4a9f8b7e2a7a1e6c3a5079906161148184976309745d84c898316322268ec43b093610fa532ca651a3531fe0458c7e9a3722740068011001e20ba68cc8cd03b225da4d5c89d13552e9e0078ba69a2f0bdc04c4cff8aa233fa68ac2e506fe0b3a689c36716c1344619780910561343e00981ad161934365ea8b749a1715f42a285a49a1315fc683c4f91a0b275450b4d0381ae0ba41694cc7961a331c0098ca89a0306242f24cff99962a72418c33510610a9604e82dd054933f62c18a2c99f702cc17f82b299f30cd436b4cf785f20aba67ac30b0da132e62db8cb899e7062c0dc434f869e1b7a678c21f0ca533be0e882ce99db0bfc28a80b3101d33ae0098189161933a613e82c4981f0d2436f42518d2e1b941288ce291430cdc607489d913a2282673c0890171339617d8c2295cb15fc2a88ae497a7160c5e94ce38b6e17c2670c65b0b722a2c2e9832f03220aba66fc189037133761038205031206ea66dc57f13661e1458a4cd98b0e2a0266bc6e702a613d266ac55b0db10f162ac83c509b9334e56880fa99a314ac36a8ccf888219643284bbd85da2c6224bc4971779283e51f89e5141d33360d682b49997212442387cf106e296426e4cc9943e316a4c9c6111325331e1598085161933160b785a683f30b5c0fc82d09987196c2e94cc18cc61b525e0cbc1096932fe3e284b4997b152436a4cbb8afe1c6265cc55113330f244cc4cb793ea31ba65acb3703c532ce1f38600996306fc3034caf81fa03ec04280e294b30eec52c86d4995b175436482a6849710f4125843e99570dcc6558131133d32ae17282b0992b184464a490b91d2244c577890a99530b4c63382d0994f005405c4ca5843e195264ec2b3055e04ec64e4ca3855e32861a5834d00a9327e15982af0bc6179409d847f193b090402a4c9b8e72213264cc481027e0152395c7a70a5614b43738491029e01ec09082550e561cd44cd874f0e262ed4082828b0f51325e0eb86029523198c548479f866a0cec1b8879f1509049e25985a50b4e12c409389a2992b18543444c938c06180420281df0071324602688130ccd01ce0468072801309f40044c21887e308421d40bb811202ea4e4c2b301122c321d1c3a309e5001e00389c8983b001c60e4c05800e3012123c007048d30a60038c28982f001c60b4ba7800e2e9a585c0071615253e003894e8ecf001c3b3405f800e017a42ac00710a9222e003888a80bb001c02e4035800e00d2030c00700c100de00380368073001c01c482f800e20ba2b6c0070ad91a16003868496ab001c5aa4b0d800e2c324d3c007134d271e00389c69353001c4d44055800e01524d2c007134919d60038674991f09f44104c8d827e04d41944c8b8b0e1b8a644c2350441321e15882b5060206e24e5c57f0b491dfe1e583c30efd1f9627b849309e906564e587e5032909260e182490be106560ca89a0990b0bb41b98b1899070bb416a49cf813a27aa43ac875139d32063558c3a98ff058407049ef8c2a28624f5c3c913de27aa63ec3f718f715ec279458b8b1628b262acc5503c931e637e806898ab099462a4c77859e0b4c1be80e093d706744f586c9139931d634686e498e70efc2dd85d498e3161c27a4a2f817e28ba637c5870dcd31b62bd84f485430a842704c078c32301a0a5c1490296) (ReplayFast.packedGroup 6 0xf9a6d9c2251b6636d626b84d5003136ce1128b410c5213540234b4189ae13540344a9589aa135c0304969810e2a524b3c4d509ae017a1f5c42f08ee0faa212c425075e011a112c4c904491bb64ba88cb123a23ec45b8b4112810e1e42d8986844b089400b86ed12ce177c1c38969001e04540b4853d08ba114c10f83e30ca6183c30f86b892d3098c1c4c219031d0e1e1c38389001d259e376822514f6259c0b48d5892cf14f408a8d58918f231c4b3896911ea31d45588aee8ddb08946de842f084a10c41dd86ed0bbe183c31383dd0c46187c6da845d1b72003c6d981691b72003c0b1815d02ca0d842818dd30d72194c10a8055131a375442487cf111635bc0a0809109c224ca6eacdc70dcd374e6dc8381001d36e6133825f0ca51bb61128dbd084a005c1dd83e914f636e40288013001e0464133853d0ca21bb42678a110b421c1438083610bf91bb600981190dda14f26dec017008e0f8c2ef84731b6b36d46dcc16902c614f26dac00f1356097c0c74bd78e0a26da54ac131023128c630e8625136f223c486488b911e243a436c94712f62a54491422589920892356c27f1461089600b886d0bbe089422689d707c617c630f8984871703e407d813701790dfe2df85f0845726dc270422590da177c115806700ca005c009837f0716222c35689d700a2014c08c853d0af212ac3288225031e06fc30e8dcc945324bc38c892c8d5b1ab44c2491b9ade228e17282ae9117177c033801716b2183c0ef83e3031e014c11246ad80ca08ac033837f10da177c00b801306c2187c30583e300a2014c08c853d0af2164c255888b131a0894373818f109206fc52189770e32246c540893e86ff21b42ef822b00ce019400b80130b2e28a408c8051009e0f8c212842f0c1e189c25686ad044a063c1bf81e690db08ac032801700260d841dd83e914f6011c02881191452228c31486170a7a15e42c784ab0ca225cc37e898710b621b44b286e71092211c57988370ba21b54495cdbd1255228e11580650026005c1f480510232228c4c24a298b2e14f2451c3e900a601440238a7b06c20eec3098dd30a7a12ac44586ff0bfb17f44c6422b899208aa352c9730baa21ac46f819d119117f64bf896d12ee262c63a8a2910d50c865eb897e8457228c00b822b0c521874023422b9146005c1dd822b0c3e182c1f18473194a0c842fe85790b26163c37f8361131a25dc3528921128a2ba44c046a58dce21243e78db9126517f6451822b0c3e133c35f85fc8643187c2cb86a5099e17f2115c8a3002e0eec1f48a7b008e01440298ca50c2618ac6e98db50a7208ac0de818b06860caa115c579061a019c009836106421b7c6e1837304550c86190818f06e6079a6dac017114629ec35f8db49ba7165c3528db4845708ac4c686e710922bcc4bf886b12d9370e15a8c090171228e2648dc2910f0c046b3422b92de221c4518979119e23fc472827d045537464c789450afe258a49ec95b0afe24f26e3c989128215fc4af4dc3930a0de400b8dc70c460f8c6e184730b2632942bc86230c1a373e4a08c2b931225d44be8dcb0d1a30aa6e6c98912ea1c644be4dcb92ea0fdc48e4dc7930a0de400b83bb07d229ec0238477194a109430b862d1b8a163c6e38dc98dfa261a6e3c9730af2371a4b9c97312d216fc4b34dc790b60d84436837312ca1b9c4248af30fbe17444b48967118e2bbc47a496592ca312c49b4dc5994a15cc2564dc3899e177c1bc801707c617f42398ca50a7a15cc19185fb031d37064a1857f12c136fe0e8818e9b7b15444ac4dbb855e0ad417f80b89b7313746dbc55112c121b63e587d113ca1c6c373886c8bfb177c00b83e308e611dc29e84ad064609ec2fe818e9b6b13241f4804708ee10942564db38b2205742da4db188ee0f8a445c05508a6222a6d7c71f1a850d960b2816106590d7e028805306bd0d8e1b18365133536b60d98dab85f20ada347c1c30d1e17c26c3c00f1b0d36a613c86150409369e3ec87d69ae701546b78d729a6706946994da5813a234a6d1c1a7138936860d782b69b3f18443014b7382022dca6cec26303c5366e53d84389b330cd467c875b0639365e2a08a829b2b09b40fe4d9381a60b526c8cba70c0d363e30486a10d46003a6c6c40f0c11362e1b983269b1307641768615177b0fd45de4d87801a00440224d8586fa26ac172837b0eae0b4a6c1c6ab0d521d5a3aec75d0e5134d669a83249b030b9c58c4d7f881e104400680389a530b9c6944d7d961a02e46bdc04f037135e641b8b309aef180c0f08a648d6306b415946af8d5e1ac43ab45b3836a32742f34521804603e407b85b30a41002e6168ab70ee615442a9854f033e002a6bac2ef14352ba63468ae89ae702bc1584d718a9214ba6b7c35706aa01520e4c783104a17040e447eb8cae1fac5d84d6d8c5a144c17a86d09ad731dc0e880369ad3069c2f247198d1a1c644404d67834a0aba6b2c4c71ac7250c6b0c70312812dfe3018b7f0c0d357e1f08d5d835a179a10dc21b001d356e30486030c1e0f9a6acc375001d355e1a3834500a90d4e3078a6486a30d4c1a8805499330dcc1674bf397e6258244ec89d1931327644e8c9c994722746514c9f913a327a60ec89d1839091e44e8246985322746144c17913a305a585c89d1615253e44e894e8ecf22743b3488b913a)) (q (ReplayFast.packedGroup 6 0x1cc112811909ae329403446ef90d6265c54546cd92da17546f789331b6e262a2cec1150b2214f218ec0730bbe105c2ef807309ae0c74307859c87130e24007431d8bbe01cc26b831d0c3e16761f180510b2d166629c832c8b2f0d0c6e145738b3201cc26b822516821bbc2cb85391372200a18ec073044a135c18e89e30c6511ce3288e110d710c762ef83dd0e3e379419283270d66084c034411988e629ec38f85df064a0c9c6f281170d66085c1098dd680e7046437e807283b70a140ed4073899201ca0bcc1e1059d01ce03989490232011c314862d02f215cc4db4179823201cc02386170c5a18a4219843107d210544a482250ae60eec0298a7b02f20bf44c4831d055e06e40c58655121a25cc1c3859d160e0a1447d459d91ea0d9c463431d865e0c741c3872f1c021b5c41d883515e61f7c4f288f90396230218ec2fd1c22195426784d719120c74586417985fa29ec5068c0b02ce06fc66f896902f215e42ce86511b9915ce382811880e7132403941db85be336a039c1190c46183430e85df129208944eb80291c2611dc0288623076200a4039862307621894011860d0c3a177c17e8ae90566133c26b80b903b61b3418ec2fd073232bc0b380fa83b713144b481598af2373a039c61d0c1a15cc3118625099e135c518827b1bfa076c36681591c3201ca0edcdd9063901ce51481db05ee01ca574c4d70bf91bb637688e092931bd408c492d929224b24c1ce23128925e64c3855112bd252670b89788bfb0ad415783030171046608c85fd130a187c264802882332fb408c472f97462ac4588442f818a2e0a18ec913130625ec4688901050a07142df842f0e5d0466267811882f32e446634119899238a42fe89850c16187c18e817907620f8c028898d10da15e429e84d7023121b64bb897f123e2ba44a1480b93022574625892e8a4f2bec3ab82d48117022c01a431d82f238a42fe89850c3e182c310831c885f2024436431d899e0eec18e898d098a202a10ac911120e1544481416782ce08521afcdc113190c764c6890f1c0a377a10ac1610a7905e626485fd02f2187c1d8884482f338a42fe822506be10bc307861116b213241d883e31b323884328821508ee30fc38484cf063a05e4293839f05f6378a217ce291c5e38a4384842f08620c742fe83df1c52177c26b8ddb1292115c2c78e2b0a79252610d8c628f2b00d401b8c828a430b9c157435f9c5217f41af8df70c1e18443848b5909920cbc1dd83b107c6388432a805108ee164418e82090a7a133c29380ff12920e542908091121e24cc47e8285063e138438e87949bef38a46fb8e2f8992384e1d883e31b32194432a8e1100a2004c70980650d7137de7148e2f0bf90d7e2fe82251bee183c1af8d6f05ca11cc16785fb0ca137de71485fd044a37dc717c62707ba35bc6f14df78c6637dc1afc35f09920f8a6fbcd6f06aa11cc32a8221031a29c2631c653174e37dc35c431d8b22318a0edc2d715f6076c01b422b845624a2108c31f063a09341084e2d91ae312c46d45998b3208943774e2b8232014409783e3086210bc2da4e298dee26120edc1db05ad389e1428aae922b24b44928a8112292a4e54989669c4b12244494e23927615444924e2187623664708800e83431d740d04e1f850a23f268dcd1b142220ba70ec9010fae22f26eecddd11d1386e04280349c3316440ac4e178aa2256a70ac2f90565384e08c821b095614f2708c65104c21952707c8fb10ae2432706c00d1c17003c00c4e09926a239454388ba9c0f018c35c4ded9bf22432089c11300b917f62fe898482b314f42da81590231222e4cb8cf890e706bc15745fd8bfa132453d8844842b085432a45fd844a0eec37b84c9099e135c20a83e9008e0fac53d84310c2618ac37f80510bfa21cc4c68707111528a616882cf006a076c3ab488b8af225cc42a888b1c0e0b4416781bf059628a4048896d12fe262c32d870c8bfb14f408c894902b216d44c6888b13ee17f251ec36711d921ce439896d12fe23344c588fd12ee28f4435487392e625c4489898f10e637b44804e07921e0b944474e0586ce23f2628c91106ce23fa415c0fd1056314407c4b11922225e44c088ff0d1a072a47cc8f511f22c4443245fd921e23f41b385fc9c0706744724e0192ea1a344be4dff85fa0ac26fec58f095928f651e8aee8d6b251447288ff0d6a22ea6fdc90f15a6238a2afc55f00a9089626a82249bf32b4c470413f827a04fc15a4225899208926f9c905018a22aa6f5cd6f1b5908966f585df044a00a430f8df29bef063c02f4df5920624dc3c988d69be711f44eb89849be30ba41594deb899237ac1124def8ffe1c7426e89329bdb0a145834deb89aa10526f2c71f056936d631486170d7136ce26b805c9b330ec41f18053044108961128db31bca18746da480b92fe247c4bb88cd128622e42df868d07ee00ec4054ba3930223fc4bc8aef119d242e5d186d8921309fc6cc48c19212242c4604a0185e228026f4c6b71a35379e00688029bcb08945a043b188e60ec41f1496992360b9423982b312d214f26f1c90f131a1e4c4714de19222263c3c988e49bbf26344bf891f128625dc63a83f715622a7a6eec9050fae22aa6edc4d700d137664708793121936ce2648db29baf11741d880609ba70b944144dbd921a20c44704db9875e) (ReplayFast.packedGroup 6 0x23260cb821091172284686486b868633da403c65d132e304235fc4d509ae01a410f86bf0ca50d2e336834a8f9306bc6dd46c198222a12347c453194918c66d7805486970d2c13a8217035e090a0cac6c103290c4e0a485a8832b1bfc188896d0a52262c318812d09920652096c97712fe1a3444f8867025a1b8c55888c8832b24cc188896d131625fc32d88cd12ee0c4c487819511c6222c403419590ce220c44f897712fe065447e82e5187e20144238881182631d2189c8671106227c4bb88cd12fe24cc0ca88fd0d1a16dc186868f06260b9461f468f92fe25dc44f8883100a211c464868f18ea124c63241958cb616dc57788050ff220dc62f886b045a2bdc1e1855b032918c62648cc111c6262c188896d12ee16dc466889f1106219c31884191266301438389610aa236cc5f387c90f9e290c3ef81c3099e250c5e08bb309e62efc60a86e702a6307a3e4c7f1107621245a88a2d0dc6013438886970f92266c25a814b0b5123064608ca4998313244c5831112da25dc2db88cd113e220c4338631083224cc38389610aa236cc660890f17ce301426789431782285c51686e304aa36626dbc2e5059d3666686883b107e2bcc3f98cda980b1c1c6024be797ce19946cc4cc18686370c660899f064a114c6db8115043a25a40084dc392d20dd41bb8de69b6f329408b80689b67198c1168d99932e2a32679cd5718c5338e1b08c6299b7169c2d2814b0e621f0c25a83cb08d217422f6c5ed09e533563e184b499831c7c631c327064a043c63141c383861a5c6714c8d9ade0dcc655832518c7085c02a4c47867a33525c6c555198126f611a8cf2845b0f2c33185d0825b1b8c4238733106e21245798d2f198621ac54589bd08d608b4096848f171a311a61fc7f9106e338261dc2970f510c4e32d87f9106e1ccc6618a8b065e191c10487a9052e0c4c1c288d494630dcc5184c27833a330a60ec4030071303e6c282d097e3303c0da89a717e1303e11e866f035a30742298220980b133c1af4311862226125e6c3590dbd2f2648681cb11f5212e408884a86231bfc18889849683033c01a4a398bba19c464e455f8366179c17c8c1686230c44334855f174628e42f381b5035a088422c8dda9473157c3108b4090130cd413f831a8c97170c6134311931a262c2af861f10ce220c44f897712fe247c487868d0b7e133c6ef89431472201440488370e66212c2c58311121e227c44188670db21b5c237866116ea156c5e44311866e0ce4188864b16e92e8e2ed8072968323344718aa1121d2c466ab8d8a84730d1411c83248abf2614360855e95d314cc196438586e60c921c1c3850706003a573c1b7047a1fa41924acb994a087c0c784570ca6099435c404589aa135c0224a7b949e1b92518c2090649157e2af898493af01cc2f3486d85f635ca2afc86d0abe25a431080731bce275c2f381ad1371275e4b4855f1bce179c08a87e913ae06dc1bb880293af08f419549b989aa36ca2bbcc8d0aed157e34f8c3a8abb15742af496988ae1a74328494986762f323b7c33b0db10fae1f58a9c839b1cc43b781cc90db187c38384cf10d923e63468ae691bf014c60248cf864e0cac12f8222919325dc54f897e908b0bf441446f990762bcc218896a80e701cc23e84c90df213541f4480b8afe24921bfcacb06fd1be62ef84c900e611f440586f91309202e26a89d68ddb371c37647738e3e17f237cc4c900e611f430f84d507c51bbe01c80350a0509de13b8d5704851a96465897511f607146e646338d9e0e7a039c4d500e518a6479855111d9165e2cb895c886724c44a088fb0ee622da218c43110ca237a218c865173e2322212ca1f18950fae42485bf0fbe28da1c4c8e1128224c42b988fb185a22da18ece010dc509ee08a832c82b3129c255860882330774007407380e6132426b831d02b2011c53d862904f60c7437e8118844b09f447d41198776132418e8159008e18a41c48633130e135c2f88019070e04641f480530c5a06f402880bd086610c42128a7b07d601cc11286cf0d4a0454193853d065e15e44c486d70d9b380456246a5899e25cc26b84c90d4a0cbc1cc86d701fa20ec0708af30f9e209416888f904fa38b2319c70506390e2637a831c82b3132418e84d700e6187431183b102b209ee652801882b30c7426485df13ae11dc26785f10c4609ec1d8861d00e618cc37a84cf0e0a25f41c4811502b214f21c4c4cf12ea26240ac8dc5071206fc6e387188d4b0c9c59b85391b8a0e22319c4d7003117c63068617008d0c760398c0f09920c7453d8985108a0c742f8898509920464023862b07761c1c4b9896d0d9a18cc35287f70ffe208438e880b1c5a0a5c37746339c06233a2f8c31d0992011c30989848b3b017c030805d1bd10c7618e860b130915ce4bc8930863b177c26b85f10ae601a438384c9076201cc2ce83e308ee133c13d8633063a163c37c8dc4925f1ccc323457389ae01a426784c90be20ec40398ca5130a15cc436c98d06be21b211bc327065a08dc1a38054918f084c02a48c18a76200e10f832c8233132408c472f8686339218ec00f039e0e2208cc073044a135c18e83e9008e014408c862900320d0c192818b0bf9165e2a8892e82330c741f4805300a201cc11284d702320d0c192859700be088a2cbc343064a135c0c585968233)))) (q (q (ReplayFast.packedGroup 6 0x1d9a03fca170afe2ab40e685b704fa2094410836d0fe21fdc66d404580fe0114499894312ee238c4b089d7131a04b41af82d50b6e16fc4b6897f0ea2262c2a8889519961f642f686e285ab01144eb898d1286243c03f88e306be04b44b0831117da24cc4bb898b0bd2154447e82e51bbe170c3ec884717662a043738b57017e247c1b0897f05aa261433487a518a90c46499897712da2fbc4a181cd12c2220c44f88670aa20c445e086e316921b9c34b87310f862a243f789cb1b6612d2544c9e9106e2dac44549d7808a38a244ac55113d220dc52c8c4a8f570be43cc47a58c4e1e623a8c66f17e2275c54445e9850a2dba2e1c9e9106e2b3a2e0c41b09e516b6381890c89632a0c45e4363801a004400787a482ab11ec05b407f808a261438380451266243c4bb8943112a2d8c4c286ff0b6e25b42df897f0cd22584441889f10ce14a44c58551066a170c2e085b704fe1b64702883b106a20fc3e78a430f1e1fcc6258c03177e0eec38587130e1e17a43a887ab0e9a06442d6846700620f3c27b8155096201fc1b186ac96c70114499890f12c233fc5f747278d261c9a550c6e1136d1cae3708dd48cef0d5c33b434d869a32aa244c48916c50ea600e872a80170b7400541278912049a018c03107511486172852087f71b8455041cd87f62eea037c06f039937de0088e0c9ae70df4538427780a609da418c27f1061200624088009a9f0b945334d1f80ce353a44ec241113933fe13f855117722b4a5bec3051a3d16b654185a50b5a16040b94b578afe2c9a586c07b0421011637e8044951319bc5f885e28fc713544e245b3928222dc6e38b7c808b133c0224521836614841cbc397040d0fc66ef81b3041b081c101826d03d102e61068a88808b1c143818987112a2c341f882fd1bbe011426b84d50fc5011644a8b0d07e21c0c49882fd1bbe01146fb80b91a2e16cc67f84d700d7135403545b38d1638045ab84d51ae60f8c2d94acf959e375a6fbc895161a1c0c4988df7008b225458683f105fa1bd46ef8044969b2d344924ddf835a327a1f8c703130e1c0c4a0870311c22c346fe87050e060fc468b80e5121a25d449882b9112a0cd413f886310fe15cc48e8ad31bbe20ea1f8c703121a37f437a870505e20fc44474e0595a6380e50f8a829bfb1c140cc870312822c3438186f5112a26244988df792be15442bf8ccb1c1d34fe28f8d3e9bdf0c043cc4ddf8f9e05545c484dc96e3029c158415587ee1ddc521882505522a0427b85c10b86025c0aa8b709bb706b44e24d299c22322432a40b985d602e267bcc4b045531de1858098961b1c1458649cf85c2273a586c6f50e0631dc3818b0d12bd31de17e8307136d2c365868b2b8e0625d2586c703130e1c0c5868895099e26246948b2b1262154448689410afe238445b8ded10e2039c41d4b0d8e06133c4c38703121a2624586896b017233da586c703131234a444a8b2a826308f402a40b989ae135463b8d0d1619021e04381310171375e4da82b09b5716dc1e48cc197ba137244ac8330dfa225466089749b3306945864a2985b60b84454489590661bd444a452785a2034c2934895998222544198a290c4a3712514c4c9145236ac41987051b3136ae419862d1982133c3828daa9b8b37644c44dc384c607a26e0c0651c0d36be24086889b5734a44c44d99912a33044db489589922252615c1e51815225644a8a298dea20ca44ac4cf112a20cc514862319821c144a08dc7185522565148cc110662e8c44a82fd147122562f381b5035a088422b89670d722252514c4cf1451365670d88289ad70f244914a2990661c146608a29130d2a6e4988a9b12bd28a64198cc11452319637a8988945333044198d290c5a24345148c649a5325ac3708941126225e448e8dc7155931964b58cf705d631944be4a29945225ac67bc6e1128224c4431889b12be371c67b88fa94530bf426b84d5003228a4663818918ed28a626a84d705fa1314514845712d61b844a0893110c6226c4af8bc11baa2a741b0868b0fd6302a415c0b30606145c4154d0d831200da67bcbc110ad28a66c28a2899831c0c4194c65987e2014423888118ea06fc1b08c0a98bf10d44cb8864947b28f44814c1585b6238a4d9c783136520ce41989849827154469646818d0206ac2f3413382660152602c8ed11a62a0c454415d82ba059407d49db85f20ac24b4c273073d22563298c890bcd20ce37b812c8b2f165c4c0412d825a26123cac25d031a07a235fc29b0ba9112e0e78d9487e3135426b8d6a804f009c0fe4137826e04e4158412d825a263212fc25f064d0eb60088894862337045568942825b1bfc09641f985da065667788330f2901c6483827f11b501b6038806d0b5904b61888529180a06544b6812d131506562648635180a0c440ca862b0a52219c441889f12ee25b448f898b126616dc57681f911c60eb43ec89db123d0eb61e485b70ff220dc4e6822d1822311c0cb8a850e521eec22587a905061c4c1f883ac83f3262c499862b123e1afc4878c130fb2211c54086e710ae250c1b088fd0e0e07e453889611a52037465c8afb0cb225a2609c9330b6e18ac48f83c90ff227a441b89cd03221c1c4b085510db2138c19780911b552bde38389608d7f18ac48f86bf0fb2276e54089da8d7f18ac48f85b707921fe42e886590d7d) (q (ReplayFast.packedGroup 6 0x8ae4bd8431099e019c03289d703a6062420b835309061024532868b093e107c1dd8a690455120e2b9848286a7133c4bd87e30bca0d4c62a83bb0d1608ae4c489410dca21243e78a431c1218a41158cf70afe2d32218c4570861120e1c38989130e25ac36a88350df2279448e86e70792202c4af44318d52270216aca95037b011c0de83771ab106f64bd81bd09aa135c267805d05a9105626a84d700f10d1656589ab1376180a092c64510961b92023c703008d01e601b80390c0d011e267897b0dfa135c0238079068a049454a841513ae186430b84270a660c9a20ac017082a1bf459b81d31aae11e421383518812107a1a2c06711be18344eb834510be178c2f0818908fa088c2bb43458d521d9c5bd840d105d01e6023897b0dfa237c26b867510be01e41a2801706a2186430b83e7084e159c19282610d6d0d464bd827b0d6e098457443458cea25ec0dec4d709aa167203cc60d0bc6178446783af08fa00e46ab8b46808f25ec26b86fd00f231a426a859d037a1a0c1a2853d021e011c30b840913ae0d444df8d0d166e0eec20b832f070e261c4b584c110762bcc218444d92ba24fc4c0859715f1011e37e8683008e0d4430c8427166e0c9410980550867120c24f849b0c11109e4c3896b070e0cbc1a184c10df224741e4893086a3275c59b8d570906127c24d8600868b019c2528ab7089a128455286191aae32d430441bd89aa135c4bd860d13ae343459b8a5f0bca0f746ab40798dfa135c4bd84d50cea16741a8868300f2185c467827b0bfe1adc12d8a9304c22394192853b0686355c1a28427037a04c6183820480f31bf433a83510d06135426b807907ce04c21a8c97b09aa135c33a859d0dfa18344e1877304f631541a886b704c20c941978432934f2a0c46c46298c52301233ac4d712f61d4463182d589aa25ec4b38039105e269c6da8674824b2d6409282d498d3135c35484d50ece0182467c6070c02099435b413192f6167402385670d6e23944678a93021e14ec19284830261318e3b386ab001d269e6c88d1a8ceb0f9c68d86ab1c1509ee30181dd031a09ec69043518c2e324c0ef83508acf182468d818d04f50d4658b82cf0d6e0bdc63441258aca0d444d385670cea085c09244339b8e10cc4704bf18da210b41024acb8c0e2e9c30047738c1a1dcc0d6859c93870f9c4e189c4956f1294250860094bf135c26a8d0d0fc5275e30184a90c0d270e686860680130fdc004497b8e0a01aa49ece030da924b62df864692572cb437348e5919e0cb246ec0171729233e26b821909aa017a460c8990bc211d402a42a584fa0a9244cc5e5047e178243ec30b167921ee04e82a890ef014402786888d9b1b3436a486190c221f444c89a290bf1204343485985ba2ada421c375043a0ca240fc1e904091a3e137853583aa081212fc25f0655037606e875689831b6436b85970cb624aa05bc43d087611dc05b44738c5a0eb61858a4a86c70bd4591429b81ae297a035c4cf00d507c601a803705a5049629a881e80d701ac6b040c3824a1b6203fcbdd150501ae38186f500d601fc498895f05fa01141a182b101220a3c1868dc90aa2137c4f487cf0fde20ec4b586d50cc6371c41d85510db21b5471289d915e2355203fc6f500d601fc4b986fd070e257c498898718260eb42a886d5107620d457989e506c6239c4b8829b0ba501fe37a806b0dfa257c4988987008a030c4c489750aa223ec4b588e1113621fc4318bc100fd030e4af830d05720dcc1788a1b19e602fc22f89890aa215fc5d987d9148627a441b87f110922bc44ff8a8d0db238942d38a9d142e35540a582550f3d002e13e87d70fb21dd4005406b8e061bd449886fd008a030c20b81ad036a0bf41a182b103e2233c08b8987012201ac1d6c55109be1f2c4f2898906c715fc18e41f181220d0c2398c6306c20ddc1ba8a950982361c1d68363039315442bf86e71086137a061c7030dea25d458f86fd0392257c4c485c91c0215fc3718849108e1f3c521883713fe07c45d98a8109e60fe406185511216238426f829907fd030e4ff857f0b9223944c08b81050209f406189d71175072637a8931008a11cc6ab86fd17e217240e4885f10f6256c46e897b11ee24b449e827d07fe338c39541c9808a11cc6ab8c63131201141ba837706c2270c5f888c10e56236c42c8877112623cc46283ad109209f416d8485039111ce3478472918337240228ca306c232ac4608acb100532ae6e48ca306c201142398cf2994715443958a491996188c48e4acb821e30a24e1c045159611cc6ab8c6306ee0dd44e18a951b0d270e0228acb1b922fc437e89c319552b2e10f81a70d1e328c5654cab808a11cc6ab8c6306ee0dd454a83ac88e719c42298a9508e5270e3128551112a15fc3ec87ef09ea13cc2d380bf1b9605b44e183888d1f19c43474ca39852355c6a14c55861202625f8c37305e2135426b8a1b059e00d459b88c117df0d1c6144a9b9536261a5ddc05117751dce2f185e508fe1dcc5ddc04f0d0d2dbe02781b5138d2d8e1818a88959f18946f74a898e3e328c15881b5015e0152039c5e700e6178a29ac5350651083e107822293af23fc68b892081872a0c54380c30a9e00124dcc27d10491e960b885a68ea304542f6c80313710c4628f862d19e90b5646f8dae825b1b9c37183610d16) (ReplayFast.packedGroup 6 0x145428d851f01e6298c106851f106600dc4b38df6806f0c140208279097a2f8c21c83d1006d00e60668305008203e40be81d50b32024405980a702da05dc06880ef059a0fa41b1803905fe0ed4035883304950bfe01c82cd019a16640bb8041060a03e4059861b05fe2d640088d24876b0ed4125c24b087602dc23b827500a900e60668041060a03e4053859902ee0b341f483b700710ed6316820c86c7140c20186ee859b03bc0668a5d076a010418280cd01f2029c059817d06c601ac41982cd13090ed60ea80410c36102421e84b700aa06be0d7827316f90d8e03380cd0b3205dc1828041076a18b41b18577073a221c40f43b581a203342cc816d00820c1407c80b3012205f410642cd860a010413c84b9040a2df421e8189080200da106c9611266254c4a18bf301da15ec3e640ef80820834077849c841b03342cc817700820c1407c80a702fa08341f48c1d00820c14066859902ee0fa40be820d059a0ed21f4c1a50896003a1dac041060a033407c80a7016600dc4e98d03076a18b403443b587e23492166c4d1041b18c42d040d1841a0334020830501f2029c05981d501a20edc63c420d80820c1406680f9014e02cc0ea80d118f20d640be820d0f920152106c3d1087610dc31584b702aa11e436f41d5860a02bc0b3c17b101d033606680ef8c5a18ac4c240ed952a137a068c1a506b236ea066c0cd01a20c1402080ed00ca0354069817707e233b407780171a4d03be068830501da05dc40780af012233b406a80cd01a601041f88065049605840b28e1b01de083421d81af055a0fb41da80550e7612ec23c847b02ce0c9c69486df12e6261437a895711f624c44a08a411c4e0852076c0cd01a20c1402080ed101e2a4c0ea8757080e100452f8013019e07a41ce820483ab034454980cd060a01041368b7d040a06940ea8501142103b606680d1060a010405980a7015e03b41668e1b01de10ec20084030eae038c1368534859b005c0d28ddf14c2003c52f84071a4903be70d83d11ade015413982cc819b034418280410c362d64066875708122a4c21e80a7093e286450a80e2819b186c18280411a660344066816502ee01744078405015e10f421d84771ade25a402a40d1860a010428f851b0a2a142c068861b1a6603bc0328b4d065e0d6456340ef80820c14068861b16b218c4077850b0a2a146c28f875708122a946b783e916320ada1f4c61b16b21d5c2048ae914ee038c00a8a6707d210e425c8708954b034430d8041154a2be25acc1d704da0812563c0bf019a017426a8ac6969b03bc068861b060a010469980f1056e26ac3ab80cd02ca01741cf8405163307cc3034af988122bae25b8438954b034430d8305008234cc5524ae99bd60f743e94ac793162b1c41d8a4312a6250c6368960959725444af8c6d12812b1e21586d881a3147c4c280f1060a010413c862b17c62df40c482cd01a235ba554c30514cd0346077851f0082261431584bd01a2069421c8aa587a202360468034952b10ac2a08954859b26ac102839f059a07a24d5c06700c609b410289ab073d2a4e1828041101e10f421d817b08ee298e6b78da100a90346182804115260344203840301aa00d4531875695270c140208a93040a2df40c48a11098a033c0ea87570802297a508c1e900ce018c5084a93873a34fc539c2791309297e01a80e3034a07441014a118826005407149c5819a270e0bb8b3893432c640ec83f49303183c2f0493f80fa04a44d048e585fa2cea467c60d13ae356a460c90f1062238a42fc1bf0c0921562dc85e8909724dc6b589708ceb19d4499482f841224b2405cddf082919f633e86c68fcb182c30047e3831a078a3b9cb7d031207a217fc61105fd088e11a82228e8b07646cf46f98e621c2c06387e48d1f074c4eb4675923e0f244b641b1938e06c402a45818b023112322cd2b1b3500b60168744894f186425346318dea38a2212c425086910ce48e8b99086518a64ad8917150224ea2ffc685179d17c617980410d1d17b63138d688b3b183c44c4599860a2d72235c98711c20cd4486446788d6119c2d24577872a0e64657427584ea06bc1034567895e2aa20d5c1ab0bc5117605982b685ff0bfc3cc4243956e11742f08bbb118107d6139839f03ea090a29cc17715d513064bf896d0cb6262a258c3b50c0112ae41b8da6894f1aac64b43e787ce2b2a241c9c5172a06dc02983e28863076417a8bbc884f35f441443458cb217841c3427b8d56195a130c6f5008d08ae1818822808f1c0c023420f80c6083a0b4ca73001d011e0238261022a05a42f6822a84cf2b1c371422b808e09840b481150b2a018c4bd820f00c6019435b8017045630cc13d4261808e25ec13084d509ae133c382885508621682130c6fd008e25ec13086190c1a185c26a84d7099e14e42ce826702b2163c0c6842706550986023897b090637a41a282610b31128627988ee8907129c2558600886713cc4a04267801e0864196834504ce185c1f38a10841f083c196425984b60964301426184ba098430140478e0a011a1a9c4b1126d0b5610b866d0ca508ae00b801300c60ddc35b8566837b10842da40478e06011a0d4c5ff0d8d011e0de804706c225ec16a80170dfa0dcc26784310456186430686170be21a0c2138483082e06a40c4818b065618c429d85330865))) (q (q (ReplayFast.packedGroup 6 0x7dc19781f3006e212c4398c290cb224cc1db898b0dae20ec3e7867509c10ede048898b0cb224cc36b883b15e625b448f8bad032238520fdc98712a224c462d8549153107de17c89db014e07dc6b3805c83ef0edc17c81fb0d5207dc15741fb83f6180430c898483f7276c0f9884b0cb21a2c35386ab093e0be41578177014e024417c81a500ba13540fd839f06c21ef4382815d126229fc4c347bd8f7a262a0fdc1fb163123e61bb832483ef18040fb860891e30ddc24f47bd931a1ef453d487380a2013c1ab80af1b5a1a22425c6ff0dfa2612419c98d128600444a9481389a20172341c4d70c9f135402e41f385f21334327835903e60aba327c06108fe13343e982f91026017c0e981a519f6063c40f86830c9e180c30d803f1881207e30a827903fd0e5e17c8619072d204e17c82b1055e02b40f9c1a500bf132c02ec05d00bd018617c8b3b1ade07ca02fc06100be127a407cb2f10ad1f36425896488e31a6c33586c708e219423e4c1d90c2a2f921a9c94706a626b470e47bd926615244a947a58d461a8424f479b881222223b9c98b04ce26323b5c2e917211d5e2be8b4b0ddf095409346db8312078a361c587148a31ba333cbb10cad01e63a2807903b2264c4dd816505a5192e2a288370f4e1b5431e852a84ab1b8c12a86e68beb189c51145c58b0e23e22d0c3c91159166617582b08b170ecc2f0449d893a02da2bbc9e50f2e1e6a2a3cb7f076e181a29ac65f0da9119e23384dc892728b434a84930be9146e161864b0b161cd2285cbaf09772b5c2d344b18a8227b224fc00d1bcd11de57e85f4802331c42c38b86801b003c008800d1891112e3e78d968873102c1d98d24886f24dc2a8898e84db09b426e44318136137a213c2fd181627dc0ef808487530ea437144018e0625421f4cb7b01ef354c30340f3808610fa03cc993081e076430889d70e8a353403c8b171a960372050c4df126d000e41b89e918ba1b5426e8231025211b45428715009a1d043d7881307d2000c050829901e603dc3d44003800601f42e583ce87d327a426e846d0f4e0f241de866701e6028403e807b0f5218f46b840f393d213742368bbf01e61c2a1e8c57f0c6224021daccbb146d0e0660c8c3686c70cbc13342ff89622adc65940859052021421342cd89aa135c03c81d316fd0b1e00b8b7e855b2d846f982c684eb316c270826d92420f244b7424b8dce21244238a43106e13cc36d8944847b1b5436c84650443048c6aa420d91e615f447841f5929a15f44ad41f390e601520f8c0d7071507563b58393172106ee0da8054835f06245bf41a98a8e1e920bec4d11a1a0aba0aec42b12aa258c2a0893481ef30e42e2866681e7303414086670b8e1ea2068c5410af625d455683111239029617b857b0dfa261c2a280a5062224740668931155a25d430c89a0819b0bdc612851719f61b440fb8b0e814b0bdc0528013002e033461280b30566343458740cd89e214a426c40a58b921bf44c38545014a0bdc15c80e50af6218c43f8829012202cc053893103e2137c1d087cb0f2e14ac29684df0fa21c6c3e58a3f148213d45e3848f029a032c3a187bd176a08b422440bd8c3210c2052c0a5106e0bdc3fc8ce11b9102963ec80a5131231b405f8a20814b211c3ec857b0dce0d845688a0c80d301041828b59006e09e46d48b7d15f605dc034804f047e08d411e81f502ba059428a80f7011202f2034c041006e09e41828da916fa074c034805503760294686840507aa10e43618980814b0c1405289c480d3014402984bd03760f7434281a9087100de1828041019a0834068861b16b234cc0d7805500d209e46d48b7d01e62bec0bb80f7014e00dc2028d0c81e712f457c86a108fe1b1a034c0cd060a01a40538b3907320c145b88069841a06bc02a80d1060a010430d8d330072147c0be80f3080a01a20bec3d100d103ce10681af00aa034418280410c3634cc5ac80390a3e033403481d5138600e40798091041a06bc02a804101a2186c21c847b0a2a146c3e9864502fa0c145ac851f03aa181c11082ad03e60e7c1c08708844300e428a817d0a3606bc06883050082186c6998a33055e08841978387153505f610681af00aa034418280410c3634cc0be8aa9014e31e420283d1087106be068861b035d034601c851f17da03420bec35908f211ec36f40d1860a0344048817d056107561e8801108022baa0bec0d1012203341828399167103460668041060a03440b680f7014e00e428f817d07da2614106830504f218ac5f1803716fa005c686417d807218c428585150a36147c0be40d18072142c28a851b0a3e03441f689850dee05f64a18933131625841af85511481034601c824b014e08340ea80d100ce142c28a851b0a3e0334182804102fa29cc10280ef16fa062451080370e11092e10681d501a2019c01c850b0a2a146c28f80cd060a2ce40be8a7301de0e4c4fb420d819a0c14057817b167107560668041060a05dc07b80630072142c28a851b0a3e05f45398b7d01de0ab41be853881df0c1402087730409034601c850b0a2a146c28f80ef01a105f6419820c81df135c10640d180820c141f480390a3e03440778833006e37dc0668041060a03dc13689ab055a2df2077c0390a16145428d851f041900de182804104ea00dc02a40d180820c141f480390a16) (ReplayFast.packedGroup 6 0x1f2c4f487cf13ca283c3f78af11626095425d417d8ffa2e7a0afc27d144d05664988951130e257c2a2889b10fe218c4f4800301d904ee00b840f07d102be18484c71262204c269850d104627ec48e896b079202bc06a850102b218240c4818d00da05f4159813b134a25f438286fd130e0e1c62f895e82b3131c49889fb099e254434586af1b06262438286fd12be261c4bc83870d5502be41184c70a1a27ec4a580230da2134c1c580f901f602bc3d881590a0610442fc8399072605dc1ce85fd093e26f41344159899e16bc0af81590dea167a3d8c4d3073205f23a4c2f701ae295c409447388162a8c4094047808e11cc49884cf12a21504286887d12d60a3c3de87cb129625d42db882104fa07c447d4047851e24c44c485a3116e027437e89870ae61d2448e803f0f6225444bd8047121a11ac6f6827f1076030c3bb82dd10f623ec0c88c068f6321fc431857d1b2e1f2c4f487cf13ca1fbc41d85a718ba05bc19d86ee8e930c1c58e40d181a2250235bc4c912f51a3e4b989891c0224741da89748bb32f6c2ec45dd90fe226c4be8dc70e4e1b8a26ac7a50c090f4647983d111dd04c6264813084b7145c1858c4e826304c44bd894b12f604c453487030e0a25ec31886fd008e13544c3896b070e096c2dc897c89ab18640ec84d516fd096e26889311826257a098c70309ae13544bd86190c62017434781d3137e180c35b825b02620c1c5f841318c6225ec30c868f03a6180c35b825b007e04c22d0c83b1092383c6e88931151a257a268c8fb050a2432151c97d11f6371c42a4219860226420c7c40f0c0101b624381f100da131c26786fd06121bd4525818f043225d43068989126225442d1888f123a168c0ae8221130e218c43f88fb11961ef44b5827d05b61f2c3ea89e90f9e06744f2877d0fde20ec1518c110ead0866036894b12e9063e26786fd090e131c0f884d11026063c4b888fb1262354413e81e78b46057448e8dab12d5063e03686f503e217ac1848a4b099e121c263850d09a6204c011862f071603546e2821903ce127c0c789890bd61f720c7c21f031d13f6381895e831f063c2ee88ba83e301b440982f703e20a6c01141f18a1a131c26982f703e1121e38181458e0a257a036c7030e0a257c37a8333098e1c0c498870300da133c4a8406d8dea1c0c470870509fa247445b857d0a8202746cb87cb0faa27a44f287970e921fbc295852d00da16942d38487028a21fc46582e1007603ac447825516ca1ec227ec57d0a82131c2688813060e25c42d087cb13ca1e5c295844109fa25ac4d6891c89fb204c4df84fd189d26b62be854112ea29f4371831d0cb22b824b8c6251b45249e1b38be08b432a0c26e85a11169086610c8375065a2f7c192485f8f2622aa3eec9510afa1a923edcd0f10251f361fb87dd15011e8e3e689268eb328f449b40d987da217a01ac0d90069125641b87a70db214b419780ff06510dc62bf8a9d142e09540a583710f461d6402d8173092a1f6c578425787b2179a11cc481113a08e2119c39f00ee08cc192407780ee095c19242a190421fdc3e582a1139916862d088ae81ef03dc300496f91b215fc31888e68f0b031416f87d70f0a2e0a24ecab11569037e24e80b70a06019406f4969993614b24b3c0171bb5162e067858b00b92596055805c884310846d84955860614744fd494d8afe02fc683494b8c320eb249ac2e707ea3602491c2f31b2524860d385e509ca0c1c36849178cd2262246ec9d70c0e2dfc6dc88dc922b1a7434f849e86a70d4c47344a980262a8c64984a90d6d210642086d491ff15c40a048bb8ca6129432a48978d522d6a23ac6530cae11d422d481389a6204a012c38f05fa0e541848025064d221e1768a1a90e7145c18180b301f1216628b83090da109d63f887ef0f9e20dc13a8d1118b909b61838b1d04da278c470426d8dfa0984186891d044321644a882211736389443189870f7a1f3c41d8af10daa355462e42218fe21fbc3e788370f4e09b44d889ff078a1b5462e852d112e088242cc57d12a11ef648e89b112d51aae2be8d3a84730c9c11c813500a91a2613e88588c53290c3e7862901da245227fc2eb1bbe06cc09b8ca9145613fc07044a1999232f209bc2eb1952018c0b28c2a80eb04dc03a43b7843e0caa1cbc54510822cc2125c4cd099601741ef85ec83ef178c2f081b507c201520f9cbc91311014e0fb824b03e60e5c338805300a2221c6738c86872f092c42582f9055e305c11f868886af1b544c7424b8c3207dc42581f305f219641ab8c290496135c6cc8414849718641c68d8106860cbc17c86d10e0a1bd40ae824b09e2142401f839703220edc35584010f7a128453587cd8afa24a23dec9170afa248a355c97112b215f44a544a1879213743e8871b17590ede4c4815d076e261c36b883b0f9e243442b88f511d626c449843b79092211c3e788370dae09b449a424b82ba255c12588bb131e25144b188ff18a234143eb424b8dae20ec41a8a4313ca377412583ed0c021a2c3de82671c39092e2798b33094107de42581f30cb200dc4398c2903ee0cbc1a183b70c320eb438286f5071a3604355895702ba1f34345860107da26241258c510dae20ec41a8a4313ca243442b84a08f9b05744c389570dae099c41d87cf0f991ef64a3826712891aae30c82cc876f)) (q (ReplayFast.packedGroup 6 0x14f422b864d05fe2b745bd80cd0a32062400785e502ea06f207dc5910b1e14dc071c00d043609ea066c01703ba233a057c4c904c1011e614810f0d062fbc1db4039893e1aa453240098c62371a001c0e5015e25d401c891d001225ec4a880030a1a14744a0895f07ee31ec3ec86fd02b1000e37e80af001225ec4a88039123a25d402387d9000625041fb8cd918f603f44c4400380060c24525404793d202bc004897b12a224c44c3854901ca226c43f88630199006613e8daa80071bd44c380af001225ec4a88931007224744ba80e506120064001894101ae286c486870512be011c312802303a9011e4c4897b12a215f4498891d130e15244ba889b10c625ac31787bd03ce16dc6d983c9197207ac02387cf05162c043328af10341006647d8989015e00244bd89511262261c2a48039123a25d4072889b10fe218c0018941003224341b3870512be15f43738849108e1f3c06640198032038a001c9890a92226c43f886307ee161c5a28a4100061f62071c8fb11c20c24057800912f6254449889870a9200e44ba80e5113621fc431870512be011c4658023038a0b6c269838b017e33a43c080d193d2033600184de80330c344c480af001225ec4a88931130e152401c891d051e1c14604895f044206b4409400981a2033447d801911c209f405789750a2e00e448e889b10fe218c18486f513121b44382895f001218945d188cb12a20b6c5fa857d038a0fdc63e84770f9a1f8452186970f0e212428d40d181a2002400c8039004602bc26680cd0a2e247442c86cf0dea038c0588705098e25d447d88cb038a25046e383f70d4a30a42f387e90ca61a2c23b40e3898e314a068c30b0a2e2cf40044019819a00e405980cf099a132c10c8018819f008c43983030a2e2b240ad84cd098e038a066c517007202bc17b86d1099a033447080b300de132c00c81ad043218ba066cbf5051e0334266851705ee1b4405784f10dea26243828dc7001218946ec8373059e06fc6e680fb185208e45bc40cd8dea145c17b86d10012177c03788e1015e00e42638941174625442ed86251312161c3c9890d019e03ec6e7406f816637c2004c00910b101b628b86d0801300e4057862f0dea26244ba896b0b6e0024264872f12a22434382895f019a15f42f488fa801301bc0a3870512be238437a898912d600e448e80af12ea15f40368009128101b601c806c814b1514355406f807202bc31786f513120c244ba891d11f61c144af84c7099a132c4a0805d14920d846774039815e00e435b8950807300e462a896a80731bf44c3870512be151401c80af12ea029447d86f5131209f443f85b70622232c16d819d144e0cec3d481c50ec61e04402884703da0b0c0e1849300dd00e6184851f0dea26244708039014a23ec05789750fea1c144b5895f0b6e15f42f4890d068619dc29480d1137a2dc41a1832b11f2046a068cc090bd22432052c309015e345c4b586f501a22384188870512be02944a080d71a062e445018ca881a302bc068828f06121bf44c3852901ca26241c189410b0e1c144af89b70a8a0dcc50d82cf019e02fc0df8dcd073a132c02e818d025a1254423439d92be25045d981590fb10e0e18480d714362f5a068cd1712d602bc3828d6d0dea257c498804701a103ee17b80af099603ea07ec6f312bd033e00980cf195103ee02e821f1176194c35c838317f502be382895f015e12cc37e830901f502be05786f50e0a371c4af80fd13d21fbc3e587cf13122504072887f1262372451f8bb313ca2bc42a88a1704aa283c2d3815315ad03f637a8989015e250407e88e104560c0c1ce851d0df62554627898712d6008c21984c9016620ac4398ac912a237c405f85b1184a064400884ef065e1a2c1dd83e51a4617621cec0fd12be12cc498850112d61bf44c3839d1895140607e895f096624c4470822b123a0f2426e86fd0ae50d761ae82b089672384181822b015e250428b825b099227ec011895112d6029441540fd86121bf4382843301f7145c4fd896b04b6209c48e80230dea26244c388cb015e371c4af89410bd6226c43f886301f6140c07e87f10fde1fb42cf8af3106e279402b8059184e21a46088b510e4a2a7207ec9fb12d602bc37a8dc712be26244a085eb01ca12cc2d3850102da03f22cfc19d0fe21fbc3f68af3148620dc4f28c730baa21a46088b510db2285c12a85bd150a1be43cf450392be261c1b8c545028f13244a840fd815e1bd46e38cd3128103ee28b89fb12d6096c465819d104e247401189870dea26243c9828f1bb202bc6e3895f128217ac072889b10fe218c1e384cd0a02051c3f788470a06285c0b6814b06e20d8407e80fb057209f416d8091017e038c1538acb0ea21ddc41d85dc828f03942f580af12821bd44c4825b1196145c4fd882712d624741e385011136218c3fc8837184e30445a88a850e2220543a981470a061fb44f28a9d04aa040c34c414781ca05cc0a384f48a0717042d544bb80ae12ea280c89b10fe218c3ec8a430ff220dc3f8884915e2309c6088a9d04aa2a145ec88150977016434c44338dfa261c382895f1262312c1ce896b079229a448e439d8dfa1c142b98931015e1bd46e3895f130e315430688950fb21fbc21943938afe154462587cb13d21f3c4f287ef10761b9c12a84b30db22f143cf42698afe) (ReplayFast.packedGroup 6 0x12ce1e48864894f18342f042b392a2143445b85050a1210ac253891d1312232c498857d007612ac3e7876518b611dc04882eb0b320acc197819118ba20d441f89e50fe61b9c2d3836101d2289460544ab8fe220ec42486d90daa08c4255449581221252255c1bd0afa21fc43186ee894f141c4af442b8a0e1414267842a892b0cbc2cc44938d36194a000c0a300022c3210cc3df0c46144c21f843b09360862164c0c507da32c4164435b8ada0d6c2b681b5056a15b40da856f048e13b42f344838a8a1dba23fc88f04c216b223bc951011e365c4704225844a209221cc829139202246bd8ca6886f28a445382df11a510ce2d686e1141510be41d884916961c9a216c545072e19046964415908e2d5a129c5f304a617ba07cc2e9184502a605480f885370bb414d8812881715345a741618da6058442d4341865e0d021fac6a10f350f963098472873b0df4491439b807e36a21cac42f07172acc52940d18a9203421c1c6390a550d5e44785ac86a7069440f434d8f4a1b1a185c58d19ad0c261bd837d093d0bfe6c2876a85b70e1c0b0c7030981022e1a1834d05ca0dcc50d82cf01160ca412e818d044628ca045c08b02c2004a045c08b02c20052166ca2d0d2a315a161c3f5059d0ab641b8c4684f7185413c86c70e0e2d9a0bac617158101e617a807881bf1424205870501be05d4021422b84b6033e11580ce84db0bac413825b0a2e30940118399159108e602f822185d6077c110423785d6131c02f813904430b3c4e8816582ca038210dc189036d08660aa8a22842b1514107c57b15aa31f2039cd2900e508364f28b1283fb14244f380430c2e102c21d84c7087107d60d6805e83db077c01a41e7829605ca0e2c14b0b4d06f62c28cc4834333e43ad880882b711fc34341598836137209cc1df00bd04be2db87cc8237168c13640ed89b603b208bc01d127d04462df85c480a71c0c02940ad8216083a02ec0ad00b90436086805c8217044402e40db81b60172054c0a900b9029e053805c81fb045c02e40898112017200ac0150235004e009811a81c3004c07040fb834e07f40ff8627007d038e058856b14a902ee0208994801f003433786690cb2003c06680e30e0a02ea050c8d91272028445840bb8dea023c0ae89870daa24c44ab883b01761f3c07389a681c719bc3348987008a1964334866f001a003c066870502ba18941d686d510761f3c49888b712a2316c04e88e0819b011431284cd0996248402e4077860e2cf2035c139025e0eda022c6690ce230a4022806b001e19cc6ec82f106e62c446ab812f00ee0e7a050c09d0941023e00188b680d71bd448b40458e0a19bc33489870dea19bc3348045001a003c32c898900d62fe43738849108e1e0c41b808f11b6256c47988c504fa2e12047cb3112a101ae0ae88cb0daa238441d88350f062794373820d04fa0b6c4d781f4808b1bd400786710cd20d840358045011e37146ab8b25014102ee41f87f30b4e257a047c3610dea003c3398c290ce219a46e28d5700ee18cc0978326808f152439040458c4601ac1b086f5001e003461486710cde19a432c8c55008e1c142618813111e0e545928045120d011e62a80bb0c4613645ca83d500ba023c055851902ba255c1a98237008e261a055c7f507360e5438288fe80d702ac311851307be3154263806a815719a438286f5001e000c26386ec8143120c1d98b9480d7010c610400f8dea003a02fc4cd00bd003e035867116c61c7c337800d0ce630a4334865911ca0bf464682b10d661c14193836102ba343c4098957001e24041ab88bd0956251a007c00f130d01ae61488e50cde00343398c290ce219a432c82fd147232746b7886d0e0a0ac40ae8091015613fc4c386d510761f3c050815d0daa20d44f2883b0f9e383c26f87a2808f05744ab800f1c1e332c3ac400f8e560574527400d801e011c0358047001a183417e880a808f19a400786310cde1c22006c4c90cde003c02380fd001a262c487896111c624cc45c85511c090036318866f0cd2011c0068de10cb219bc023800f01fa033410a890311aa24f445540cd8c62003c006888e80e3154454140459bc201c4022888f11d101c64898937117a234447382e1013a20c2022c88f1bea03ec10a88d5151a027441d87cf0eee138c5c48688801b003c02280fd02ea00342678522801b19bc318800f008a05d433980470c1a042c32c80fd00e2129c00681590a12056c07181bf019905d61838c4e81c7263c6e88c510dce2acc35a40cd819a244c21b8937117a381447340cd81c615444c1857f0199038e36a883b0f06038c4b7857f07a22414458836705ba0ab2071c6d5107e1fcc41a89e5107603340718d371109056e022860d0c0e108c2f6841482b307646b94071920e236c4b18071116624a467c8335013a20ec418877705b20b8416e887b13f62314479819100f2264c603842d0a4503f607e86310cd2011c6f186690005042e22b86a90cce275a07ec0450cd2261433786710ce632542678311059900c657289cb0062304a035c4c900d50116264800f008e133c022400f801e19a44c240fb90be229a066c90311ae24dc3ac80cc81c723644a388ef120a0d9c066c3351255003e26b864f001e011c614810b099225ec306853b01c61aa43f589d6801f19cc2ae8c290992133c4bd860d01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8a0aec4cb00b9051605e897a81db333440940ab83b207fa045c1790a4d0226044838712d634bc22640478e0a0bf40128333008e185c4bd86fd1262257c0ae82a3130e21fc431889b119625ac047895112ea2f9c2db8db30b861fbc4028847037a06a40e18cfd1345011e01286fd05fa2ae402386d10a3e022c4bd8931116e02ac1608c0b05ee2832055c9571282257c19988fb0fae1f6452189e9109203b4707812d0789022e17e86d10a3e2ae40238025011621243e78a4301561aa42d98309084d02ae17e86d10a3e2ae437e86010c060fb467588450d0602444ab815d09e6137c492408b85fa1b4428f8ab901161a2c3018ceb0871022e055833312ae09842d6823903960f42023c3330112009437e82fd008e29a4021808b04c216b40ed85791ba2051442381cb07a208842138dd3010a0c241c6808713a210241578cdf0c8a237c29e41db866602240558847130e051641b838705fa25ac36a8c3f0b2d02ae371833281170ccc01283870112255c0ae8d3b130d011e4bd8957070e05743668986804b0ccc31186fd004a315402382fd0986377c0a280ab0e0a05744ab831d1092211c521883703b604dc0458ca91a9202fc70d84f5099a25120edc957063a05564248a430b6502ae02382fd098605143118ddf0dfa009419980890e0a27ec055815d12ae0fa437183ed084621244238345148620dc27986d512890516311804705fa377c26186fd004a3154199808912f6098438289fb0b5a02ac1f483ed08460d144c3814502aa2b9446188af147a076c476415591e62314459828506ce168416f89b2828b23bc711836714f502ae31182fd193e06d40558981028a11ec343404782aa1c1401283331262022402386e3054725442be895e808f21243e7847712bd0116047893112a223ec0238940804b0114012815584c20df2012c025008b188c17e8ddf02aa01142f185e1036a0f741ea8d6f054601520aac62305fa377c4fd815507d2101421182a51301055631182fd193e06d438289fb015626040a2842902aa1aa45bd40ab8c460bf46ef83dd07aa35bc02a89650b31009631183c914d2009417884730e0a0d5c50d830118fe19c4588402594d21bf431180df141616b418084d918522e541f483d5084604344fd802501550f26311804506010df650585ac86e3293465e4351821a0c9a180c5e30bc21fa41ee83d504310bde675808485830bf41be82f71a920b0217bc2fd05a632a40c48a00858303846ca42a58ce230a46b782a392ca37fa12cc5c3100908e617582210871058e0b180128433194c32a84a508b507ee62a81fa83fb07d42f241fb90320c1c021821883db13741dd84a6828b0bc420f8351080a0c240bc82cf05a207b424f41199a8a0f7c680805e80db0bdc03641178bca06245ca40db9026180430184110231036663280899b9201d606c8931011e01d4470809d12fa022447d827d01b609844a884a118b618dc5ee40db811e0b7413e809d0da616b42358dbd054a0d9c3bb863a81130364498808f00ea238404e86d31c021a2c0448dd908d61d141c3813103f5022617880d91262023c370807511c202747008261190a286c4a880bf01120acc62d89410f9628fc6384089822e1b4203ac68b1c02045c06d8add037e022447d80d9011e000c38282fd12be377c3cc88cb03c60b7c031825904c601d41cf832f0686242c2d6883b050a0d9c3c182c081b7023c04488fb01b6250406280d9126225ac3698387028a09844a88c71167e32f20a2c6e10b5a1c1415140db92fa25ac2dc8089051e036449880031c0207f448e83c901b60c0462785070856257c660811b09a1036e4b580d91262000c70081fd123a0f24047897d0b721b4c1c381170d16232c01d85d10ffe1ee459a841c8113380437081171456022405e84c08113045c700868b0c0203644a080890da60e1c49883ed15ca0512044ce010d16045c69882eb1bbe28ac06c80030e0a08e40448dff071a27dc06d803514ca148a11cce010d162dec001840f080a148a06cc0031c021c1426380d906e2290c269823911f5134e04786e11282371c70081170d162cd458a4371822e036417e86d10dc21c144af84c71b8e1b4c41d884906e2383c1a182b1015e13ac4a8834516610dc670084c701b2000c11c40d9811e1c144af897d1136218c43f88e101b21fc441d872706e206f206cc1171c0221fc431889b011e25f4370870512be131c4a08dc711c2036447d84d30d162bcc52184d707da13e45a280bf12a2286c6ec87450261135e4be8e01022e1a2c3028b7b03b225ac61388ca81b31a2c21782dd01b1134e047889b10c621fc34582d905e223ec21780d9818a1e0c5218ce901b213e2255c3ed1689066e2a087bc822f1bf40cd8b8f0336045c057890c878b0244422411792fa023c276891d09ae1864465803b033618344b58987070e132444d887f0b7224c41e4870d10ca2c1c3ff871b05161c743dc883d078a2a3c36b88a1022d066e4be89870dea135c306861909da25ac2dc89890d261a44047891d11962544382889b10c621fc4b5838712be1514598857d0956134c41f8af303361fcc54881bd0352268a276c61709af380463244d3870e25f44c387fb198504ee306813a881f1a2c700840f16f50a9619a82a4899b16b436c832f1bfe37e203cc63112f601e4260c4cf0565) (q (ReplayFast.packedGroup 6 0x31dc31684fd066615440fd83070a12002419c8045199601cc4f18e0e808b136c4bd804506650ce626d86d3071227843e983dd1add01ce45388d911a622546d3400d84c2003403983b1094d01e617886f513f601e4159415b86721302005c78500150516130814502b50ea63ec8a4313d2212426e84df07860ea2246c10b064d11761b0894c887f123422d8cd4887b076c163438b87162e0a0fdc7050e0601dc0fd425d84ba1f8a1edc18903c90026381800887a7025c04f851885e715fc160423b857e2872102c2fb08b9059e058816684070bb44d04167860a059a0f4c1e90f2a1a7c32940d3881212e421e40bb81a602ea054c04105e60f6c02a8d1d07a6080c0e88b410151080e101823b04090f6e1ed84b7087d10ee28480de87e3125436c427386661c0c50d815b808e10ca029c2fd09861c0c37e862503660eb401f8521040e0fc413987d31836014c0ad43319132178421f833114ea1a1a198c5e1087e10ec338833088d71d9c02f435d88f60d7a09ec13d06b900be235875f005d06be0d785e280c3157c1f080608b1f14b42c6c7a70fb106a65ff83ab035104461fb81108ae70bf44fe413780ba04dc6a4456f87be3082181c3030ad515b60a7852c80e70034039456b81661576358805e8ab3019c03183e68a9b13bc2b6868100bd0b1e02f81d3058d013e027867d0476271a0ddc1bb1235150e6ae805e8a77296c3d28d31093d050605881408a6f03644c2438f871e32d20d2c1a510d5149e0b086d48a3f257c34789408a3b262c545896c8a0f0ffc37344638daa2f541afc6610cbe10a2153c63106bd06064668c1511f9040e0d68c088147136c2898517115a22cc427854501461f6452188370fe2212436c84830a0d028e13e85450a3a04740818c6d0b02028c423884d106e1fcc5a884830a862eaa051c0c704fa285c12a831f057a11ac3bb873f0916060423182a7067a028a18fc7f1063d147665b87a9104a0dbc3ec87ef108e313418f41fb83f6009228dc9bd0ca508f63f3883b109214b429588570479146623d84288603116c2144147828e0c02286c14719210a8e0a38b6c81a30a8c0a380d0885f0a8c0a3842e8a170a8c0a387a084d30a8c1344393828e0e4a283c2a30ead0ea61518147075114161518147185d08f60a3823c8017051c005402d828e00b2002c2a30009140e0a382a3111514060a38c4289ff0a8c0a38b7289db051c5e044eb828e355226cc2a3028e206a093c2a3024d135e15181470efd134e0a38bd089a3051c60f44cd8546051c5f444c1828e0a8c5ba44a58546051c5ec44a385462b5a1e0c2a3028e0f02244c2a30911124e151870e89170a8c389447b85461c2a239c2a3028e266a235c2a3028e1cd222dc14705461cc2228c2a3028e1c5a02dc2a3028e016a226c1470e2910e60a3872c809b051c0264437828e1ca2215c1470e2110a60a38a8487ff0a8c1ff4423828e0a8c393441f85be232a207c68b06c50fee38188fa87a30c2c5668bc487930fdc520416585a6059416743c59c3e243a1cdc98d121e25dc4b688fd0b6e17a21c3c657094611d2053c0a705610df61a182b0863f0a8c12a8af10a150c6e63882bd18dd0bde26281758f4a35da06fc61714d205d406f42a38546220a154c1470a8a2cc436c852b0a5a08c4232812319210a8e381887e845f076449a4193843e085c085810908a2015201ec55916d1006e0a3801b032600f2114c279060a2f8a108c10d00a9068e67d81a500bd06161ac88a28233183c08c86bb15b5051e44d8703113d04ae3348492820f122c2d340ab8bc6069c02f40938c4a1e6200fc1470c622634000c001003e20dc67c83350db211bc151809304fe0fec0d14093828e26142ab8af680af0bb40554001854620dc19a86d919f211bc3ba827f0552007400085c90256015c6488631028e1e444c6809311fa1ea41b38106812709fc0a382a3106e0cd436c8cf908de1dd4154801d000217240958057192208bc2f5865905ee2c0c16c8093117202741708933119a346456d839a8127039415c8631028e263441b83350db233e4237877504fe0aa400e812b0546015c388878b01262c0a083c63f1011015e3ba827f066a0aa441b86d9025633e45818631028e1e441148beb063e053c03d80570a9221ec083874d0f1a26341b3809280af1dd413f833505521e4441b8cf904520c7c03d8beb0db204ac5818631028e2634499836700ae028c39e878b01270fec1714057906e00040a3827f0f222fac318898d06ce23f43ba833516060b641708185119900063ba827f066a0aa441b86d9025633e4237801d028e0a8c3d480010126220c4b68c390d81000613f883719f2058431a8775066a0aa40a3896d106e0cd436c812b19f211bc00e82a30f2209fc6088c0d0e2a1cb43a787410eda0004108854900ad0bde0a38984830b017c0d382f71b7d015e41b8c4719f21e4413f80970f52041c0a788090d5a015c0c241a383461ea2180c88310ce2672117cb9712ed068e117875d03450bde104818d15be0c6a160c6f50665051e3828146854b0a3c21b88bf05ba22920a3c703028d015e02b8106828f257c41b8335054a277c0a342a58e0a20dc38186d30ae62b4a151c2a3111a227c41b83350e0a224c4ef84c911210a8e41b8ad30aa2224c382889e834717340d142399a06319c5c841db8a26) (ReplayFast.packedGroup 6 0x153203ac61f07be143c25f824b01e501ce05485f1093d014e362839e809b155429a4047825a017a022c2550a150036382800c80730dc463740298f2e14b2006c6f50e060032012c57d13ca1e5c373825519fa14b40a7850a8047128c561400d801a13f426d855100460024022802512f6100401c8029008e211c02688370f4e1b641a0852c808f13f4006802300120114012803900520ccc2a8831d001e238402386d918b20cbc2d68325164a0bc450d8217011a0ecc4d4404789b625ec023402989b625ec199855111c225040148155008e154436c8c59065e16b41928b2505e2286c64c821d064e07941888c7e80730ccc011802509b625ec02284fd06c21cac01c8848809b011427e85510b5a223c3128cca804b0094199800d008a02f41b98432804b009400684db09fa0ccc02280bd0c1a10cc1788c990bf6077c50d8261080202341dc8d231662011e41d80398f9e11da012c00d09b60ccc0118045017a0bc416781df03c2011c0128a69028a09cc20080bf007200d420286010d1600444a0403994ca00e4345816100220282023c00d09b613f41998023008a154400480bd05e20b3c0ef86d10a46223c2d68d7501162d04078840d0466103c3004045801a01140238619045d011e00684fd0aa2011c42488470f9e20dc36c832f136a1662023c02309b61b4c0238045001a0bac00484fd0666013437386e306c21a2c03a8a0d1816022c0ef8683168210042cd8455081a12b45bd84af04ea342a026c2eb0dce0884291836113f602145064045801a0bac011800909fa0ccc26d855112f610040228047009a1cac1b0891d12ea000c04788cb1282372c605820f0792331c01d8a51037e03a40c88760809b136c4bd8009001a13f436985511092211c314883707e1011600682eb0126008c00484fd0aa225040148311116e2d0c27e894109b625ec2008009001a0ccc2a8872b06c2283405f8bb3075225aa014c551123a25d4556896a8047003427e83330da6136c2a88029051e0bac022897b080215f4011811b163a16b4029891d054a25d467e86e704ea0da41b585a71736116c431808f12d605c421486651331008e4bd82eb008e0acc0118a2b0c5e07543ed4045801a00a427e833309b602f43a4843b008a133c2008079054a2a9c213404589fa01cc199402989fa136c014804510761f3c23f8476808b00a4006804d008a31ac1ab404d801a10ec0f8404589fa0ccc2a884db0db20cbc006897b080215f447088b71542365c3e58d8b0f2e2af2014c00d05ea2c740f8400d8e06136c022808909fa0134200800d04c216b44bd860d0666154436980d900520d1453d836711f500a603d800909b6011404484fd009a100400680d912f6183413085ad066615441dd8029111e37e41d6883b106a1f3c4f284e303963694454402989fa0ccc03d80090af2136c0228089009a100400680d912f61834369824304c216b4567896702760fa41f180290822117c29e8113093e09140f985850b06116c2a88849108e1f3c41b8a090daa1b645ea84630462218203dc4db011213f4026840112f6183413085ad00f60cca006c00d12f501ee2a88ccb10dd013604484fd0aa201ec026860d1995013627e8551066601ec42388370daa15f43d3852b08ca1b64118852d024621343f988490fbe02242e480df020a00841d2804d0f5e0f3c5cc8975153e0aa2082c07b10921f3c62584fc81bf01ec42487cf108e022427e855109ba18742a8883714b101ee27e83330afa02242a880df00f6316c26e809107761c0c19986e30d160c74707800f0bc2179c32986250fd20bf41be407b89fa022406f855100f619640f6407b866615f412a86e30dce15445988397106a12443cb852d029e11cc3a583fb10ae137c03d81210209037e199857d0aa21f2c3e7879710761b5436c82310a5a048c32c852b08ca110437386e304aa053c3458639092219444304089808a13f4199855101be10042be83630112214447588f511ee10242db89990f961f3c5788aed0cc619944f2879708561b9c12a852d029e11ca044c4fd066615f42a8819b1092211c3e788370f4e1b5429386d90a5614b42328635024608c404489b110a6246421c85b70f3a20942f4827d067d066e27e83330afa1544371868b03361f2c3e78797107614ac36a8ccf0a4d066e27e870303350d8e27e80df080201143818362881323ac4d888f486c717ac199857d0aa20a940aa8635033623ec3e58b4b09b10a9642487cf0335055606c8ac50a4d037e26784db0e06037c13085ad0666002443740df9092290c3818003099e16ca044c85d0a19011627e804501121c0c26d897b0802009402388e1000623ec13e8551116e0a9404e807f096212842e6896a81130224284870301bd022624a8617008a13f419984db0aa200243818089008e10cc1308363081210140aa86e3025a1a2c3018475043a078a0aac703000605521b1c0f70c02181c0c6868b0d522e9c1b188f8892b011426d87030049022627e855109b61b4c04443398b6e26e2039c57d099e1002022c04509b60ccc27e831100e609842d684cf00121c0c2a88941067222a444288b5050a0e262e588468673203c47d4073862218b427e83330da6136c200857d0e060c1c55c81550dce0d8419c807307110ce6199857d10de16b2039c99f0686021c6ff40458e06))) (q (q (ReplayFast.packedGroup 6 0x2caa004c13b098e1c14004400382763594160800d02761c1427887030006106400881eb0bd60364317800907ee031401d80bd05fa003c52887b5083a0eec098812f10921cac18e8e0f06c2033416885e7035a04da097c0030e0a13c4097413180060044006813b0e0610640f585eb01b218bc17e855c81b31c0c382895f000603641fb800d02761c1437e819905fa281400486f50bd60ccc00880c500761c0c00785ad10c6294441a87b5058a04c44248b4904aa116c35b84d300f20cdc4ef413180060364006813b0e0a0bf4502812f801220b206cc00d02760bf45028d60818b1c0c04740bd802207ac2f5870302760034001841910b20c0c3174011802201860ab8d608023003438282fd0006003c2d684f107ee1bd4199801106c20d9c1fd8c0b05a206fc05f84f7148621240048003025e0ccc2f58703001a04ec4b5831d00c2232a008c7030e0a257c5248002801b1bf43818011001902be0b188b28023131c057801104b6186437a80bd0dfa1c1419983fb03320024057800f0b5a215c42488470f06290c00f88d9114e0b2458a40af8d6e053c58d86fd098e0664381848700f225d4001800f0b5a23844a0801f02a5000e001813a801b00340cc40038006131c6b040038006121a008c00f0b5a1c146184003818a04c4381800309e2168c26480790a260bc43fa800f0b5a076c41386f5111e0ccc38180af002e05940c4818d152e0e3416880bf01c200440328dc108ea0362098c70312390316179800f0b5a0fec06286f506661c0c1b386e7108e20dc48e870310b21bf40cc86f50b46003c31689b719ca132419789df00f103161fd81310e060fec37a800f0b5a0ccc45b80c5083e0e2a098c30703b622b406280cf001e16b46368a4310921bd45298332824f290c044411784da08aa057c829026e32a203bc58315d901ae0de8126801f1c0c0074013909210bc54e400f8e0a003c0ab80af0dea002403580130d4901ae09d8705022e0a3c0ab80770a2e1bf438186f50666132403540778e0a055c057800f060e01dc38186f503b6147a08bc7050e061bf437a800f11c2105c0af81b3022e04c403c400d801a24c20afc013015e055c004800f0dea1a920aac18b0445054e3ec8c7c822f003c06c819902c2054c19940af82be02bc08b865902aa04ec306801300da129c1ec84c7035e23742ac81e282ab045c0078161157d045e0aa860d027601b4057815f0026017c263854703ba045c1f084e50da2355c1c741558e061bf409d84c902ae1c140cc8009015e003c06c801300f21bd419981550dc6029443c88391092236c2dc8224819f132403c40af8e0a1bf40cc801302be04ec067800f07f6239437a82fd06661c0c06c80af00f2059c052895d1166064c5fb86e2832706644248847148630fc0b1857312b1059e32c81610c1a07da0b1c0090fae24ea0afc61902760c1c502843c80d7003c0cc800901b201e44a0801300d60fea0abc4c70275053e0068abe801f1bf40cc800d001e2c7a051c25d1b3a0ca2007c6fd0e0a003c02f880309922c9407f832f00f2131c051819900121bd41998157029e32920abc659165a04b20a7c33300121a2c220853119361b8a035c06b0021028e007846a80d7144406280a3114d003e02f815709960c8c264816300a2086437e80b700d61aec354800f10ed01ae263837909920ccc0ab8163016e04d4035807909960c8c07f89c1070e110424c814f12ae14c43d388470259055e02f838d076d054e052895e829f14442da4013827613241788a1b19320dcc09d805f031a2cdc1968365068e004a0a2cb5300a904ee37e8199001a2c7a09cc5ad121d04a622284430a31048e1698ceb1951046e2158cbe82330a0c24541138ca22d9c363410586860ad415882f9037103d60d68c6081e7204c10f88ba81e3054c0ab84f481d3333402f408b85de022a05dc21d042e064c24f844f1a3e084205bc37511e102a6331842a80e714540b380bb00e6010405484cb098e02dc101841280e714543158072817705dc05d40b18ba60a7436b40998252140203cc40112a501b61ef859d0c1e1794511824b01d2132410d87e91a8a1a2c03c811900da15342778569100212042ba86a7013101b608c806d04960f7c2ce860f0bca03a410d8d450d16181c3f484c7099206442898515016223f44a188b90de2031441940b18a26060428784c90e12024c13580b1065e262c5af88e310ea23e448740b18992262c5af815f11c5026632c853f0ad2227409a8bf9111e0cac4898d3b122101b612583df0b3a183c2f280e90436351451186bb01e20b6403c860f04960f7c2ce85e501d2086c53687e9098e132402f8191144601b402180990a26143c18482d701c20d9403180b10cde1bc425440b193162d7c4718875121d02661ef859d0c1e15342778569066101b603c824b07be167430785e501d2086c6a28a2300da14542a684ef0ad22004353870880f3092c1ef859d0c1e1794074821b1a8a288c273807907be1a1435e80b101e501e6273824b07be183c511809900f219fc021870118690266273824b0c1e0f7c0828331008603d404c8984820b139c4c286f303f503c63078139058503a61ef81fc81bf1a6c36340a18b6e2874129802e81270fec47e40898fe220ec4248af10b4a1b5436c848908d213aa03dc8370f4e334203cc2470162) (ReplayFast.packedGroup 6 0x9fc06c82ef0dee1dac1f783610afa0174373407d80222c7c31883ef026e154413f80d905de0a1414680e50b8601743ec87ef16922ebc10880519ac606cc05784f4802f066409c827f01b20bbc1458285051a2c7c072813713b20d646a78185012206b405383a10926005c3a18d630366072c2a084df0f9628fc3cb84f50a5a05340654015808a091c05e865900fa024c13e80d918120d0c17d81031512029c02880870dbe082c00a825e810f01f4049827d01b2091c05e804505f60d0c4f186590206029c54483d70bc204ec0038b1f026e04bc00880610aa21bdc1f7825901d901f60038b1f008a091c05e8137025e196431883ef10960044030855118d6358c1b982ef00ba2d5c062808b0c160fd416881af0b15017642488470f9e20dc2e184df0db20a6406c403384aa2ebc185802c800f011412380bd026e04bc4ec8659000e033c019872f01b209f41408283012631ac6b181b300ba1b7c008863100c219842a2807c80bb091c05e804500661cbc06c827d012631ac0d980cf026e0cbc1a48d57002218c4030854507de2b640018162806704e40cc827f05de15ac06c4007808a091c05e8659006608c4003872f01b208d413e8092800f04e40cc800704fe0362019c247017a1964019813904fe026c06c40338a7e011412380bd025e276432c872f01b209f41408283012631ac6b181b300ba00cc008863100c2198403ecbcf044a03841af812908f614ac2c6811c80bb212c09a80ff0a7e091c05e81370c6208cc03083ef15b2021a022c247017a0114049827d01b201f40fa8659048e02f40228199012609f406c807d01fa0d6c030805d027e08cc32c8247017a0114049827d01b201f407e847d0a850176118822f00aa06d413b82131bca095c02e40fd80fa033c03086f7008a024c0cc827d01b201f432c834f002204dc2a280cd13b20fbc2be808914861f5c6b240ed8c16096a03ec045012609f406c81990cb203f41a7824700fa02f2043c00304c101f658f813700221544066807d163e04dc008855104fa03641a180cd010e03b415a8d630366097c3eb80ff0b1d021e58f81370022154406c89d90122021c26f89f90f9e0fbc088c57d011103f606680450126212c29f801101fa01f6318821107de09f409b89d91ac606cc09387d6808b091c05e812f027a018403e8044813713a42a1408d8222038203ec2e500221964136807d1676017c6af81ba80fb0a3c00880cd026e276458f8d0f1026358c0d9813100fa18c430583ef112a02243f78d3680fb343c4098d63163e196451d8043027603344ec80c5024601f404680e107aa187c610407d8d921f341e483f70382026c03e822b155509b61368136808b04f40088137008a09b62a2826b8aa209b2022c13d01b218c41f780110572033409b812f008a09ac541826d819e2c7a135c13713b21f2c4f487cf13ca1fbc41d81bd08461b8c131c211036508d61b98231045e355c5888055064a08d4109825700f101161f78283050209fc008866113b215f411281290a561e9c3f78847037a2ebc02286e684570ef41ae42258022102c19e883502c61e5c1c1413d848e02f432c822b027209fc06c86f107de0b941ac81370dfe1b7c29b853f06b604f458f81bb1bae08943e5857d140d08ae09b834900661b7c07f853f0de21bfc1f7853704c20d2436f822b006509862be89690dc500a601487ca84bf0cac12f815484b72bbc062420b80c6055447c4015802a08920e3c1370afa2e020c3c5b90416065c0e3818684a7088c10d849e8497154c21840d7817e035c5d98d62848f1724122c0610dfe0b6a071c7a701c6111429540e38f4e1ea4296828b09fd025604a802080eb01d407185fe80f7152403d424383be0b0a11ccd0304c61daa11bc5870751005e00b8812801f33c400742338a5215d200ac529002903f6294857080f303f403c42318ac201e2117c56300f1043e0878078822b045403c422b8a6601e2112c56500f1088e2ca80788443115c03c421b8b2601e210cc45900f1085e22980788423133c03c408f8aaa023a005c57f001506be00b81ae841f2e34281415b866e056a100c61305ed06c631081b0803b00741e941fd85d208e20fdc57d0c9501a630d8068804300842824005804200120f9c37b1a71022e184808a83e3131c16340d38c26034a0f6c61b040507961728c0e81c7145407141e38a8226c20f0c3af084107763d289ee83b7052428541d58a7a01e20e5c68300f106e613886c68003215c00088468007000c1904181800606020d9c003054d066e001851c8333000c1e241478006051a0c9c0030735059e0018c0082c7000c3b9415f800623020abc0030ce9054e0018dfa82a3000c5e5414f800629e209dc003119904de00189608263000c292412f800625fa08bc0030e110386001891e81b3000c47140cd800622e2062c00312ed02f6001896c81770804182803e815f095401640838a5614bc0a88082811f198c6bc83970fde11842d2408189ea02045e387370e7214b2030c003130900ee17780e08023000c4c5400f8ca602ec328400d88a22072004c5150add000e160803b07f604ec006800f0006045c0ab80090e0a16b41b386e71092290c057806100760fec3818009001e16b41b386e71092290c0088079189a023a01dc00d0276000c08b82368023132409d40038006)) (q (ReplayFast.packedGroup 6 0x9e408940df86ee14e206ac6ff026e004434589150d3a05240bb80d5027202dc1cf832f01be05ac08a85450afa058a06fc137002215e4111854502c502b613c86150e0e2e742388b7701bd019e1f780610172060400381790e0e04dc07f86ff0022019c056868b0f4a1a8c05280d506ee094c07e40ad85b2060405c805300c205540bc80ff00ce1c1c30a818f02f602dc0818ae3015905ee20886008207185413c8103016e05a424f839f1942075c40f406782ee019a07fc18100a601840bc8707000e0fbc0aa809302720d9c09b861504f2036437f801102920cd4484892712561a2c07f85790d8e09ec30081d508f22dda0bcc06100c60fbc00180c500c2001c09780d9012604942df827d13ea029437282bb04d60dfc36a41558302018413c805301720194315822901de073c409414d864a04e20a4c01f1a7904fe1088d62804f1e5401341018202180a09ac1cb034e074c0ff40fd822a05aa06dcc8119e219441108219042e02dc24f8d57091901a635480fc80cf1e9430a80da80cb01a403280668253194416a821700a9048e37185670b49014e03086f7019204dc02980610dfe004432c8123027e2c7a091c1810172018437f80c907de04dc00880d905b209e432c8093024619ac5aa817b02522fe449586e7065e0cd442381391af204d2091c0b900c21bfc06483ef026e014c008812301b2276405e865901ca024c09788650fee1ffc38d8af313ca1fcc41e842f18222e345a886e502830db41b784a4827f1544093caf515190326383806080a7018438380610dee048c16c81810172018413c813d02ae131c1f782d9030202e409180610126036413c813d026e038405e83c70dfe00444ec8d630366014c3f887ef0fda290c41b89e5041a30445a88a1704aa10ac15e847307e613e2029cd6307de02e409180610126036413e81370dfe00444ec805302f62d5409781670027209400940538172048c05e806103021bfc06c82d904f204f40708011026e024c13e83ef036604fc0a08d63077e0f1c4ec865901ca014c1b0892b142e1b0c684833b067a212409380c9018e10dc2148b550546122c0978bd3030e116a0a0cd630cb20b6420d8d0b0b5605b40298361142e049c4238b5502ce02c209fc1b31ac60fbc16c81810172048c030809301b209e409e813701c202f41e386ff0022276432c80e5065e0e6436b892b025220ec41a883f057a0db41b7866b15e6290c4f287f309f204bc5cc865d0aae129209ec0410c56337411f82068173024c05c80d881631fe441b80b0826b043c1db81ca82671a140bd834700a5048e091809303020b6406c827d05ba033431883ef00c209e433c86850cf619a4008817b025204bc0668659026602dc09c801f19f20684423883b0c861b92099c17b04f219641cf8707065e0d1c35d86d7125604e441a8579036606844f2813304121b9424f8c3d000504ce0bb853901aa0904099816a8247018432c86790d0a19ec33486f702460496383813682470fbc09781810c4209e404982d901b2004413e82dd019a05ec0918129024e086c52d80c5000631d42df8a7b108e049429f801f08820754087813882530d841b3839f1aae04e2093c5a30366358c373892b108e0cbc14f8335106e072409c86d5163e043c29f8140824715f4085c42d0149040e24f86210f4a021c0dc8ad902fd04060e9881281fb088432840ed845218ac13c826501de1a8403440678c5609e403384b9069a03ba004c62700da010400440298a96040401484dc81c705e406e82d08197182c29d40bb86da116a05cc2dd019900ce03080078e0e018400380178dee0fba00ac52b0756169a003c247017a1964019801501b2001c0d68ba100c1001e0308247000e04bc00b8b1f0066005406c80bd0cb2182c2f083bb017204dc32c853f0aa22f3400840b989ba1f2c40981b3017100560308247025e001c00b8015026e02ec2be82108177005458f81370196212442388250f4e18f405d852b0421032e05c87ed0f962c7c37186e704aa1a4460180bb1506169c0a484a2802b2c7c09b89d91ac606cc00a80b90f961fb405d84dd01360ffc2d28bc50dc6095421f841b0c6e2aba05dc55100c502e64f288210c6e1b8a053c2790176207a04dc13713b2358c0d98506810f184435181d704de181436381e10bc101f61b48451028e1f0405c40638dfe004202ec1b3170100ce0978007018a16fc09b882510922ca41318b26802f091c05e8137025e196403080170066000c5e780e11aca01161f580c4806701b430581f1174204e4370805f035a223a00bc061048e02f432c803300da2b643058ba11aae005c0228a5b016e2e4c02e808700fa018c29d40879742182c0d5818b02d20154084832880fb03dc03e806380c6042c0aa832880fb1e940dc8d7e80bb182c0d88b0906a10116305806d03e201b456c860b002e01146ab8ba100ba0ddc1ba86db09aa0e44537405d8c162e845a3801715ce0c9c08681f6808b355c5d0860b06e615640d781550652042c08687a507ce01543f2849b009d00ce003812f019e071c062401787b2178200ac46908de11b45c589ca800f1b2412380bd026e04bc4ec804501ca001c58f801502720664146828504fe036400b801100c2198432f855100fa01746b181b301c61f643f7884718da02fc510803307dd017609b80110aa2) (ReplayFast.packedGroup 6 0x660058013163e02f4383801902ae00aa00cc84b0016004c38383ef05b2004458f81370aa2036405e81ed02760b8406680eb0092149c09c883b1436290c06b400b8dee212c3838137163e002c07080110aa2036405e801d018a00b401380190125009e4258011026e0fbc2a880271b56062c03280cc803b212c38383ef026e2c7c00581570022154406c80bd0056024c13e801d0082185405e8cc1029e0402020c84b002204dc2a88d63027a040a00ec84b163e004413e80e102ae02f400e813a8057212c1f7813701c2004406c89d905720e4c6b1803f004f0fbc09d8049139e04e463580cc80171c1c0058b1e803731ac024813880171bdc425800b018a106400881370aa2036405e89d907de00ac09d862b04f2014c049801b019a0104114830501de2df401381cf1b86064465088750299006e05e85b7003604da029c0d900160282010c84b05da09e431580110aa2036405e827f05020a0c09c805300e2137460180cd004201041138cdc80a70ae43e587cf004a20ec29386d900a61b52050c84b13b2004405e8137083203141f7802b027616dc2a8802d0536033403f806590960bb42db80110aa209fc140828302fa04e43f78805108e0dcc5d781bd04a204740ca402b8b6e15445f3819d1b6601940c287a9086e10ac3b187ef100a211c39187710f8a09245d781ef020e11cc0b7802a80cb0a0414180a100422c02005c6f701b2002c09d81ed012609f403280cd027a2edc07e413d9096004409b8551036630b46b1406583da04f403240fd9096004409b85510066059c696400b9096004409b8551017a067407e809304fa0614513833b00162edc019816700ce0842005c84b04fa0fbc00881370aa227640d98d63001609a42e58b6b0fde211c0a086e681fb212c1f78419002204dc2a880bd13b203ac01981670a4e20ec41a883f15e61f3c4f287f30bae0f0c1e585511a5a03f45418c030eaa1f1c0f3810681d72edc0bd8d63046e060201fc0eb007e07641ce81dc833f1a6c06d418b84fe09f409c8c6b0125061e149829513e104f613c830502790286623855b013e2bd419e855b0142137a0c2c33d0ab6027c3bd40a18faa1f3c3be883b0556173c36e402d9096358c1f780c50b6e00444ec81cd02fa1f6440288470616094422d802d104a208441d87f71822311c1168428805b16dc4ec827d05020a0c268814709ee02841e1802d033a2bfc543417d8ff227a441b8c0d0f523044623828300421afc27040538cb20cbc0298d8a807b043c5aa8052803b06140ce89eb007a16f42dd801c807b27cc4e6401d803a198c0be803c830b0674332833b0ef1060634d817b095622220bdc61302f22f92075c2790c2a29da060c44b0fcd006e04e827d0e6e1b2c03f871d0e8e1df42a7855309c21a240cf84d700360304075404b975e16942d3843f0096128a071c30901c505e60ef81ca82ef08e41ed8d0282db050c28541658a8215da0aac9e5008d04d62c38c71145e1baa08ec3a1028d001654083a30009021e09580871911046634d8d46822b153c23340ff8b12123c295400d801a1a6207ec2810231014e02981151229037e17380de81db16942bd857d128d037e263805f034607440b240d583be0592064cbc3028d031e18c852c80770dcc0ef82cf00760b5a05cc6490c8e1a4422340ad842e1952033c5491a59018e007899e80a7043c0b5894f00f1004e03380c9036604dc31883ef0302018413c80d900a602e404982d900260104032862b01da08a407786c7039e1bfc25784bd0022018c0f4800280c71b8c0a4884d02721fcc6ab85ab02da26aa009c06300ce03240d9863107de358c030809301c2004c34580ad0d36031c06240ad80261a2c03380c9036618c41f7818100c209e406c80b90126001c05680c50f4a1b8c42388370dfe00440a486d702720cbc06f40ad8c620fbc009868b01c2018c03380c90366358c06380928027018c03380c90c620fbc0308093015a004c09740c787ee2aec52187df01aa13e2009c0d90dfe00446b1827d026e276400940ad80c2014c0c08155019218c403086ff002203840318067036604dc1f78d6301b2276402980b901ca024c0c083f701fa188405e80ff015a1fc441d884915e230440a08a16815b290c3ef823b09f1018e03380c9036618c41f780610126036413e805301720604031806501da08a406287951702194c097406380c206040bb80630c4202b2031c0c90c62038403381b3026e0fbc6b1806101b22764049868b0dc621244238a43106e2a0427a811d018a031c34d812f00c6171c4a4804d16a21462056c06100a6060406482790d8e2d9c0bb80ad05b2194409785bf026a03120bbc06100a6060405e81670b6e053c0aac0c504f61942081c2691895035615f85f6815b0184031806700c2024c06c80b901ca1bdc1f780d5019204dc2a28d630b0e27640568a430b020c6c423884d106e1e9c0fd8d790fe62d4424182a90cc62eaa06ac0b90126036413e806100ce1bdc1f780e5104a1c1c056c8491ac6161c09b854516960c7a033c0610dee018438382d9030202e4029806102aa019c05680c50dfe0fbc070827901b2024c09b80d501fa188405e8103042105ae10c8650820716dc008827d13b2040c5dc840a820715f42db80ff00ee0ce441d884909062d2c12a830081ff2e344cb8a9081fb)))) (q (q (ReplayFast.packedGroup 6 0x9e401f88128037036400a801300360fba01fc1d101f500c62018407061207e200ec01f108e1fbc438814b0095005637b801480330f741ea8d5716220e1408788c700f100563838031003a2c7c09b83ef0afa00442a280d9002a006401f8053025e001c0238a8d014a35e41cb8281050620d43488693108e11140a387970ada1b9a01fc01d163e00c409b83ef01b227640088019002a182c13c803f190a024c13e80470cd201ea023c57d002204bc00380a500ce19041cb403f87de15f4008854501b217ac09c8153003e0cd45f08cff106a1e0403880a30c6e011a00ec0310032005456c813707de15f4008854501b200744478053027204bc0038d57014a35e434586910d261fbc42386e7007e358c2168bc504fa142a01fc36100da2b643058a5b031e351c0bf804f00aa00fc12e8329021a04240b4403f857205b4065401d80da04dc2be80d9002209e401f809304fa00740978007021500c60088137019e2c7c2a883ef01b2006400a803100a608440038d6303662a34572883b106a20fc3e78a4313ca1fcc6258a83061609545cc804a8063004409b8b1f0aa203644ec80190b9201340038a8d107620fc3e787830fe6011c64282110126358c13e8030808f09e406c80110032182c09c815f10ea02740c880cd16fa015c023405382561fa45d2404d8d3619a406d808717490076305869b0151005600c804d00fa223c06c83ef163e04dc00885510276031400a812f000e000c5468a7b107620f441a87cf0fbe20444f28bbf125a33f4593824d0b0a142c064827d1751005609b80110aa227642e480151092211c3e78837055a2a3436c833b00a5005609c8669026e00442a880c50b9233f4012809304fa2d2c0c280150422358c04d801d153900562be86e304aa1a2c3288441002a14ac06084a2804b33f415c80b90afa009437382550fda0714285407d809a0fbc58f81370022036400c807d012e001c0018a8d014a20d44f28a9d027d025e13c81370022154406289d90c4217243348005012609f403d82111ac606cc04d83ff0dc600761b0868b003901ee03d8849108e1f3c6cb80d080f715f42a886e302461a2c03d87ee800b19a413c8137002215444ec86210b92029c6b181b3012e212442683ff0f9e290c3f982810506312c08a8004812f0ae418680b9024600ac3f6407d826e00442a880c501b20064310813902a609fc19a801f10ea20ec41e80c3108e06444088097169233f451a812f000616fc5948c75175201f2029c63500a502ee4f485491506034205cc373007a200c0e5401d807a200c3298651025205ac10e8221068e0072053c66901e6035a029c50d08da1372026c01901b201344478139018a04dc1f78011098e358c0d98065000e014a032c66900ca2f3c424882d01c1019633486e301721b9a026c0c5026e0fbc4ec801101760c342638d630366020c097800700062d5c2df8847106e2524026876900c901365a8804d014d02ee13c8621018a04dc0088139003e211c2638d6316ae2a74097868b0cd21b1c2fa8b670ca102e609683610d160b5400781b716160d1c19340ab8cd22f3c08940a98cd2044a041c6210105029e4a48428810719a4055407f85aa0512023c083014d006638380610dee0062017cc11171a2d442154019803200b46b181b307de04dc06c80bd0022002c017800102720084024812f02ce02a401dc0bd01b200440058d6300420124097816700fe00ec424884715e630ec661403b802202f45c680d90016358c0108049025e201c4ec8b5108521eec598807f065e059c37386e301760d842118093028636246c5803b02760c9403c8c2704120e843fb880d017100862f580bd0022276432c80330cb6008434d85450ca2110429587e70f4e1ce45218847107e09543718b510082205c24b869880030fbc06c80110002223c6c48092805f036400880c5005e011c024805380060294067404980922cc406740478066011c024c1551069011e008803313b22d4402086630cca0c3426d80471092290c067854518fa014c36c402f81b2004409c80490cb61a3401740bb9696108c37186e50b0602ea06bc88703e6037202cc05902de046c2d4405b8fe2212467e825500b502a641d883515e6309c09d8d89191e024a051c7970ada1362050cd8b0146182444b8d8d1afe02dc2464083812606fc689407f9096066a038c84b02c50046425801080cb2c9c38c8847030624ba017c5b704fe007c19a8149160a20144238381059a22041288b49032e00ba029c44d0e9e10dc2be85b700a61fbc4028847059a094402dc6e702360c4c23940538f5a16dc3d487a70eea1fe40418299052e0f346564049909616dc06c801113b204e413f801f066a201442382cd04a22d2402d84730eda01245dc86d680930cd413f866500822d442ab88350186289c3c781211191010633280a8805b131c005402b8a8a0092010c659033e0582006ca3f13ca161c6458a0f06160954006401d891a127a005c00b00c10066425811680171bdc0058b1f01b202f400c80c50b6e00740708157030e0a8200ec019018a1c1c1f7800b00260ae409b8b1f01b202f400e802100370a6c00d4021909602f406285b707de004c008855101b20334170813b004201fa013c3fd0bed007642585b7002204dc2a889d90366358c27681cd19fe1b9c12a83d10a15) (q (ReplayFast.packedGroup 6 0x764ec8011027204dc2be8545017a16dc0668059002a099c412831504c10006034807100fa0004042869d003a063401d89a48063276400883ef026e2c7c02880e10afa151405e85b70042005404780cd0f9e209401881a918b61374146828b0786025424581f30cca1efc0238397090a1122028c01113b202f40f1803f8f9e0052009c3ef003204dc2be803f0326004409d813907de04dc2be8545018a02f42db8051019a004c03d8d63065e277c41d8835104a27943cb80c7142d014600880bd027215f42a285b700b2029437182671092211c426832f15e61f7c3d387f30106070c2f7819101fe27745cc805080b3276400881390afa151405e86950d2e0164332866300a201743738847109a20dc3f9806b13bd01764ec80110982056c0b88ac280b3004405e857d0a8a16dc5988d79106a211c3cb86e7018e2082028c01113b202f4332866300a2211c42688370fe62f5402c80a280a300444ec86630cca2d24373843f041e130441f8171049d00fe00c813707de15f401f8192807b00441f7812f000634ba018c01113b20fbc09b857d0a8a02f42db8d63002a0734521882509e60204540828b07f211ec24987c3099a12d450b8a1301d9006638389d9002202f41f780c5026e00640678b1f0aa200c4276813e8063015c018803d042201746a08d6280630044062812f0066000c2938c75107a0d84408882f0649009e03b805706e6362c03680a08033006410881b30325006600889d9027204dc06280bd0b6e0fbc15c80cf163e154400c813b17ce08446b181b309da002c41281cd169209543e78a43051a0a2c1e0824b00a100660088137019e2c7c2a88139017a031400c80e10422358c0d98aac803327640088137163e154406280bd0b6e0fbc01080cd0032358c0d984ed0016209437380e7061e2b0a00cc011083201a409b80c5017a16dc1f784f1006207cc1298047090a12e400c812f0066000c2938d2f14f620ec2c2836106d21f7c0ca8a7108a20e840df87b3004d003e03c808b013a026a004c057001e33c4004406385aa018c67880b70136019403f40a3808211ca050c057070a26f4041406d964201b2000c1770001027e6ae800080c7018c000409d82ba000204dc1050001026607a8000811336dc000400b8016022204bc00b0479022e0d28000810f0814000408583fa0002041c8a3000101f617f800080f703e4000406f80de000203cc34b000101de397800080e7374c00040719a060002036c73b000101a6172800080cb02d4000405f8166000202ec99f0001016e15b800080af0d0c000405586aa0002029c2f90001013e17d8000809b072c000803d043e0edc38f866b0159009601280008093017c00081d306a5011e00080dd03c9006634e8018808b000430587aa8087000456c8d6f0c1600bc02a80b501d100fe06f8000807719dc0004035806a000201bc00100d20c240bc8db6806b0b9426380d500bd00be5b78000805b000410083e50262184c17282430406010c069808503c900ae000861305ca090c5ce83f502ea101401a81e4804b3454510800101660b2c6e9402383460002010c0370001007e00086690ca2072c0d68d5d0bc6187c1d8401d855e000200ac00b0029006e0058c5d0132316a00cc221095900562a28110802700040bb806e80170a3c000c00100c1002642180a0800b2cc436a85491251000638386f7002a00140098d890276036417080cd05b2000430580090272022c6ba82430d422d0420687e48013005400280131b12223a000c3ef002a00140098d890276036417080cd026e004400580bd02a20674000813918d6358c0108049025e330c4cb803a800b1bdc383801b002a004c00880d907de031409b8d630366002406682e10276006400e8b1f013a154426f8e050f9604e44f2800516ae04ba00ec62104f203141f78011003a20dc399801f0272020c097803300061b5c496832f146100766b1813707de211c5ab8a9d025e1a2c055401981b20054170813b018a27640088013001602f42db801907ee0ed45768697003a20dc0178473019e05bc10a401d8fb2201442384f9143a1b9c05f81bf06c2320a00cc0bd0b6e2764008802b0b6e09fc00f88470dce28b45dc820e801300b400d81b31ac604dc06283ef01b20054009800901c20064447801d025e000c1f5401d8272004400a801300ca2c7c2a88a8113aa009200cc0c5026e00640978003008900661fb80e5026e00440418b1f0aa20f240028a47039a0a7c04f813906d60da40114009805a006c0d98137018a0fbc06c8011002a004c16c8009111e04e41b98133179e2c7c2a88019025e000c02e829104cd00662a8861f0032009401f88468013106407281b3026e0fbc008800904522c7c0df85510e3204bc0028139066a007434b8070805b039400d81b31ac604dc06283ef01b22764008800b017a16dc01680e107ee01dc1da8697008e0fdc09b83ef0022005400982b905c607ac44780cf042a076c36140478f121e2c22d802f107620d452189e509f500b60d98d63083202f42db800b026e0fbc06c89d900220054009802d111e00ae09c802b048a04bc0588414805716dc15c80cf0092151401586630cca20d45a8802f0db2016c1488824807f27a44ff80ba8033006408f402d8c5601ca00dc707005a006c00a82d90026036406682e10276) (ReplayFast.packedGroup 5 0xac0ab863107de02f432d8b1f001e15242f580151ac6137400687ca802b00444ec800300020914015815701c21f2409d863107de1a6c05e86630cca196c32c8069163e003c2a485eb0e0e038c0048137090a04e40f1857d0f961f444f487cf0052134c4f287970f6e1fbc02084c10f762054374852b0b4e1d4c25d844902e60e9c5fe400f8e0e00444ec863107de000c58f81370aa2003c0ab8211036613743e7800a801f00444ec8003163e04dc2a88631001e024c1f780bd002a03341088d6303661f5c521800a802b276400880010c26000c58f81370aa218c404983ef01ca013c01082111ac606cc00582691486137c279809107da004c02b805b0c0e062407b401380221544049813903320e24529400f8e0e004405e8003163e000409b8551001e055c212812f006e1964093400f800600b400040038002010c37b8707002227640078093026e0fbc00180cd098e358c01d80ce801f009c383800f027604dc09c83ef00060334009809305be131c1ca8d628027000c01a8000801f0004029804880071bdc0088003012601dc09c8707026e00041f78023019e15142be8857108e20dc6bc86d90a4e1964197869b0a36021a001c707026e013c02f800100f601bc6c48073098a015466f8025098e363c04482d307de358c1f6845c80031bdc008800f07de000c007801500020064062870707de007400940158022003c1f78015000700cc00180a50249005638389d900220fbc0008669001e006458f8549026e00543e784dd0776027c409401d8022276409b8b1f0a92187c08f83bb007e137200cc011003a003c00083ef018a131c00c8d63025e00cc052813700ea023200ec3ef000600660008669179e003c1f780c5098e1c1c009c01113b2358c2c380e1026e00c4540400f819e003c1f780c5003a006409780330b7e015c009401d801e0fbc0268002801f033c0628019025e0fbc0018033001e04e200cc0190d16033c000821107de031438389d90022358c58f81370366154454e800b1996290c30f8a8101c10066067801f0001004e0928011163e15445468a7b107a0d844088d34801f049400885bf163e15445468a7b107a204432383171a590006383801113b2006405e83ef018a04dc2a2857d007a00041868057001e2c7c0b287cb106a2a345c686650035003e09b857d017a16dc0138093001e04ec00e868b002500ee626803194860052009c01300c5007624e86e2802700442be865916aa19b46bc8065108e04b404d40018022276405e8019026e15141f7857d007a18d406285b70272004c58f81930bd200c400e80e50002358c2768237039a2ecc0408b49015d))) (q (q (ReplayFast.packedGroup 3 0x4409b800d002a024c0018b1f001e152405e8001176e1bdc097816707de10d4033857d014a20d4144828710821a4c34889e5088a2d2c0a3400d8e0e00444ec8015048a1bdc1f780bd0cc6199432d809300062c7c0078549000217ac09b857d00a2025c07087cf176e358c009800d061a20d400d4005800a287c0f14015802200540018b1f001e152436a883b0032038400e801680331f3c00c812f15e6005405e800309662c7a00ec01100062c7c2a486d5106a279441d8a4300d2000400e8d63168a04d41f6868b11110076034800107ea038a00cc01100062c7c0078549000200ac0ab84dc802b00440018001048a) (ReplayFast.packedGroup 2 0x15440008005000e2a3441d87cf09ba0eec04c8812800f000400280450c1600bc32c800702561a6c08c80091761001638386f70022001400181b3026e00546b1800d01262c7c0078549017a0fbc01c8051046e35e4078836d0fae1fbc423804a800b1c1c008800d001e02f40018b1f026e004c00280e08027)) (q (ReplayFast.packedGroup 1 0x1bdc4ec801100062c7c09b85510002001430583ef000e358c0d988950016332c3ec87ef0f9e095418584f3139604540ac843e800f00440018b1f026e) (ReplayFast.packedGroup 0 0x610e0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h96 h105 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,Z1773,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z382 1),(R Z3972 u56 56),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1225 57),(R u70 Z1951 70),Z2797⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1416,(R u105 Z2211 105),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u1 Z802 1),Z4160,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1570 96),Z2389,Z3574⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3833,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),Z1826,Z2686⟩,⟨⟨Z442,(R Z4010 u60 60),Z442,Z442⟩,Z1283,(R u71 Z1997 71),Z2838⟩,⟨⟨(R u6 Z638 6),Z4111,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,Z2270,Z3341⟩,⟨Z866,Z1640,Z2433,Z3610⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,(R u70 Z1103 70),Z1852,Z2712⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,(R Z1344 u59 59),Z2059,(R u128 Z2896 128)⟩,⟨⟨Z682,(R Z4128 u56 56),Z682,Z682⟩,(R Z1505 u32 32),Z2330,Z3417⟩,⟨Z902,Z1698,(R u57 Z2502 57),Z3670⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3929,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u6 Z1909 6),Z2762⟩,⟨⟨Z522,(R Z4059 u56 56),Z522,Z522⟩,Z1389,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3211⟩,⟨⟨(R u71 Z723 71),(R Z4144 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2360,Z3508⟩,⟨Z942,Z1736,(R (R Z2588 u113 113) u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1778,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3976,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 Z1232 57),(R u7 Z1965 7),Z2805⟩,⟨⟨Z609,Z4084,Z609,Z609⟩,(R u96 Z1420 96),Z2257,(R u128 Z3311 128)⟩,⟨⟨(R u65 Z821 65),(R Z4164 u56 56),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2396,Z3581⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),Z1830,Z2690⟩,⟨⟨Z451,Z4017,Z451,Z451⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2844⟩,⟨⟨(R u6 Z650 6),Z4115,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2276,Z3375⟩,⟨Z876,(R u1 Z1656 1),(R Z2459 u64 64),Z3623⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3883,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R Z1875 u5 5),(R Z2725 u61 61)⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,(R Z1348 u59 59),(R u121 (R u105 Z2096 105) 121),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z694 7),Z4132,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1511 96),Z2335,Z3439⟩,⟨Z913,Z1707,Z2541,Z3696⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3934 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u6 Z1921 6),Z2780⟩,⟨⟨Z539,Z4063,Z539,Z539⟩,Z1404,(R u105 Z2148 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4148,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1549,Z2366,Z3517⟩,⟨Z950,Z1744,(R Z2593 u122 122),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1027 u5 5),Z1789,Z2677⟩,⟨⟨Z421,Z3997,Z421,Z421⟩,Z1270,(R u7 Z1974 7),Z2820⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,Z1430,Z2261,Z3320⟩,⟨Z845,(R u128 (R u96 Z1622 96) 128),Z2412,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),Z1839,Z2697⟩,⟨⟨Z460,Z4022,Z460,Z460⟩,(R (R Z1318 u89 89) u122 122),Z2016,Z2850⟩,⟨⟨(R u70 Z664 70),(R Z4119 u56 56),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R (R Z2302 u41 41) u61 61),Z3382⟩,⟨Z884,(R u65 Z1673 65),(R u128 Z2477 128),Z3642⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3909,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z504,Z4047,Z504,Z504⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2104 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z701 7),(R Z4136 u56 56),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2341,Z3469⟩,⟨Z926,Z1720,(R (R Z2562 u52 52) u58 58),Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3959,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1198 96),(R u70 Z1935 70),Z2785⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,(R u96 Z1408 96),Z2170,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z752,Z4152,Z752,Z752⟩,(R Z1555 u32 32),Z2376,Z3546⟩,⟨(R Z977 u52 52),Z1749,(R (R Z2616 u52 52) u59 59),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,Z1799,Z2682⟩,⟨⟨Z433,Z4005,Z433,Z433⟩,Z1275,(R u71 Z1988 71),(R Z2829 u56 56)⟩,⟨⟨(R Z627 u69 69),Z4107,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,Z2266,Z3333⟩,⟨Z856,(R u128 (R u96 Z1629 96) 128),Z2424,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),Z1848,Z2703⟩,⟨⟨Z469,(R Z4029 u60 60),Z469,Z469⟩,Z1322,Z2043,Z2857⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,(R u105 Z2315 105),Z3388⟩,⟨Z894,(R u105 (R u65 Z1684 65) 105),(R u57 Z2493 57),Z3658⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3923,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),Z1895,Z2753⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,Z1375,(R u105 Z2112 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4140,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1520 96),Z2346,Z3473⟩,⟨Z933,Z1727,(R (R Z2567 u52 52) u58 58),Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3964,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1207 96),(R u70 Z1946 70),Z2790⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,(R u96 Z1412 96),(R (R Z2195 u44 44) u59 59),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u96 Z775 96),Z4156,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1564 96),Z2382,Z3568⟩,⟨Z986,Z1760,Z2626,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,Z1774,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z385 1),(R Z3973 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1226 57),Z1952,Z2800⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,Z1417,(R Z2221 u123 123),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u1 Z804 1),Z4161,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1571,Z2390,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),Z1827,Z2687⟩,⟨⟨Z443,Z4011,Z443,Z443⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2839⟩,⟨⟨(R u6 Z641 6),Z4112,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,Z2271,Z3353⟩,⟨Z868,(R u1 Z1644 1),Z2435,Z3611⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,Z1105,Z1860,Z2713⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,(R Z1345 u59 59),Z2061,(R u128 Z2899 128)⟩,⟨⟨Z686,(R Z4129 u60 60),Z686,Z686⟩,(R u96 Z1508 96),Z2331,Z3424⟩,⟨Z905,Z1701,(R u57 Z2503 57),Z3689⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3931 u56 56),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2770⟩,⟨⟨Z526,(R Z4060 u60 60),Z526,Z526⟩,(R (R Z1400 u32 32) u60 60),(R (R Z2143 u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4145,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1545,Z2362,Z3509⟩,⟨Z945,Z1741,(R (R Z2589 u113 113) u122 122),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,Z1780,Z2674⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R u7 Z1967 7),Z2806⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1421,Z2258,Z3317⟩,⟨⟨(R u65 Z824 65),(R Z4165 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1586,Z2399,Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),Z1832,Z2692⟩,⟨⟨Z453,Z4018,Z453,Z453⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2845⟩,⟨⟨(R u6 Z651 6),Z4116,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2297 u41 41) u61 61),Z3376⟩,⟨Z878,(R u1 Z1659 1),(R (R Z2460 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3884,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1122 7),(R Z1876 u5 5),(R Z2726 u61 61)⟩,⟨⟨Z495,(R Z4044 u56 56),Z495,Z495⟩,Z1356,(R u121 (R u105 Z2098 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4133,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2336,Z3443⟩,⟨Z916,Z1710,Z2547,Z3707⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1923 6),Z2782⟩,⟨⟨(R Z551 u44 44),Z4065,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1405,Z2158,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z735,(R Z4149 u56 56),Z735,Z735⟩,Z1550,Z2368,Z3519⟩,⟨Z951,Z1745,Z2594,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,Z1794,Z2679⟩,⟨⟨Z424,Z3999,Z424,Z424⟩,Z1271,(R u7 Z1976 7),Z2821⟩,⟨⟨Z619,Z4089,Z619,Z619⟩,Z1433,Z2263,Z3321⟩,⟨Z847,(R u128 (R u96 Z1623 96) 128),Z2419,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1841,Z2698⟩,⟨⟨Z463,Z4024,Z463,Z463⟩,(R (R Z1319 u89 89) u122 122),Z2022,Z2853⟩,⟨⟨(R u70 Z667 70),(R Z4120 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R u105 Z2309 105),Z3384⟩,⟨Z886,(R u105 (R u65 Z1675 65) 105),(R u128 Z2480 128),Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3915,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2106 105) 121),Z3158⟩,⟨⟨(R u7 Z703 7),(R Z4137 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2342,Z3470⟩,⟨Z928,Z1721,(R (R Z2563 u52 52) u58 58),Z3713⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3960,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1200 96),(R u70 Z1938 70),Z2786⟩,⟨⟨Z566,Z4069,Z566,Z566⟩,Z1409,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 Z3296 128)⟩,⟨⟨(R Z760 u32 32),Z4153,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1561 96),Z2378,Z3563⟩,⟨Z978,Z1751,(R (R Z2618 u52 52) u59 59),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1043,Z1800,Z2683⟩,⟨⟨Z434,(R Z4007 u56 56),Z434,Z434⟩,Z1277,(R u71 Z1991 71),Z2833⟩,⟨⟨(R Z628 u69 69),Z4108,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),Z2267,Z3335⟩,⟨Z858,(R u128 (R u96 Z1632 96) 128),Z2429,Z3602⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,(R u70 Z1095 70),Z1849,Z2704⟩,⟨⟨Z471,Z4030,Z471,Z471⟩,Z1327,Z2048,(R u128 Z2887 128)⟩,⟨⟨(R u70 Z676 70),Z4124,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R u105 Z2320 105),Z3390⟩,⟨Z896,Z1693,(R u57 Z2496 57),Z3661⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3924,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R Z1900 u69 69),Z2758⟩,⟨⟨Z516,Z4055,Z516,Z516⟩,Z1377,Z2117,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4141,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,Z2348,Z3481⟩,⟨Z935,Z1730,Z2579,Z3719⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3967,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1212,(R u70 Z1947 70),Z2791⟩,⟨⟨Z578,(R Z4073 u56 56),Z578,Z578⟩,(R u96 Z1413 96),(R (R Z2196 u41 41) u59 59),(R u128 Z3302 128)⟩,⟨⟨(R u96 Z777 96),Z4157,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1565 96),Z2383,Z3569⟩,⟨Z990,Z1763,Z2627,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1775,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z396 65),(R Z3974 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),Z1958,Z2801⟩,⟨⟨(R Z601 u5 5),Z4080,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1418 96),Z2252,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u1 Z811 1),(R (R Z4162 u56 56) u60 60),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2392,Z3578⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),Z1828,Z2688⟩,⟨⟨Z448,Z4015,Z448,Z448⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2840⟩,⟨⟨(R u6 Z644 6),Z4113,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u89 89) u125 125),Z2272,Z3372⟩,⟨Z873,(R u1 Z1647 1),(R (R Z2456 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,Z1110,Z1869,(R Z2721 u61 61)⟩,⟨⟨Z484,Z4040,Z484,Z484⟩,(R Z1346 u59 59),Z2062,(R u128 Z2900 128)⟩,⟨⟨(R u7 Z688 7),Z4130,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1509 96),Z2332,Z3427⟩,⟨Z907,Z1704,(R u57 Z2505 57),Z3690⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3932 u56 56),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2771⟩,⟨⟨Z527,Z4061,Z527,Z527⟩,(R u96 Z1402 96),(R u105 Z2145 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4146,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1546,Z2363,Z3510⟩,⟨Z947,Z1742,(R (R Z2591 u113 113) u122 122),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,Z1784,Z2675⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3993,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u57 Z1235 57),(R u7 Z1968 7),Z2817⟩,⟨⟨Z612,(R Z4086 u56 56),Z612,Z612⟩,Z1428,Z2259,Z3318⟩,⟨⟨(R u65 Z830 65),(R Z4166 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u128 (R u96 Z1617 96) 128),Z2401,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),Z1834,Z2693⟩,⟨⟨Z457,Z4020,Z457,Z457⟩,Z1312,Z2005,Z2846⟩,⟨⟨(R u6 Z653 6),Z4117,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),Z3378⟩,⟨Z880,(R Z1661 u41 41),(R (R Z2461 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3885,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1124 7),Z1880,Z2729⟩,⟨⟨Z501,(R Z4045 u60 60),Z501,Z501⟩,Z1365,(R u121 (R u105 Z2100 105) 121),(R u128 Z3095 128)⟩,⟨⟨(R u7 Z697 7),Z4134,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2339,Z3445⟩,⟨Z919,Z1715,Z2548,Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3938,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1194 96),(R u6 Z1924 6),Z2783⟩,⟨⟨Z554,Z4066,Z554,Z554⟩,(R u96 Z1406 96),Z2161,(R u128 Z3247 128)⟩,⟨⟨Z739,(R Z4150 u60 60),Z739,Z739⟩,Z1552,Z2372,Z3524⟩,⟨(R Z973 u52 52),Z1746,Z2606,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z1796,Z2680⟩,⟨⟨Z425,Z4000,Z425,Z425⟩,Z1272,(R u7 Z1977 7),Z2823⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,Z1434,Z2264,Z3327⟩,⟨Z849,(R u128 (R u96 Z1626 96) 128),Z2421,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),Z1846,Z2700⟩,⟨⟨Z466,Z4025,Z466,Z466⟩,(R (R Z1320 u89 89) u122 122),(R Z2034 u56 56),Z2854⟩,⟨⟨(R u70 Z668 70),Z4121,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2311,Z3385⟩,⟨Z889,(R u65 Z1679 65),Z2483,Z3652⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3918,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z507,Z4049,Z507,Z507⟩,(R Z1373 u123 123),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1518 96),Z2343,Z3471⟩,⟨Z929,Z1722,(R (R Z2565 u52 52) u58 58),Z3715⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3961,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R u70 Z1941 70),Z2787⟩,⟨⟨Z567,Z4070,Z567,Z567⟩,Z1410,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z769,(R Z4154 u56 56),Z769,Z769⟩,(R u96 Z1562 96),Z2379,Z3564⟩,⟨Z979,Z1752,(R (R Z2619 u52 52) u59 59),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3825,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R (R Z1823 u44 44) u52 52),Z2684⟩,⟨⟨Z437,(R Z4008 u56 56),Z437,Z437⟩,Z1280,(R u71 Z1993 71),Z2835⟩,⟨⟨Z633,(R Z4109 u56 56),Z633,Z633⟩,(R Z1451 u61 61),Z2268,Z3337⟩,⟨Z860,(R u128 (R u96 Z1633 96) 128),Z2431,Z3603⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,(R u70 Z1100 70),Z1850,Z2706⟩,⟨⟨Z472,Z4031,Z472,Z472⟩,Z1328,Z2049,Z2888⟩,⟨⟨(R u70 Z677 70),Z4126,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R Z2326 u125 125),Z3413⟩,⟨Z897,Z1695,(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3925,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R Z1901 u69 69),Z2760⟩,⟨⟨Z519,Z4057,Z519,Z519⟩,Z1378,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4142,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2357,Z3491⟩,⟨Z937,Z1731,Z2580,Z3721⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3969,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1220 57),(R u70 Z1949 70),Z2792⟩,⟨⟨Z579,(R Z4074 u60 60),Z579,Z579⟩,(R u96 Z1414 96),(R u105 Z2198 105),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u96 Z784 96),(R Z4158 u56 56),(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1566 96),Z2385,Z3570⟩,⟨Z998,Z1768,Z2630,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1777,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3975,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),(R u7 Z1962 7),Z2803⟩,⟨⟨(R Z602 u5 5),Z4082,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1419 96),Z2255,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z814,(R Z4163 u56 56),Z814,Z814⟩,Z1575,Z2394,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,Z1829,Z2689⟩,⟨⟨Z450,Z4016,Z450,Z450⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2843⟩,⟨⟨(R u6 Z647 6),Z4114,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),Z2273,Z3373⟩,⟨Z875,(R u1 Z1653 1),(R (R Z2458 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨Z190,Z3882,Z190,Z190⟩,(R u7 Z1116 7),(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨Z490,Z4041,Z490,Z490⟩,(R Z1347 u59 59),(R u121 (R u105 Z2093 105) 121),Z2908⟩,⟨⟨(R u7 Z691 7),Z4131,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1510 96),Z2333,Z3437⟩,⟨Z909,Z1705,(R u57 Z2506 57),Z3691⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3933 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R Z2776 u56 56)⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,Z1403,(R u105 Z2147 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4147,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1547,Z2365,Z3515⟩,⟨Z949,Z1743,(R (R Z2592 u113 113) u122 122),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),Z1786,Z2676⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3995,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1269,(R u7 Z1971 7),Z2819⟩,⟨⟨Z616,(R Z4087 u60 60),Z616,Z616⟩,Z1429,Z2260,Z3319⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4167,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u128 (R u96 Z1620 96) 128),Z2410,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),Z1837,Z2696⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R (R Z1317 u89 89) u122 122),Z2011,Z2849⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R (R Z2301 u41 41) u61 61),Z3380⟩,⟨Z882,(R u65 Z1670 65),(R u128 Z2471 128),Z3641⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),Z1881,Z2730⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),(R u128 Z3096 128)⟩,⟨⟨(R u7 Z700 7),Z4135,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,Z2340,Z3446⟩,⟨Z925,Z1716,Z2560,Z3710⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3958,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1196,(R u6 Z1925 6),Z2784⟩,⟨⟨Z557,Z4067,Z557,Z557⟩,(R u96 Z1407 96),(R Z2169 u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z746,Z4151,Z746,Z746⟩,Z1553,Z2374,Z3545⟩,⟨(R Z975 u52 52),Z1748,(R (R Z2615 u52 52) u59 59),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,Z1798,Z2681⟩,⟨⟨Z431,Z4001,Z431,Z431⟩,Z1274,(R u7 Z1978 7),Z2824⟩,⟨⟨Z625,Z4105,Z625,Z625⟩,Z1439,Z2265,Z3328⟩,⟨Z854,(R u128 (R u96 Z1628 96) 128),Z2422,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),Z1847,Z2701⟩,⟨⟨Z468,(R Z4028 u56 56),Z468,Z468⟩,(R Z1321 u122 122),Z2038,Z2856⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,(R u105 Z2313 105),Z3386⟩,⟨Z892,(R u105 (R u65 Z1681 65) 105),(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3920,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z510,Z4052,Z510,Z510⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4139,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1519 96),Z2345,Z3472⟩,⟨Z931,Z1725,(R Z2566 u58 58),Z3716⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3963,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1204 96),(R u70 Z1944 70),Z2788⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,Z1411,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u96 Z771 96),(R Z4155 u60 60),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1563 96),Z2381,Z3566⟩,⟨Z981,Z1754,(R Z2620 u59 59),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3830,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,(R (R Z1824 u44 44) u52 52),Z2685⟩,⟨⟨Z440,(R Z4009 u60 60),Z440,Z440⟩,Z1281,(R u71 Z1994 71),Z2836⟩,⟨⟨(R u6 Z635 6),(R Z4110 u60 60),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1453 u61 61),Z2269,Z3339⟩,⟨Z863,(R u96 Z1634 96),Z2432,Z3606⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,(R u70 Z1102 70),Z1851,Z2707⟩,⟨⟨Z474,Z4033,Z474,Z474⟩,Z1330,Z2054,(R u128 Z2890 128)⟩,⟨⟨(R u70 Z679 70),Z4127,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2329,Z3415⟩,⟨Z898,Z1696,(R u57 Z2499 57),Z3665⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3927,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),Z1905,Z2761⟩,⟨⟨Z521,Z4058,Z521,Z521⟩,Z1383,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4143 u56 56),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1532,Z2359,Z3501⟩,⟨Z939,Z1733,Z2583,Z3722⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3971 u56 56),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2796⟩,⟨⟨Z580,Z4075,Z580,Z580⟩,Z1415,(R u105 Z2200 105),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z787,(R Z4159 u60 60),Z787,Z787⟩,(R u96 Z1567 96),Z2388,Z3572⟩,⟨Z999,Z1769,Z2639,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
