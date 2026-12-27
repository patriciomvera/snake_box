import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 119860189937736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3162431) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 6375989323) (lf 13208364209916567142438)) (node (node (lf 102815008776339) (lf 3309929) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 14832836821) (lf 132507192090831)) (node (node (lf 123705863954589) (lf 105564391079976) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405487) (lf 999920078253867210) (lf 2072701))) (node (node (node (lf 13423149193) (lf 3178773) (lf 13423149193) (lf 13423149193)) (node (lf 499757) (lf 139652204838996) (lf 499757) (lf 499757)) (lf 1035941177416278210) (lf 9371954918371161129118)) (node (node (lf 1252047977422446610) (lf 3408201) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1482805) (lf 1712209) (lf 62129453998121)) (node (node (lf 6241361941) (lf 3391859) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 119311441649815) (lf 9372026984762097385646)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 35737953509409) (lf 53332555767837) (lf 14093884496544365527102))) (node (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 126458870415456) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 123710025179345)) (node (node (lf 31338296188949) (lf 3539285) (lf 31338296188949) (lf 31338296188949)) (lf 66524816023605) (lf 132506252353737) (lf 8389533803)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 136903762043033) (lf 140753663295664)) (node (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 139103322218709) (lf 141304358904033))) (node (node (node (lf 12013756563) (lf 3309867) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 14698586323) (lf 62129856897071)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697964) (lf 9150593986187708924056) (lf 141303956054201)) (node (node (lf 10920940896786848227366) (lf 136351925076026) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 13624729795) (lf 53332690034719) (lf 9482770506746634698944)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 12027664488512367419458) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 7449862223) (lf 15973802150)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 1761367) (lf 132507192058031)) (node (node (lf 106113677893785) (lf 119858042454056) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 999919527894007962) (lf 17181941980))) (node (node (node (lf 147339658756124) (lf 3211543) (lf 147339658756124) (lf 147339658756124)) (node (lf 1450157) (lf 128657222615126) (lf 1450157) (lf 1450157)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3539273) (lf 118208171532435) (lf 118208171532435)) (lf 1387139475112869908) (lf 53331750395977) (lf 7449960523)) (node (node (lf 10537361557) (lf 3539315) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 972895731106496662) (lf 7584211025)) (node (node (lf 1466531) (lf 126455917625396) (lf 1466531) (lf 1466531)) (lf 11806208974138999439392) (lf 68725718556701) (lf 140754603065566))) (node (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 138553498501216) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063703115) (lf 123710025113761)) (node (node (lf 10330428900450345598984) (lf 3473751) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953443865) (lf 1080987069898653896) (lf 8389484589)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 136903762026697) (lf 811091)) (node (node (lf 56628003266595) (lf 2031736) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545760) (lf 139103053717709) (lf 141304224751841))) (node (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681343016) (lf 139654889193596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 761933) (lf 6913024035)) (node (node (lf 32437673615379) (lf 3473761) (lf 32437673615379) (lf 32437673615379)) (lf 1116998273120764056) (lf 14430134467) (lf 61030076833871)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 104576584825608357357961290) (lf 16711876792)) (node (node (lf 12416524455) (lf 116561118134336) (lf 12416524455) (lf 12416524455)) (lf 14295867587) (lf 69825498701903) (lf 3187075)))) (node (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 122610245099727)) (node (node (lf 954848893111279762) (lf 3522881) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840803) (lf 16040730831) (lf 66528037642343)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 855787295844221098) (lf 1540282755446358086) (lf 131407411994831)) (node (node (lf 864779649745649816) (lf 131952670539816) (lf 864779649745649816) (lf 864779649745649816)) (lf 1144019871287591070) (lf 68725987057755) (lf 16980345020))) (node (node (node (lf 13691617436) (lf 3424537) (lf 13691617436) (lf 13691617436)) (node (lf 3288719399) (lf 139652339056726) (lf 3288719399) (lf 3288719399)) (lf 1477237857751474184) (lf 1585320401457348640)) (node (node (lf 117658348609682) (lf 3342667) (lf 117658348609682) (lf 117658348609682)) (lf 101716973740181) (lf 12396644407632502292552) (lf 61030076801067)) (node (node (lf 12684894365) (lf 3424633) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 119311441764553) (lf 62129454063665)) (node (node (lf 12148088995) (lf 138550545711156) (lf 12148088995) (lf 12148088995)) (lf 106115691389089) (lf 139103322218715) (lf 140203706269886))) (node (node (node (lf 82814444134824463330082835) (lf 3309863) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 119307280507017) (lf 3391835) (lf 119307280507017) (lf 119307280507017)) (lf 11511308769138242289688) (lf 5704933443) (lf 1639378441197944876)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 123709622395033) (lf 1728691)) (node (node (lf 127005338443943) (lf 109963645616186) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 9298167940976811344028) (lf 141304224555201))) (node (node (node (lf 46732801155093) (lf 3506485) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 1712333) (lf 1892455)) (node (node (lf 10404368998033204142098) (lf 3195235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 8043744303020015894674) (lf 69826438291535)) (node (node (lf 53330676293663) (lf 128653061865496) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 122610379350219) (lf 8389615707)) (node (node (lf 828759099802173576) (lf 126456722931776) (lf 828759099802173576) (lf 828759099802173576)) (lf 1679561) (lf 52232909938719) (lf 3350935)))) (node (node (node (node (lf 145140367032329) (lf 3260687) (lf 145140367032329) (lf 145140367032329)) (node (lf 1417261) (lf 128657088397396) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 140202699612319)) (node (node (lf 47830433718291) (lf 3211591) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 14966972615) (lf 66527500754985)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (lf 855786745484361882) (lf 122610110882003) (lf 140203773452495)) (node (node (lf 1008911880453062808) (lf 1474612) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356260897) (lf 68725718605901) (lf 1720444884832075870))) (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 14564335817) (lf 123710025212121)) (node (node (lf 31337759301653) (lf 3391829) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163571348) (lf 132505178595529) (lf 15973834922)) (node (node (lf 14832607389) (lf 3539321) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 136904298930391) (lf 140753663541424)) (node (node (lf 1417385) (lf 1638472) (lf 1417385) (lf 1417385)) (lf 141300197744801) (lf 121510733455517) (lf 141304359002305))) (node (node (node (lf 14161191059) (lf 3506473) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 9445746397716005191888)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 5839151123) (lf 69826572574827)) (node (node (lf 14966595743) (lf 3539327) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 8265118743802991411352) (lf 206716307046456)) (node (node (lf 126455515504802) (lf 123157785346106) (lf 126455515504802) (lf 126455515504802)) (lf 11880144581317376917571) (lf 1826911) (lf 141303419248833))) (node (node (node (lf 10182981059645553156114) (lf 3391803) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607919) (lf 5436465227) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 3424615) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550600218) (lf 1531274456545771540) (lf 110621361578709332299202606)) (node (node (lf 53330676293657) (lf 139648178307096) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 121510733373595) (lf 8523833403)) (node (node (lf 32438747488291) (lf 138551351017536) (lf 32438747488291) (lf 32438747488291)) (lf 1630279) (lf 69825364418591) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 117108525670547) (lf 3211583) (lf 117108525670547) (lf 117108525670547)) (lf 864788446912544936) (lf 7449731147) (lf 13208364209366475784230)) (node (node (lf 120407194820755) (lf 3391851) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 14564368533) (lf 132507192090799)) (node (node (lf 106113677910169) (lf 109962437656616) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 999920078253867162) (lf 8389369917))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442498) (lf 9371954918370892693662)) (node (node (lf 87421443301523) (lf 3424585) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834773) (lf 53331750412361) (lf 66527500509225)) (node (node (lf 6241624093) (lf 3424627) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 122609976533143) (lf 9372022478413690945710)) (node (node (lf 10699552943005631823907) (lf 117659824472116) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 11806208975238779568176) (lf 68725987057741) (lf 141304358887647))) (node (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 141302345490649)) (node (node (lf 31338296188937) (lf 3359063) (lf 31338296188937) (lf 31338296188937)) (lf 31339638497305) (lf 1008921229322191048) (lf 7584178253)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 123709622493385) (lf 1007715)) (node (node (lf 25841275035683) (lf 1884262) (lf 25841275035683) (lf 25841275035683)) (lf 106115288670369) (lf 123709890928797) (lf 141304358904001))) (node (node (node (lf 14161240211) (lf 3178801) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 630859) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3375457) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 14295916739) (lf 69826572574799)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697948) (lf 1794139) (lf 17181909208)) (node (node (lf 10920940896786378440712) (lf 138550948364346) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 14161633475) (lf 53332690001999) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 12027736546106405347394) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 14027448523) (lf 15503769766)) (node (node (lf 981871590655615122) (lf 3342701) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 52232641470535) (lf 140203907735759)) (node (node (lf 123705863938201) (lf 123156577386536) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866543) (lf 1810525) (lf 17181941948))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 1477237857751474246) (lf 53332689952801)) (node (node (lf 86871620378770) (lf 3162443) (lf 86871620378770) (lf 86871620378770)) (lf 1387141674136125460) (lf 62127843418185) (lf 7449960491)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 999917878962077846) (lf 7584210993)) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 106115691421881) (lf 105180088500219139439820828) (lf 140754603065534))) (node (node (node (lf 3422740499) (lf 3293473) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 139653010145376) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 141302345490593)) (node (node (lf 10330428900450345582600) (lf 3490135) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524816023593) (lf 1728595) (lf 8389533773)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 139100906021045) (lf 119311307448473) (lf 811059)) (node (node (lf 1324083581899038754) (lf 2064508) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9445602264933595480224) (lf 139103053717661) (lf 141304224751809))) (node (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (lf 11216124826914795126824) (lf 14027432139) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424494424216) (lf 14430134419) (lf 61030076833839)) (node (node (lf 35736342749213) (lf 119856968712216) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 104576584825608357357961242) (lf 140754200232120)) (node (node (lf 11342766217) (lf 117660629778496) (lf 11342766217) (lf 11342766217)) (lf 1679555) (lf 69825498701855) (lf 3195139)))) (node (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 140202699612375)) (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959840787) (lf 13893198023) (lf 62129454243913)) (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (lf 855787295844221082) (lf 1540282755446358038) (lf 131407411994799)) (node (node (lf 1008894837821505688) (lf 136350717116456) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1144019321196232862) (lf 53332555816989) (lf 2089087))) (node (node (node (lf 385055) (lf 3473689) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 14027399367) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 12396716465226540220488) (lf 109412288176132714901618730)) (node (node (lf 14832378013) (lf 3449251) (lf 14832378013) (lf 14832378013)) (lf 68723839311917) (lf 136903762043093) (lf 13577312605488242360368)) (node (node (lf 1384611) (lf 139650057355316) (lf 1384611) (lf 1384611)) (lf 141300197744825) (lf 123709890977949) (lf 141304359002361))) (node (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 123709890896033)) (node (node (lf 119309428007063) (lf 3440987) (lf 119309428007063) (lf 119309428007063)) (lf 106115288703145) (lf 5704933395) (lf 1639378441600598060)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 136904298930329) (lf 1720498)) (node (node (lf 127005338427555) (lf 116560715481146) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 9298167940976811278492) (lf 141303956250849))) (node (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 14832771277) (lf 61029942616163)) (node (node (lf 10404369013426501156891) (lf 3228003) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064487963) (lf 1744981) (lf 69826438291503)) (node (node (lf 35736342732825) (lf 131951596797976) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 122610379350171) (lf 8389615675)) (node (node (lf 1400875) (lf 128655746220096) (lf 1400875) (lf 1400875)) (lf 1745097) (lf 69825364451407) (lf 3416479)))) (node (node (node (node (lf 110512261243017) (lf 3293455) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 131955623329876) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 140202699579599)) (node (node (lf 47830836387863) (lf 3227975) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 16040714439) (lf 57731273269289)) (node (node (lf 4093911069) (lf 3506545) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 119311441748167) (lf 140203773452463)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (lf 35738356228129) (lf 68725718605853) (lf 1720444884832075838))) (node (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (lf 972891882211819656) (lf 123710025212113)) (node (node (lf 31338296188951) (lf 3424597) (lf 31338296188951) (lf 31338296188951)) (lf 1515577) (lf 132506252353743) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 123709622509721) (lf 132507124760752)) (node (node (lf 1482921) (lf 1736788) (lf 1482921) (lf 1482921)) (lf 106115557171377) (lf 139103053766861) (lf 141304358969585))) (node (node (node (lf 10403111059) (lf 3522857) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 138554169589866) (lf 35737416622121) (lf 35737416622121)) (lf 129207314768067) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3162463) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 6107586627) (lf 62129856929839)) (node (node (lf 10671579287) (lf 92369177608216) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 9150593986187843240088) (lf 25233924152)) (node (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 1630403) (lf 53332690034775) (lf 9482770506747171700960))) (node (node (node (lf 86321931657363) (lf 3440955) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 5436465223) (lf 13208364209916567371846)) (node (node (lf 102814874558611) (lf 3457383) (lf 102814874558611) (lf 102814874558611)) (lf 94905178115550791936065562) (lf 186922681647124) (lf 110621361574202983892762670)) (node (node (lf 10625612834976808796184) (lf 98967321215016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11732417495893935505438) (lf 122610245066955) (lf 8255266907)) (node (node (lf 58827831894059) (lf 139650862661696) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 105784551419033653416149022) (lf 3547567))))) (node (node (node (node (node (lf 548899) (lf 3293449) (lf 548899) (lf 548899)) (node (lf 129204361732267) (lf 126457259802696) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026328744) (lf 6375989319) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3457387) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 14832803989) (lf 140203907735783)) (node (node (lf 123705863954585) (lf 116559507521576) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117051) (lf 999920078253801626) (lf 1711436586065559612))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 1417387) (lf 123159664394326) (lf 1417387) (lf 1417387)) (lf 1646665) (lf 1843297)) (node (node (lf 118207768879251) (lf 3457353) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674337476658) (lf 62127843434569) (lf 13282196226605859799080)) (node (node (lf 85837127663781805736280084) (lf 3473779) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 999917878962176198) (lf 1974385)) (node (node (lf 1368227) (lf 119858847760436) (lf 1368227) (lf 1368227)) (lf 11806208975238779568160) (lf 68725987057693) (lf 141304358887615))) (node (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 131956428636256) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 123710025179297)) (node (node (lf 10330428900450345598996) (lf 3408215) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279119913) (lf 1080978823360118984) (lf 7584178221)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 136904298930389) (lf 1007699)) (node (node (lf 56627600613411) (lf 1917034) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 139103322218701) (lf 141304358772929))) (node (node (node (lf 7748434236364146507923) (lf 3211569) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (lf 6241787981) (lf 7181492323)) (node (node (lf 1269787) (lf 3408225) (lf 1269787) (lf 1269787)) (lf 864792845361676440) (lf 14295916691) (lf 69826572574767)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 52233044189211) (lf 17181909176)) (node (node (lf 89464347826477860678582280) (lf 139650460008506) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14295834819) (lf 69825498701911) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 3440961) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 14027448519) (lf 130857387475110)) (node (node (lf 981886983818403986) (lf 3285391) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911211163) (lf 52232641470487) (lf 140203907735727)) (node (node (lf 123708011454621) (lf 126455112319016) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 53332555817045) (lf 140754468700348))) (node (node (node (lf 1679517) (lf 3277079) (lf 1679517) (lf 1679517)) (node (lf 1548461) (lf 136353804124246) (lf 1548461) (lf 1548461)) (lf 1477237857281687560) (lf 53332555735073)) (node (node (lf 117657945956498) (lf 3195211) (lf 117657945956498) (lf 117657945956498)) (lf 1387141674337476628) (lf 62128917192781) (lf 7181459531)) (node (node (lf 14832345243) (lf 3375481) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 999917328870719638) (lf 62129856913489)) (node (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (lf 141300197744829) (lf 123709890978005) (lf 140754602934462))) (node (node (node (lf 5570224147) (lf 3457315) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 123709890961617)) (node (node (lf 88520954929301) (lf 3539287) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023577) (lf 5839167571) (lf 8389533741)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 136903762026649) (lf 679987)) (node (node (lf 1324114368627269666) (lf 2080894) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 9445602264933327044768) (lf 9298167940976811344076) (lf 141304224686305))) (node (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (lf 11216124835161333678124) (lf 1679563) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120665752) (lf 14698569923) (lf 69826438324303)) (node (node (lf 35736342749209) (lf 123155503644696) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 104576584816600607743361050) (lf 8523849851)) (node (node (lf 97318121824393) (lf 119859653066816) (lf 97318121824393) (lf 97318121824393)) (lf 1745091) (lf 52232909938767) (lf 3219847)))) (node (node (node (node (lf 145138219417609) (lf 3211535) (lf 145138219417609) (lf 145138219417609)) (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 954862087519273109) (lf 3391811) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550840499) (lf 14966972619) (lf 62129454243881)) (node (node (lf 4093878299) (lf 3441009) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 1540278906820018198) (lf 140203773485263)) (node (node (lf 1008911880453079196) (lf 138549740404776) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1581121) (lf 51133398294605) (lf 69827243532351))) (node (node (node (lf 647215) (lf 3490073) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 14564270279) (lf 1585320401457250336)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (lf 12416622741) (lf 12396716473473078771788) (lf 131407411765419)) (node (node (lf 12684861589) (lf 3473785) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 119311441764505) (lf 132507191877809)) (node (node (lf 1417379) (lf 1523770) (lf 1417379) (lf 1417379)) (lf 106115691323553) (lf 121510733455565) (lf 141304359002353))) (node (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 139653412798566) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 141302345474209)) (node (node (lf 101715631349909) (lf 3490139) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 6107619411) (lf 1957999)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 136903761928345) (lf 2039929)) (node (node (lf 95668787273890) (lf 117660227125306) (lf 95668787273890) (lf 95668787273890)) (lf 5570617411) (lf 9298154428528259072156) (lf 141303956250817))) (node (node (node (lf 10182836931263069331474) (lf 3227961) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 106114751783081) (lf 1810637) (lf 61029808365639)) (node (node (lf 87421711769747) (lf 3359079) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665770) (lf 51132995624981) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 136349643374616) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956063) (lf 121510733439179) (lf 8523833451)) (node (node (lf 32438613270563) (lf 131954281152576) (lf 32438613270563) (lf 32438613270563)) (lf 1745101) (lf 69825364451359) (lf 3449251)))) (node (node (node (node (lf 11275534473) (lf 3326223) (lf 11275534473) (lf 11275534473)) (node (lf 368683) (lf 136353669906516) (lf 368683) (lf 368683)) (lf 127008023109831) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 3342663) (lf 47830836371475) (lf 47830836371475)) (lf 12550824083) (lf 16040845519) (lf 66528037642313)) (node (node (lf 6241394717) (lf 3539313) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 122610110881991) (lf 8855513644349823500462)) (node (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (lf 35738222010401) (lf 53332555767885) (lf 1720444884831944766))) (node (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 141302345490653)) (node (node (lf 31337759301641) (lf 3473749) (lf 31337759301641) (lf 31337759301641)) (lf 35737953542185) (lf 132505178579145) (lf 15772237994)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 95509714816837451367415836) (lf 136903762043081) (lf 1153054011731607728)) (node (node (lf 1482925) (lf 1753174) (lf 1482925) (lf 1482925)) (lf 106115557171361) (lf 139103053766813) (lf 141304358969569))) (node (node (node (lf 12013723795) (lf 3162411) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 139653681234026) (lf 62125695688745) (lf 62125695688745)) (lf 981897982156300482) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3211615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 6107586579) (lf 69826572574823)) (node (node (lf 12819095707) (lf 98966247473176) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 9150562459341049888920) (lf 206716307046456)) (node (node (lf 57727649128487) (lf 128655343566906) (lf 57727649128487) (lf 57727649128487)) (lf 1663171) (lf 53332690034767) (lf 9482770506747171700928))) (node (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 6376005711) (lf 13208364209916567371814)) (node (node (lf 120407060603027) (lf 3506535) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124557991190806554) (lf 186923151433748) (lf 132507192090855)) (node (node (lf 10625756950164884652056) (lf 1376296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11732696719620923932702) (lf 122610245066907) (lf 8255266875)) (node (node (lf 58827831861283) (lf 116561655005256) (lf 58827831861283) (lf 58827831861283)) (lf 56629748359235) (lf 105785658228184424664121374) (lf 3383707))))) (node (node (node (node (node (lf 141841429446674) (lf 3178765) (lf 141841429446674) (lf 141841429446674)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 3309887) (lf 99516339658901) (lf 99516339658901)) (lf 1080969475564880044) (lf 7449731143) (lf 15973802182)) (node (node (lf 120409073868947) (lf 3195245) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 990910679573217428) (lf 132507192058063)) (node (node (lf 123708011454623) (lf 117659019165736) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 990912328639266970) (lf 141304224522429))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 57729796874311) (lf 53332690051153)) (node (node (lf 118208171548823) (lf 3490121) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 62128917192783) (lf 1925227)) (node (node (lf 10805813403) (lf 3506547) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 999917878962176150) (lf 7584211049)) (node (node (lf 1400995) (lf 123157382692916) (lf 1400995) (lf 1400995)) (lf 11806208975238511067168) (lf 68725718556749) (lf 140203773386943))) (node (node (node (lf 5570207763) (lf 3244321) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 141302345490641)) (node (node (lf 10330428896601853558792) (lf 3424599) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119897) (lf 1080987069898670284) (lf 8389484621)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 123709622493337) (lf 1007667)) (node (node (lf 56628003282983) (lf 1966192) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545776) (lf 139103322218653) (lf 141304224751857))) (node (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (lf 663629) (lf 6913024067)) (node (node (lf 50031738724379) (lf 3440993) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120764072) (lf 14698602707) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 51133398278171) (lf 140754200232120)) (node (node (lf 10920940896786848227336) (lf 109964048269376) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1646787) (lf 53332690001951) (lf 3162371)))) (node (node (node (node (lf 13020446866) (lf 3293453) (lf 13020446866) (lf 13020446866)) (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 140202833862815)) (node (node (lf 810733705035423890) (lf 3473729) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187603) (lf 14966989007) (lf 130857387475110)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 52232641372183) (lf 140203773485287)) (node (node (lf 123708011454617) (lf 128654135607336) (lf 123708011454617) (lf 123708011454617)) (lf 864796144299262110) (lf 53332555817037) (lf 140754468700348))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 12101532530700077023240) (lf 1585320401457348688)) (node (node (lf 117658348617879) (lf 3244363) (lf 117658348617879) (lf 117658348617879)) (lf 12416622771) (lf 62128917192777) (lf 7181459499)) (node (node (lf 10805813397) (lf 3408249) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 123709622509781) (lf 7583965233)) (node (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (lf 106115691389105) (lf 123709890977997) (lf 1153061708313116862))) (node (node (node (lf 5570256915) (lf 3227943) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 141302345474265)) (node (node (lf 101715094462601) (lf 3359067) (lf 101715094462601) (lf 101715094462601)) (lf 66524279021593) (lf 6107603027) (lf 1639371844128178220)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 136904298930377) (lf 1666398938913718322)) (node (node (lf 127004935774371) (lf 105565599039546) (lf 127004935774371) (lf 127004935774371)) (lf 9445602263833815416992) (lf 8265136760400524181660) (lf 141304224686273))) (node (node (node (lf 46731190542357) (lf 3473717) (lf 46731190542357) (lf 46731190542357)) (lf 11216124835161333661736) (lf 14832738507) (lf 13060772241828601151522)) (node (node (lf 10404224882845128286226) (lf 3539297) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 14698569875) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 126454038577176) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 104576584825607806998102042) (lf 8389615723)) (node (node (lf 12416524425) (lf 123158187999296) (lf 12416524425) (lf 12416524425)) (lf 14295867593) (lf 69825364451415) (lf 3227907)))) (node (node (node (node (lf 145140366901257) (lf 3244303) (lf 145140366901257) (lf 145140366901257)) (node (lf 1053937981860438178) (lf 126458065109076) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 140202699612367)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 16040714443) (lf 66527500755017)) (node (node (lf 6241361947) (lf 3457393) (lf 6241361947) (lf 6241361947)) (lf 846779546229620890) (lf 1540282755446259734) (lf 140203773485231)) (node (node (lf 1008911880453079192) (lf 139649252048936) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738356260921) (lf 68725718605909) (lf 69826438225983))) (node (node (node (lf 148439304618014) (lf 3522841) (lf 148439304618014) (lf 148439304618014)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (lf 13490512009) (lf 1585320401323032608)) (node (node (lf 13745439023113) (lf 3375445) (lf 13745439023113) (lf 13745439023113)) (lf 12685058197) (lf 123709085573321) (lf 15973834954)) (node (node (lf 14832345237) (lf 3506553) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 123709622509769) (lf 140753663541456)) (node (node (lf 1482915) (lf 1572928) (lf 1482915) (lf 1482915)) (lf 141300197744817) (lf 139103053766869) (lf 141304359002337))) (node (node (node (lf 12013707411) (lf 3457321) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 123709622460577)) (node (node (lf 119309428007061) (lf 3195229) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184565) (lf 5839151171) (lf 62129856929895)) (node (node (lf 12819112095) (lf 3506559) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 9150593986187843240136) (lf 25233924200)) (node (node (lf 126455112851618) (lf 119859250413626) (lf 126455112851618) (lf 126455112851618)) (lf 6644359235) (lf 9298167940976408625308) (lf 141303956119745))) (node (node (node (lf 10182981046451145187346) (lf 3359035) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849705) (lf 1695823) (lf 61029808365607)) (node (node (lf 102815008792731) (lf 3408231) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 186923151433810) (lf 110621361578709332567638062)) (node (node (lf 53330676293661) (lf 138548666662936) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 121510733439131) (lf 8523833435)) (node (node (lf 58827831877675) (lf 136352327729216) (lf 58827831877675) (lf 58827831877675)) (lf 116561924391106) (lf 69825364418639) (lf 3482023)))) (node (node (node (node (lf 13423018121) (lf 3522835) (lf 13423018121) (lf 13423018121)) (node (lf 401453) (lf 138552693194836) (lf 401453) (lf 401453)) (lf 963883583378350274) (lf 8265145767599913156766)) (node (node (lf 1252017190694215698) (lf 3375433) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 837768498751226002) (lf 8781650092566125297862) (lf 66528037642281)) (node (node (lf 4093878293) (lf 3359091) (lf 4093878293) (lf 4093878293)) (lf 35738222026797) (lf 122610110881943) (lf 9372026984762365821102)) (node (node (lf 3422871587) (lf 109963242962996) (lf 3422871587) (lf 3422871587)) (lf 35738221944865) (lf 68725987057749) (lf 1720444884026638398))) (node (node (node (lf 13825851550) (lf 3277083) (lf 13825851550) (lf 13825851550)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 123710025212065)) (node (node (lf 18143619751945) (lf 3490133) (lf 18143619751945) (lf 18143619751945)) (lf 35737953542169) (lf 132506252353741) (lf 130857655943338)) (node (node (lf 2214846491) (lf 3375485) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 119311441666201) (lf 1153054011731607728)) (node (node (lf 98967590600866) (lf 1785946) (lf 98967590600866) (lf 98967590600866)) (lf 141300197728441) (lf 123709890928845) (lf 141304358969537))) (node (node (node (lf 14161207443) (lf 3195179) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (lf 1053955576194228418) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 14430150867) (lf 62129856897103)) (node (node (lf 14966579355) (lf 1245208) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 9150593986187843141784) (lf 206716307046456)) (node (node (lf 10920724719606218145800) (lf 131953878499386) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1728707) (lf 69825498701915) (lf 9482770506747171569856))) (node (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 7449747535) (lf 13208337187768711561254)) (node (node (lf 120409073885339) (lf 3539303) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 14564368595) (lf 140203907735787)) (node (node (lf 10625756967207516225564) (lf 102265856147496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11732696719070832476190) (lf 122610245001371) (lf 8255135803)) (node (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834058006599) (lf 123710025195735) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c2c44c5b8f6a1e2a62cc7b50f1122464ac83a50ff71fec4484c578dce19ea62ac5e50f31314e373867c98a31ecc3c44c4f8b6e1e22626c6d50e75312e0b9806d01891fae49e87ea989305dc551caa3006d11163598463088923d647a87fd8ffa24b43ab4c4780da0a9a5bcc07116f13116160828b063a0a92403c8070051310e2ec865e96c70cc41608b6298832d6c3ad4c3f899a30f603884f88fd30b1c3ad47e78fd21f9a61dc4030a2130de3ab8071186e24da61cc949186f2ca427c4c3586621e12619c071054d2db62738b6c8deb00dc37a881b11be243a618c1f703fa15ac2b480e701da22ae221843f15290d8e49d88aa86c30d8c0158360985f13842c14c2d8f9e2d863c58b61165530ae25f8740985301740554b2b86b22caa613c1d30d15309638481d30d11308e61185c50f11308e3c4878b0b8e2caa5f9c41d17e5308623a83f6983f1a1c345870903a9307660e8a030a7227fa60ec53d0a9e289260dc7090e7d306660c8991130600fc34987191319306660c86a10d3621ac5274c19941200fc34a87191409305e3c4878b06ae2ad260ac2c31827004c0654c11946214cc5104c0f89ce16242c0852d00b616f40844ab58b7a2ad2606c49709161cfa605c70b09721cfa604c2dd031e0382603c5510cc130161aa82b89807104c343486b8e3200fa429c85310d52d3629a8b4c98031c1439b4bff8c0e196256fc70915bd2ff6160875a97f71d045fcc2490e6d1fce3f988e50c612fde497875697eb254c5c88756914b24644524bf38e0e1a1a5f8c5db0c612fbe58e892e97db1d643fc893697d708b40184be985b61d9a5f3c2db0ec92f96589893e97c70c6c3c54be18dfe2b6a429c94310a52f7e1988b0a97bb17945d88bdb95f214425ecc933118d2f5e4a788c297ab1fd43174bd384ce079a5e8c03706f6221640c890d11092f3e1ad878a979b19943488bcb880619ea5cec5b10f1d2cfe2db879091c311f45ce42d385a62cfa46dc93b11b5207647087f1806e1fc440e4bc9864e0bda5e3c4af0c692f1647a894f113d2f0e26a85db0ad52e562738b9497472e8c27e4bc19172250c4724bbf87b610825dec6f10f312eee1a587909773041c18c485b8ff6216a42ac93310a92ede5438784976b17a43cf4a87950e21b25d9ca8711752ec62f2879c975f186c5d6c7190f512eae20a868697531e645d3cb1311c520be5cc882e966b1eac59a87ac974b094401f4ba3917618dc3fac7f511cd2af655e894c97432e644454b9f8bd218d45cec47f0f312e6e16b87669733250c4354b978d2e1d725cac5ff0a4d2e4e2608740906b23b441a4b1794fe1b7458b46838dce1a0a5c8c7f5126120e649d8838971f24c4499888c971b05941c84b8b8f3a12243cd4b89806e03c440a883b927a20ea5c3c45b0b0d2e1628884870f312e0e371879897030a041e64b7f86960c4a42bc85707461fdc4474b7d8f9a1e225bdc3f500612de626684fa96ef0c843c24b758fee215a5b9c5c116e31edc3c44b6f8e9e21a44a7891e96db18445b5c4590b112da61a2878a96cf0b7c3b24b658e0a1eaa5b1cb5d0eb52d862e4878896bf1d745aec78516b724bc4a0c94312812d6629c8b578fae1d8a5aac5330ed12d4e29c8b518f7a1d8a5a7c2d70ec92d3626f8528969714f43b14b49870a2a3a5a3c5df0f392d1626f852f0c12149a5a1c6150a592d061a5878a967f0a041e74b3989c22ce259ecb3105492cee3e5878a967316b42c148738ff621ca59bc53915e12cd630e8b338e1a00fa597cb2f11712cc64358b2f8fe62cb6497875a96570d5c0184b298ff222fa593c7cb0ecd2c961548b23917e2c864768870963f228458ec94311712c6e589889e96330b643b44b178f362c564968b13929e2532588c3e7001d2c3e33d8aed12592c36309852c961716443c24b09880219ea583c8a5123224d2582c94d0ffa2c0e496875a909f24ac4274b0185ea21de3fe887695ff1ee43c4485990b2229e3fc88a695fb17043c44afb880e1444244867a95f3231c499895295ef0b5c3ea876495eb1054345489b9256226a579c6650e9d17b626a85ed080e1442567cacf10d52bc63e9876295df0a2c19382a495db253c47a4aeb88ea00c2574c35306a200c2573c4df0a66149a572c49b15b92b8e38d849b007d2b8610986be95bf1c1c01f4add84aa00fa56dc7bb0f512b6655c820d06312b5e101831495ab0e34569c38b007d2b4638587b50f512b3e4a1892e91f7246447d4acd80ba1d4a565c38d0c3a1ec20ccc19902cd2b260838582958f25b42aa8a02958b2af44614ac38c322b0630b803e957f01ac27c4abd8ffa22da55dc7fd1186144255cc4ef156f13b40074ab58b7600c2559c34f069a00c2558c317155f0a6c556c29d001d2aae29f85289553114c0184aa78e2e2a9638a803e95472054550c0290fdb1fb44044a9f84a600fa54ec6d70cf92a6e3f4806b0fcf1f9c0034a9988b61af254bc06b00e62a5600380290fce24ec4034a93869a1e42548c4590c2e1602547c295067e0c4a546c4150a492a2e00380370fd624f440a4a89902a00da543c7f512892a161ee86b6950713a4275800e9503073c3454a7f8d221d6253ec9c7138629ee348875694f326a434889ac94ef29cc5354a75858226da539c1bb14e326dc537c2cb12f929b650b8691143529ae4db82c11331) (q (ReplayFast.packedGroup 6 0x24ac40840079256001a43ac92b10e920ae495882a904b24ac41248039256200a337c93d0cdd235649e890691a324f446b48ad927a22b242fc93d10bd208e49e8822910324ec440485d9276217240fc933103d233e4a18d3287b3250c1ec48cb9286234243cc94310f1206e4a7881a9127253c46740519126014243ec89310f920de4498836824b23b4092489591da2352426c8ed1195068e48c81a28e9f24a43a74841924e1d3a40fc9230e9d206e48f874e903324943a7466f91e219ba408c8f30cdd0f6644a83d8834721340d1412590820492028c81f00a100de40d8036901b206401b4029902200a2405c80b00511fbe4068028800f1fbc0034c318efa30c262ec4ef18b932b62778cac9ba71f3c60b4c4b857e312a5e6c6d717991a0e33286829aff0b8c6bf4d7385c635ca5bfc29516fd37463b6879a96d31f2c5b44d0f88da343a6e7c179057e0e926e6c1390bae372e01783689b93006c0704dc7883a1a3a579c65f0cb2063c2ae4921928624845794dc588b21ada6e1c49d091e1cfa6e0c73909221d026dfc6d50e7136f61ed868a9b77340c5d38634920b24644824d5b9ab6286a6dcc01b01c536de0e083f90d1536d65828d0290db24cc43649039286240a6d9c76d1b421bb440ac037102a202649e88090d921b1c0144db188da1ada6d7c15f062536b626a8a109b5712fc32f4da980d203126d3c20b0621204e40980369aaf100c6ab4da58c121eb2646c4031919368e25086349b4316946cfc3390f0936762f5879c9b3701b419c82a69b3304841534d97807e364e5578d929b2b069c1884d9382020c4a407c02911be203a6c8c5ef1b1f13542884d8d8ea20c4a080c101001d362e2c88a129b13195c3a04d8782b20f326c2c9411189360e3608a1e910b221401b47eb8fd6001a3f6c26900521fb44324d8180ce0a9a6bfc5550ed5231e49988c70a2535f602a8129012535ee00d80d89af3162c3c84d77835a06ac1884d758daa0fe43434d73803615540704d718aaa1da26b7c6d50f6135b625e87409ad71b9c3cc4c958bbe32526b4c2130621359e20685289acb10342924d638c261ec26b0c4e70ea5064e0a981270325357e0d98b109aaf355c33d4d5d85021ce26adc6c11431356626a8a129aaf1d2428a4d558fb2354e260873e9aa30fc40184d4f806e204c3ff4d4d84961ae26a5c0371026218a44bc93b112d35263cd8d4786e226da6a2c16102ca2b9a6a1c69708061d5c638851699df251447385a519de1e126a0c5f90f3934fe20f848d09361cea69bc747167934d62e585c90061171e2e285c7006134a62f1863508f6144268cc02d005e0d7a5a9c9dd064227ca59acd290f762cd45a982470e1a1eec3d486091a522d2c68c873c9a6724843a74b539a5234cc3dd8b4b007e18741c4816116a6346469a84e9084214ac2a087bb1a6e34f60d98a829a771d9469cc2d9133134de3b282e518b61d041ad82829a6b1eec30e81611a5234cc5a58bbf0a5934ce69487bb0e0a33843b187ab0c3a34c628e8d2f974a1a32696cd131a571c341c587aa9a53186c5684d278c3a00fa692c389007d348e1c78d21848e1ce268fc2470e79347614589b49a37137c29985069a33130c68bc4730f1134561c3803e9a2700fc56a861d0f5934462c1858507c6117a409c93b1025343e1ee845e91731d3c45c85109a1b1ec43d483850fc9230e01b809f1032243441647fd8ffa230a685c28b0549342605a8c5e9a0f1ecc3d44d058f761d8a681c76d18a91fe603887f91291340610986bc99ff1bf439d4cfd976613da45dc933117533ee22d86b699f31c3c3d44cf78a1e10ba418c933106133d63df876699e70b943b44cf18e9a13e2451c933114532be2988cae99df046c3184c5d8016016c62e4ced8eea1e6a675c061021133a6005841b015614b2673c36b074d33962578ce382f218da670c7b50e0a1ea264ac7771929337e2018cdd8a2219ec47d88c899b72c543cc4cd98016335e0068cd5853e1d4a669cc7b0f3133465bb8b5b0eb1333e14a8752999b135461d49179232245a665c4af0855332634e8cc78eae33165f784f69987100c63e8ca50a21330614c87529643137c29248bf917e2c841534cbf86e21e6a65ec92f0eb932ee36e840319732f6c3cc44f1801200342784817902e00da65bc4030a292c3e5878756996b2d6c3ab4cb18d3a32c463e4cb3974e18c2658c7f50ebd23ae47688ea995f137c5464cad8016041c62e4cab88ba1ada654c75108b616241878a9897ab12bc5ea88c6994f1dcc193878496ef1dcc5bb4ca597ae238a651c6d50e7925364a6894f1225328639086b6993f0a541894c9d8116038a64dcbe50f0932665f28798992f1b743488c9597ea1e62649c6310f0a32464a088e4991f1b5c646c6650cf51fde48b87f711d218ba645c36b0f550e661cc8630991315045f44c878daa1e62632c77518c9321634e8c7d0fea1d5a641c4150a7a10ea640c53d0ed131fe03882a898fb12bc3174c7b92a623e649988f898f3255c59484f6965f01c4498cb2f09f122e6462894312411fce3f988b88feb1fd449847f98ff222fc62f4c7784ce079263ac1790c6131ce1678c6e98e32f5c4964c6f8d461d725f6cbed119531b62c5865e98d7133427b4c69895e319e2ed862e98cb1b643cc4c6386361e42630c2d90ec9317e26684f898bb) (ReplayFast.packedGroup 6 0x1d6c4978b991cfa2a8454485e91e2107360e681e09e3b0a2c73e82a70fde011441f80f09b032e646c085069e23254c47388451e222a2278dcb311d4d3c664a988e7107e20e440688430bd23c46470817b0c693bf64e68e6505de250c77e8f1113813c5e1458945127e21b440f887705ee0bd40d086b10402008c0788f1580d60aaa786c28b064e3c4c5c5895312a221b44a088791d7e39f465382f70b4e3c3441c88069e270a2c193880d102620fc7898ca70b4e16a44038b019cfa087458088689e270a2c4a2893f10da21dc78682f69e23167c653893f16261e742f485eb0f360c9c145887705ea08ec17b894510da22ec2b18abf101a20fc787cf0101e13c361458ebf054e01ac0784f0180e60aaa55fc4d3157d3bf67328f011dfa270240cc8fb10312e162fb8b849e17121c2884f098d9a201a5edc5f717b62ef277ec97d1a8e3bf4161859f194e257c4a288bb18d63c1e74e89bc9e0325f47808a471e0b0b143ad82c5064e3c0e4978b991a153c0677e8eff858a272223fc6310f3218bc0b4847f07920f34409822b10860d9c087817a9dfb167c77dcca71df3251477bc86d15dd3b562f48ed49db73b6c5444ef59bea18ba779c9ad0dba26a276dcedb0fd53bc62f28ec69ddf291436c8a429ccb39944e54eed89a2134c3f54eeb80920282774c1ab0429387e1bc8e1e9ccb3994773c78b0f1208b455a4ecb863a3b2a772c4cd14613b5e45f8c5e973f14fc20a852889533b5c0bd8b9e83bf0a2c3ad892f17320aa4038806b1cfa3afc49b88eb125a2c4c49a8b7510f21e6c3ce85eb0bd23b9476f881315121ffc4218863100e20ec754817b01e218dc17e84a9095a067400b826d03bd3b9611a823b047e077c17e81e101e21a8c41e8803002d3b8e07285829dc308d411f81e09dbf1d6c4978b1d102e2a247548edb000e3b76269806b12613b6e26884f69db321cc49c875b13913b5e421884510263aa476ac8e10c5d3b4e5898dda9da31b744f84ecf93e61b644fa4ecd8aaa1d8a765c0711b9e2e841534ec9801e082435c4ec7899a144a762c31d1d8705c41d24ec1899a207a75fc28b064a01cc1534ebd854e044c17b4ebb8026079275cc4630d653ade00984309d6324bc49c8b9910f21fec7584eb582f618ca758c28b06e20c747584e5192b21fec4a8887912a621b41458371063a3942759c23b17113ac615382f70746373c1d280450222096c03b8825102d393e0228e4e9d5f12546874ead9d1e0bda755c6fd0d0d3a3e43e89589ccb3a3c7324ea98b4216745504ea7858a39f61458e7c9d4b163c5504ea38b1a133c14582c300e230f445b88c1112621cc2b582f1054d3a861618b2580e22c9461e4e9f89a2134c3f34e9d8a82389a74dc2e112bd137626e80069d3319ac74bc4db119d3a560bd86369d27071c0e28a8a9d230c741534cdb99b61d62747ce6d13953a362c78e889d171d5c4e44e89895218ba743c8a508553a1623884c29d07264c7298a5e9d03099c1d14e7f87ea2caa73ec323054939ee13388f09cf314cc3b14e77937e39d62ef89c09cdb39b4739cd350f1139c631789b9095e271a737ca57095e281a736c22d0f15399673289ca9cd7133463c4e69917613da55dcabb125930c6475862e91a721ec4698c3105e91ab635685689ccf1b745d48c7c9ccb1e243c584750272173a731c6871cc31a2c1298e5f834a075272eccbb1405396e038858d09f139663fd89589caf32ec5064e558cca337a729c267057a0e8a728c2a705ee373c1d28111008a04fc727c0f100ee209441e4e4d8cca1b9c4678e4b92a21e62724c9531c8f21b46854e458936107a721c3f313cd39065448e3f8d8a2a8271ec4d5137d38ee24684c29c7309743994e3786f20ddc5514e35858a1d6a719c0ed152938c615d82a69c5f1fac414809e9c5b15347134e2b998a1d6a714c28b119d389e17087669c4b38340774e23800e20f2710c141009204440774e1f86ee230a70ec8cf12a1386e0bd8e198fde212270bc5db13a938564d285db1345384e50a8a130bb62842708c84302f5383e267858d0c5e18c4470880d109205ec08881190ad613e445d88d29c1b20ec5444e0b89aa144a5cfc631173e16745514e099c120b2c160897a9c132604162899c9c0f254c5c8875b1c0b25f416289989c071de43bb89d69c031de46ed4dff9bfe380451985ef144938062ef85e5144537fe5258a310bb628fa6fec2050d7537ee5238591147537e630d8d269bef123c24c843a92eb291c52f89750c6218bc0ba816f1beb12b42538aa29be710e439d4df1811a0d4c15c4def92fa0b3c4af4ded859e004c0f34deb9496164451f4de983a61a3a6f3c2130d71379624a86b69bc71dcc3b789dc9bc31b044b94ddf82c602ba6eec7710ede28da629c66518a5376e4da8dd99a8e1e726ebc9c71bab31944e24d33895e004c2174ce9893a1c84655c0390c45253e14b875292871dcc3b689e4927b138c3a9493b82c602c2499c97d0592257a495c00d035e117435f4929853213943a949278ee21dcc4eb4925850a248e11186b891db069c476491f8d3e1d6248cc5710d6d243640389078282204a479c5490ed123c60bc82c9075123b611281be91bf2a141fa8caa91af1f44611488989d233a2014c889005100de46f80369097237c425480591be2012406c90d10191fbe48687ee9023))) (q (ReplayFast.packedGroup 6 0x27224bac9b70f9e271a0e6c975039939a64e387cf1a8d36661458d9892eb177c4df89cb09c217642db858112fa0b1471a85e90bd613cc3bc8eb1136e11b4254cb2b0f2107360e689c083bf0a2c15382f705ea01ac0a58eb2839b1de402781cd03be1e741bc837706e225d44c48993130a133c2c684a9058e2cba4bac7790f3a0dc41bb83790f3225d41618e69143e287450989e90fd21f3c78d892f126e286c5cc88eb0dc6311c79d8aa11bea163c3174e698ef21e747518f47147525d63bc879d06e21e644ba8a1f143a284c4f482c50f9e286c34f86e30eb23cec4978937173223ac7538e0f0b263a92707c7790f3a0ddc1bc87990dc62034424837105163bd477e8325054d25d63bc879d12ea16342d0859d14760b1471a8b911e3d25d63bc879d06e20ddc1bc8f43147612a62678e0f03eb39a447341df8bbe17ac2f48989147a284c51d8f471e3638d47a081df126e0ddc1b88f3b11d620344f68ea910921f3c0bd8a391bea18da0e6c04f03ea25d44be87790f3a0dc41bb83790f3212a416181cd143e28744f487e91e361f3c4978a1b17321b8c62382639d422a220e6c2c30ef21e741b8837706f21e642b1828b0b423d1c53289f70f9e297c63286e30dba2964544881710763aa4427832304c639f4437886916ea21dc7a282fb01e21c9c00081cc9e8b1b547a244a98ef21e741b8837706f21e6414584a9143e28744f482c50f9e286c34f86e30eb22034497893710922e644758ea71dea36661928d989deb05ec6fa8634895316844e487790f3a0dc41bb83791e3612a24bac97512f93a862348aa092eb25d44dd4e959512217c10049758ac627242f48f1b1d523cec0ef41f58ac6013c4ba89c912fa26ec0fa8f4292eb25f44ba89bb1e8e27224bac9bb0ac627247a0897503bf38d44978b99188a077a4bac2c51c6a24dc4758b910bd217ac3bc837706e2351c4e587cf10263c7c4e38843095a3a520fac7790f3a0dc41bb8379058607d450f8a1d13d21fa478d87cf125e24dc50d8b9911d6311c77a41f585861de43ce837106ee0de43cc828b1e8e29944fb87cf14be1b8c79d883b12ea0c8c73e8ea110d2134c776887703ea0bec01180f092eb0b0c03880b312ea239c43682a8988f0a2c1928c469e970a2c7654f499e8a0bd27a3c07105860a2c3f4892f17320aa27a2c1f30d713d0e3bc879d06e20ddc1bc8f1b1e8212a671a893711d612a20efc2c50ef2077a7a0c2c50eb62b3c75f4f1b858a3c6a79fcdf51d293cf6194821d05e938e63728e389e770de41bb8a889e730dc4732404f809e266279bc79d06ee0de43c2862f1daa0ca42338aa29e6b0bd417c829301e13cae23584c29ccb0c840bc83a488ff1fbc424814102f5013e4e6897d009e399423f8f2b13813cbe4a08ca69e570bbc4a18147137d11fe4e08f2f05860af416282bb009e0bbc73289431e6a3cac4df8591194e2524475893f16260ddc1bc836b0f020bbc23f8d469e6b0ddc1bc836b05de250c3c08d8b194e251449f8949162623ac4df85df1e6611fc4f44f3391763cc626784f69b17167c6c54f2f9382013c7328aef10e6252c794cca70b2226fa77eced50c62384640981191c21051e2c885df194e2f943ce4049828e0124078404f809e27326cdc14d02860322027c04f13812c061458327194e11a458088d9022e048417b82a710f721b443d482f8516329c2348efd11b204740908d9b105e032a46cc5ab0fde236277ece7d043e214c0f3404f9dfa39940278f2912f93cb6743886e9e530a2c19382ef128626ec79482bb058a0b0c795879d12a625444368bd910f20bdc17a894105160c9c1778943194e36842d1821d13921d9c792cf250ced3cae2f289c90cee1d9a794cebd1e513c9e75e8f269e073c0c75ec28b064e3af2794c56305160c9c7948945127e21b443b8b13054e0bdc3ce80450bd603c441e88251e3201da794c5631e4f0c9c7818e490f393c963f788271e4201dc1554ebd9b42251449f886d10ee3af2791cda1150e366a78cc5e90bd60a2c1938f03128a24fc436887716260a9c17b82f50f3601a47594f038bd217ac1458327194e168c5808aa1101e2a244848f030f36254c4a8886d10f23c7417b4f038dde1b943674b0185162c02027c04f12f93bae4a488eb0c613a262d18e889c5b20a44228a8902f63baa026c5170a22013404f4da9864e3c0c3ad404f9dfa0bbc7328943009e36a44dd82c31a8e38b44af4f11808613642894eff954219cc5444eeb8c6a34a423d84d9013e145a76cc27f0e8136a673282ef12863bf477f804e91c3128c31a404f9db23bdc02746778a6615344b446738bd23b5447085a31c3618d2337c6af0401013e43d894512a62bbc437886910e22dd441a866f194e168c1938da10ac619cc3cc86d506ee0de42b18db3009e11dc37189bb138a271c3b186b70e6e152422984c2809f0ddc1bc880d151220fc027467386ee0de414585e90bca18a44068a89107e20b4550821d05f603c47758da88cdf158c577886f16ea21a44a28ca70b46162c6d0895310f60dc41bb83791e323c8c7888799009f329c2d183271b420ddc1bc828b154236cc10e821f05f603c402780010006206c33786730cee0782791c37706f20a2c19385d90bd22a244dd8aa1043a0bec0728c2e9db33b645774f1f86e20ddc1bc8f1e9e43136402485129e3f) (q (ReplayFast.packedGroup 6 0xaf47b98ba10c653dce1b88f729f2b1f243b14f938bde391c4f64f918fae389a7c5c4e10b5a141a40ec81d0bf533de7c58cf69f1f133403888bb09f53e361f08493083d33de4e389b7057a33da7c5ce351cd2308e4e587d718453e263cc8c650dba293271ace3512f912c645984b09f0f182c303803e9f0b305c4df4f838ef20ddc7c0c6e50f353dfe45388709efb04bc3314f7b9626375a7bcc5c11eeb137c2834e359eea3a0c71a435786ae171a7bbc5b10f11078e0f381e3046209b27bac9cb11ae39a2780c4b1005222d2192c28b064a3c027abc92f1cfb2e646224cf78ef20dc47b98e590f3912ae62380131cfa1de42fc85f71eea1e6c372880d151221247ab817f095633dc0644f759c6e12ac75b4e83858a0af44fb4e359c6a351c3bc8e830daa1b647ba89390ff63dcc4db4e838f36254c4ac8b910ff6247c7414f75923e3c9c52c4f73863a3a0271aca5f1c6a24bc5cc8f72951b14dc5464e8393ee0c747414f7394be31144fa4f7188063dbe33d87490a213db60da80309ed30b2479c4f678d9a3d747b2c6cb100d3d762d2832b0f093d3e2578c7d1d1218d42d28f4e9eb7239c6778e89100d34265ec88bb1a123b1a79fc2c902f20e9a794c669038a19f2793c8ed0d7139a673489989e473bac6534f19880610aa78bc803101538b631781450c6d0fee1fd8e2c9e1f14d42834f038466079277ec4e10b6e141a734c04f139919de734817c8cdf0684337432390da0a9a027c04f138107363bc886910e62c4c4a58799194e1b8c0a3c5a70b523d92027c97d1eba0c9c0e687790516013c33b8323028e26ec2cf8ca7127e21dc58982f70f3a2e2c3cd814b1d793bd649f8b130f363af6145893f10ee0bd411d82f7128a21b401b880d10c220fc78b84d31e1d0c8e1918d468c670b0c61943238faa0c8c31986731376271c1458327194e251443682ab0d9a329c1bc80730bd20ddc4068849129223ac1b88f3e9ca32a1c153463385863bec3bc828b05863c8c2f485a30b3e3d9450d43239ca23af44a488eb0ef224fc589894510da0dc41bb83790c660c8c77e86738b3e26ea319cebd129223ac3bc893f16261e641458327128a21b477a86331e021de41b8837706f219cc759cea30c6118ce3bc879906e20ddc1bc8a1b0dc620344248eb31ede1ca43194ef58b4a168c2cf8e370dc6286a75ec37106ee0de43bc8ca71b42168c2cf8a1b0d9a38dc3f786e310921e644ab88eb1de939461618ef90ef20a2c1618f23194e168c2cf8a1b0d9a393e71b86e31ed21e6233bcf5d064e1de414584f30cee39442ef85eb1a8e3c0c78c8ebd1e4e251449f886d10ee0a9c72782f69e330af44db4f0989be13846ff4f038ef20a2c1618f230bbe3c62728c4f30ef2351c0a38e510f3938b626b85108cef07347ae804f0cee38b2724c6cb1ead19de72485e50cee3a6c3b44e498bbe1f543bc82c3138e392477c8f029c930b0c77d877905160b0c79185e91ecd38b67ae8e2d1c9225444a08f289c933c243bc87990dc61e741bb8379039a3d74716804f1c923a6c1ca83271eda25144a4886d11d63d6c3188f6f1d453d6e7b6894911d60ddc1bc859111e6203450088491eb53db63bc8ca71b423d9e2d18f658d9a38da784c04f039a1f544e34e498faa0c9c1618f091c921de43ce8f650f313c966538c910c5d3c261618a390b223bea716c1cd009e1f541ca8f5d1ece3c244a9895112ae21b45ec894110f223ac4e38779064e1b3465385a30b16368427084f3051638b417b8f251ed938b63bc83270d9a1384653858b0b4636841458e2d0cee3db62838f6b80ce0aaa716c37706f22a847164f098ef21e741bb83790f3213843ea8395138e1b8c7b586771e1225144a4886d11d60ddc1bc83271e763db42d286311edf0a2c08c82aa9edb3a8c318858b0b46141c033832315413c266538da11e113dae1ca87791d361f544e3879d0f321b8c36e8f6b17b21b541bb83790ed215344b7880d105a1a1c1fc804c9ed71de43cc86e30f3a0ddc1bc88e7128a36843948ea30c693d9e7ae82c31ece3da677b89529ecf07347ae804f0faa1de43cc879d138e3d963718f6710da3d927b3c2c315dd3d961bb83790ef20a2c1618f23128a329c784c8130b463c227a5c2bf1e953d764be81cd009e3d744e54f638a821da27b0c2e11ae13d7e26685109ebb1f2c3e389c7136e391e1b8831d057a099c1d18e47111937663bc8dd89eb712bc31a8f4102f53d6629e8a8c9eaf0b0c6238e7d15413d561b88e53863a394a7a9c5df1bb53d461b8879c9e9f05bc5514e519ca226da191c28b06460aaa6a4c7791a913d3668d8ea5185d3ad675a8580839b27247028da903993d1e47686bc9c0f16840398c5e839b073470389c89c3318c4317814102f612b470c4f4586e23d0e18e8dce9ca31de415e8e509e8312bc63e811d0c6907364e081cd13913c7e465856e839b07344e54f1b802610b20e6c1cd12f93ad60af85869d6737d475a4ea382f639a640688489c1f18d42328630839b1de40e6879d009e3a8c73482c50d3e1d644978937173223ac7538e0e9d6310f435b4ea3809e3a8c16287e9125e2e64623893711d63c6c3bc87990f3a1b8c1bb83791bea3cec750862e9d4b04a402a808e9c1f1de43cc86e30f3a0dc41bb83791c1d3a8e3bc8e690f39383e707880d1b32212477a41cd839a) (ReplayFast.packedGroup 6 0x167c7dd4ffb890a19ea7fcc88b128230d27fbc2110d7d3fd612a83909fe708441c583189eef1f247bb4ff186620e8a5c7c75b171e0e927f7c5f707fe14427f6c6d919d93fae3ce8b8b10393fa619880710b3e0a9c438886d1652251427c8745186922fe03888bf187d3f9e3ea876a9fcb07543444fe38dda204a7f0c04501dd31c663885149fbf1f3c3c54fdd8bbe1ddc3ce856b06d60394189487f8fde21fa7ecc4cf1fb10cee3f7887f06753f6e30787ac9ecf1dcc7b34fd980e23bda7ebc81b12593f5619f83109d8b0dbc7624fd38ef20de46ce4bb58dc62ed27e8c3a702360e8a7e7c7b70f5111962328c6a9f9b3f2c1d2811d0232317a7e5c123023e317a7e4c53f0a4d3f1e63183a29f8b0c0c10a41f98bee07e27e1c6030f593f063e8878c9f7f084435c4cbf8ef232fa7dec6fd17553eee3b68c349f73063c1e64fb782ca057c18a4b9b8fae2e6a7dac5410ecf0b8c3b34fb38806323a661c4cd19853ec65d38c7c9f5f05e43f98c3e9f5b00f41c74fab870a1efc3d64fa98cfe026c7494fa7903624fa7d2c7cb0f113e863328cdc9f3712542c34f9182ba0e3a700c5e51c013dd62978f749eff022c15c4bc5978a10ba7b9c405080e2a2a7b5c35b06ba00c25f5c78b0f1204e45f54e73869a39ca789c4cf1cb53c362668071117e13ea211c3db084536fe12c8dbe846f0c4c113831883ff08dc0ce81fe9e0f099c34f87329e0b1d2c1524ef982b206426cccaa11b313bde193859716470a9c59184f89d7b186c38c87b09d5b1efc74e4e958f8a3692724c15b015536662428151151132e6034828f054d308e283813916f52a763328a9c983b17cc5de426d93923c141364bff89ae1faa58dc27f1603170c2df803095fb12ec5ff4acf8a5212645df4a878d321d62463c5c70f1120c62f9879884db051c734826d1062272a42fc4bf0cc520c61778b7d0b8a04e4595822d06bd2046267856a811f014c04745658f9a2bf2286c4bf006112ae13f873c84db12ac4e541e184da0782255c7cd0f15051e0a3897c88fb01c43f48325959e0a9a0fcc6e307fe32e20e6c69d0ead0686266851318e21d6a0a3cc231cd2189440881cd138e051c0d085530a8a14e42a7828b064e1de419282c312ce25a44b2847d0bf217bc0fc432585160c9c3bc832508fa12ac4a2893f10da21dc589863305ee1e6c4b4814b0bde3af2255c3270516329c28685970b4e16a4434863312d217e47564325864a159425541a19e3a06822b2c3270ef20a2c4a08879194e1b342b282f70d9620be08b88d883433be40d0850d10d22bba286cca70b2e3c4a255c88b1ee506863128ef90ef215945804147938e0734193828b0c4a06842a985450a72153c25582c312ce11f40a3894510da1b3415586cb1e1912ae145832706e20c9423e8a8715dd11f62fb848508fa30744b486a1002618cc7bf842e864b259c50889fd0bde1a84009882f128a24fc418886d11462c4c25541a1839a271c0d088c710be251436686cb10da0b0c28685f7064914362868d46918f3be442fc5d9194e051c2c585970bee351c3eb8e470fae19740c389bf137a2e542738c290ea506860e681a105861e5c193828b12be26ec4638945127e21b4589885f0bde26fc7b58f8a918f1764653858b1a8e1f5c72341a1839a1e5c4e38327051626ec0d08945127e21b458982a700ce3e2c4df85f30bde3cec724885f9a9214364af87d71e0d06864dd83770bb20c9c3bc828b0c4a329c366858b0d961b04463810f1b32048408e811710d221c443b883505f62c6c2fb8f3b10be08040cd81a11036132c2868507018a257c727c07f1c3f0fb40074b1b937a346c5738053011e3e446a348c791b217cc71b41cd864e1de41458e4f0aa6151429c854f1dee07343ce895312a221b45ec894110f2329c36682f70d96045c3f7883f15de0b0c4b389690b2e3e6a0e6c1cd0586259c4b48e1f12c907361458327039a251449f886d162626ec31988c712d1073619386c10d961b346538e95039a2c6a466c83711992c6e3bc896713fa38dc35080130dc612943cc8b1b08613bde193828b12e6286c515863300e213344388b2909f5393e3bc8e4f0f3a254c78e8ef69f3b0aac27a881e9c9f271c7278f1d85761da2727cef90ef20c9c36086cb194e1b3474a8e4e839b07345774e9586ee0de43bc828b1b32045c437886916ea21dc58982fb0f321b8c39587271d2a06740f04ef584560a12408cf9d184507e677a84cd064e1de41458ca70d9a16a42d386c10fde202c550883f15123e0c4a9895117b2207c43c82f505ee07e407880490006145420188109e1b01cc71b4a87950e051a2b2c5f50be60c9c3bc828b194e1b342b285990b360bdc550887d151225647c14ead864e1de41458f0d1e3a3ab47c14f13864e1de4145887716260bdc7c18b8b02963c4a7cecf9d1f422722192c3251c6d3e8e3608a589f430c9c14582c5123e3e7e4978b9905493e767828a5e9f3701247634e1f899a231c4a9895117b2250428883ff028d231e0e684cd0ef21e643718f9b028e01ac4a28e1f118d051e0a38ca69f370c9c14582aa9f3316642cd8e369f2f20e40244c23984625f27c9c25f0745391e0c7865c9c6b0afc6194cf7899a2612611ce351cd233dc6118f9314c2391c4fc4f9385161f244e38f950aa6151429c8f771f2627ac5088969063a)))) (q (q (ReplayFast.packedGroup 6 0x255447e884d0dba179485d8c3aa337179465d519985be3f9a8cbc49307c211728cac00d08ae085a8c9c453006216cc07c8582a3230a6c007518f8e361ec28abc15b22ad0336066918d825e06428c5c16502ba160a8c4c20b0d71461e2088524a30b1b9c4d55183803642e28c0c321201945fe0c78660a2fb1b044d54fe18ada15a40a58fe0a2f71c2c3d45179871234528bbc0a9001d45d60b08064a2e71cdc795c48b1e5545c6051800ea2df39a44cd516d84460a0a684cd090c6145ae29e90fca2d314e42925167845a0c428b2cbe51ea1458e58988930f3a1e642b4824109061bd28b0c46f08bd457e15e897ca2bb05841c7515b8b1216040968108a2b300ac2eb515780b604228a2c7ad228a1ea26c5cd8b142a165c51947f382f21fcc61e503180e20afc8185155832a065c097801b01bd454e09a8368a2a3093435c514f8c36453638a87a8a2971c5c3d5514984aa1c728a3c24703e145160b08ae4a287006c0f851419fd225a277bc74909ed09b6150826c9c03133c77b45d1872a380223ec2c708f9051e3c98146809f0a8402745cd8b9a00b42e84eff8eda3bfa136c1db04d93bde1458ef6828f0a840a34f3d8ee63cf2027c793009d39363ba8e4c9cab1b5c72a48f58d2e23d27ecc28b1fb13d463bc8f509fd30afc7f4513f857a400a7aec7731eb93a663bd8e989bcb12746f24ded8d4637b262bc66518ad44f63498fb2a2771c248494c1d8eee307289cc70f0d1d3de62978f788cdf08743374ee984963ba287ec49321f93f160d78fc4a0b7069c82d4e4980b6392289bca4d0d82293a89acc03007d44ce38c8ae322632e94345512f868a1e3a896c7430f3144ae20f912983aa1a2a6decdbd07ed449e63182a4a24b2e440e6512385361d4a890c1711891447e26f8752a23b177c2c8862ea2372c746355119854a0ab4147807680d301a415450f99f0243e288bcbe70ab144561f1845ca227179463251118bd22e0a887c5e9177944360d681d490ff1f54713433d90fe0cf26a7cd4f00292c362738b0ca21700240494233874a0ea4119826a92230e143d546fb92221bea884c3450f21441e74e80aaa20b326c3cd5103843e08841d4510188d2119c31b48e18bd22382816c2bf205943fe2cf8c34a1fb0f8421050fb89d61d4a87cc6e50e6543de08e83a4a1eb151c64e50f3960a1e62878c4d50bde30ea877c59b0b322a82876c79d21d7053428947278eda22dc58e8b13125e1e643938756a1d3133466350e7866a43962d48784a1c7169c27b506f84be41ba870c09701b5437e7588568a1bb01c415650db813617e42894f0b89123c2a5c2cbd716262e12564c4ef159143663508bd380260b245e950d79766402a86ac45b0b01434e1ef87529cab1a4c72a50d1908605f2808d0110c69433e10f83a2a19b1edc3c64bcd8e563f1a47ac8f51799432e083831681af035c04a46a9925e24b44658b130ad21aa43cc50c991f625546814cdf899a337a863c76103e1431618d82aca18705e465950c1820e161a6bbcd7703a92b3602f8acca17f162c49841c384ba070c0f250bd97ae2c4c7f786e321771d143cc50b981c2038c02980b0a16f12cc31a50b58116141a859c74b055142c6211843aa15f00dc856c851039542ae14a89b721530c844da50a786960a5418850a592b21fec1d150a3868e0d2401849118fe22442850c38b0e2e1ec284fc2110622095435c509d82ca00fa7c0c2331f013ea63c286cb0656201a26bcaed17ae3dbc28885170de21d2426b84d91f513dbe5768bd71edd0b6616c82db0039137616b8e9b187e266226dc4db09b9426e14a8f7ea1331e242e39097869a1e2a712c56f0ad2052408b8e24a12b13042a18658a127074434450919d1218bc31884a302362a8a847c9c50d82271a846c7b9175e421c845c03f0c3a42261c487aca10f1ee4842c71b21070e1c3d550818f9e0a043a046298c522e3a83fc2970532003a83ec79b1716406c11a8a88a0f713043ec8662a0f325041608c35066234da485c02912161b3a7cdc4e11f3630ba83bc07320e62f0462f5075895a1674829507382ee16843185071933e26b44d186930806337436b89aaa0df0994551506d8f220c6c1d4506b827204b418a50698eee17bc3cc50678f962d82832c46d08b93f161138fc4a0c724bc5fe50618256042282fc665103d417662d8c5906b70d6c69a45cf826e14142e7505b844a085282cc12d0215415e1aa8fdea0ab17e41ba879ea0a7179431750519ed61e2a28ac515090a144a770c1c71dc219f2827c09b0a260514062504d8442202a5f7cbef09f5412e3898fbea0931c3c3d550478f6a1eaa822c15b0215410e2f78c64a083153c3b1503f8806221626a85db0a210dfe442837ea07b17dc5de503b830e0f3281cc2531a9940d626a9034a06f1b9c67650358bde144a819c4bb0e6d40c60bc80c4a05b167c816502f865a097c6fa502d9fd21d3461e502b86ea2a8a814c7770bde1e72813c7b50f59409626a85db0a25408e2cf8c6aa0431f2c3b2501f8b02127435b501d8e2a185c3d8501b828605143ce50199282222a80bc76f0f09404e11e9012a02b067c152501384620e8a808c72f0751403e3b78920a01b165c3b88784a017133c2cb84f8a013099c803c4af0e6540161c58310a0070cb4152405180d60142800c59f194d3ffe37f87e49ffb) (q (ReplayFast.packedGroup 6 0x27d2979c9eb13ce27c489e89f4a5e30a2c18e82f6a5df39a44f252ed94ba4bae3608a62a5d30c7423e52e793e640dc4f852e587ba003a8c2d18513514b8e95b850680a7014c00752e1810a003a7b4cf691ea14b7e1ed841ea5bb296c3738a52a52b2c4c5eb879d0e8a1dd4503929514994b6e185875294eb29d44e452d98c2e2ae42c052d7a5ae1de43ba89dca5af27943be8a5ca5ab455c0958790a56f015495b52d39bc6278c3be8a5a9f473e8c53252d180b6392495b80e286cb00b40178364a59f147420f52cd941a296c5298a2f11ea29827b4ce591ed14b2e1c6803ea51f47ec3ac527fa4fe4a3a964c9430ef2278a963c79d0f364a1436e9286a58b27844e9847d12c14b0e12a9150a51f4a3c53452c18fb21cf295fc7fb21dd4af64be90ef12bd4aee0b2815d0b094ae601d803d07254ade0948108a56b26a44d189a7136626b44cf90bb255d4ace73489e2a5630a2c5e452af9352268c4d5913d133d4ab650c8d8314354aae5f78756a553037c070812f01254a9e332867ca54b29044ed89f113523d0c4b752a393be27d44d68a451e9625ca950c9bb099a26f294fca1b099a28aa94eca190cca285a94dc6c114854a662738524a5074a0c518529793aa13344e95295987628a2949c40318ad4a467028758a51f1db43ba8a5a9eff0b547bf528d8f821962945c59f09ed30de1cb8c36a51329a451785e514914a1e52085e5144d4a165318a2b0bca291272ace5514614a0672c90ee9f4328ac5318a4f14ae4a043738fa0a507292c5078a2114aa167c6614de19bc225c2940ca4f0806282272aca0f14c6297472a8a5499a71dd4669527da4fa28c293fc76d0ede29727d1cfa314bd49f65259023144149ee51685e5148d2fd65fa879ca4f31e443c483450fc549de2708752a4eb423c4e55273936245f68be89aca4e311c41fb526f8c2a00fa936c03124d7114c35b526982c2056c18c526782b6016c0584367805a00bc1b3517f8fb245fa86ac4ed21a92e5e1638b9682df05bc318814f019149960e381e18dd619f20e2c1c503c1217e3ec885ea4c70a040f84f9b89c23e6c6878586a4c331ac27b84cf14450e660188ae90731497e1f989b8a4bb082435e4c078982301a92dc6651385496638787b0a4af41fc3a952559d0e251a929c4eb015214b2928c70f1755493e8f0853521694936053803ea4971b044e54e3381ce38ca924c6c11389491e1658e80a48b09440ea52439bf232ba920c9dd247f1b044ef5187907203ba823c70d208d14c62989186a47b1b044d8523b9e9625ba91cc6c1145d380603889cf1c0227e291bc41b001d48d619883a4a4672a7c34552318d8229a2917c93711d618d2916c41b0d1d48ae31c878895bb12740b28adca4531c4c388803ea44f1c143e187aea44b116c8d25223883a00fa050c043014148862c88c92a43f1a7c4c6521d8fca1eb2771c58b1dc547ce1908e6523e6222a90dc01d08750a1e0f88229050d486638a87b0a42f00b409784c50cb548561148284a42747dc5175211891a107a907c5471602141a8fbd1f71451483638c871b007d482e010855701bd464e3029192a4131c0c13b873aa40f133445c4fe38dde3f8a638c46508550e762668c710ead0e6604382b8872f17943b6859f240e1e141cb875b125a24dc58988eb07322ec21cbc5e5072e0e746598bb0a40f167c3b685e5128a24fc4a48b91162623ac3ad8bb1073618c2902c5970ad9480e267858d12612aa65548582a40313846178aa98b0203fc5544ea186621db4446894512a63fc41d28c35043e41f408e8ea097430e8c5d082a4a3ff1f545a551fd8a662c826d3c34d1b4d43362e090cca3f7257c77cc2cd136d198e3318ef90cb147e63be877b13ad0d6e3c5835b0f1147de3608a2a85fb0bf417c829105260cac1948a9499a71b9c6698c52a3eb25045bb51f392822c2a877c2671e7d39163448e450d153e663bf892f125a25045898f8321de3e6437188309f330de4366877f1f32204c7d450ef925a2c4c7c1892f12821b343bf879d171617d44098a8921de3ea27edc7c31a2a1c34385803f07123f6a107c20f007d34563d487ab02ca183468a51c98cca47228f8c71b0f55472e33291caa3df0c5c0ae810aa3db0d0c1a08030a3d72acc3c851e98f6a479e62c91e58f160d3469a51e38f9a42628f0c4df1379477e3cd8b8b0de9433e11090cea3bb042c018815d069a081c18851db893a00fa8ecc7010e0600fa585c563124e2c2a8ebca470b1a28ea8eac2210675416618b831102ba41628e9c4cd1fae1d6a8e8c70708261a328e7c5b90b6a00c20d8c1b1001d47361608a7ea3970a2c16091c99fae29fa65cc2bf1971471e30c803ea38b17643d651c38fd62a84146913ea38318246d287a9071a2b94292852b237f13ac05551bd960a40a28ddc13906c946e64118844986f1d5c49b88eb125a2c4c49789410bca13342cf8d030eda36843188c371daa1e7480d82411d450d3e292852d0a7e02aa180c34f069a0c040188ab508a616128dbc497236b139c2c48b0d0b0246ce0969156a363270c4e48a7b138d46be02980aa9b5f05946d751ad8802128c21751ab8d161a1c12981d4a3532ae48d3d1a714d21dc451f51a78eda1ddc51e51a58d7a1adc1278214a34702b40b351a18dfe1ada8cfc24d042941462dd9050a33b1f2c60b50bb91f6) (ReplayFast.packedGroup 6 0x27644e98cc313b5516e127824b0d1d2b5e1a68ad6955b516c5568236a8b70a6c1038318a0c31e442c38eb50ea60c148305311a5a64c4452192d3280a1b04a15526f8c2249baa2cc49d0e3d4bce97989f2a84b509452154578622090c1e3545584f20f2aa29c2d726592d4e52d89f3148625c44d58b5326d6373a9f9d3f30f315146a248790a89b5134503544fa1460c42a26ca19149a28a49d5c4cd1875407e2768eb5203e4eaa85dca4d14ba281c5148a4314ae4d9c85d8bcaa8971eec6955449860a1d4a187c6bd061e1d4aa23cd010afe509a6b4c29b1ad151165578312a88704d403243078b0e0c1c35e54278536509a989c619053a041c7f99312a8831bfc3d8543f955e0c42a1ed3670f3150ee2c0858308da03fc01854398eea336aa1bc03f020a0c62a1ac605007d50ce5568752a86343040074bff951213645ff542f83a600fa8c8d1910ea5466e5038a572336290aa16d04b007d2bce3ec8af2a857504c50d5429a77226f2a13c213063150962cf8a18a84715f418c5421820a18142c2541f95721d4a946c6032519507635b93a50e4132ae01e8caaa6ef13849bb85069ca725f472989b6a5fb4bf4510541b89c24ddc7cd8d0f00764ada650d3a5203e3282796d15f1e5a0a9a58fc9d113c627644ed89d313be2c7c4ea5419a75e28baa0bc9cb282b4edc4dd541394c2167c52253a7a74e294aa08c7510b0e3ad46754fc38f7a3f0a8b2d16516ed503e4a18784a81b2ddc5f28cbea8171084295540992861e1499489e513363eec4e754078f0a4ca44cd8c35139d4f0699493c1133550163c28b530d82277c5bb89f4a8071d5c4968b13280335244da50ad97961a0401b866921594ffe3bc8f511da21e629feccbf13394fee27385ff0b014db652089d926da27ba9fcc9d106e2279a9fbc54721694fd608e83a8a7e71e749b586e727c54fc63ab93ef960e3ada9f0c9c127c21e628c6d18d0cb94fb64ef814713594fae02d800ea7d339a44ec53e7939a351c4da534ba6961e625a1c4e716854f964f189d90b3e274a9f1c9db06e227c29c5d38b1bad4f862f289bca4f749ec5335231a46229729efd24913953b967728a20a7bb4e843cc53479a062702324c6490795315662a8cbf13c64d1c4ec53db8e2600fa9ecc13b00614f5e0a38998a7ab14d4724852ca03f116480f53d393b24f462f289d49da33b444fa53cf825633aa9e6d20f05d94efe9df89c8a797160c2c386171a1d4f264ec8a41148a27bc4d38a4323971df48e54a7d94fa24d44528f19138d087e10f873284030bec17b823904014f1e3a18bca963f12bc2019023163e10aa9e2c9d5275e329a9e1c4030d014f0619889cea77f26e44e389c3138a23d44de53bd8dfe1eba78cc9b9138226f42578f18a7770b9c06c53b9937230ec4e14f1993723c644e153b78b3e27029daca17142230ec4fe539fa70e4ecc9cf8030a76703f400753b180e24aaa9d7ca250b3e28429d6c717007d4eae9d2803ea753343c9c686170f5d4b16962899a9faf3f5c3ab4325864a1d629d3c59f14814e9635b824f0d794e8e163895ea743270c36e89c6a73f4e6401f4dfd8e2e37f29ced387001d4e6e5178a1f13622de44bb53998e2e081435c53978e364e560e8868ea7271ec49c8d38d0b014e3e2ff8b20a71b125c687538b937a17944e05389830e41ea9c3c20f0d713b2607c81031d9131564fd89eb13de4b2462a5385810600c2764cec900614dde2c093770b0d4e0e13c803ea703015c00740838106003a9bfc9d113aa30ec4ed537d945e294c61d8a0ca6f734744cc53799452290c9b58bb0a6ef057c95b5375880a14429b9cb13190d29d653a8998a6e314bc5ca536f93c60dc44fc536d8dce32fa9b5c9dd06e227ca9b4c9e3149227e44d88f4312ed31ee9b3879b18f64da29b3d3670dba1b6452653698f36255448b8733149e28245158c8d14ad4d9e52786e714ad4d9663e89e6a6c70b5c15c51db87ba13b435e92c3150a0c342c4816523b52b061c58ac0a6c3082c35e52dba5b616229afc76d13954d7651485e514854c8e0b29322a6b7392429553598c264a6457287a8a6af2abc3a953558dfe1ae294cc61325314d4e961820b0d721af422c8720a6a33404007534f861a16229a6c161007d4d2e4e286e71385425e84b8ab4a69315c435b849d0e414d1e68189d4a68b278465389ae96bb2d743ab532189da002c22d9320a687265c4d9863312f14d064fe8a1518fa286a99fc5b3006144c60b2861122614cf663589bca6734ce4920533b943e13345175339994e45f291fc9dd247e278a957d2af13594cde52d8a0d145e294c89e8a60a66b09543d45333a61e2732998c9d31442051c4d04c178f72305a997c32113d14cb673489b4a65724a40075329864e0c844ce532780ca003a992c7731369347e12a8d1ea64700ec0ae8d0f0b1133567b58cd4a6431624096815d02113d964098f64a63f057400784ef0b054c76083800ea63731ec81b531995922adc98bcac9262b4b942c05313807e1254860c4ef21814c463c2859f1ab54c3e4cc930d828e26d2985c52d0a4a15047245309a5da29a2983c46d07ba0fda982c9db0dba277a981c9e114ce051c4d7530193c629a40a389b0a5ff27540a389a2a5fb29745078a631462295420184cd0cca1b5c66e52fb9e9625da97cc061001d4bde4f992f58d82))) (q (q (ReplayFast.packedGroup 6 0x5726ac99256978b2f1433d55c7891611ac26250bba17628a43a4919aab8b14ccadd4be98aa62fa2ae1c1a5001d2f762018bdc99ef33dc4c355bb89ce56ec29355c182f2032a62ad3790dce3152adfc00b015556f629c84e7172a56ee29290fd236556e651886e7145156de50386e7141d56d650c86e7144156ce47c8bcb137156c638a9178ab5f08a411683caab571ea4ad587acab5b12fc57455aba36e45228d9c5812366162292ecab50aea4972acacec114594a7e527929f14ae56544d655a9892e117aad3ca4302f225c2ad2d01317fd042601d800b08aa04242c455a3854a2662ad0c7910b06567e116812b006156762d88b70ab3726ec4cc8c3d12bd3b8e93594f097930a2c4a0887926723b8c5e45599807600e438e4fad80763eb247ac9db13be27444ea88f513b9565e3e29088a3274cfc8c98580ab2b1994a9851b7893646da62ec40d069d016e02d8c5d0b1211bc2c15593a1aa56468ac9224ab1f089454c558da78a268aac5c6690fcd5626a1586c12ae9561e3f287a88bfb1c546e245158a2a17f2ac2c27b07893b262298ec8ab07287c5178c3f1361560638683870f5d55fe1c6957d801e53ee27794faaad72b2c01f51a18dfe4684ab58736aabb285c9d39510aa0711bc2c454bd87120e1caae54898ee652f2989cac30e1a0e2ca819313053a5222126c24d0d7615c43c4557b86421dcc43c8f48aa631df4a98557986d61ebaabbcc59156a0d3462d54898ae65222abad42514b555ce4fe89ff133e1334a98557193b627544e8929718754dfe3a2877d26fd55be01d803d0e160e3c3d74bff97320a2c160831d1d8a233c80a8bfeaadb063432f544185ba0f32992d325280d428637f92012142082c35d944108b24b2aab5d5670c2e130aab4d1790f5d559e37f87a8a03f116c80f556595de2662a7fd4ff0d71543e506947f2a1d558e30987a8aac328bca0c89eb16ee275298fc619263d557e3da9548aabb52c401f51a188a64682aadc9ef16ee2762aacc07d001d555e70c8ec69c5b1b843948e2d151122464489036aaab133472555538416432a725c7791c9638a63bc8e28aaa30294007554f86e637d2aa6cab30b761e22aa5c9f1058226a29e8c7e30f114db69e8936caa9341443c4554787ca41faaa2c4a10e65550e58993dcaa8304bc09882b89acb359483f553f92c2258c5bb8976aa7b134c03a553b8ffa4eaaa9cc28f000d54de20283d8aa6b0a6c18b5533849a0c4aa98c28b103554be1018310aa5b47b41c083caaa5721740ff5529940a281c6b5c7751ad5549e6f3800eaa4b03949785523863a0b041d1552193b20a2c4d3551f82a600faa8ec99b1ea22672a7bd4f70b11546ea478702a44b00349124703807e1c0c9c342d38fb20b4aa8cc4cb0b05545e00a8430aa2b061c32991d92581544e16e818f079d54464ed8b7713e1543e4e88b7713cd54362298d00a93304dc0185175853a52648ba803eaa17116ca47949528ed54262ba9360aa0f084c007550591361022a81cde729e94d3e9a786baaa03139c083829d29322db418c861529ff084401f54fd9a0235a422991eca9f70a74a4c54f98eda2514750902b86e640aaa7bcd01263948068e79200a9eb51ac35b54f380fe003aa78cf6b0f2153be038817ca9db0cac71b54eb84861aeaa74d0a3052a539e189831101fe538aa72c76d0bd217ac5448aa10b4a0cd43c254e3841600c2a70ca99001d43de49c87fb125e250419a90f70f09537e55a8aa8a1cb0ce48724ec395420cf47618a88a057439c815450b8b523f2c3c243d5890a142c1ea8408980f1f640c78c06a9bb054ca6dc1270321536626085370cb1535e89b8a52859b0b2c166895aa9ab276c37389dca9a7114c25454d188a64692a67cab50f214ff69fe899aa99b271c4be9247136d532e01d86051a2153260de81b7156a46943c884531ed5531e2d485a7100d5316333867aa24b44944a954c38d962a82a60c45b297f2ae4660800ea97b0c9c14582f4858b0b14167895c9e07071c781417382e62a8aa5dd35f27b952e636e89c2a96f4d9c3cd4c2fa39e30baa3fd47f141952d622f90c0a8ff27f42cf8a02a5b351fc96c54b3986a26daa58c61722f552be18584550b1152b6385873c955b08b49a98aad0f21425e84b8788a9570a742778752a9530e0ca53c381007d4d7601d8390a52b2c4c94a9287206e4d72865c29d219552965dd94a3837a2ad2a50d2c3213951f614a810728fa2b22a4fc1b9239d527627685830b0203fc2278030a937296c6478a60a933041c5648237062616248e7933f027211bc2eb547991da51e40df439985aa0e62a4bd06b0bad52563818fbea67f16bc99f54938a7645fa8b3d167037d524687e852ca91f116438086b6a8ab0e04a2a548d852a3582a45c3370f092a563648a94a91308dc8e75487859e1d7aa42c1b71571520e3738cdca90340dc4e2547f88aa003a8acc02f22b151f62c4846f214651ee64f8317049a085a255c4ab00610da61168368a8f308b418a547789da00fc0828588a8eb283c525900714c551ce25789b8a8e327dc19889aea8df351c4e653bb80424eeaa36d1570a5915de3a88577046d51ae22d800ea8d3194c1e5546794ba26ac7dd89f2a8cb4a9c3408403140d513e14a8225289d518e37f8a84955b4d842bc8aaca8c326e463e89c0a8bf47b418a545d93a2) (ReplayFast.packedGroup 6 0x1b04a1246338ff2329a1d8c3231d36272c4de8633076226d43eb89cd16ce4f5a1d8c6331c4e1f5c7e195970f521d8c3b28b67070e0ec42a782bb183256c436a89b526f645244cc849118da0c9c4dd88bf12de25c433288188c6756cc31989bcab67389c43e948f0e9f153c26084232c7a486a319c9b5138657ec4dd894326f626642668e270fae0c9c4af89c50cca1d3c439863316ce25f274dc9cb2b663a6caee89d313b227549d089e4abbb26f4ad98e9b1e1a26ec4e093a1899a167c63c93a11a053c365258a211366167c6538945117649f274dc3230f7e1d949bd8999137a577415d89bb1e1a3a6aad9c3232b6658fcb1c89c2ac7f21f4996963d8faa466414084390e8158e6191937b2b6658e44ec89d5252e2794b1dc9dd0bca3932b1cc3232b66584673495e98faa2d9aad9c7d5297b52f43d64c558cca206a191c323139521f6b0896008ecf154c3b34323936a26dc43e832318aa56cc0dd89cd138657a415d89332c63154c3b45623880a26f2af4c3211a8e271c4be86dd04ce429465f55b398aa1f4caf4963517d226d46dfc9b7037627344a189bd137613344e189331b7e58ac4e289b90e9625f4373869b2b6536fe1b88321111a254c1d18dbf0f3531567e187bd0f520954b119609071d0c8e4db8c552c624ccc43e83232c6f154caf9563198aa588c43e54db8cbe536c2c256238f7a1d8c2a78fc30f520954ae693072c45315662a887cac034c1c7a34c5598aa1f4c3b18553136e0c8e9bd89b5265226ec4e689990646257aaf4c7d3208155c6114874098ab1f4c7e18be115b634143b294b10e1a154c1c782e502ba580258fc31d051613340bc8071057e3d2c71a8ed706de0db4434887117322f5c475888b1a520ea454482651d5121f64e589c32c622c7c4a1887d2c6a57a44ec89d513ca179462a8af92ae157a658f95e92c3e2702b1ad307037a06dc8d2563190fa2c7c4da8e692c16584698381b903664692af4ca15282a57a258fc87d2c6258444e89635163d247642d891cac6b34143dd9116ac2326dc4dd93b72c2158c643e937b2c624f9494b89cf13362744b198be1163f277c3498b1eac674b4c4ee8c350cca3e9ab18c9bb138226f43b9859f280e58be4a2962d9176408ab15c81f2c5319944e25627a60e58969d29623a0b61af292ac69308061dcc92a9406ac3b0b8c3b2487d90fa250c4dd961d13b24f944f289d50bca4a5cb10cc791bb5587e4db859f2c2358445bb561d90fa26ec4e0859f136e2ddc49f8b13137a17444e6561b96ee26dab0cc94313b24f944ea89e528121794769893eac174dec4a1960b20bf251449f8b1318aa3b9482f8a5cabd7250cab295e72bd6585ea909602abd7250c2cf95eb2c2b1d24b0a5603a65227bc4d383231495579e4b6896312d225e42cf95e6aacb285450889e9144226844b3837117633d1472c8bb0a62b0b6c6b8487d936a580c4dd887d0ed20aecab2931505b226649db8efaac2b33f4a03561383520a7ab08c9452bff22ec99e556588e2131c24891baa62b10ec211849b23773eb43d8487dac0626ecab285550ec221f4a428091929e0244ac994be8123253c98891bb01220a64675812d262946ee2c1858922b211bc2eb91bb026e0ae414c92e4a623566499187b090fb21f426584ef09da257c007937b036626644e0859f1fd22c94aed898090fb4ca443e836b0f6257fcb08895f2622562680e93aca6234dec9888945117621b44cc9589187e38d44f55611ab32040cac9960f801e58360d48752abff0dac3d885830b1211bc2eb84970266335c38b8753007e059c02e80ac90fb21f49bd93290ee60bdc07295fe90fb1dcc43e894b2c175054a0355ff8ee6160c2c59407128a22ec4cc95e3099a566aae4c2e31ae15596b0187650f5a1ea476695cd04aa0e3c0ae9565290a5722ab2c2bb05ca57fc3b985830b16501c4a2886d2ac9580e68285550f761eb43b28adb0e161c345f0838f02ba580cb04c7bb0f5a2f84a429322ac0f13b4b02c1b7001d580e172960199ae57fe27784ed2bfb06cc0074cd78b061624237845f20a2335a713c7d70aa6389a32bc28103e206940ec825304a21cfc32b83ccabf71f4ca5e8fc286470dc4191482f9e7a20bc17b55f98f7e1d92afbc9db142e29044f889a92be225baa48c4e70a7a00fc0ae816129221622760cec112a557d65348a2f25125552acfcf4b05c625da191c2bf00e20c8c7504365899a3d44094ce2912a1024602a82b906ca567a02ac05502520242af9c2e30ed157aeaf58a6913f625e44d995f185163fa2af5d2c92bde0a2c8a095eaabdf268c4d895e7133957a6af489d2abdb2ecc81652fb94d227e49b792faabd728bc94489f91f5e25da8a0d407128a207c266914113d539964ed8a5314aa29044f893e312de544480c8e64abd3287c5108a1113d2579e2f29164abcb11cc3a055e393aa284451289eb1e9625a240cc28b099a22fc4b289710efa2062951d2a31435414600584ef2b521622628c7b320a231429b6d36725ae42ec33295b312a6375c6a4936cabc339a44ed55df8f8e5522aeec3271369576e161895e903320645e555d989ce160c2c090fd2615575e9f68a62abab09440ec55d394c21b7453455d193c6287c53495cf949225dc4fc89b126de3d2aac1d58312ed56cead989bcab9b1eb43d48fad2291572e9b386d714b9)) (q (ReplayFast.packedGroup 6 0x335217ec77305f93ea63b98fa8a2eb041c8ba4de39bc65012086d1dd021942f62fb90bc84db1e4c1364bdb880e2f6a747c7791d1d51ee2d89592a8af0e04a2b544f852a51ea968c15b25a1485e09b9216a0ef168483b41c98cd20722a0dc02f289d1416282941aa4cb19949324b478eee2d1a902c771240946d600691aa98cf163463344d38c2646d2028c4d300a1174617785d0aa4f1c5ca9355818c1e565aaaac6712b954e3e297938ea6434c8486a52b18ee64ac2560c165158154663e28d14a49f142492753cf8f865602967c499259d465601e9194860b0c149e752c98f264b22832c3dd20c9528e5508807151207243f34fa78516167c3b98fa7194d4dd64038edf0fce179c9ba4b8f86de05c45c754759eae29eaa29cbfd12721fec49a88fb125e0b0418e8a1714324a743be8c8f153a101cad253fd80e6168476b536d8bce05c431841c98dc2072433e53478dc2404c33e523b8dbe2a228b5c3730de61e7a765c5e51ad53b06022820087634dec40f409181223b04a6480911d823ddc76583b12c4d44f69fc8a0313ce267c7a589648763139c29e852707623582765cec12c4e024476094c9227a3b2c0489453218a572499650c5a33a45ac8628779268e55947688ef30dba0dc491d8a40a18b274c4ec89d5252e273c4b0899b0bca01c415f8b790fe623042c58873218a1e429a3d19d0ef255946a4946f12a64acc45d899925fb2de44af52d58ef20a2caf189ef13d61794aaa516bab9e277a89ececb13993b06760916b09ce15042938525268e56ea747c371197e3a3c9784d4f9462295452e89fb1496298c50786d70cca1a4c201913d095e4bf45e288f90bc6179c48a947504ce097c6a7516b93863b048b5931501223b2ca2993fd0f961f248b589cd037639949b6516b81224ff43e48ecb26f62734ad589c327fa514c76580910f9627349b38d4912a221e4a37937b29464b5c8b58a2913d6268c33292f1119e0394a8c516ba7fa02443e58ecb28a627349b38d4912a64dec4dd92d7099a58aa760d4a301223b0427385830b024b54293916b0a593b064da8ecb28a602449fe87c925ae1f2ca3789cd258e271c4ac87fb1d821f243e589b71382257c87792a5837625f2760d2d728de273496389590ff64d9c95296291d8156ae4ed89d913aa4a5cb1d4ec1abee4dec4da956528de3b046a454a3ab56528c04855f7944256f44f255e386e232fc760cec12565573e4fa8371254556f65188979136627ec5258b1f14c556ae76593fd01222ad43e495aaa68f10449a355ab936a06e473453fd81224ff43c4559f92f226cc7a589faa7fb4ff404855938b762ad43c5822b29231d046e084c2a8a70244773c7c71dcd4ff62dd8beaa567578c4d14ecb812235963d98ee691234dec4da89b7064726ec4cc89c11d96257a048c32309ce024429c88911aca56f2448c32309ce024429c85270ea60ec602e9612812302441d883231122406616f945291231efc3b195dd25650ec6048832309ce0ec444887612b7635966b287529e732ddc80c8f38a68f343c8d9489193960c8c3b1853d1122423c9a38322a5671ea4ad587ad229e1c5ca4848919122272a5a9c69b132922461d883230ec614f4b1a95dd136a270c4e089cd1376167cb0b43b181220c8cacf89cb07621d84add43b187620c8c3b185412b3e024415d84e70ac62244ac9875327fa57ea1d8c32316a6567c1d895aa96a7567c048887d16a61eec9594b53ab3e21f404882bb0646158c3b185412bba56c444889e32b9e287a448d5b12bee2d4c4e98a1513d2259c50c932906e205e444855dd8f521eb4a58870d2921567e19184e70a7a149c292840d2c714aceaee89e3143e29244fc89b114d24acc9b7959eac83139c29396398ea60174afdc1a9001d577604885632bba0b8c99655dd96a626eaad8d5b1144102464e58091064632049a3d59318425762048c0910eca1f548474e659cca1a6c34989909ccb282434a89828123272c4e089b506461da42a08c81268e0244b1a95dd0b3e57ec4f8896f1cca0b240dd898cabf70c8c3b4854119024d1c04896352bba167cafd9617938a1b9ca0689b6abf702444e655dd93a6285c50a89e912ce288450c832106e205e444882c903762612048d34706461da42a0876509ce1efc3dd8090a68f272c3b293470faa577484755f1a5362912aeec3231902139cac9875303520a7c9fec4e700c201745b684210a594d1e19187690a8232042b189bb268e21f4ad88b532b9e278a5a9d5f716a62764b0b896c96a756c4969859f281225144a3893f1292252c45d8905162623ac3fd8ed527e62d4c2f586650dce4ff4aee89cf205a2582aeecb1319da54c41bb84d1151222b477681fd088956c64fd89b314d2279452595f112f14d1e4e583230eca1eec64083b1211d22fe4f78e3512d90ec627395930ea606a414f806100ba2db42108b0c86470c8c1d888bf18331f5c5a748bf939626f460c8323076222fc4dd82d71d36271c9a389d927ca1794aabcd7128b94d1e4e18323117e26ec60c89c71d3602cc1ca86dd268e254c4a8895717b2250447589c1284b1b342cf85e51eba555a74dc9c3138e1b749a3895312ae23ac4af89c1282a17946844c1986460ec416b95f9139922fe1918af70761206614584cd194e31e44a292c7207a22ec40f8f3b157e199c33487ea8ff3) (ReplayFast.packedGroup 6 0xf662b185d90c4a180c31982a106c21d2c30086050a9e0f644e693ff028e254c436881f0c9618f441789f9063a38d44bb82e3230520be19383f107ce06e40d982ab0062003c03380fd0275207e6bf89bd0fd73e3c4af43d997f600fa094d5550742180c2ec8129142e289c4ed8a55099a38a44a883d91a9e1f5c50b8a27099a276c52a87790516206c43483271c4e25bc03882a705761d921eccf5113e104a6aaa83a10c06180430285d90252275494b89e5007e0f648ce89d313aa0a8496487eb13a2100c9bd92068fd74b2494b836513be1b743cc89531a3a207a1ecc9e513a6158c7bb89cf045e278c964882f13a2100c9d5920717b623145ec828d051e2c744a990e30f3a35ac1ba87f1151222c43f5844907b120be96482a117f6277c36e879907630ec44a9412987423ddc094474f8f921e22094d555074204a44e543659c4e1d3a094c6050c02180c2ec812913760d943eb8e27105e0b7c3b586450a9e007c01f8275079a2e940f8482f8ee60c9c14582a1028e3b945b7934286cb1dcc150812913760a2c71389bd0e9e133446788b912a2100c50795b32a5104a614586250ac618cc0948a3113d628bc3bc9165063a3d444a9886d1f3904a6266828b06ca1dcc42088cf109a25449d5803f105e2fec09489cc97f71f4c2608bfa905f279c7a88a0e903309dc39c4633851627a45108a1f063a1de48b283711ea211a44a88879105d0e86aaa83a113861d0c2ec82a10cca18cc82f919d103227544e989e513ba4f9473587990dba58fc4ef48198c66417c85d87430bb220645188a2b145e1b7464c93c490331d0c3a4863320be42ec1508e691376176440c95a51cae3c3497d8e5d1489395e3a4874314d2395c53052fb85424e8478648199032292c74d8a4890330a8440c8a692ba61e644a988bb273520661508f0d0b3e206285dc2a11b8739a46c3c7d505be0a046e1862302ca361a82fc9b50c6632ac332905f19d242ec514919ba0b61ae285dc6330542417c73487430e9242ec33292fb2aca5694b13919b14b9559615090c52b794bee1508e690e861d2485d85d925f65694a379565148a397452555658e921d0c7918a6917ba283297dc74b0542565caf38f232c05417e31986650e961d243a18ee7054242ec73492fb2b4a21f482f8a5b2002290a97dc2a12bd64bea85dc9d313d2284450a8a211cd255941b895a517ba27f2319c6650bb2185c30c90bb0f7e31ecac9958d233a18caac6d58d13b9564eac68a288c671efcac98665007e0e1c3d5871714b6295caba8a43198618cc5038ecd12e1564e94e958d9e2a00fa85dc6190c2e42ec3d98665007e2714aabc71725861eaa85dc9bb13962704791c7430542167cb0a4e318d9a37d26e9c6190c2e199401f89c5258622fa1d0c3a11385353e8ce8a52874355542ec82a10742374c7188d4f13aa28c451587790dba1e644a889412b1a46745174d4f9a9e26d2725c9df27ca555a6a7c9bb1c62374c2ec919d099a3c8c6a78a451c96292a791d5d32be938c630c86171ba638c44ef803f0f7e0e1c3d58717233a277436089e29c63374c30b8619217638c417095f89e2b0e1c8a54e318c32185c2ec919d05161efc78a8a25145e506401f8969064e0e1c0388ca71e461eac4a28169049221b471883cca1771efc01f83870f561c5c8ce92ac9ba7374c4da4fe785c215547f34dd39ba642ec4dd52d5987e25e285dc9bd1e2b27044e58d4f899a3e9a63dc6170c3200fc1c388bf8f761c343d543a1936a5554ac989bb0516176415088bf1cd24b54ad28d4f13fe28ac5188a2513d61a4c25786dd0ef24ffc094831d06e2254c4aa895709a2589c43688f9122e23ac85d8c7b0cfa1b0c10f90730c6a0e8480a8f149a9f4b5405984cd0252589c6a755a58aaa006c6fb862302c605646b9412982524ffa96ac2a12b7a573c36e92d4917f5554ac989bb117e176430c95a5137a13344e587b31d9a587473289c71372100c66e86d50dae1eac4e292c3071d5696ac989bb137a26dc4e3895f163e2702acbca4913f228bc5308b1f12ed0d964fc8a2f06ca29a297dd2fb1491564eaaa88bf1dce272aa2ece3512bd46862aa8d04917f0a843c088bf2342275494b89cf27ca3474b19961913a61e049f289d90bb2273c4ef945d1f5e25841508ecd1ae21e8c1718f26a34326ec4de84cd1f4e2702563c00b001a0a7a45fc781054222fc4ea929713a6273c9f2961913b217647d789610f021eec68e91a12c6522fe2ec828b0ee622fc5639141099a207c7d3895313de3d4452551418f025064518916513d52b1e3b9828b0bb2158c4f48a21142228548b28f5106e2162c23485a512a6254440f8879099613649588f3d01ca201c2c38839092a03c409e8622917f2b1c4dd87bb23421dcc1458781054222fc26694192282289245fc2a126521dcc145881b1f4e21a445f51a19d9a4682563c7810542582c2ec8d05137626f415093290ee60a2c266881b1f4e22e443489ef080638d45634f15900e3c543f3555581222722a50c0730b4213e2725c6dd1c9536ce3778db29f531b347d452c78f264b1a8f9c2ef23e50436004810ca80b18940275131883644c2902c4cf240901461478050979f1c94aaa47cd8f9a231e5e788c6a3bb1c3c3de87a90c1a52843d541df8912077a8b1c77722c540ae3b6902a91a71dec4694cd59566))))) (q (q (q (ReplayFast.packedGroup 6 0x45547ce8c71116e2bb491e4c719f3a100c26694a1247a23f4453884d139631c49d5902d0bc6179c8629152a47b2f2c3a5895f1fd2272a87fc75506ca45547ce961d0f7648f445b8aed21fd48f626694a1080643fc47e88a7109a31c49d585e30bce271c862c4af218943fe5e5874321fe272a8aac9cd225b17948968cde953726ec8c18a9aa18b41bc3994d739f3a5724506947f0662405c5038e570bfa00fc0d98ee29537076c4af8071057e05e497e88b711822bb441b8873268640c4065809900321ffc3f3828d18fd1fae7ce87eb118221cc4e583310b3e30d43a3945c8fd73e744af902d1395131e4db89991382431454d869512fa26ec2668bd9218a2a6c3498725247a1fac4e685e51de2144404b83f913720b8c00d85551ae610ec8aa83f10076131a94bc471098d1fae3f589ba953727044dd90c5247a2f6495e92971f1e133445d88f9268621544be82bd04ce3ca497d8a9b09f54d0e20294c4a5f71ffc00b81e6a57b26ec91e8bd9252e26ec8c187eaa52f4eac941c5e5139934ce2018d32a47b1d541b28f9d139643143aa83651f3a26ecb1692078d82417c5215183ab9226e28bcc8bb2b35459653089950f761a6c3b28a0d23420b928a9cd4f12e5452eb0e87bb138d450607f8318a18b26ec4e090c521c73b9c4e350c5ac5a272a85dcd4f135942c630c838d0f59417e72b85fd1e453fce74d803e9c9b203c40389090fce1b441478e4c9fcf16840ba8630919b40c44668ec69f3b1ecc84b4f23807e3c361c68e9a9dd72b5474d803f1caf395c14e81071fe53b8e01c86191cba55fa74dc0390c320414a7d9427001e397622d94769caf1c5c108952708b61afa725c617203a116438a8e2995c22ae49a74e1d8f8e425a6fec29d1b5e08dc8a980649ba71e6436a8de69a9f512c3dd94b1238e353a6e1c039020a160c2c4846f1b9a45642eb8317026e45d46df845f001a085a6dfc45b2a0d353e3dd944b1a474b2c3d6476b8a9e1daa5f4c0910c020b5c3eb86031a461dacb1a86450c822fa413c8d1d879a095439f4be98e462fea40fc9b513322fa440f89c297d31f24aa4481f9a9e19945f480911a3a26ec3018665198618046df89cb28de17649ff8951136e21e44a0874b1e7a2ddc19090e72af6169c17a8721045e207a6dfd08f14b52fa604886030c021f4c5f48d232c6a36fc52d4d4f9a9e02442ec8d1d0c0618044dd89bd24ea13349ff89511282330c4e388cf136e272c149829116ee439c36685a710165074003843d2a6d353e04886030c021f4c5f48d232c6a36fc4e54d238fa6153c260876b05b242c268ec0910c062732684c54f0ed1330e3b9877914d1326658e902298f71f0ca5e46338c663b8a61ccab50b0518ce2b88dfd15690d961b289c8876306f41cc436586ca18cc1d84bdda29600fa319c9c30122176431982d7233a2dbc5ee8c3913aa274c4f18e4b1d36279261cd19d1872272a628c695132930e64de8b6f01222f742ec89bb099a1dcc61c8c51138e32ec4dc4c51a506298a61cc9cd262a3a6a5eecbdd01222dbc311849d091e2fee3ea873697bb26ec3ea8b6f233a0b5c048816502c605641e483cd063626f44e58281012217642668bdd1fce2704010859f01b2503c0338c3897bb27042cf940f128a252445d8bd911d6317c7638631016a257a5b7c2d72bf118ce1ca80910bb2266c4d189a70c6626b45b789b30ef21b743cc895312a2255c4a088eb233a2f644d089b1284a167c6844b6f8122266c31989ad0c2e18643df9179007e1eac38b89ab233a48f2319cc7b1b850ec64e189b5076219943a587490e8602442ec836516de2f743198bfb299229749f9962b12a52fee0488ce90bb226ec64c8bfb13de27ec9d089f897f719943a5946f17f6292c5218a491ea255ec4a84633812226cc4d086331cd226acb1395a521892f7604885d90c2e18645ee8c51137a26ec4db89c117f7272c3a183210b3e58bc3c24bdd8cca268c4d089a7133a26ac01f822f17ba26c43d9955697bb19a43a487430642167c3c28945129222ec5ec88eb18be3b1c288936d00863dca5b7cb6f17ba577c5fd89ba993345045174bfb9382587c4e54bdd93423b9c3194b6f9ba602421d8c9c3076226d2417c95317b23bc21d8c9bd138232641b2809113760ec45b78bfb099a20bca3785d929924b5c4e389cd27ba2f744ac87fb137226dc98a92bc99330d9404889bb16de06ec5fdc4cd0bb226cc9bd87791c3a54725b7c82f0f6655244cc482f81220ec42ec882e90fb167cb178b76905f272c417887d144a50644ff8a2b2ac22b766488c7c90fb27044e39415198626e2417c999276e270498a89b712be2ddc1ecc1791dd50ec604885d907b220bcaef89b313461de4a8e84cd076120be2ec89cb136e2734a0a91648c6726cc4d389b10b3e57ba1ecc0910c2e18643dd83d9117e00fa1eccadd1a450e865238f2314c90d9609489c8849b09348234129aaaa0e8409489b50c06180430283d9138619943198365054221f44e243658fae153c1b2814705be1daa319c665007e29743eb9041260e4e921eccf770e961d0c30186010c0a18942ec85630c660f6401f8a5513e2294c11793e322ca1e742d385a912a221e479e9489103f203c430866e87b3158c2ec86250c0618cc3a182a10cca0f6440f887d26d628a4503879d15f24eaa40fc87d14b9) (q (ReplayFast.packedGroup 6 0x44f434984af0d861b446699007043e08c40bc87eca27b44f44e85055a0aa27ca8a9cf4b13e1452e0e1912d8a8257ca87fc97f12c21a5413390ef02f23f9c399910306ea37d2871ce6913a240244bf50bb9cd2273a83bc45b28393d2e9f1896f13523d2c4ed50759cca293c4c686a1140941b610b8314a0c33924624c58922c2160a480c901189249d282aca432b4e39bc31a44c98b02127c2dd84c8a09f4c6c62b50078c6a2e9c6b54ff3826a0252738c999136e2704818895e99ab270c6b589c4989326ec0e184e70ea60a7414d8289294a24047f98cd50a8239c4557926f0bb240b455a857315ae0dac6244e718a7a139caec85bb25ca0fdc2c483db261531264e68c4912a621b44cc89b712be457c63f4cd58386139c3a9829b053a39c400783e719a939c62738753053a0a6c816800e99ab070c2738753053a0a6c803926f0bb224042c585bb156a33542b98203062a0dac4e08e7118922732738c95711d639c2816d06120231e442278ab2a00f139c00783db0a493fce0e184e70ea62abc7e38fe98f220fac5594fc783722ad2773c4e70a4a149c1f08ed19c921622728c4e70a4a43f42c04d4f8f021db464d94ba99bf09240f849019202070c2738753053a0a6c562800f08b632842eb80ff16da5072480cac5156624043c848ff91fe4d820e1c1c313791376728878487ab0f5434141c38386137457b8cde89bb1d541b28cdf1a9e070c66f919d0eaa0d9476889bb1382270c26e89ca9daf0b842ac44dd8b3e1f544e289cd0dce340c4a988bb09ba1d92768d48f292a3b44b0088ed07e20f9c8f690cb007e003c1c194fc9da31f54140963d1d0a1d0266fc1c3233a337c93a4d73a5362922694c8bb187d337e0e1919d0eaa0d9482f89bb139a337c4e04ac5aa1a2b1266fcd731a52070c3aa83651da20daca7e81c31a5235cc768836b0eaa0d9456291ed19be539a768c59f099a31e49634cdf853a337a562cab9158935ce694876d1399337e66f800e9a53070c8ce89ca99bf116c6548ce90d6d070e0e189bc99bb42c401f4c718f763182628d49d001d31269b3879e95370d2c54d9553001d2a6e55a8bba83871d541b28a9b1a9e070a5a9c6192afd070e54d875506ca070ca529275294a417a54dc75506ca070c54d81b7037a2d4c5e7d0a3006203fca274b5388da2d4a54dc75506ca070ca5282951536523ca4a81b7037a2f3ca7490a30062476c1c88daf001e13bc0409174979f114c5a9c3eb08ea50c254dc1c30eaa0d94a528a9a958b114c9d28ca126920faca7b4aad852a428c15c81bd010e00c254dc9cb137627044e6859f099a179463c94ba92032ad4105936126a623fe2bc83148387070c4de46d18d26401a0e1c1c313851a962c58fc683871d541b281c30daa1a94368890114962a6c47f8a449537481c52449018daa1b743738a451486523ca4a86b70d7200fc11281051b7e49b4277829d1b8636bc0b194428da31d541b281c30d4a26ec36889f9133a24046a7905f13ea1b5c4f949018daa13344fd85e50de61db43738ed113e6523ca4a86b70d72326401f88c5027a36fc8118511008222dc33a8f73051a206a368c75506ca070c35286d513761b444e589011536185c30c803f2896271a54dcadb138d24062cf962d0dbe1b84473936d0e521b343658c490c6d23fea2587bb15b652c48e346d19376070c36889cd0de21bcc4cc85e50b3e3eec7d78945129222ec5ec88eb157e3bc49b688c28da31d541b281c313961a9636a8ee71f3a1b4453186a526cd1b467ce8ee70daa2f3c352c6a5098f4c1c35b41c393761d541b284c712a6070c4f786d113f2340c4fd905f13e6353c97a48f7807e18643d647479cae40747f946d193de3b9c7ce89f513f6444c2f289f30f321d0c35289e70d26337a352cf9d07ce0fc45568ab3299d070e0e189c08c5708dc10b41c38eaa0d943688f9d038642ec4d8872520be45f20e1c75506ca1b447ce86a5098e25144dd81c30c561a6c4be462b93960cc42cf87850e862f2c64c88f683871d541b286d11f3a1a942638945122a239c44689bb038623fc198859f0f0a1d1c7f4897d0d2a18aa47fcc5122c9070e3aa836512020cc42cf878526da1d0c3a38fe912fa070c315d153137246844e341c39fd2167c19886cb0d9a133415e826727fa3b5c39983a900d618ac6fa8aa1100e33749a38801080a23fc00b87e710b6070a480cf9d13951b464cc86a51376131c4a989150da224044e68d0316a644b2480c4251dce438c73284af225a1ccc13389968da3131c368895312011ffe53487ff12f11b4635284c713761b4487148cd91ce22342c5862d0f220c6c80846d18da2214e34a897c8da31e044a9891511ce1b4494188e7111a41dc4af82bf02f223347d786351c1e026c2c584a7100b41bc83646d1816625f44e682bd04ce179476590550f3245ac83a87330e8e129c01b881312121b4489f885325f51a964cc89bb15361a942128693100a452c2ac8d05138d201634990e3100924064e68d0313952016266928318762b143f5d02313951a964dd84c7128a1d541b286a51ae61faa3ffc59f1fd21d1c61a46a59536131c473888d1376460c4af8179057e01c40ed84cd0eaa2de445b88c117ae20dc694904f019600643ff880510262404352825f074e0dcc4e64a9b9376131c4a98945122a1d541b28a9b21fe) (ReplayFast.packedGroup 6 0x6442c181311b190efe04a835107260efc7c48c51037a4cfa628cac9036e06f46284fa1959208341018c509f132b8472ac7d319430b943b24ae18fa6154c3b143bf812a0efc3e9803f04ee30ac2bd85b301fe34422bdc1b900610efe3e993072a1630841fb84bf0cb2154ca6d4393812a478c3e9803b00721d8c1c983bf0e46193439b43939ed23e749838c2125750d462bd80950eaa04a440f899905ae1f5c04886050c0217648ce81b7037641d44dd835125ae272c8fb8ae1099a3e847c489530d822f6472a435186a20e4c96183c7124b09243c6c2430d710e4e1c98721124a0f1a1a8cae906a253422bdc09520321804302878d0fae15ec31f85af267e00fc138c2712a5915ee04a878d0fae44bc80c85d90af626ec570927f138e3e244a98bd9194115ee04a9019228a15ec22d9356a28b1804a0e478d812a1e342d8933f203215c4863d36124e9395650c8a4d2756281a650c9bd099a4ee2570cee51ca91e3604a878d15c249d23c6c7c92a9a1e32570c0952032181457087532246328414e946a95c313b4277857d0af6003c5708ff5284d41de86a8ac926a140e699f8aa8a03302540e19275012a070c80c933f2a124d849a9912308b655f280ccac521aa0fda7d8d01b07493e767b4810529f6509c0074f69807200ec72e43bfa60e50820e1c7c9212d02560e184e7012a184c04883bf0a7a4a642938411081a45143d987bb1d3600fc1c594fb23210efe0e180950c2602447d583bf0f7657743b14ee7870a1eb274dc03b15960e3474d95989dc700ec6e143bf877e070c04a861301223e74aec91591ed1147e2738753203a0c2c5b643bf83860254309809109ce448c7ce912d1202007c1df851f007a076414387612ac6125c24d90e28a3f184c01f838b1ac61eb454f8249218d0efe891803b1dc64c42191c2790e71025619183bf2bd2025457b932c877f0efc191919d24e90efe0e1809506460efc80c8c80877f025419181c3077e57a48d09600877f070c1918095012217648ce84e70ea60efc28f8299129e184483b800e8a3f4bbc99893012bae39a496493e927ba167c7d889d0877f0c8c04a809103860b7c3b48541003e49bc13a903903e10c3e03882aa812b070c18786150c220254191853d09ce32048918f611ace1d8c14e8107007e0efc8b0430f8386025429e830f06463d8477340d7ab6a285a04ac1c30646460c187809524ea1f5474e86150c22139c8918af70eca1d8c28f80d7001e49bc1c082791d0a1cfc1f5824f2a5a064ca2f40d7853a041c01f806522c204d406b4095a306070caec9159012a3da627391230ea60a540df430f83860c8c8c1830f22a614f427385250a4e1044206912309ce003c0299501070245d2187c1c32306139c891830f158a1d4c14e8f690c2a184419194a70386460c2739123061e2b143a9829d1ed21854308832323da00fc108800f062a116c2b98ca09ed3070c2738f692bb1460e5b48322812b06ec04a51538c2a184401f91830702511a04ac1c306460b7c2738c8122a6184430a87692246150428f801f0372481c007829d020e00fc8b0806506860252903d26f070249bc13a83eb03e247b4018824b01fe0c528c1c03f07020844a8094e0a2a70c8c8a981c305be3204aec919d09ce2d9c3b491230a82007c8c18381076e07640f851838386139c891915929f6459405587ed0a59459601d8039020a003ca3b821708de517a8a9c1c309ce448c191919d05be2d9c3a98c810faa0a74aec8ac51ed3175c07f946b0b110c8e8a980910bb20c8c0e191652bbe460c8d09055240e29044f88a55131a25bc4ed8f6914a5481e4dd89b5139627349db9616a3b7557452951a189ce58d43a9853d055e1da28c1c1bb22cb070c8a980910bb20c8c8b287c7169651ec3c45165a2ca44b49965165ab62574496489c11bb625444a0867328114586a998316a2a7070c8a984e71e95454e0e1948d22a5457e3a0873704920a0a8aac63102f2257a8a9c9cd064638748a989c1139641844dd5153936e26ec4e083231c3a454c4e5927f0b3e45542ec934b12a225043985155864638740e1854109ce5764292915921fa162407f8aeaa2a70c8c18781c2a297167c8274d67801e02ac6b350e389ce4c2c2c450bb84ee07c2830c59f136e257c4cc904fabda3eea773c4e70a4a149c773841120c13d2e3a98e6587ce2aba480c4e70a4a149c87e8ed0861f139c9839495061e49bc2c447ed87b6003a398c9cb186a2662191c9cd06461fb400e81c31202024430a86110bb2334c4aa895712b2245c47587fb1cca271c85d8f4b0a7a320415d87630fc253248718d47138a26dc87f83f9209e1a544ad89c102f218d439883a6a1ff4a5c21d50e38dba274c01f89d9139e08bc87f4f4b92020c8c3f680910bb2334c4ac87fb1e9642ee52089f127c62634877896e9e971fb44808323012217646698955122e26e44ab88eb0dba41d44e089b7095e18d4804817912b53996aeb90bb27d226ec1728f4b1902399436e90e2a0ab0b6c7b147ed838615043f6900785b61da23f6c901265a0c8e48081c30fda14f458c912d139a320415d83229fcf276450a89ef12da269c18e8e34864726dc9bd89b51a8e0c8a3f6c901012217648a587ec99a737644da47edac4e06ec4e081db138e27344dd8dd712ae23ac4aa891726ce454c4af8fe720aa))) (q (ReplayFast.packedGroup 6 0x195c0ab84e7001a002432a854f1a0215d40d2865b08661a2a7cecf9d2031370e891873195720244a168f6928650c2e083873115910c06048830b195a0c2c0db8300877b0694345430186160ef41808e1d0536024432b8383020a370c6888ee3834e0c5a688cdcd1a22372e0168dca9b870c2c18080910dfa379a185c09106022ae418587071c4e1a1c2c4841926390c2e18083bd0122195c9918e1d291e024432b838306152fee8ac85d7042e04e4865430186022fec0488cad834a2ee2103c207062d2fee1de8bfb060132a601e935c97f72ae4a558753295e003a398d50319590c061de8bfb0536003418080910cae0e0c3f08ca909ce1d8c39890c7086a107a398c0910cae04141c1829b06d6084c18b86bd08a6428c6f386d5139a4d7c3cd8951128226dc4e594150e6132a66678dc297f70ef4a548301077a024432b830b218e2ae40828ccf1dc616241f08aae861704147b4800f09de0c2a32bcd77174a2b94344430b999e160c2c48dcd08de116c2eb800f026e0a748b0917486030ef4048830b05361d4c1808bf90d122e94082865697f3095438f465781220ef4185829b0ea60c040d58317156616ec0584301860249743c8430ba956003c2768753061616246549140877b024432b83bd09ce2fcc89190e322090ef632b8e1d29f602441de803b007a1c1c5dc91350d0e1064246800f0536073c5fd8bf91a7d0ef670e94fb012246443ea90e30536309401f810506261d9417083bd2345438e3ea8e1d29f60244871800f09da32848ac9165234300fc13c91998e121ce28c8c091220a0a6c612803f020a460e0d38318a28b02b40cc51059c3a53ec04890e3001e13b46508aa907c251dc2c4870901fe1a242eb824508e61cea650c5810b0604146508d76955338748ac80910d161a1c0078709153e13b410b8105199e373418a46578122195c5b494fb1552139c882803b083a149429685410155441604886571552139c5b494fb224648dc88290c69553024432b8b6929f62aa48a2803d22b22ee48c181a508ea085ca4b51838e22379c3438419001d45168a280910cae2da4a7d8aa922a7431c1ed8475155e003c8f68d94a28b024432b910596d2438a5f4c7cb16cd2aa655480911772389c5f44aa981222aa42768ac9220a003c32a80b101fe06d46a851059552195c8828ac901223e7480c8ab695532b240488581155246448a0c3e1218d2aa632b8ac921aa2aa41a0912f9ad2003a882c7cb225d438e7ce942ca18f1a2c34382530e3d41de0e8868aa0334f6c6f34ff3881e46d27c4c6d914313bbe7778a4a9cab1a240e981ab286d23fe2dd8ab3156a082c47f4d778d162a7c3434d5f883e2a0400746578122195c27391230ea60a7400792370d161a1c87191b503a2125c22d871e8caf024432b87e129f6357c01e8bb91c4e35dc588c1a5162135de3b287630ab22fa416d961d1b9a35da6afc6570fc21d94a7d876b1d9a357c17282952c0e1d4a6afc6570fc253ec6af876a99430f84007476b81221d8c2ac961d0caa0fac3b546578122195c5dc8e27007a02546508be89c4f125c6c4c4930d0d32862dd8ab31aed2fa6564858109da570a5dcc68909361a2a32bc657158a2ad42bb8f4a958b1e4440fc3f11565195e04880950cae02442dd876b87ee4b7c8da465795923fa432ad2df0323570c34540b18b0a11b4688409583663f1c5648fe9001d024605880950f7a410404a80b10c0602447e1838d1f561ef43d48b510aa62b5424b849129b64b6c2768c20825356dc50240b1812a02c459b8095016217fc04884e70bfe45a48918129081a50ca094c4e70bfe070c8b485391ca243f4863933e816302543aa8191016204a440f89990fae0b5c3b540b1812a02c43eb9041032102c604a81910a9e2bc4058864b852a0f0ea428752816302c404a81c31396423c9618ac5072200ec390860526a64cfc65040b1816202540e183c3032102c605881910c9600e40578d5f09de0a7408380651fe64582325c191012a02c40e1864b0caa00fc30094fb1abd19560e1854f0c0a0414a7d80ad02ce1d8c32a83f12995192e32b803f0c02192a32bc6051f3902c604a81910162195a3b3c29d1771195e0e183c28c97116483b9361267d0f0e1e183e711da50fa1e1c3e7155e23b48a08368816302542a7801b0ece0b8c3e48351007242e432594fb01624aa21a8c287036607620c8c0950eaa0d440c88129103e2fa44cc419186a2064457b819106a2195c1c18381012a1f4c1e1803e8e7f12ec300873f04fe0ed499f865e8caf0d440c8865704f202543e98c2b2a5a36243b1465786a2064472a80950fa6389c00f86572c021c8c1e1c4bb0c0237043e9827f267e197c1e187649cab0d440c880950fa6389c00f86570e6e12fc8f6873904fe23b40df829b0621195e3e982df0cae46626dfc7d30e7136361228738994304145649421299636fc35c4c518eda44125fcc283044608ac18843bfa67e52721c9c4bf0c9a532a0c8c09506a21f4c0c886010c0a0e4c628803f1caa0efc65080ff283600c425f8bf91855328614a8c9f0632428c1218c2a98a302545708350877f3fd4690439386a202540c886050c0200fc13b87d30e8219043b1419186a202543e98393077e00f425d839118a22b840c8933f037a3282628c4bb0fa61d9c0c8933f04fa37020c8c65f29ba) (q (ReplayFast.packedGroup 6 0xfc5ee8dcd8206584a6dfc94f19b933ee49484e1129e387a66fc00b001a0a7c49e4919807e2a7c66f43619f5a0e3c5d2914680ff1e9c3dd87b30f7a2dac2ec86130c2e18643d183610a9a361c4e5891913ea27bc4ce83f3139e13844f384af1e4a162c283937707ba01fc9ce8504923327041f98d870a9a138467d87531232141c03f9387053d33ee6c3917d066233ea6c3c54d200d33ee2a684e11386271c4dc89bd0d2612bc201908f2be61d4c48c8289216a141c4cc80671e590d863d387bd09c22dac3d986170c321e8c6c389190ea633ec0cb93870d6e114c2bf86190c2e00fca5f800f27320d8402b93d89b0f1e9c3dd87b324e92b063d387bb211d23de2a48b188f4f1e9c47b90970e8e2b0447b4ca5994a18d23d3c8f716d613843d387ad0f521c5c3b1838f02ba2f7628085828f4f23dc30b861917ba2dac30c88f70f4e45441c74ac19b0e2b043d44d878e2a2b5266ec3ed265523de27088f70c2e1eb43d4849725b623dc30b8b6b2962573247bcd8711ee1c748e387a891ef23dc2a68d0491ef361c66e8d8716d613846df8dcd18e223dc1c787a702ba33646244dcd96d6361c6df876505ca23dc1c787a72c1136fe56d87ab0c320e3a6c3cd870e1a348445f4d87989e49d2699c617175932b6656803e96d72dac270960c96d713843df8cad1c3e1d4c0308b6b0ec614047cd4b6b9e2a00fc30b8b6a9a231a546994cad8f7e18648444ca18e26424a64dc41f1aed2d4e0df802f07ed2ade71383e11aed18ae38986be8aeb02440ac8575007618641c6810521623eac92c8fc30f6653ec315800d05361d4c189831909ce34440d58349228a4c5420f868a8c5704141c68619007200ec5a9862b09da0a542c18d1122b241b22bac159156e185c0488ca1193600fc1c5857499430a6c01f8ad50e36395264dc159156e185c048800f07b635da5cec38b23e12b4e38d800f081e1a1a55bcab702b202445c38b9d15a52feeaa08194973b02440ac8b87001213bc0838ac9007e162438c84590896341c5fd4b878716463a569c09115a632b401f4ad382b202440078ad30cae463c01f4ad38e3210643434ab782b202443de86031f862eb4569476785061cea182cdcb1b9a52d20e1cab51b9905660e1824902b21f5418286050c2a1d9c3a887630eca36bc17083bb23da35b42ac476783860c14302809102b2092430a8d8702ca041401c87670dfa509c7f24767812209240ac83050072070c3028615020a05946c3876722462aa601c800f053a18aa3b3c7d5001a0754345840f089f1d8c76b876483db309401f415983860c140828165089e509c55c81c304920c140b28105089e509c0ac81630c2a18140488753053a003c22d8eb507ce0f6c5b4868b236a0b7c1f5876923da175c2ac83c5026e07b406c46458eda326c3cc444f83860c140b2810500720244322862b0ea2113a322c03900761c7c14d8e54889f070c182809100720594082862b155e0a74124803b218e0f848a98eb4860b070c0488301007e195c5fc83050ea2508a182d1230122070c1808657007e2fe43b382451aee09240078dc307c21f5c18283cb0c8a1d8a182c24923da16bca2485868493070c04883050602092414d8c25007e04140b29182849302440e183050602387455c8ccf089e1bf48c4926d01fe092465094f48fdb26f495085108493195c124803e889f02441828ab9199e38740e1844f007218140828ca1001e1fb41f08eb522b2373410b8fb68fdb02440e18305089e04140b28e1d1572333c650860506022aa43b5ceaf0b0d113e1808657089e003c01f857597f21d9a227c301001600fc6e18709048a36fa182c1c3012215d4182829b0ea615f46fe803902ca509c38f8e54860b52ac55b876b295615d40e18305020a0594007844f11fe2e1a227c76b0aea0c1404894ab001e00e438f90c70d120f840ea8fc71d690c1604881c329561d4c007803f060a188c91b913128b61fb456b8315156a113c55947eda95615cc81643058f9216c45ce8ab3060a113e22785868ed715d40e180910ed61d442be87ed1bfa00e40b28319284e06ac38f86889bfb00fc106865706311fb655c876ba24615d40e180910fda1f843a9829d001e370c30a83e70ed5370e31192371aed32860b181651bf918ae31583188fdb02442ba81c30c0a35dc32b943517f21d9c3f642498e26084435f876728d5091612482450d112fe6125824f0d1115d60e180910603126424e868683870c040488cad03850efe7c48a1a86030c0404881c3157200f45dc8e270b024cfc0dc81d48757288496a8a3087270dd401b41c3860202440e187d30aea0efc004800d0536309401f81051892139c3b287630a9e154c1c98d5f083e1a2c0d5831706320eac0ab82e50cbe16bc85143bf860202440e1857515720c2c00783bf19422fe4a3b83e11b852fe63e9827317f2306a6e1c09103862ae418085750616003c34387091a1e51da5fcc64d0ec515d63e986fd1d56462481c83bf09ce2fe20e1c301012215d46e1800d1f3a139c0e187d7218e2fe63b1854f083d070e6e185750122070c14d81a5034e1a245fc831083873e7404884e71b8600342ba90c7083e0c042a7800d0012070cb0281b506d210cc99f81310cb53e768918dc38aea024455c90c706161fb2398ca090db2281a2bac3010e62370c04881c31f3a) (ReplayFast.packedGroup 6 0x33ac4e144a3876a180c72386170dfe15c480f40b7876a185c3018e4719d63cb430986190bb22ffc76880b7007e128c4f3899f1ca22742251c6ff136e1a5c3ab892f1732128c80389d5188a268a803c6970eae24e43fd892d17ae24d4452892f1282100c61d842b0e8a1284a03873b24121e0c31682591c120ea2251c757125e2e644ec8c45134d02de5248a0d13f228bc01f89e313621a5c2018d43045e2ff4160831d05160c9449a8b8f00862294215842d094602dc4614ed193e226a44ed8e519eae2ff22b8d1cf0b6a15c426186bb04461cea723c07f1392387e309860314fb33ac53e89c299f704d48a34a7d93721a5c53e4bff9cae2b0a1daccfb19d613841da85ad0b0243f49c783b517fe138467d85ad0b02401c9c687c509c216b42c087af0e7e343a63dc5471c8d311e348869714112ffe2708cfb076a16b42c08ceb00fe2ffc9df4c0d837a00c25ffcbff0976343a5ffc7c1167216b4946865f0a8e53721dac3b500fe27221dac3b51ca22ffc1da91cf043216dc2c58cfb19d6303470f95bb0a6a311c63d9339128a2e443ab81b920e9311e5298a49141a296c4d889e312ee2e5c163892f126a24dc5cc891711f623ac6238e9b18f6298274dc697095e1b5c64286c30da2323c54e8637154208c420081451511387e60683b50b6e33ec270838529f6448c70f4c0d876a2ffc67d8ceb181a1404add4c0d876a16dc5ff85b5239e33ec6758e9b09c2303274dc07f09c21f946868e9b0f5a45245729359092e14b429a8ed097ff2ffc1da8e51837a473a626c4a118992ffe1da85b71ca233ac2da91cf0b16401c37587c304fe5242375d2d30dd6501c4a28b910eae1d6caa5869713ce0b044cf46eba5a6294c5248a2f141a296c4fc89b113c6199434b8bfd080624bc49a893911f61fec646867f0dd62ffa728c3b50b6a473c67d84e1200e30361f681b5001e041c18590510b12122c39d82230456432a1daccfb19d613842c0858321fa394403f915109c233ec2c1858122a6455c3e192670a0a343c9d48c0d0a0e0ebc14083b50abe459601080d8a2af454c2708cfb0b02343c7d69392a2a733ec2709317036a50ea8a8cceb09c233ec2c090fd0b0639448034dc58d2237128a3c031045a1e42728d3d51ca145061c587b0a00f01fc803506d82e241ba67dccfb0c06185c8a085b50986473c561870d20d94516871803ea28333ec2708f9b07da0fd430c8617007e180c30b84c30e1a1cec139803101fa583a898d2d314a629245178a0d14b6278c4d889f908061a5c332910597fa24bc49a892d127223ec7b787fb17fe19fa72ac2c11ca92ffe3748bfea1c71c34191c7c3064541b6139873a841b0a6c01f820d15aa0c42803cceb277d371634e8a049abf06d40074cfb80fe33ac30993be99d733ac3098cfb24b2357c9908dc50a02590270eca4913c627e47a189b09b8b49642708a910b06057432b4d5f8e1e184c5c38dc52ad533ee675861309c2357c3828d6317e633ec32b4d5f99d6184c2708d5f1b0e387482f91b30a02149a70ec4e12721357e6758d5f0c2601fc6b195631c3a16dc7d587e507123b5e91186869c3b358c27086130b02160c803815d1c4e00fa6afc61309c24dc459c938f02b6107420d8ae31cba2b546b14ceb89c233ac6af85ad0c062ce454890d524b2057420f8ba52271357e675870f1c3a3b5c6af948f205b4b7c3434ed799d6361c70e925926421c3c2708a911dad357e38787a924b201fc2db8dc51f5634943f24d4d9a9a44e2675cd8709c238746af8ceb0b5a41b26afc705205a1ea2675d0e309c21d4c70e8d8700fe3eac82f85810b1216e40308ceb00760fb496f8d5f221a1a2a871ce1d09c216dc836c58120bf389c6875039a3f61d6a816c7c319f61ec45ee8656a03338245964cfb807633ea803c4e10b0200f46874fab8e36463c7cec7a9070e1f927c4c7c321093cb63da8c4e9e331c6c8494e1d87da387213ec27d0e75395619883249a8b47b41884b6b94b2290c6428a0680ff0fcc03f84e116d6184c57391fd083a106c72a8e5d0e1e1d4c92c805d001e35149c34e5da366117c624802d22ad395603f861323fa106c20e84e122463974185800e96d701fc5b58e550e1e397478c86170c3200fc96f945b0d713c66387925917ba4c8476bc41f0d0d397627087532246395c14e85fd001e2b0c72e4e5580fe2dac27087531b0e0fb470e8bdd18924b7c64d80610d1600e46af910c9c3b185c30c8c9a9bfb015c14f4d8789c236063a99123053a387a6b7c295068e089418b4cfb8f620574624858919af0f843434bdd8e3246ea560c70515b5108e21190fe8f4f0af44ad407f8f4e1ecc4e5807f0f4e1ecc82f8ac08a63065409781330a0d0d861b58d6e80ff138403f836117ba2b9c8fe95c5014e02948d983e10a6200fc007846d08be1c5c9c34bdd96d626dc4da83610a9a1da417187a70f7a2dac3dd87b31b0e26644e589c107e641d415d84e1138e270c4dc84af06624dec4de8f1924aa22842c58d8086c31e9c3d989cb07e601fc2708cfb17ba0d843a98dcd1bf90d8603f8b6b0f4e007c5ee83610f6233ecac4801f09c2335c24b949f0b01335e270891919ae1d8495b949f0a0d0d861b0815d1bfb06e4617436189c20d843b081b9185e473c9714bdd99f61e9c3dd807f16d6138484782e50ed21d4c79387170e2a)))) (q (q (ReplayFast.packedGroup 6 0x1d5c4978937128223ac3c28631066605c4848405795b20c1403280112abe184c08386190bb20e843ad82bb071640e40dd805687431334497892d163a2f5c7ce902326f90c16309810700ca08bc2ec830506ca15f447a913125a61bac1d0947f2aea4e9c2cf84cd08061994a9088b891eb004438687b50e72091c823457d942a284450c929d13d2285c4e989fd13421df434b840322090c1608380110c26176403289bb025e0c1452c8a47145a29445058a6528e24eac2cf8d85202d0c160328011025e184c18283a1934627ac1d09062860b0c141ebca6b0eb50c160088065025e17643098107137624bc4968bd7060a3e721d0c9a313d6506483c8a2e860b184c2ec84cd19324df2097c38b15ae3162083c0650c26004438686190c2e1764612913b0cae35dc82383f9060a0f5c569810725a64dec4dd81331c1228b44d783a1025d0c1630b86130c32065696f8d76826724bc496894117ae3d7cab0412f899a233c80c89c8820f002c032838b020e0a74823830522c1015e010855721720654093812f0262482c47a83128023004403280910e36186430b86130d0e15f432b868923e207440e987b315724b7c21b84350ea62b4c1f8876900ba018402b82e52796036c09985d6971f1ecc4e5457d80ca024438d86190c2e184c1eb902c80232e3c30980651f420d941c5857d199e00427d0c613137a2e3c7d090119e96271a7d0c9c5171e496c5c78ad9099a17643ab892d17ae144c49b88eb1ebe0044150822f1382270c4db90731f6626d41c58fa09f6710142668757125e1df4467829305221f9c7b98821013601d49554fa1852a15f43a94f199ede24b453d4b8f939200445c78e2f938e1c6c30c86170d3a1a7c1eb8f1913052e3e30989bd15b21d5c49dc92d17ae17647af83f90c32185c6bb48f580ba24ea1ebc68903a635dc55c840f24ad00464e489c70c2623d400883d7144e27544d1947513d50f5e032861311ea00447d085d9099a4f241eb8a790d2229344f8954b13b60c745fe8b8f05161df458f892f125a233c5cc8bd70cd619b41538e2f1d8d0f5e00888f500ca184c7d084cd279217643ab892d17ae3d7c4cc85d917ae3b1c11783d713e629344ee82c1063a101c1458b1f171e0c9403588c287af17645eb8ec7099a0f5c332953113690f5e26689f12a96276c18e8b8f051654c458f832507ae19b4717c06b1c5d3e8650a8a1113d22684536945313a53d2e34889c29c6318bc9b68e30802300441c5857d1e952b6603289ba91eb272438d80650c26186430b85d90d1207446bb8e0907f21fb64968bd70fd9004603286130bb2155c56c8fb306ca401c47a8757126a24b449b88a511f62f5c94f88eb25e64abca268f9d26fe0b0418e828b1f424044192847d190a12bc03384f50c6a10c48e581690022289c4b790e11d8d404650286652ae5094612886889f671c6c7d94ad98c262b6438d93be95b30e2c2be87ab0fca2b5c56c81072795401e6239005940a1a745274ad987161eac3f28ad70afa401256bcab50ae62b5a2bec7510afa2b62802c7e5200a161c3a9829b2022003a802d4510fc93ece30b861320593e865088a1b13fa3ecc50b4f9d9482285450193ab14493cb649789411396266465389b49e4700e401e865724b114c629880da81ab0f2c06a83c69da312e439b4dc99b921622704ce090eb53b2681c89c89d071c5c35c4e51807611648ad4e479f3a1ec270fd3a3133101961f980649b93124c1f08c489abf0b746e44ceb871654ba59ccfa120092a4e49789412672272a3c6ccd908bd15fe36b89c2841b428c10644a394b6278ca9889b0876b34643c8407f9382257cae089b680cb01fc4e483b500ca128c2d690d5167213842bf91930206357a2bfc3b509c2128c2d68a91275a128c27080650b5a160459c83b51522114c86a939e894701941da84a30dfe15fc3c6948f037a36c4a31939f185d1e36270803b0f1a473c2da84c314fb08a439d457f894615fc1da86ff14f91e3686a878c94fb523c74286b90e76416c13b88ec8aff0ed403290a0894701941da8ceb09c2128c2bf8a7d2b762a4c01d850117fd2a4e1da806519d6138454995ba97ff43542c1842102b62c32549c03f0a022a42483c12105551e362c08ec90b0515fe25183b500ca48042bf878d0e2a3c8a3c6c3b500ca48042bf807f1a1915fe2db8a928ae3204c7b344a3894601941da8717070e1ec2251c07f00ca0ed438b958709c216dc1fa95a080cb019403f84a3158615c48718a5e8ae301fc2518a0b0c06291c2578ceb14a21a4c1da8ac31cae27843098a2d080608bc03280b714ca176421588a1113e22944a08bd71ede23a47b385170dbe241c31a44a380ca186430b91451c3d02de3dc8b6080cb01fc1da86170c06391c37f8ceb00ca2b0c9898f2d14ca15c430986190bb202dc80f951b265502de52884a3141628b420180b7148d128e505869b132609dc742873a816f27844d7828b13ee0c8450584a310de223c4748947268a02dc215863511422bbc1cd957a8947229421584a10f1a1cea05bc9f7094218b439d920904b2264c74183a880cb185c05b861917fe128c3ab8065007d128e34b86990376260a032cbff13721a5c3098935114a13841da86191c8e02dc5ff84a30dfe546c0078299010a26f42ec84031a8610ac04b84a100ca1cec2bf94ea97ff) (q (ReplayFast.packedGroup 6 0x178e5bb89b4825f00441c5812f0e1a1ec2097c0511cae00942f1812f29ad178e02880251cae2b642f186171cae271230bc757125e2504a6b8b1d099a0bbc9258a612826403c80b8c5f1f960a8c36391d48bc70144008838b072a4872028c01100ae014460b89b68a1f0e2c1ebc7b90f59015e386805680a3004402884b307ae271a259c039007a1c5c6d89387273248949cf8ab918710f5e0328509004a2b640288365138208bc4e189b5138a0c8e2668a7b125a2f5c49b88eb126a23ec48b86910cca1b5c8e58c8f15f6184c28990731f65014602889c882670a541a5832280a3009402880f381e6311c348869902662642079ca4f0d3a1a7c5028133131901461c580112282093c85386d515b2395c1778025045e158c3ab892f126a24e458e891711f60f5c25993430c2e291452b89ad0bce178c33292a7191a381c406867b141220fc287813301e6014474989908c2f395c4e28757126a245c47d84cd125a2f5c117866515f62704309c5e7151243a4313821f1d5112ce1178a4d1482293c4d485e70bc6381c23e8a050266263478386c51be911f636190c487af395c4e289c70a122b643ab893711d6009472b838b126a27048398011072a450436a824f214e29ac48b8b91045e4efc099897d1e0e1b14466936d1be90e866fa8f0680af1ed4690805686472ce46758ab482673f1c56240578e1a1ed43d740258e360044128918e80232b0c30989bd064601942ec8613045e004472b8717004a024409988bf20921efc3d98ad900ae26dc43e89c080af273c4ea868707f23d7c5ec88e700ad0c8e008802500ca02440998b8f209104ce03280910c32185c32b40258c2626f456c80111cae04cc0128c170e2e17644e08323072a08bc4e589b50ee646c4126c59f125e24b449b8b91163a2f5c4758cef18be3d7c763862f0c6211ec1eb413380221c5c5fc86b8804b019430980250022395c4dd89bd074226da097c691138d041ea0a8b7680af27644ef89e327ca41cc71840258022015c0088e570c26019401283650e2e186430b810729924e1c9cc8a7915722ad43a9879105120c6c5358b3c820f2b6401289b7020e184c4de80650bb2184c11780111cae0d943ab892d17ae26d449c87fb125e2e6438b89c11386101c3198ec726f629ac4cc831d08fa0a9c7628f111185041e03285d90c26004472b83650fda1d5a05aca710eb5015e38b87b5049900964e480110e2e00946508bf90d12382435f81d32981009656c8613137a00444968bd70e2e17647af83f91a9900460328011004a02443df9084804b0044309806500ae00941b2813321c63e8a012c01121c6184c0128a29002228ac60b9238804b0044871805700ca00441ca822f0bb2041c212812f0dd602d45228a5728562984527876f0cca1e3c34c89910fd62314472892f1d8e3d7c318862f0eb6101c0a080bb0fe23a8c45a802509651fae2668b1d1282403c62f9017054606ec53c478f899a1d5c4978935125a24dc5c88b1d11f62f5c4758cef18be2bec76383d70c6102d61ca924b14862934aba8a7b125e24b449b8b1d17ae23ac62f8ec71ebe18c405a840702823842375cc17002104ce3dc8387068a2b5c3c7412f80ca286450d8c171b05041e02b80650c2600442ec812f182e041c0998a09149e1a5ca9d41338d824b32097ca191436285c53689fd0dae100c78c40578c2600447c49087242600448438f891f46015c008871b1f1224ec3ad87571c5e1a240e88e04820f295caba8b6a80af019400890871f124ab2008c0110e1a015c45f87bb1a41015e30989bd020e184c032805706ca176447a812f137604cc3ab89c30d320e84251c1bb13010e864e089cb10fa26d2099d2d3125e24b4099894117ae476c76383a1148627cc4ee887d14b50e862028b1d1282133433288cf00961fac1d043d7828202d475143a193de2764524955b0522439c2d38a94825f019447a81070c26015c1b285d9074213341eb892f125a25048ed812f148627744d5900114b504be9698665094604bc106c59f280d04be4d3953113b1015e02b84250c26041c00880650e4a08bc2ec812f1172296452389f714a2287453286650ede1bac10689ae8dd7167c5288a2d186a25144a48bd92b2a23ac3758f5e91730194008812f00ae184c45c8a2913d65064517876f16c608344d148b980ae22e4106c6190c2e0fc40de820d179d22e61eb80650bb20044083812f074224bc58e89c12046004409789ca8dd71014203828f051a3dcc3f3936d02e222cc2ce90b68743285450c929d13d2285c4d08a1f06620b045fe876f125e24b45c886c90d8e2e645eb8cef100e0c1440d8511051e0a34199c4050fcd0c163a682a480af041c032861300220c14aaf805706ca0ccc51389ff2ac21a5c65a43338ac601942ec8613020e0044182955f00ae0d9419984cd07421d5c2be89c30d2e279c4e8887d141915f6520869714050e86497892d12822f5ca878c3b23b50cce9698a15142228644f48a1713a627f450f83210d2e350c2018757125e24b45c8887917ae3dbc67793b50d561b243a682fb1f2e3d6a02bc011060a557c0838613045e176456c805714b2291c51689f714a2282c532859f27561dbc4628bd91282239c3c2936d0666424202bc06500220c14aaf81070c2608bc2ec8057144e289451489eb13fe506451786970ede) (ReplayFast.packedGroup 6 0x66c273803f00ca4964990816123162c342dd841507ed02560288011004a00fc2518d6301e60d34032801100a20094273803f094602543d68d6304ca1c743e180f313764b4c5df840d1cba312429381030a7e003c81c894f125e4dec4e589411732501c2cf8fe684cb00440288025007e128c04a8265244e49d2251c4e702c205746e48b0c812b00940288d630022409c38e87ad0f7203cc273803f00ca128c72e8c49161a149ca8f810301f2105491b85610bce024c04a93ba8bcf0a5c6b044a3804a01446b18011204e1c74079841b069b4e34269419b89ce537c105834d21962a64965912e81e700949658011004a01446b1803f020a139c9c6858880a3272402885fd137a00940798d2500ca01440cd80f31396004401284a3137615dc30c45e38d9a531c7d444a39a4a4962079c19b137a03cc03289c31376272c4e08c99125e128a079c05101e60094387919a8aff1ec47ff87ac8aef1f0c9de450f94d61d6c4978941139627042cf85e3136d12ce0d581d48337066c4de43a19eae1d6a0cdc05101e6019460b94c926f629ac3ad892f163a2e644dd8c6b0b161e4418d95a281e703cc028801103360d9638a948f1a19066e56a819a864749ac2eb419b81e61d1c02840f380a2009400880f30e2a2b5401f8f69020a509c00788ff159103ce008802501e61ec401f84591c510146032801100a2066c1d084b306ca0c8c7d143a1937a0e84259805115b2272c4e284cd0c2e1d5c4e186650d3227044be89b503763e9c4cc41d9834a0762259c01103360e1428784b3138d143e028819b24920e140088a5b24962984259c7c30f590e861d0819b00220c8c84743a180a2272a19ec0f105f50c8e38287c30f51066e0cd89c884cb1ec43d687050fc9066e4de806500a22b644e589b713822714a0a876f16c6266464c809d925e1e3c3ad4051982e014202dc225042d01464e489c5137a016c0288ad9013a270c4e389b50cca557c3be813394d64dec8e9409d80b655dc4e3405b938a0144032856300b626f44dd8f4b099a1d5c4978935125a240c47d8bd71382270c36b866526862bec4db89b50efa233c1498291000e22bc22281fb0645016e4de80511e96027402889b714ee01943af892f126a23ec4968bd71376270426689390ff6245c58e82a105de1e043c989c30dae199457d84b31f9a04cc02d934682671d7c4978b1d12721fec7e68935122e24dc4758613026605c41d041339c1e0e9c1328ec2813b26dc0288f4b00a229ac008875b126a23ec4968ad913822f5c48b82ef004a1e4c0998477067a12cc4cc875b125e2c7449c87fb1f9a24d423b88fb138619949a1809d0d861b1483794a30d4a3b7204ec75b125e2c7449c87fb1f9a11dc266893711d624b45eb80330bce05c49b68ec71c1e0e9c2c5809d04ca2b249ba819b25b112ce4e18a9d047a184c763814d06fd0e8654486c31c7d0cf6028857e82671c9438e803f01e70e343d84051982e004467089c7139229dc4db80f315b21d6c49c87fb125e2c74008802500a22f7401f8133137a0cf40dd897d04ce1a94635433d812a394c4cc41338eb624dc4758935122e24bc5cc8b1d027a00445ee836b13820db43d889bd138a1b5409981bb12fa1a7c78386c5094e37d43099072826704f404a899912fa381c75383a081e701444da40959f8e02c407c83b5228d01460088ce1004a0194028836b071a425c3d2803f226a11dc04a864b1392271c083855705ce26ec4db80f31389041e34e869f130503ce70489390ff624bc58e8a6b05de1e0408389a301e625ea083ca6b1c1224e43fd8935122e24bc58e8021020e00cc36d825f0e660e8c1d38fd10d861b1418d81690f2242e42c58aa1108a04cc257830b82f22592099ca25187e05f2083ca6b1c1224e43fd89c112fa099c92383a71fa20cb40b88a890d862a82079cfcd248e016e36186c506790146028805b158a15dc55a405b80a213bc27680110f621c6432a405180221ec438c8025224600fc0828aa907ba1622012c06500a20094048405780163172028c9c900ae1c5c02889bd2586358a02bc01100b64f3c09989c3094603cc02b80650022016c9e7892f128226d44e58107136d04ce02889bd00b61c341288d6280b7271c079805700223eac91f8051137a391c01e86d509ce535c3488a7b125e24d44a088fb1ae604cc020805b161a0fe4a4d867b1ece199cac54133802200f40798051137a00e42738d0f22b5015e00880f300ae12cc4e389c5004a46c407987eb004a3d2c49a88fb002200f401c89c3191e0fe46878c0e81e701441c580f30e1a358c4de40f3938e03cc72b93de81e718cc56c801102662e1c02b850f0716395c01c803d14d627043ad892f126a24dc58e891711f623ac3f584e71ac60c2c36a912301e6003c62e812f043200bc8f5858b037213f44cc80730fda271c4db900913711fb64c789911d36260a3f5c051137918ce0088133170e015c287838b1cae01445138a4113e2552c6b1875b0daa24d448b803d09ce0c2c5278039224603cc0078c5d140a04bc80481b9131904be55a949c80a32724012806500a2004409789bb0c664f3c4e189cb1382167c4da84a30dd624ba251c7570eb61a6453584a30f1f06ec53746eb9282586a319c06500a200944dd89c31396271c53d86178c2e24ba30cc617125e46c230bcc991381))) (q (q (ReplayFast.packedGroup 6 0x4262224ce2708bd05ce1d183a504b605ca0f8c1b91aa1028e00d82dd089200fc0dc801b05ba498c1f8803116220b7403d80a283b30b7400d81d903e1132630f80110c45128e0c48db88937133c2668a228893074413a81f0875b22ec930434f8b1a0d3a1b2c03d007209d40f88ba507890d466c589ca8147028c0c18d7a80d30b1c1478068869f446c497434d892212743304323836e080627184e5001d06c616b8df083370d5459d415b8f92231a099c5c51ed504be92685268223376c5f2940881fb0cc41338ff9074503ce29285290c36187402e800f007e1c5c49540e98e2a1c3c21040b18b6e17044eb85df13b10296ac7922480cb06dc0ea40518022184420a90c680932734008c0510092004430187bd00ca024469980d31959014600880491f86180c3de80650122034c2ba8f911a6647743b1905f0162153c2c485af09da0fda024c9c900a2004430180a5229a014405280490022180cab389c681a3248c39c404980a202942b180650022180c67c80e901a203cc0248f15026503ce008860309ce36940cc803f02c205745ca8b0d0b1214dc87e40e981a23baa052c05100221f14052803b007a392c1c7901c814b00443e0805101e6271c00887c10f8a1edc775860300ca158c02484e701d246cc22d89cb136e26d44e183210d2203f401f87171ac60dac052894116ee162c2c1938727d50296445892f299a029453f40fd89ce004430180a702b64a3c2c1892f0b1647d2052ca6b23f602940d840e98022180c5ca8b0d0a6e193c86a842080931a9c3128793139626f44db89b5138626ec950877306421a4453d892f126a24b44a088fb17ae1b342f186cb21ce0d8c024874b05260a4457d87e7089254da024c8db10ba20e443c88cf0cce19a43f3820100923c84074851481e700443e089c700a200443e087c50f6e3bac301925906d61c3c4e589b7136a0c84079892f127255ec3fd937b03765332079c7c50eb60734791819a813b04fc088867680a32724008860300a2027407980fd0e161cfc3d740f3864600443018051013a03cc3c0956f24e90276028812f0022180c04e8da5094600fa04ec9c5025e027400889b70267560401f409d81e60c8c028812f069a26f400886030f5a01943c0839513764b4c7c889b5138619940999485072a004430185830b161bac04e434d81e6014400886030f521c148474323938a04bc07980510d8242c401f94b1138d099636386c91015070e4c082cf12c5066e15d803f14d647ec53789b9030a006c2a881b701c2038c1f3805283334cd46d2412f8022180c02880f30f0249d43868d210f5d03f684780f381a2272a069c71b0f510346ace8010812b4ca44cd405180221edc3e09274804b060ca20401180ca01442ba80250022024406892590e1e1ea43df8095071e4c8434480f301a64c7a079d1591dd21ae2069c1ab0d7103460328051012202540088ac124e902a61f0841e812b3594028c9c90022025402880d3236e02a4273806501a22db45488e5101fa0c8a068c01100a2025406991b70f5203443e18d63075a0ecc054803b09ce03cc5868525025e066429f8e49235e30a42c1858b05722a4c8d8419981520044028809501a646dc3d480d10f8604bc91f80f309a611542738b0d1ac60dac0cd80a5001e06dc93981b325a6272c83a9291179224ba097c051002203cc0698095236e1a1a079c0d301524b4c0088051012a46dc3d480d10f86358c1dc83b306d600ec27383f90822124c20e923f033616248d992b701b200840dd9273236224bc49a8bc911f6535c623949a81a702a404a801106ca014404a80a901a60e146b1870b24e9034e0288011015202540698d630f5a1c2c3f240d389ce004496d912308aa00940088065001e2b248ac821728fa070c86540a9982e0254028801101a2147c05440d1a36e3eb46b140a9982e025402880110076139c0328265161a149404b80d10a7e0d3c72480a881a3014400884e7012a09942928b0d004a448c0cc8c1715a2019407980d101a6029400792d9199e1154097858b14d6132410c875b0daa0d444978b1d138226ec27e89c714d61d6c49b88eb126a23ec48b9075069a266403989c51d3626e21a6c9f1140a40244c6426589ce126c24992db1ac5066620e87190d0d03ce0328561120102a681c8ac9126e2ad441a8d6f04c902560088051012a0094273803f01523c34079834d071215dc0cc925309a62d0c22d815b001e160c4a7858b1e5a46c20ccc05100220094273803f012a02a40328f0d01e60d341c485771ac61b540cc819b15b20fe42069257236224bc58e89410a1e179c2c589c70bfa1a4477b8b0e8bfb294c65389a88bcf139c2c1815b086a149a287c9df27ca25844ed899b0d2230f43a48b0e869b02540798011004a0144273803f01523c342bf836b264205840ae8b0d0b06108492b858b02062b6481c892f12722c744a087fb2a7e38744cc94070e8a30f20cdc0650ac256ea0cccf0d09ce01940538103161a2ffcac8842081e70254008802500a2139c01f80a91e1a4964990838915b2495c28740a9812a0044012805109ce00fc0cd80f301524c840b08b0d0a4e10d421040a98022009402880950336139c01f8065182e5324b138d6102060f9c1f881a92b42003c6e685bd01520662132ce711375040e0538fc881e700440128051012a) (ReplayFast.packedGroup 6 0x14a429185249c5306f45bd4e1d811a170c2834e1192f21b644b84d77860235da704c5df142937de1c183109be326fc6f5c58d138137362968527082a158252fc6d914bd372625f87369b8747b41c183ca9b7b28742cb8a3a9b6f197c32e84c10ab9362e20a9397248536163e290849b07088c1424d7b8f8218243d74d73960a376a331cf7d0cc535962a38b3a9ac740a457c90349ab31de43bf8d4d93f634ce00889ec9a43004435c8d118d6e467c01791969a1b160475a86431b8533ae3cc82410f392e0616e8b80996b56043de8f1518cf00fc306914c98bb1f2444d4beb82b626625bfc5ef29052c9e4e6906913792b263508b75114a31dc6db842c953727344db878f27ce4294a0048ff8bde410c47f450183d2140423a8dbc91371e2423a8bea89cb1cac1d4447b8a723e52211cfad0f5612743d6440b832e04ea042c2d7164d01f6205867118ba2d043e387b30f961f2403e8295069606ec042801d08f613948b08c9f0f221d4c005805905721d841c8803b08463082272c29518ba018c3a9447b852a43ec62e440b98ba0a5487d840b00fa25a45a087cb13d611ec51187c714561f2451287b31bfe31741a581bb010a261c5088cc10b1a018c3278c9f11de0dac95f440b96821f2c042840b136d021662e8b41052a0d2c2728085057206f43b08d350a0d102e03e8b410f921ecc62e847b1bfe2734020800b0f8e0bbc205836b24ae018c5bf447b98ba002c0048b410f6630c456490c115363aba205c9c1093626fc3bb902912a625444ab8bd9119623ac28889bb20e61634633936d0ad615a4318847b01de0f4c0bc883d12e6226c634840a98bb2eec5a087b3052a0d2c6188c5d20b132b61128d3498bb069c869800e986316dc0ac407d852a0d2c16d82b9010e426c2ba807d186208940188475177530c614a834b186130e63d989cc986347bc8534c1f9bee43fa60dcb1311263f7260bc8cb16263f72607c5df1ea10666304819897ff1d2c146828f000e3a4c40b86f30cf904ce3db8b7102661e2a490c77b12412fee34b8bed196d2fbe26a85ef1c4a14441e9844697cf0b047504be59daa3aca5eec58d099e2c925a1c75116852f3e5cb807117dd2f261408d54972b0a043ec8b92971f1e6c72c8ff096db13543bb85ef19752dae044818b01b52d0e1c28312967717042834b398a6e10542954b1188e211d432f4b0d9442167c5344ad993ce267c279862512ca2b4c00887b314022834a3f8f130ee22ecc61a4ad7848a4662291c52302c635da569ca0f133e279c279862512ca44f40ac8a01099e2b3e2c685df0fe52b1603784f8958710546418bab0922431a560cb9f1756029c56f4aa9a3c2141a54acb1d1e61000e3b88003008a48144088481088d2a4e3b88a6c952317942ed8a6d939a29ae00889be94cb137c6df4a5182ee04541d4494b9862255a49dc5910b1a272c48ac6231375228e4dc86930ce2257c4e084af12fa3adc4af89b90026076c4e089c30d26227c45488a511462c4c41b885b0ff623a449a8915290e272449e893b136e099c499817918ee3cfc804867900fe440c0e38d9b0dbe44040908aa2927b270c4e686dd0bbe1ddc3cc493b91422c7439289c11256423c4e5893b1376133c2c6819b2b3524ee3df8b608a3f147c688492b8f7e3c548a7908a8cf3099c34984af002605e431b88e711d22154451891718ee10bc33c86d092531db436e8693125217943a48cba925343245e549238d0e106c5d581a503d22d4a480c5451f1523fe3cc8ddb138a1b5414a8de711eb24f499548db94d2177c51e48cdab4e27ca463d11b118922e66f58a6889db13b4277800f039e3912457c3db183d21f651284cd14291fb62f78f5e8fd73b94008849a8f1f26dc85489ca8e3b0c5c188815d1fe91bae1b5831127cd126e375849b14211c6e4a8940080bf06dc02f871b07b61a1a38dc71b00bd1bae24d8d588c9f25a45128c7513d501964fc859713d1017e0dd871d00be1d8c60f80650a92153c3274065a422107c03281d51771193e0dd805f183e1d8c5f3871d086a1562032c2451835017e38e81bb037a017c01883f108e2193c38387092255017e02f8064869327a40bc896680bf1f4c3e3800f12520a643a984ef0b9a1c743dd91a900c6017c02c84cb03762bdc37587eb032e04ec1a4878e8fd70b6c98a8bfb22c91e3e1a88dff137658844e646eb801e24a414c875309de1c7403180590076107c3e987c706a217343dd8dff086a1bac3b482b3027605a44dd8631075a239a3bec03d05051d1e4e089b7139a272c4af8f3913691c7638e800e8e7f182c29c85268e3b13ac660471b8e1206ec1ed912880cb1a1c0dd868b0e120192375c7630fa62702327c6890e7609140ea464b8c121962309c64b0bb2184ca04858b1e9a39da309c6131295192e3b6853309be192c03385070b160442325d37b0c9622344368999136e3a444da464ba592376c4a9886d0c964dbc9b4464ba6f626641538331064e273a30bc6171bad188e1fa83ed0c46346c0dc81b3270918ce2e291ae8c4706e469a461fa2c20e4230cd3672802185e4ac86138ff6180e4e0899912be26dc7a289b4840f0a6c10345fd93b2274463e89de8bcf14cc26f8acf15cd171601d8163177e47f22bbd189241d147e44f8bd7207d14562a28f948a1f0ff42008a8a89c71f543b144d38f92)) (q (ReplayFast.packedGroup 6 0x2c7447288c1106e22f448b912d0c4611ec5f4864d0c2e02440dd88cd053a21a451c89ed12d628044d286d7206205e4257869319ca1b4431a86c31d0e1684242814f20dd21a6896895f17d2193458e88e50b1a39c44e3461986d6471214ec9f112de28d45278a1714823f3450288690b1a18620f7c47b13820a74311864d0c2e02445f4912d037624540f789c7136e26fc4af8999137224ec7898619978233920f7c6170376188c326809117d244b423d8c810a7a18640f7962507e2465c60f46198c9a18645714af58bbe35aa571cc391695233632689f3119a290c4b88a371356133c2c68f130fe62c742ef88e514ba18dc3d98b4b1cdd0a7614e95fc929725c451b8f13135521a64b78a351482396c4d446178c2e0a7443495fc9113073c57a48698c2e2224311847b225a1934274841b0d0e127483b887110d122263d98dce90e30fac77248699ff21c7c01d88888c2f2fa4896847b0c46142432686170d0e41dc5408a83093a589c0dd89b71ff24dec292852d19b2003c929805d241a35849f38fff25462c745cc8fe71822252c4dd461788f62704326862308f644b420a841b0376185c20e8689003e0a1c15d89bb26f6589c0d9800f008221a44af8c7f133121a64348b130c9a26ec9bd86d510e227d44b1899d13e62f746998ff090e326d443888eb082a19344dd937b18922b8c3d9861d0f5a0dac0088b291cba16344d24b2995d62e64445831d1d8a21c4594886910ee21b47a192a317420bd44b58fc312e2097c0fe858d11a6177476d4c4997323ffa30bc4150c46106c0dd81b31506003c20e912d08f61a140f4876520421da428e8e150f6614243268753053a0a2403093e7254631244db8fff163a2e647f38c111296382430b494ba01244f4257894b137d40264eb89d312c23c4c4cd4c119822567c4f24fff9116180a7fccdf928b13fc64fd8c652802177c0ac89ec85330a6491b91aa841b27e44a189e9041a27ba7e8d04919f205946f284c89c1338245094fcd946a133c50b4fc99402133c4fe4fc392ce133c4b54e3d9c7a26f2327c8eb0c9d3ed64d284cf13413ece01d80390e453eae4c789832526261a3c6c5870b0612543c646038c0627327d4d0470c1e409a7d3c7ab02ca1ea27d1c03f09921c3456d4fa1825a41ac18981af042d2bae8fc89dd0efe28da3e3ca270bde28d2326c7c70c9a1e243c5813904562baa326c7c70e821d8c3c4864d2bca10e4a484d8d84a636327cec9a718ea267224ec53d082a3d6424e85229a4f1efc4884d25a10a2ebc6928d269f2f063c3ec83ce9f231cec1e087368feb07343fa8bc69f1717bc7a84f899412281c9fc8fec850b0a5c142494b981e177c2c6894a9c2b36c47724c83934638542f28011136520be417911290ab215486c4c1f983e43fc292852b007646fa248c53d190610545d5849121fd3df620d92569147228c4df4f698b1a2622185c30b13cd3d6e1f580309e9b589471390649e9705942644f458b8e2dc2040c081001d3cfe238915e9e7310cc938460f8c1a183a796c4f122453c8e02a82b89e331a848044f1185b658c2786c49d09912b96572852a90af1a84164826706420dc442b8bd29dd72a0c6674285852a0a6497291a4848f0f241e7824705090e4635e962511da2acc1c887909dcb589c03e8ab30f224c1c1c88f468c1f183c01f4edd801a3912761d62511da3ace83284970d713a6e1008079842635fc8328d0080870324065804300f13a5e5dc92df0d15395e54187529b8f0a5418b4d7f8d72125c35e4ba78e22371a59ac33121b92b6620e830123f90a7614e90fa872315d42e6807d133227044dd85750b9a2cd43d987c71cae01f42c58ba7139a39dc56c84cf072227d43f9897295b33a5c4f643918aea162c2e6807d1cae2cd43e3839113762e9c3d989cd1cee133c3bb8ad9187a3a5c4b14ad9916e2c7458988e518fa2b643cc93dd0daa2eaa5d3d12d072315d42e68b350f66395c03e858b072226ec6ff8e9a87230b8c6bf8d710aea173459a87b31bfe1f1c2c589c1138e26fc4de89cd13722e9c63e415d862e0c440ae8390974f2e9c8214d7f937615d42e68b350f661f1c2c589c1138e26fc4de89c51cd624f459386d50d6e1a1c2379196966b2cd472b85750b9a01f42c589bb1afe3ed474dc9c1136e3a5e4df899912be133c3f94d7f938226ec59a8e570aea173403e858b1afe1d943b182e30ab135fe6bf895f136e26647d789bc9d2330f458e88e50fe64d9272cc9a513da28cc3f9896a9b9f2ebc56a8d27975e1eb48f88d26966b395c2ba85cd00fa162c2ec8e59134227a450a8a130bba177c2f085db144228443d487ad15aa2d2c7da8b35175e453c36a836b13fa259c50d8a1714321a4c67288e911de245c3fd847d065e373a72cc5d91cae15d42e6807d0b1639643d487ad04aa0dac1c6803f15a23a444e0849b1c2a3a5cb0e895e9d2f1d9415d8071187a26dc4608b1d02f220dc3fd88e5138e03140a78dcf0c6e0e9c197902e9d232d2c7da8e91099e26fa748d59b163a23944e3895f138239c64db8ce5137139764d6895d134e2674672899e9cb327342ba8e769caf15d45b485cc9ca715145bd850707da020a2b8c5eb0ae139460168dcb208a0c4a725c2132a69391e37983770f3538fe3ec956c9233199c74b4287850e00e448c4e31883638be29286070a47) (ReplayFast.packedGroup 6 0x64407e836b27ce07d41b481a702560c620fad5c3034e1c7434441918a822d4209fc0c705c23d8a063c421138206444e684e709be0f641c88421018e04fc36a83bf03ea284c3bb8e0909964d0447284799196437a09fca130eee38240fa8ba92681031e26584e709be06441ec84fb07221084063896b027e07d62c58fa506a104fe2738a0114722a0c265813f0366262209fc4af187a22f445286a11d6d031e2658a8309ce137c0c883d909f6108469e85df0b1a1fdc06381f512e5031e2ef858d0eee01c478988b711822c745898893106e23942b4856b0c5e18c463e8479027e26441618013018e39a46758e0d1c411fde3bb858d0bbe259478988b7163a2c4c4728a091cd231942fe8dd3140d13ee4d689a51342267c4d9858d0bbe07d60fa8c7c87230f64210819109be139c1c8899d135a25744d289a71342267c482858d19ca07bc473885512f50e4626584e709be064421083d910e20e443fb81ef09f51fde1a887f70ffe28823fbc351234e1fdc43785df11b627b4827896a90df245443789631d2227d2437c7f3186a2b744b947f786a227a47048a1f2682324461a44fb855e137c0c883d910e20e4427384eb09d21d4426595c309f641d4345851b19e513ee27d8a21147e25e453189fb124e3c4a27dc1990fee27a44b189ed13ea163427d47f78fee28e44b98acf14351fde3fb8967077e24744c247f7895e21bc038896b12b638442c685df0fee3c62437c86f116e2304589889310e60ab418d831d124e25ac4b0858d1fb9249e58e88e5117a2dd42578ce317a63da2437c4f910de163436c896b1312247678c891d17a521c621089c087b310840c884df1506139c3a884cb0c9a469c1a88871120a0f644f7896d142a28cc5248c3500e2435a1ecc64d120a0d448d3892713d2259c5108e09143e0f6461a49278c9a24141a887ff124e27e44bb88db0fe51ffe4bc89fb0ffe2ecc61e49278c9a241449385df13da452c4b549278c9a0d4472c84f70c9a0d448d388b71176224c4a2856b124e1e14072831b1dc524161a8895d134a269c4d089b30bbe3e74451cf3311cd21c621084e709be19341a88191234e13ac2748a83099657a4271851b2b861a2c43889a5134e26844d989a90bbe31e48b78d6b1ba626aa438c4e709be064421087d509d21d9415d89cd09c6146c27595c30d1619341a891a71506132cb0889bb138231e4438896b12de25842ef8d6b1ba625c2438cc79164a4dec4e18e771ad6374c4e247a7abb625f2210cb59084116760a389da884314e42104519a01a26ea210ca830ed206cc172429d91163d52143c4e709d613a454187510426340435c8d7f21fa117439082551ca214aa0ccc19912c61e9c4ae419983320b0c15f898083332674164897a8323137c27384e91506132c2ce8191050e241414e8539033218248e0915d1f5a502a14ec1910842137c2ce84e70c9a0a740f788a3138d10862658a8309ce137c2ce8191050e241443888cd15aa1d8c28c8be10eca0aec4e5842112de28d450b89a91fb2276a466c61b22f521c627384df09962a0c2ce8287120a137c27383510996233443888e7128a453c4348ad5124d24163d987bb0f7a1e941a8890511ce251443489271bce21c2493c927280d24163de87b3119902561a889a5134239744d8809519224032466c8bb06a2566a45fc977187a287a143c59d09be139c26582870c361eb490c87b30f761ef41a8917910e30d4447389451cba21a46ee94b290d329844fc897714923394506442186a24dec57589cb280e251449f88bb10da3f9c62a886e850f06442ce84df09ce13ac2748a830996108445f87ad0f621ecc3dd87bd06a20a1c29580ab1c925664a13887113951a4e4f48963133a38044f642878f7a1eec3d9801f0ec21a4cae182868d2726dc14e8351126621a446689bf0ee21a4a466c9ad12f625744d38679133d1a4e3498c34917f146430e803f117e1d8c30484df0b3a139c30e85d909961ecc3d18351119a24548be8d5b120a270248aca6112ee26c45248e91143d24166f087f3136d23369c38a8290d329844fc89771362292450f8a0d00e221a20c8cd3d0b3a13ac27482e50ed2146c0c84871924e501c349d179128916763df8d250b3a1efc26f84e70ea2132c4e086930bb2146430e861b19ea00fc15d8f15070e1eac12789bf138a26644dd877b0b1a566c45b88c1112621cc4af881118fe039418c937a8d27137c2ce89c10f7e139c3d487ad07120e1c01f870b229e271c4e189bb137e27144af8999137212bc36086931e26272c45e88a503de3adc4be486f929628622cec7bf09d6560474a85390c1254648838ae489f7177c748439195a627f2157c1ef08f60e441e8853309be1da43a982af03524e045578efd1d850f46b13930700fa3d1a1c8c3ed10e107be311847b225a07bc20683d103760fac1ee8390881b13a4006800b0a7a1034292852902c6359a1e8c62313761934311847b225a2fa430b809103de06ec14e83d1119a13ec3a68fc3099e3ed47e48a3913da28cc03884af057e21a42ce85a1120a21bc63f49058dae1a4c26787450cca23ec4828e870d8a2a74200880706c63a7c0ce844490d305e42578ba289f744b43118617012206ec4348915165213ec4af4b29934a24ee2c684f6922b21a423d912d037625b44d384fb80e213ea434c47b1382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a26b3cd4f0a52358629280a71aed353e5408a829a83154483d4d3d8bf243b2699c7d915d20f241e3818d1a4b09fc0184d0d8c1e1eba488c7c30e0a244267ac7050f8633663448d8d1cbd335e297841d0a49331e5de86f11ff505fe80d817e96b71d5c5ad90e4998717d41ba879c9703063c3ec8b8099830cc48064cbd9db22c0260fc53d169610543eb8c1f003a32ce16f87689923154c7ca4c678a8a2bc262acce5187223a25abc54516ad313e71481bd036e2472624c2af1d2d30f60d281be98730b240098ac898631f5c8204b838bee2e0a608c41509ce17fc292494d8bbe32cc4a6442d880622842164be18bca25144a98da1207a2e8c6758aa28c2714cc326912d163257a414c8b370c252f4e2a68768964b274481f89d4891f131401d848f2319253670185df12992bae5928aea97831de44da4b3b8ef2380c96484e10b6e2f044ec88d70f221e241fa95a1056e190c59d4bc19c064b243c9862517812ee62db8bb8978316dc3aa87910f1239fc3f14bb989524f42244c489046a204a5dbc1b90b8d2ce630580a716712ece2d4806f12612eb62d387fe9753439c363880720563f8c3cd4b7f8de62dfa5d1c3751a812e863728b7f86e61e6a59ad01b02f52ca62f5901b0c612c9600892d695cb0a3c03582a895bb183c3d64ad3836e46aa31fc5471c9e141a31ec5bf160218f431f8270959f1ecc3d54acd84021d4a4a1c76d1e6d05ce164817283bf3afc0ef48918eda2242088c94302211aa63ba86a881e7004407948af801a22ba499c4e912652476100891c95771de47234ab7857e2cd202bc4e900ad03ee2748e3081eb1c3c35b400f81f6003a049c0f5001d01ee03d800e80c7018c007405d80ba003a02cc059001d0106020800e8017002c049410b8016042a056c00b01590026004810a815700240554679859219e255ac9890b2e2612548c06513d92986208853f0a5528d649086991979280653f87590d3226424c0c1b7150516562678595198d25be51c8a3f146a28044948a22929b1e649ff93049297019c80549339bf21492493cacd015924762e18e52922b24cc4db49058f7a23e41c6838b18cd23e63de87ad0f561c5c30748db943e284c4e9896713d247cc50a48c19f5a48623b0c5ef1379187e32d87610cbd060609381810c3d22f67668f610fc11fde65087f6912329ec64b892f125a21ce2f4894116263e0c2b84871836e020415c486f9986250c4f14855899a2aec3ad472d8f321cb43174837899a2e123ffc4cd1c551fde01f871122691c7e28486250bb61c7c942424d925a09345898cea8247046c09186308f1b1c7c531474f89aa19945bf471f802228e20ebc1a503ad195601c815c8c2f47747e84549834a3a5a282cbb7054909261248ad926ae106c29144ed801a106c8d544eb82ca195a24ec623076910660bb8634876b14cc73c876905be1f8214fcadf0d190a664af8999057e26da14bc9c1035b2a444de41598ff6180a084c49d1755018614b829880a3014414f85bb0b6216f455a864d035a02440088159036a3f1c55c801d0ea6018418083b5218e12441ed8c2080c32ae4008806107b6042486340619572112400780610b110ed665594591fc901468ce829f156a06f414f85b100a219340d6801102b23f1c9f38e690a924bba14fc74f09d601440d6801102b20a7c273912d0ea6415456381a916a50a7e27581ad01221064b0e87cb00a213b40088159037606cc3a9829f00c20ed43c64419a33a004427580510c9a06b4048815927ce14142a48e6905b655240db8769157246ac660925707c21064686454993ba27644ef89cf12fe274436c8fed129a3c62282c4eb00a206b4008815925de02440db9307157246ac2c0849925bd014632681ad002205641c88f61262a35c4ae482bb27ce01449988e69139e25fc4ea92ef27da13bc4ac82671cd61fec35240518c9a06b404884e700a23d62277cfed26f113ae27584ef0ea601842c38eaf0b0513ae8ce81ad09d600440ac85052822451c3c88753290a3462282c1ad012213ac282800d0a92570c5dc4549802206b427580910a0a003430b854902b206dc9f381991121185e04893fb0f92410432a4505801e2ae42c38eb50b0204ac6bb83010f16106c2824549835a024430b81b31572161c75a858102560c043c585058f921322275c64d035a0244008846d09d6335c22444fb88361a1a275c4970e3e56a401c8ab6856f04d411682b706bd06b627d84eb189e1f242db864d002214147cd8efd1a3603942a483f5035a2cfc7b592b5139a26d49b38e8e89f713ac62787c90f9616dc326801113ea27cc4fd89ef0a0a3e6c77e8d1b0a9227ac889895311f24bcc0d6c5b709c20fb41fa8e45228e1d4c0d693b289d716dc21043918722004493f92d7186215d4210c3f523d50f664d587751365034e3d68bad01a64b2a1c8c9c50ef626fa143d1e50f1107d63bb8e668323084c6bf40fd818e03f474e87d7138104fe01f80a70a5503f607e89c7166e270207ec13f1a7a27044be8c5d136e266415e84e7137e137c4dd80c70a82272c3b8859701fa0dac0c887bd1b49064626f89bb09ce26fc4e58597136e266419887250ce227349f38d4f211e1764143413f950606cc4e0847b138204fc4cc897d018e137c27384eb09d22a0c3a88ae1138e26ec4db89bf1396270c2cb82bd0ee2) (q (ReplayFast.packedGroup 6 0x3ddc4c0415b80fa056c1aed4c900a1056e1f3807d037a28f40db8d5106ba4c5483f808126c60ae415d81b7139a01f44da815b1cae4f9c3bc89c709de27044ab895911d61fec4dd89b714a216343528267131129466ff9154947b589483283f107ce00f482d843e92473fcc83f491b8aea589c02848c78116308a45fc08126c5229e0bc82c9019121a60c38dc290b31f5c734443f8d721af424b845c857b0dc465f814712b225ec3fd8e8083571a2c0d591aa84a30c4438e825102b9033e02889bf10b21f2c4e089cd0f020e4415e80cf13710af62c685df099e33544a8895911961fec2b58569138624844db843f08860a3413382bd0d8a294472640cf8aaa16344e685df012a0e443b480cf0f3257fc4a940cf882a2b0c86380cf0602298242cc7630aaa26e2370c7d716cd026e04d80991515146e28d891a812b3a7437080948c7300f401c84c9170d15064638f5e88f7341c2758ace812b11ec04a86d51d2249d46838acf02ca0c04264451b8d4212bc4538eb683a71a84343868907f207040e9447b9d3a2732084c4991a0d025636a8e91012a042474e847b1cf21efc984447b8daa3a4404a81090d12271c74e847b2bf248c223dc2d71245042634487cb2042066c73c8922812b3a444e38e9d0daa04245aa8bab0ed23d8c29c809500a218e40f78a3f13f628845078eef12f2265c2c68c54812b3a4408487690a723d8c36a8bab0eca11ec5aa84fb138e1f84008835126ae146c51e8a4913f225dc50f8869141a133c4738c551176265445f81bb0129146e74886d509f6042423d87650ed214e43f0935716aa00441a88f631756271c6f1894911d61b044f98a07148633944b8447b8d0e146c3b44109a4ea042415d8e91138e3a7436a847b0c7227ec4bc85411ddd18e676c87b31a0e2b3c7d38baf1a6115060f78bab0d0e265c3448a0f07f207043508013095e074e217885918ed042674886d509f60b8c16d85410212014423d8ed90d0e1a2420e892303a600e472f41d38c4200fc57381d32aa104262a082db0daa3a445d581090c723b6e3f0876282131b547488bab05c6008416d84fb0d0e1a2420e892309be0424053942f2aa13b663d987629d9b2a0c3438689083a50ba74ece9d138d3b165d18af921b505b61ba816d24693b063668f4e9d7f1ca48294e9d8db22712748c9c30dae271a743d4f301b52e6e2a28b9a8daf1b5c4e24e71940a1b5c5034e5b938e271464789c289d314e427491690a52182cadf4e598dfa1ae26b0c3371e092e3e62387fd1875096e15e825b06e61bbc5c748319986204c7f18830984706f46118d4d85720fb483f4d3b8bb617946a6490785161a743ab892f173225042798ca70d821b343658907051635643ab892f10f22e64403880b10ba20946b08d3b000135861458757125e2e64155400180ee00047604d3b85160b1c1524d23a4ee15d265ac7770dc617cc66d4b9f837a34d2598cb3105592e762c8948a96a33d5c81c47a392fa26e478c89b68a632e7c29f8d608213042431c85410ec61da4293861d1bf21e8c34487531246074c9c085308c731504578863895bb1ea43d5838b1bf12b4e3078d22930339a42ba89b4920b3c4431c48f9852a1ef64c087528dc3034c4e6465781f64d5a31cc5392be611ec31280fd01a64ccc6c0960124e9034e0698b508c3f1b8491d45018b2e26ea262c255269910b63d587a90716183a069c639098a10b4069854f0a721ef43b282d715a63eb496f44c58c7210b429c85450a9e154c3de87651cb618e43de8765085a034c2a785530c9a235c7d682e50cae13ac0ab84c50a02187a262c471098918e629c89bd085a26d42a2854f0aa61ef431c88a111f200444dc895f1386100c482897d0d363c6a482c1db18c22d9c14c8d3a91f31ef444d46398a7210b44da87930a8a1fac3de8011128226ec4df89c30c72271465a89b72302226c4e54639802226fc4908dcf26f604cc4e5442d885a134e26989ca885b034c1c6838b007e1ef430787a90e16271c482924881a714e42a2854f0aa61ef400888f9173a10b406987ab15ba1eb4acc860f0c72093c72c829506320c44095810b0012018c3a94e598f261fac3d685d92772232447d8e590f124cda72cc7930fd64ee44628b1d1376004489b8e5912be30fc2cb89be9cbb576c4cc4e5b936a004415d8d3b03b60656729803d00720652729ce5f1d2d10b6729842d11f24922729c9cb0f7a394a72cc9ab0cca41c2569cc6115a510b64e3842d13861ef45b2442d973a14e42a2854f0aa61ef432689b5002210b43b282bb1a77272c4af89bf137625f47ec8d3a885b193400889cb1372257c4df89bb0d3610b42cb8b1d24c12b763de944b15b9394e91587ac973b14e44de40d38f7a034c5ce860e9ca3051c4ce442d802610b2289c4d50be2026c2894e4f882210ea6cec3751b39391e2c5865a847f19fc11f867a9c630dd47d84d138f76512c4668d1285e7176c2c8892f125a24dc4a08bd711d61e1411088cb09aa144c0918631119e15ac0a0804b100e0bcc8c34e2b8d9235ac81b8d9918ad367e2cd8d9e9c0312ec7004e15919a422a708c7c11a56383630787a88e6b061c3ec8735097e370a704c49909261602701c75b162a41a2697cadf1a5d38063e194ac8e471ce46e087229bbb19344e54dcf8b2e2a526d2c7d915be40cc8d04d8d9a9e) (ReplayFast.packedGroup 6 0x21e45cc828b0ac640342cd8dbd0fde203c41388611a160aac1638000819b2e644a08011019a154c3eb8aef0ee60c9c3c28781058227d454883f3120e279a2aac7c51e2a1552306c58b1eea36f2304c7c50e1e34522a9c1170aa627222aac7c51a2a5604552455397320c9c3b9894107562bbc3e282a1057638143c285530c1e0e1c13a83cd031e4e8a2a9c58b0f8a00449d189bf18f61462066c3ab173203343eb8aef0f820a8415d8e050502380439c870d007e0e2481d40cd8fae39f406689410ee60c9c3c2846907561f040088879051627b446786090aa627cc35c81f30aaa55e417a455585160c9c3b9887907561f044a080cd0c121e14234801113da233c2a989f30aaa183483245538ee619b436485528c131bfc38289f3201e27c2066c9410ee60c9c3c2858b07561f0400888790f020a2c0668a9113da13542b389eb05ee18242978b4506d6192c32e8d7b0976055459940cd92821dcc19387850022045c5cc80cd188a36f2066c9410ee60c9c3c2858b07561f044b586090a5e2d1432e8155019a3dd24b5c011022e39f451d84d514591f5e08b89c88aa721e474c86af0aa51a96257843087570eac53545558d7607cc64582f48aa738cc17d40c18aa603044a083270aaa28fc8068a208aab154c4a0878101a625aa08bc1170aa70044275c0c113990ed61fa9490822f045c4df4301860213aa08bc32701820ed408b80d307573cbc2c889c0822f250458e8781147e1a942a285390aa628842cb83aa8183045c0608545076b2e6478e8aee8183270406089410ee60c9c3c2858b05de2c2c08b8b990516342c1558067137e0aec47982a109c2141c1fa854d05321f54a488281009d0b0e01980f0818325043b983270f021e4c3c28469022e13cc5cc828b01820b0c5208a4507e61b340278a03076a2894155812116da2362161c0c112820c9c3c08793022e0bbc58583f3009e0ed44b783f507da423c2aa8ce91956466a060c9c1138e045c1938b991282342c15d8b550ed20a2c15583f30ee61e142d282ef161611a427988790d821b347b387ef10ba209c00082c301820fb41fa89bf12fa0a5c4dc8555095e4b3c31a868726e6238a08bc941022e26ec80089c0841b1f5c6188b6716b2065208bc117173208343eb8764841b0aec5774117822e1e4c4a0878105420bbc10689e917320c9c14582ef142627d436089f32c4a342c98382bb1a11284e3e9876515c20aec619896292d70d44653411792823eec43c83712562045c234948905163cf45cc8773064e0aac022880f1016201c43088251072342c15f8077230213d407880330cde233a45fc59b16bd1f463e88b60917b09e43ec818f1a3922e634f8a628ed72ae43b5931890df0a8c67844a7894e17743174859aaa24c9a3cfcb1d128243943a294a08e433ad426485808d4b469c45c878514d10c1e22985bb060d046e08d811f019513be006843e82b31b1c71540a5814a056425bc4e100221d4c0d493811dfa3b6a0acc53302b20fccb128459014a107c2a689b508a6138400884b70aaa27340a38999037a06dc2774555836606e4277c031276630ba25bd62508b202940088cab20b61ae439087650d16495c0f482e482b31534b12845309c200443f085b7299256843a987910bb232ac7e286b90daa27349f3879f02b225620ccc1990f31127e8d3857510dd0f0e06792750302127c25b8575078626d225bc18102b6127e0db81bd07e20f9c1428ae9117e00c21e1ce6910b241020c0c181139a26640a389b50aea056c06792748303033c0c089ca83331d844df4181a11e033c0cc801d139a127c49181810fc212443b183c3096e26d47968435235512de4dd83511bfe126c63c8dd8830306dc0c083f1093e248ca0f91ab232e58920c0c3f1019e127c4e68575199e06dc8d58eeb081e016403191a71246428c6b79161062600c40ea836b03021a2409d86d50b161e6c4a988bb24c226ea24fc1bd036e12dc1f8803107ce32a424f90a3001e327a24fc199019e127a25bc09120ca507224fc9b50122273448a89cb136e271c24f898d156a1b74a06449f84ce52e454d4199a62a06621a4d05b057b00f48324199819e49d40cc88bd057a12dc1808e2708261c4424f42bd8332033c1a49275057a1a244e6930f0aea3cb48328ff703a90af60cc80cf24ea0d2445e8e63081e35c415d89c70aaa1b54389803f030a0af42ba84ef26ad0af64e689b52602394499482bc89df13c402c9171086e036a1a4d27516961f845d5841516721c449194199819e49d4048815b91da0fc41f3843e819f056c277898114a22af40cc8349133225f44e384251376033c4e2434985ca32020ccc9cd02b613bc55e8e9d072226045288dff14c20d240cc8a33142a25b451289a70d4a41a20ccc1990b1a288c51c8a37134a25ac88986a59f1e254a0ccc1990936286c4f48a19130a268450889671426319413381791d8a164c4ab895911d61fec31a8e7b0d4a0cb4aa74a6189de26040ad8abd084a298456189bb138e16344c48a37019e2692561cac3138d29860ad84ef157a2982561c9bb1486262c06789a6957b23b475986bc94c313bc4c08dff139a375c4a988bb267a26ea1a4cdff09360d245198a1512da28944d39069157a30fa1a4c799157a1e644ab88eb0c6213dc1a44a5196d2056c4da8e6913031f2482044ef82b6))) (q (ReplayFast.packedGroup 6 0x1c7e00793268c43239c4718bd9162636446ba906881e303c404844e389c632cc5b6461d8e1e1a24259c6b90497092c25942d999020b6424845cf8f761c143b185cf15b6233430e851d1a5d173e3dd8b6489173bd41e443ef8e3e29121f4c36b05e90f96245827c87731eb43d4838d0e161322012c3890049037e73f879081bb30b45dc40b196c202dc3e890670a6a03741f78d350b9216dc3c380df07d24bbc9f6858b1cd24c0c4e889d90162321206fc20b26c210fc8cb84570c422c8206ecb610a6a02dc3e8906701be49e41a28d351a9e082c1f28aaf29e6554418883b90766037206fc53501be26d21f7c0b70fa2419c93c932d07d3137c1f787910a0e2cac1f4846d29e61af40d7875287df32b469a85c91a9e0fbc66f94f287df0b7426f8aa519be554421f8205007e379429340df85de32b43e88d6705ba006c06f879107de2caa06fc5c91a9e173c06f83e52aa1359e05b87d11cd1358e04484a2995b16dca699376977302dc3e8906707ea0fb45958bb9087e32b43c8410d8b9234d42db8ab3021a081a6a7c5c91a6a16dc10484ee89470b74251482b9056205a693c413097210ea569c58b0ffd247616b87bf01a62d24773891d15a6349a434d2c1097612fc434803e9a371b8c54445e78bce346a6a0c2e317a5105e4728ebe87c30f8420b4d3b9d363602698cc4f05c934ae47691669a3b33e41809048882f105ca0e4ca5994a30ea0c8c191150530a614a8fd4914f13c44a740cb96563f02050c1790592229c05080ca8c670b7cafc45e78c66179a310cfb70c4117161f984df0ea6179c2e28c289a171e8c4e34d0982ee05c423e4d0789be3c3a463c03d0e161d9a191c323118d33c68b893268e3f1c7c5154ce985ca2d52655c1350f21328e0d9820099170fb455744c9899200fc99a87ac990717043c8477da2be52443be84c298ef3174100408f8a4e485c0474c5d839e3b72624d55101b530ce38286869863026474944b1902612c2617c0890275308e0b18c2894bf025452f4c11a14645825fbc20b28bd297e52f8a58967b1d4c20d8aae8ed74e8c59e43079572425c3c38ab3060e1dac1f5931c97cb1b243638806975f291c516927b0bb6004451d4ba79c0a27225c3d5510a4d2a4e4738a9296db0fcc1e14b67a13e05725a2c9ef1a7627aa577d03f13712b9e19f8df695c32c047ba4ad382be3c32567cddd138d27864f089d510aa274a561cba727b522f629f88bc956b1a645274a9ba0fe2a6a552c183014e0372509c7c3119a284a54dd55905712a661218d82952733ac6778be49523261c34f8a2a94cf00348d24a61930a1a7c50d4a519f96475251fd5471efd28f627089be94671db4549424d8eda09321d8ca33076128e66e78950946f373c5fb4a3387ce41fa45ec4c122fe22f47c34a23831e3502509d3cf007d21c683f88709417020c049813a877b10541de871287630fc41d849ed882a353c546496f882a14fc6b3496b8f521eac9618df8923b0cfc14a8ee728ae37e2483c4c10e6d21d63e987370976419435b4861871a0c44105831301ee00c423a8790907b320c4d344518426082c08080f708a200c2413c9b527c2254408b89ca8faf45cc35b4199833215d4a0047c98e1e00443438db1232e03d23b9c36b24b10426343810908f5006678b80188e272a0c298c4150a611abe0d28a828cdf16fc42f464b8f823844695870b15a5183614082dd2285159e00780308aa702245bd44f58eea1e7225bc58b194631421bbc5df28790cf619e81bd2c4a28f423693071a6a53c219ed4a529910c5e44d864d18ba1ecc19e8abd11da0c5c54c84b703020f4219ec07d29923d3218bc8ed0d721c4c72f868b086a3122187cf8104d10bee34b875685870b547cb42ab84160c5a136c7c90ec908761fa81b30372247401840f18a6e3042066c4031789011e06c80dd0aa20082000cb9905160c9c1558d0b000221e44a087730f0a11a40908047019a1fbc485883f104e1f5c16388cf0d5e0bd417d8149008a0cf407840cd97320a2c19382ab12821dcc3c281211a16033408b8879043a3cf417d8149008a0ddc2cb830f01e220f443a82c314ce0dc413642c397320a2c19389410ee61e1443c8f3d06ee167c1b582c31a163114168c2a105a238121bbcb9905160c9c155877310f2250410e82fb008a3cf40a4836b0f0a04841618d0b05420bbc3eb8c45058e381403b8821107203c458582d1938226dc5c093a284db09b4168404797320a2c19382ab12821dcc3c281211a16045c43c84f5008e154c10e8f3d05f605242b380f1107a20941bb4553808e13d409084690fde209c1bbc077058e272219ed00d00ed0b0e4e38001819a045c43c8b9912821dcc193828b0f0a1b043668469058613cc19e85630b36342c155806715421fbc407882710c2000416380b914ce37ec1f9860d141628b426a81f91e76358a19ec3770fad0b0e4a081170c96033450e85e310ba20e43b990e514ce154c193878510f22e6414582ab09ea01ac16188cf067a0bda325c55306ed0b0e4a0877321ca0c9c3c28879051613d403588cf01e20524161437792821dcc19380cd0f0a11a436686c110f22e641458d0b05560b1c09087ef101e20fc4138861000213d403588cf0586273419ec37706f219bc19e42c3a9124ac4161866e8aa725043b98327022e1e1423486cd0d82) (q (ReplayFast.packedGroup 6 0x195c0cc419580c6034c03c80c11e2213cc0dd89cd032a26fc2ba8199833226d20cac0c104da06ec0db8195235509b64db878100c6034c4e68079022a13cc04889bf04da271c03180d309e602444df85970182273447c89b529725032136c4cf137a17bc9dc8af9297506664dc895f12fa215c4db419580c6034c27980c100f206dc3c081bb093e2734267859718f2066436a868903aa00f496f411581821e04279806301a6127c4e6805f012226fc267859715e22bdc29c8c7903321b5443a934b0bde56e43e340fd807e12ec30394928017002caa840c180c6045429c8af1138e49241368079022a018c29c8af1120a0eb437082990c4a03f406089bf0b2e06544da8efb133109b603181150a722bc41d686e10ed201e40d989050c4a03f406089bf01f638bc205868504da2b0c8bb873e84db2664136895e875b01e408a80630a722bc448283ad01e233ca1d6c0630c4a01e408a80fd0a72034c4e68af1120a4c3c84781958a722bc4069935707c213a208ac0c1137e165c26780790f0213cc03180d3093e27341d68195137a17bc9dc88c517b225044658953022a40321d6c0630dc258dc1dc426d80e24bdc86b8cc08293052445b40c180c601e42798091018215d44da80d3139a065459b93d681e32d6459040c180c61b842798575136a024406989cd01821f4c3b2840b0daa105c6a440c189e615d403186e1136a01e413680d3139a025438d84f30f02030493940798f0213cc03180d3093e27342a7876915e20f0c27183ad00f226fc048857501e226d42068199082f25440608998881b1b54205c1e90d1101e6031854f01a6138c57884f3075a0f0c4e395c90ac6165c1dc840d08165024360807928cd102e03180d30a9e2bc427983c32b92138c1d68999128a21b44db8ab712bd01e603c9356877326644af8597136e33044a28d2913790eb658c83c280c70eb403182950f7a102a03cc0791505018e20583b900c6105c21cc92b211d105e4e08063002226fc267859f19fa26d40318011137e46044db440b882e2704205844e882f0eb45b7806288170ee44e38063052e00444df89c10b3e102c4518c7c881726e41dc908f09e6018c00883ad114e105c3c0891d052a17344df89c1262a1d4c6d88439037a1adc01883dd222a0164007803b0815105e1d68063052a00444df89c109e6105c45387170e2a00fc1c687530872327c1ef810088731dc4267859f063633f43c24417875a4c540318011137e133c4e0859f075a247427b83b9052e27042cf8b1d11ca26dc4e386310d82569a1dcc3ad00c61eec638841716962dbc2478295077210e46d790a3068e12f48af448f875a018c3dd841716962dbc4e0844fac3e26d221cc7bb07723e8c7868ed0882f018c3dd83ad09e6105c88b8d04882f018c1d68c710f76322457b89151a2626d400889bf0ee227042cf8781136e257c3c7817923e6186464943ad93320eb403184171256423c03184170c660eb475687a7002226fc68989b51fb2257a1d6c41709e6018c3df844f052e00444df8771099e27042cf8999075a22dc45d8893128a15ac8068ca701ca0c6c4da83e716864d5a20bc063002226fc4e08999136e0cc420b4435883a106c9679568882f133c2cf8cfd2019052658988930f3a1e6467585690ad605242418bd082b7267c038896480c713cc4e0815b137e15d44da8091139a1e0424f859f00c6017c73495e90222501c9e08d47052e251449f8c51225a21b443b829903be2662031c4f300c6056c4df826d211d056e0ad89531176133c94589c082b727040ad83ad899e4a2a159c045022603ba0adc9cd0bbe133c3c084f3093e167c45b88bb112625143c28115844215ac08a856908c61e743cc8ceb0292120c55140638a2a270420b8435093627342798091137e1e0424f859f00c6138c3ea815b075a254a0adc5df0f321b5421c873680c714544e08417086a126c4e684f3012226fc2ef8781093e167c0ad848f1332018c51c8cd30f324d2c36a81bd0d7237cc108828280c713cc4e68091137e177c3b4806312ae39ac327406399a61e749a58dd3052a0dac3a983e70566018c189415b939a13cc04889bf0bbe1e0424f859f262a26f4735815a8a2b270420b8435139a13cc04889bf0bbe1e0424f853d09c6145482a87e102b7056c9a547e18b3e25444a08663a966266228acc8105761e0429e84e3138227342798435012226fc2ef8417093e167c172895f136e1d1c63a829511c62c4c9a58dd31cad126e27983c2886b145420b89c1139a1e04279849f0b3e0f0c271805f23fe0a5cb0889b50aea126c63c87990daa10d43434515882e27044e6878109e6127c2cf83c300be145414b89bd0222133464c857518f223144df87991aea1fb228ac4151cc5105eae484172bd2123c269c1bb1331123e15089cd20c2270220bd5c90f0227344e084170fc23184830441793822734271853d138e167c4de8e6b1932105c681426d8aea589a04ec9cb013a2faa0fcc66308e2123a04ec4d316c2272c4c0864d138e034c4e68f77136a0c7414583710ef23244312864d0a2a32b424d962704da025415d8cbf1d1e254c4a8895910da21e43fd89bb1c6a0bd41d2896512e225a40fd81f9013932b606989cd136a19340f7814696c3272c46b89b696431b840ca49819302272a56dccc319d62a223e8cd310ed1) (ReplayFast.packedGroup 6 0x65414b89bd022a271c326805f2bd2272c4cc89b71466018c19881791376324c2c889bf002213846c0821c822b04544dc83f303e908764e689b7136a4f9c3bc8bb083eb02944e0804f12be07d44e58be9136e06544de8297137608744cc8c6100fa1ecc4da89cd0ba2255c4758c7506ba37c210ec9bb03ea272c5f489b7032a26f405282971382013c4af8faf1be215d458f89b4822b02944e0804f12be07d44e58be9136e05e40ca8297084a12bc31a88e711de22ec3fd821d13764a842ac8b191db2566c08a8602843b02940ca8297009e257c4e089bd095e01240fa89cb17d226dc0bc863511de1fec2128c5d037608743d989cd0c0618844df8307167d087602481f5139606ec0ca842518ee1d943a98287158e07a472241f580c626ec92f8063137601240dd899914661c9405289c1032a26f414b842518ee07d44e6824918fa188410e89be84931e042c58591137e09246c0882684931b5434380791c121c8210ec8e50002123a0fac04903df1f248474195809206544e687c90b9e07bc93a419583ea06543b68ace83eb1e4c05289c10092013c4af8195138e193402f95e9139626644db8063066205e44dd853309be184c12489bf1cee48820cac793014a1c9424e89bb00c607bc4e541158aea37c2052c09d00c608744dd4049832a012410e89c0809306544e18049014a0b7caf483d111e6271c4de89b9022a0b6c4e541158b2224a453640a5832a0fcc027895f022a26f43128297136e05e44e189b903ea19344e384af194a029431a87450022238caa189cc83eb04544de8625052e01244e585910b4626fc0dd89c3139600444e68a33009e257c4db817913320a6419881f5111a440c5f041f590da2f6418293b8822b01242c58195009e0b8c2f34049832a013c0fa89cb05c20454027895f05c226dc0bc804903ea272c5198625032a0a5c4de863111ce23945ec8941277223dc33142e1809218940ca82df2bd20f4447989c7052e26f44dc8bd5277101260fa89cb146618940ca89c305c20b7caf488f3138e26e41e882971c7a399c02443d185be2d540ca42e183ea272c3128195009e0b8414b81158a660f4408a8d390ed10f460ca862505c20a5c29982e3137206ec4db81f5139628cc027895f0cc6252468288eb19ca271a171c3f303290b86027895f136e05e40fa89cb1466324c19884d283eb18940ca804f12be1934311829703ea1d1471e8011233a27344db90c327b907d60fa82dba0ce06520fac04f12be065431189bd0c4a0a5c4db81790c62239c5ec83f327710656027895f1376024403189bf1396027426789c11be206544db81f513720b6c4cc87f30bbe2b8c14b42db937602444df8063013a37c40ca89b71382013c4af817913961934630807d0f6625344e641f5937602444df8063013a37c40ca89b7139619344e389c1099e013c4af81f519ca1ecc4738c6122f106564dd806317d2272a052c9c1052e26f471e8ca4809f013c2a680a50ed1013e02789bb00c6272c6b889b9032a1ecc4e681f51ec626f448d8063013a27044e5864d138e26fc6f8862118d107d64e689bb00c6272c32689c7013a27044e18091137e37c473b81f4832b1d94027c9bb00c6272c02781178f66226a027c9bb009e018c04e82e11396193417189cd1cee0f4406789b8809f26ec03182e3013a0b6c0278998814b0b8c4be82e1136e0b6c4cc854d0ec602944e58117032a0b6c00884e105c639a46c089b4832b00444e687d3138e0654247cd871369045e16d899905c2123c17182db13320b844db80a5139628cc08b89bf066227042c88785128e245c1f989c70f46025469d8ec2814b324428285b7014914162a68ed9022e0b8c5b6854d1db2273473b8117138e0b844e082e305b61d5455e8a5f0f463dec48944838a0e02241fa9146814b1534270850705c21934028901f29e6448c05243d1884a1e0404e84f307a2246c6f843d189e6109432689c70f0202744e08c7d11d2245c68583d10129013e0088575139a013c4da41178c9a272c03189bb0a9a26fc519887f17a61d8c68289b705760b6c3e989cd1332270473b85910cc6251449f886d1626224c19885051df60ab43a6828d0ad615a432281130906045a29ec76d11ce25144a98cef0c5e1e144a1846723a90e2e1c6838b007e1c2c56884950d760bfc3c54515919a34b2277c6ff12d513a62678920859b1c1466c41c3859a070a271c9890022265a26ec72b0c3e0e8c0a183a8893f0cd49fa449b859e3aea247c0a90139113e38b8df8882f0e14686870b007e061c39a865f160216fc206c27f1b85102e55983e1976e1e421dcc93711d624b45898b28875b0a04a89429d8fb2357208bcfbb127e224c3b6879d06ea33ac1988adb102e20ec26d856b0566137414780ee822b2734054806313760fcc08b8297022a39da08bc0a9022e26d403189b7066227343b689bb1382257c0bc8c930b2209b66c389be822f27343b682ef022e25446ed41159a82527c2f340a98152087408a41998eda25144a98fbb0182166c5f24195822e0a7208ac0a918ce034c4e68147136a361c06980a918ce27340a389b505421e041f68aaf138e1b044e28acd042613bc35c8dcb0e3903066618c1d102502a603189ba80f3389c05440638182018c60c8115138e030403c826d037606dc0318f1101a627340ca85391506)))) (q (q (ReplayFast.packedGroup 6 0x26f471e809d052e30ec4268937009d02763e087a90c821cda02fc049139202141f989b90d461bfc00889bf0a5e017c88f896b1382272c3e18591146626dc5ae90ab01232d8c4cc4085938e0fcc4dc804913921a7c0ed80850a8e14bc4af8def137a1d6c49a8b75114a02444e1809588063c6a048c9b9138e182486c89b6810b271c1f989b90092272434f81db138212bc042853512be37bc9f78c6e810b271c02489c913821a7c0ed82970ffa004471e89bd137e2214a1483f90e1e01fe259868e80fb0c6c6bc405f8f6a13ba027ce8b0093017c02889c3009225f4027895f010a27341f989b90d3602444de8403012a01f44cc805f00fe272c5ab80a880fb013c024805100be02141f989b912be02444de89c3080625f434d89cd00fa271c6338095852e135c44f8f1a80fb014402f807f010a0fcc4dc8091137a27344e589c3125201f2048c05100be013c2e2408580be497c03f80d3138200444df805f00a2270c024897d009e257c34d80850f7639e44de8403207e23244528f1a810b01244be80511386272c06989c1002226fc2c8804f12be271c28f8679137a10e44db407f80be01444e1804f009225f44af87810c9a02744e389c107e626e403f8011137e147c2e289bc80ff19344e380511386273436e804912fa1a543c0809d1382017c027895f1372004c257809100fe02142f38749019a26f2048c781013a270432689c7137212bc027895f009225f400980511386273436e86950e860e445e282af080626f2042c781013a013c4dc864d138e273402f8051138601fc2f389bd052e32ea03fc781013a270432689c7139a014402f89c30b1616dc73b8e6680bf014402489bb00c6272c02f89b70f9625f4027895f013a02446f889bf099e066c5b489991cba4dec0388be31645017e4dd804f12be018c04e89c1139619344e38051012237c44e1804912fa19e44dc8117019d014603f80511376017c03ecc4f1381017e02889bb00be031c312809480a301fc02f89c7009225f4027895f01e226e400980c7136e02142848051027a018c4e5809d00fa27044da81091066223c47480a11cf63394414831f1d51042607889b900be271c027895f018e26dc0248c3912f901fe02f89c7009225f4027895f01e226e400980c7122a26dc042899905ca2d543b489bb0a7201c403f8c391065017e06380850092013c32689cb00c6017c67489ba81e3031c0428049009e3204172805f009e031c024808519020b9408a82d8818f021402780c723fe307a063c08516b22704024897d009e257c4dc8013018e1f2c3df87d5139627344e380630d4212bc4dd81d3133210c445088a509d623a44da911d04d9031e0428049009e13b473c8b4f018e58345a94085810a027403189bb18ce08340c04085852e03c43928085002238f408489b7032a272c3d986170722052404a89ba829326fc4e0804912fa013c4af8df10fe631d44cc88e511de01f446587fb136a15ac87782f11cf504260428011137e03c4027895f138201244be81091376018c4e58b690336266472e937b17b9042639287bf00a20e24824906724e9021607887250212272c042821d012902163928297137a012402789bb254206c41ca919d137e37c40a48085078615620a4c9cd0eee01240278e690292566a0d8c9bb1382013c4af89b7036201f42ba89991be23eba0d8c9b7139a01244be804f12be26d49f392811bb1042603189bb01e21c940ca804907e61b044e281091c5206dc0d891ab052a01e4b124109809203c4392806313760fcc36089c5032a014401c8e691d2e26d40ea838307ea47b46b440f180a200e402489c70c9a272c03189bb014b0fcc7294051814a271c027805101e226ec03189cb013a1f2c8ce89c1137e37c42678109169642344dc89cd095e39dc31788e711762d3cacd410981e226ec03189cb00a204240cd8998821326f407889bb00c6027414b804f12be270402889cb233a37c43e580a5138e012461f8b1d11ca31f44dc80cf09921c6408440f187e6029402889b903ea08744cc89c7009225f4350804f12be004c07889c1095e070429984df1cf213b456c85230f7e0fe44e6842f1142229400088e9136a44745578d23137d070605289c7137207d402880f1138212bc027895f043a01244be8e5d0d42004c14b8e9703820fb42188c9b1152229423b885b11d21b340f2825d1e9d07d602881f5043b419c4e541f5814a271c02881d3137a2e6c14b89c1095e013c4af804912fa1a840098a33036e2dbc8d589cd07f210bc44f88a5162642f44748ceb1d81074e16b8b5480a301240278051013a018c4dd85450fa1060608a89b9138e013c4af89bd01a6027403189bb0a8a2734519804912fa26dc3b482e5030226fc47f8c3912a906060278049013a018c4dd85450ed20b944be895f00261e0406989b704ce245448082b11a462b243c793e7111e0e8a08ac09d00c60fcc4dd4051814a06544e589c1136e271c0278049003a25f44af831700a202544dd8df118aa26e40c0849102121ecc38c84c8812b01240ca89cb062e02544e383f3009e257c4e0804912fa04544dc4195938201240278915136e271c4be895f00c626ec1f989b9002612bc0e986d5022b146c3d140a595be19344e580631376319c024805f07e60fd434386891c7629f461e4049809e257c02480a51382) (q (ReplayFast.packedGroup 6 0x104c207816102ae0e3457580e700b206ec031801b018d039e0dd86890d0e424c89a816102ae0fcc5d5841301760e3457580630036103c0e787532702031e0f480d880c70e341c4868707f20c04008836b0532018c23d8fcf256602f4048c999136e0c7404840bd93c227642ed89d681234dec9628b511391018e1c4838d00220dac03180d31376272c14c937b27822724962875b125e2504000900d1349018e14c88db0122018c4e5409185321a4c1a889cb0122272205dc70f0fee1a24343838d039e348205ccadf0d1102a649b88eb07723b545e8408586f62f4444388e110962cd202fcb9107722a4a027c3f3002226fc02789c50ef61e4c02489c91372017c2a3852f12be26f471e809f0e4a02140548bd70a2602ec05e8bd71e162bb401b890f0df21a5c20180b90cfd02f636a87c1045e383205dc9bd002238f436a87c10cca270c34383f90a2217643d440b99036067c8578c73160e3c6a054c95f137201244e4892d01e2270c5cb899918e64a92042c09f00be14bc4de85471372013c4e28049139202144648bd711f603c406789c2810b017c04f87c1002214bc71e89bd0a8e257c4dc804f138a26fc02489c90a2602f406380a901722bb443b8893019e270c382864b136a0214073877b0b360cac2b6856b088611042ec87af06d60bdc17e8293052207ec54540b98f82004471e89bd12be26e44df8049139224b407889c327721a5c65b8b97019e17644cc88fd0f9a272c076859b0eba4f3c20b80bb017226d4073832b0249031e5b986c7139502f600889bf0ef602f443b864b136a07dc36489cb219a031c7d4831b07d102f64af89b90092272449680f113862e5c4cc87cd0d92272a054c011137e017c2a3895f0092272429789bd013e1c9471e8625137200a445a80a9125a227c07889c30d2e100c65b85ed096a10bc05e875c81e324b43e0895f137201244e4870518e625f46ae80ed80923b22054c09f0092272402789c51372017c29789bd15da033c4e187050f82345405440cf8d2e3232054c7c10e0a2d9432587a902ca0e3c3208d1e813f013c4e289c7013e492a050c6db1511027e5b9805f9372013c4e28011137e01244e489c100be257c04f89c70d3a12bc05089b71df205e43af8935126e24e448b88eb0ff6338c5e385930b1e17642ee85e108fa41bc05440a18d8202dc4e5409f8092017c2af895f138226e4027809f139602843e180cf13861c1421a8686819f013c4e0895f013e272c05087c3002226fc2c88049139227143bd86970eae24bc4a08785019e35743868e14819f01244e486970eae24dc4758835126a23ec452895f12fa37bc0099265235a046c066c16f1029028600889bf0b2201244e484df138a1dec4db903916c624bc4cc894116ee333c4da409f809227243da905d185a14544cc89b7136a1fa449c87fb1e860dac3d690471bf1017e02789c50a6a02cc14b80111c7a26f44e089b9137e017c49a892d126e245c5eb88eb204a2214a1483f907fe02844be80cd1d1a01244e4869d095e3d045e38141013e2a041f68040813f027c46188290db6087c55040a1937200444df893711d63a344968bd701424092063d05d0f6a479c9bd40a1937200444df892d17ae22141ff83f9126e23ac49a89170142031c066cc33138d031e4dc81db0f463d045e386db0d8a2432050c93711d624bc5cc80b3002226fc02489c9072a02744e587b9185a0d6c14389c7133226d47a08bc71d4e11fa04ec92f11961dec2c886ad05e5017e4dc80491392017c4be86a30ead017e02489c9137206ec4cc8bfd039a1d5c4db89c70d2e1f0c4e187051ab9013e02489c9009e25f402f85470a9614d44e08297013a272c05b89b70142213449b8bfd09a5028600889bf1c7a26f4442942907f21c3c343409d802238f44de89b90d4e26fc02489c91466030c4e3809d11ce2f64442942907f23aaa04ec5911d1a18bc04e894517b22e4444284270ead027606185910f0a0884091890a80bf01244af805f013a270c1f989b90142157a054c361074d028602489c90d2e270400889bf223e028405489c7095e030c4e580b7136e3be40bc922f0ebd030e2c88c848153137c00886ff12d60fb446f87c326ae186c46040a18512176405089c70dfe1ec435c92c30612416a050c011137e17842ee804913921a5c35384af01420e5405b89cb146616443ab892f126a24dc4a08b991196246445288fb11d61e1431b86cd0d9605d4014880b100e22c44098431088e072406180bf09b6001c154856d01da4752050c4af0bc2177402489c9136e3be40bc875f126e24e447587fb19c6162c2c885930b1e20144e5409d80be27044af804f12fa00444df804913921c3c04e8d8b137a1a1c34483f9081e073c442884d126e1fa49958998813b017c027897d0092157c38780110d0e1a24650851d083a073c92c803f0d722b2c688405f809227242a189b900be1a7434b89c7013a270a02fc04f0a8614bc4be805f13861c3c050864324b21a1c63b8c5d00f21d4c69083090d7d02868248cf92586183a04ec7c11a39017e02f808596e6272a02fc52f137a150c4dc895f009227242aa8ef9002238f49478bfb125e025c02f8999000226d464584ff0a060fd41f6843f0416084c38f803080bf4a94027c0850dfe076c35c824b0d12270c02489c907e626e4351801100be) (ReplayFast.packedGroup 6 0x16962dc89be8b1f16f44df45798af226fa07cc0f9137d15ce2b989be81ff03fc4df4105820a26fa2c4c5b7137d16162dd89be8aff18544df457d8c0a26fa2bac601137d15c62ff89be8adb16cc4df456b8b6226fa2b3c5af137d15862d689be88b311644df455f8c2226fa225c44b137d116e22d89be88a7114c4df455d957226fa273c4e7137d156e3c0838b1b4115663c0838b0f09155e3c0838b186912de3bb8bee88e711cc25b42f38ee20bca2a7d4170e8d0b4e3b782d28a9b1ddc56d45458eea20c229cc425171d000e2cb800281e71d44079453395d64fca18bc777062d0afe19494ec81831ddc06040ed871603b20b6c2bf02d914a63b88b9c827304e47d04523a99a0e9a0cdca8303350c165cf830489371a8c24d42cf859e304a28fc6a327e10b4616082d08a3b37dc32a451b8eee330a089c2d5022514462a58d628a0b137c63b4503852a2b9a27fc4df19ad13c63838c0289df151c5b5439386e60e4a138c02f04e10496109812485371c14344410d85360432275ca91075513860ab89cc886b15f421a434994f20d221edc3db1e7110e6702843889a7073464287f5125a24dc2d285a3162623ac3668ceb20363bfa264c585137d05ee0bd88471006545a259c589137d013634b82fb080624b45eb8f6f009a1bc4379882a893b1a4433e44918ef21e72247c73b0e6e09e41ef438faaa22aaa0cdd551071d0126024819a81db0124076409180920242245c04914e911fe0248ba688fb01246e6447b809236da22bc0490afd11460248af28887012493c44418092155a176c04905d910fe02487dc887301244c944358092291a217c04913ed105e02487e2881301242ad42e980920ba2173c04905cd0bae02482ea87d301243ed43df80921f7a1e8c0490fc90f0e024855e87570124516439f809215721a8c0490ac10d2602489ae861b43f435b404b9c1613540258f21108222542b542d7880a0b5c9a1430993322f7c4e042ff9482294c2c8951080f301e43434011928200444df93c1161627641d589a685af08fc37b42bd809247ec4e4415782ae1f0437f86b700221cdc25d906482af0af417f82d707164d5410886ff1bce0e9c0ab86b7087a00444df8309071a29dc01f845726ae132c10083510eb624bc4658569152a384a184c6ff0d6e0044832849524310bfe9aa86ff1bce1adc09283850f8635745a49478857b1bfc35b801106924d520cbcb452ab62ddc70b41578dfe1adc0088157057a1bfc35b80111bf2419437f87b126aa1adc0cb81f71f59065e5658de7042200fc5418df9073d055e37f896b0f6a07dc35b935500220f0c3d892c307a20e346f3830d05fe0c2401f81971506447c22b8493089a14b42e68157235e04ea1e8c6ff07861ec4961905b26a90f0e37f86b70022186c83243a7809227221cfc45709260e46aa8852c83f707ec35c438f80f64c9a078c049209203c492c438b9466272a0fcc0490fba07e21c4c48b07990d862f4857086bb05dc836435b8a4a308c294433b81d60be202dc1a700b50cbea958682861718bc31884af06150c7e4f4858d13dd0c5e60e8ada860f05c41ba83a4860b0fd4a7842d385822d8c3ad85a50b4624b45c886c916263a845508d9d06e60b4a17ec3f30fad05be7b9828f02dd0bc626b804c85cb33bc707880685c70dc483e839f10762a8410d8f3485c30dc458286291ea10b7eaa88b4c85b7104401f42d98f221ae41058d3485af1bfc3da838b0f550b4e15785e915110ac61c29258855f24bc4968941162636cc3cc42998cfa1a04333840885231b0c4034269843e09a212ec23d17a109262d18ea30c6d08ee35b8f2b0e75015e02b9550843b1b7c716420d823e24c20fdc1250d6d07de3e181f71bf21c3484141f78f864224509410d8b9604320facc6305e907ae160832f00e62cc20f4c20b0b8d07960a681511d8d070636e892d162624d447d93c70381074e1fa90a283831b745c18403215906c634b843083370ae40db81bb04024f320cac4c10f8230020c0c7390c8e1cea0bad57122bd05be26c88ce82cb00bc0168b7a82af538c21f40cb8fb236ac065414b850230aa0a4c69924ca199466390371ad605445e841258422082c228803f089a46542b341178fb212ec25f803f15d24f3c1c382790c9104563e28d852b0221ac68a4113831e151c3378c9d15d20b4c51f802082133e0c40985e281e3183c3f240e7823e0cea022c31d05162234445886d10f20a9c17a92f10476052c02281131711034e4a9886d1889031e3348006817b169c16087fe80c71d6c496876d170a2eb4551405985ba01ec06c405183760fcc18080632266058405d838d07121c64382805900a2034c048d37b139226ec4cc895f136e4ba44da405180a20fcc0088299018e0fe404880bc818f0fcc2ad90ff03d61a2a05dc889082a2a0c296405980c644cc1c680bb0712055c0b0836b00b2039c06340ed943e28745b189e881cf0e340d98dfd0ea501664b7801107e613c406383df00b1031e3c983f312de1facae48a7500364dec00880d901b615440f4868b07f202f4063875b145a28ec50e91d7175e26bc52c89f71ebe0c745ec88d2818f24b45eb80c7145a28745d78f5e818f24bc5cc80c7107a31145a240bd817a2752063c92d17ae24bc5cc89e10a22268c62289ea80c702ec1f98bab0d121a1c8499135039e))) (q (q (ReplayFast.packedGroup 6 0x44da8935122e25040a885d9074e387c245818f07160dac02889b90d3a1c941ca82bb0e66423c2528bd1045e08f413d83c5063647b43c281650b1626ec80684531a02173213dc4a1139626644978001136a24b4589893511f625041d38e1f0916063c1c5805113721a7423f827b06ae35a416d89c30d020fe420189bd0a762a0c292435786360f04636878485b735a416d803f0e22389c35b42db9b260b6c59384ab0c2d0b6e29d80fa83ff17ac2f487950f2e1ccc10f8f811a9609ba09bc92d1626177c2c8805e8197114c2c040a38fb22cac1a28357097e4ae468f909d0195016646b848a80a30e9c70f842708fe04dc4e1896f052e26f402c831b0146271c4e08051139a2664163848b072a06e41f989bb03b20e2c4e594170e4e19146498e6b1c0e1b94371901b1d4507661ac8d50826f01641d380a3138e387c21389c100a227344cc848b0d221b741f989bb14f624b45898137137a16d461b89b5068a272a09bce1f08fe122c29f81d9026a128a02cc48b074e387c09b80588017442c005405980b207660f8847e80b30e9c70f848b08fe028c4e38051139a006c15d836500b2270c0ec86910dba29ec12c8935122e1ccc25081ff137a14fc6af843b014e0b6a0ffc3a71c3e109c4e0848b08fe14444dd80a3138e266402889cd0dba1a4464a8c371396163c3c84059874e387c245847f0a2226ec05189c7084e270402889cd003625bc0d989bd07ce01ec02c81ff012e45c4417803f138a48a425ec4590d6d028e1d38e1f084e11fc4cc848b05760fcc0dc86470c1a0a040d289c11aba1cec3e784a1097212f44e59417014600c4aea8189078a04d41a18db9136a14fc14b8f248c8f1834140825303b21c1c051454b800226d22a0c18315bd01461d38e1f08fe122c02882810c1a1f0c0128c0b153e3572028c48b074e387c028813788fe06240f8405194d611fc24581ff00a206e457f81371aa10146535842703fe0fcc4e08a6b139616441c58067074e271c4cc847f137635f426784f9163a22ec497894514f6329c3c289c3136a0c6c02883e7288907fe21389c108fe0aec6dc854b0a7e26ec4de82970b1a07fa213c47f09160aec1d1c5510036063c0718c0907ce06cc02941ff874e26ec8748c6b0a8222dc58e8bd711ca3b1c3178097084e26e41d38e1f08fe122c0d981fe859303fc2c341ff80360f9c02c81f08247048c82641dda9520c4a0cec0350cca12142408c570d061acc0ff819d06420dc40e582c903ba0e8a320c5b10b0518ce1f68a0a8b7f25144a985be8c5300bc01585b28c47194439c44ab8ace15b401844978fb212ec24b8e3f0955052e3ec814a8c4309e4127873c8c3f159c2b68d250fb237043a094a928d1186e3ec81050afa061c2c184e708f5186625d85750cbd185e082857d06261d442c1461585d60f222f3c66b0bcd184e07f8f5b0b6118462b58bba8447088c139815c8c0f515401f46058fb20a040c38c2b1b85180607c84c88bff17642c145e78cda2a5a2eac7b70f1608b47a245639cbe1a321dac3f305020ed20cdc3ed20fe137c29a90b508ea158c09681b7033510ce15c81bb05d9086e0dd829b0e0a06dc92281d50d0e086c122873b08663a122e9c4b30b0611bc22445bb955e00fc0f68bf90b7517461f38d5100b3062402c45cd8aba160213bc70903a209dc34683db0e75172e3a087230e720954127831501fe11c42bd43e589ce19943ba87930b96105c0d983e50bb20cec6b5827712a2240c2b985cd0b9f163c2c2857a8b9b1e442c38ab3087a0f7423586b3155e1cec0f98255063115ce2b98fe90b610f960d983e501fe16c41ee857b08ea16021f2c5830966163c2c283dd08be56a41f280308b971e243c58585156503de0da81a703da00c407b83148b8b46ac2e280390202016c18a45c595be123c91143b787e60fd41f691ed0b8a0e0c1c08adf1cbe0a7c9088d3f076e1cda2e2c3ed155e36541f68aaf1a560c4c0078e288adf11842b78eb88b7f40ac81b44198b1e1062081c2b900ab01541b740579506149c08180568b7b122c0dd85b68b7716c418c45a189ce1d4a2b7c1f315660c4224cc5df0a7910662c2803086df371c8b0805a867715fc2af803e85f31f3c7c242f78b422b12149c7750d560cec7f1421b8e32086c3434107820e26443518a08843712642469227037606f446341fd925e25046f181718b2e356a0b5cca101e1028636286c302ee342455080a0828b1a743af893711d62f1c0b88cb10b1612bc20c8a6b1d1a24e43fd892d17ae24d448b8793110a0ffc86286fb04822f32075c36f01d61dec17c82f707460e9410d81fd0e9a0a4c0b58145115615ba0f0c6652026078229cc6650dd22c220c8ca8303222b546b444798b2e133c23c435d89aa14e212fc4af1e0e1ccc12f8ccb08020d742f08817100616ec0bc95168b7718dc880859320dd0d7625786351d1a0d722dcc7c30e0a357467a438788fe1f141c3827505763ee470f409d89aa1b1c04e45b794de0e9a05ccba50171153e2338732861f062c2b6865a84df0c3c13742bd857a153a126c5e5049916d63bc93e0827300ac09c41fb9bce07ea27fc60709fd158e2b185d28b67158c2ea40098ac60022085c563021511762b1845c8b0f161c4df45818b0226fa2c1c583137d16c698e89be8b5f4ecc4df445588aa26fa2d6c5b5137d) (ReplayFast.packedGroup 6 0x161a2bcca3d0a0e190c2bc460d8eee177c66d44a983720fd469a84a88b9b178454444fb806234d46558506871f105429b8709098213ec9ca8de91d9a10ec1c7801c8af311b42c0455388b2160227ac4f51389144620a91aa897b159c2558ae904fe54541e744a588a61af20fdc1fb151d123e19f820f209652a401f8105193d12360c18de70b61060e22d86b6801706e41f980310312002a042c1830109057e6bf848c80f7083c22991a50b0e16040af807a891b082c9b094a90af2517a23cc45929510f5e1088e82878b1adc983837d86fa0e1e0dc8b0086fb151c28285070372154a08cc11906cf01441abd3070b010b460c78269295201641a0958480b3063c25582c708a647b402c8030858f4e94680803f0aba15f42c0426988b24d8468084a484b300d42fd4249a096379c35b845908b6114ca54803f23da364a10fc6e51a35083e38884bc82cb059435b41698d6e46240b2c453006104be7c3812e823328f41f681b30c8103e625782690da102de3cc8c4d0c5d01ee01f820f0c55016607f8e4b0276157403d845b0b0d002e29f801b00b20214071803f001604d41b240a381f2160a042c0a700b314fc6af405183661572012c48b08fe0e9c70f8059138e0a0402889cd0f8600943e182811aba3704599405188fe01644e3848b0502014405b8625010a1b5439d81191386028c7424119816e1894028847f00b2271c2458281010a1b5439d8f2b0dce1adc4e240a388fe01644e3848b0502021436a8164810b01444dc83a7016e028c4e5847f00b2271c24582811332387c15d808502320dac6e8895312a22e4400082fb136a270ca54838315be059639d848d0d0d021602889b9074e02dc31280a313961e4c23f8059138e122c1408e1f02d2060c0428dd112a6255c5c888eb05f6270c56f821f17e61cec14b8da2810b0e9c70f848b030605a402889b9016e189405189cb07161e4c02c89c713320b1c1ca847f02ca00fc117821f13860bec497892d126e25040008b1311d6156c04285eb0f31087e01f8adf04ee123c1fa84c282cb02dc31280a3139611fc02c89c709160a040b289c30e0e2fcc39d89bd052e12846dd416580a226e41d380b70146272c1c58059138e2664163848b072a1a5c17d8c95125e24d449689371282000447d8b1311d6156c3cc8151010a08f462989c50e0212f208cc625074e272c1c5828113320f1418d81650bb20a5c2ef811909ce2fcc4e182fb125e25040008785136a162c8f6844b0b01059618d86250f3219144a89415000209ec4da4119863618941d389cb071626642ec82970bbe04644e182fb125e25040008785136a09eca0a411989ce44ec01f80a702ce149c29681050a6a106c1b383f6816f0e9c05189cb08fe01644e3848b0502266470f82bb13820b443ec8f9702960dac8f689b5000225446e880b18daa3572051c79308fe01644e3848b050201441d389991c3e0e5415d89752102370405889c105a2063c0518f9681631894742405980a226e41d38999058e122c1ca872502ca01644e081cd125a2c4c05b89cd02f6272c0588c850922162c22189b48163122c1ca8999074e0b1c02889b902ca01644e08725016e27340bd89cb039a24b45898fed138a2d1c49b88eb125e2c742578e1f0bb20a5c27380b1137609242c58637043e046427e42498f2216042298b2a843f17ac5da84af0c6e3a8c372879b0e8a33220bdc3a7039a24b45898bb5126e23ac4978941095e1db413a855b0d9a37442f586e504923bfa05bc3a700a226e44cc80591382073449b88eb125e250425782c709160e5453580b713961644061855b0d9a18dc2f086cb1c3502de53583a700a226e44cc80591382073449b88eb126a245c4978b1d095e1a74163848b072a2bfc05b87b90b1626ec63e86370b2a133c2ec85e129421ea470d86d5043d01661d38e1f0916063c02889b90d3a266415d8059139a0e1c46b838b13961d5c30787c5125e24d44a08001122e26d41c283c9079a343412c83570daa551202cc16500a20e9c70f847f00b20e2c4e5817b1fda37443ce89c50daa1b742ec89c306fa01e435b437d8a7613ec34481cf15062e1a0bdc3a700a244944dc41658916059446b817a86b32c54593417b82ca01444dc83a70d3a2664163847f03b6122c1ca89c1039a12bc49a892d126e245c4528b1311d60d646428bc7023a050c0bd435993820dac1ca85d903fe0f5c4e6416580a226e41d3869d13320b1c23f81db09160e541c589cb02ca27040e684af125e24d449689410002245c589855b0d9a09d40a881ff06fa530c4414275874e030c2698a6c82cb0e9c4e5838b06d601444dc869d1332387c245839508fe0aec0c781650eae24bc496894100022c4c5eb89b506b20f24ac283c50f8a09d44e686c10f3233ac4e286d50dc635a45e8813d029a00fc2528479206a26ec16d89bc894b12ac2ae842788b20f062ba858086b3272c1c5872509160c6c8f6908f04f626ec8068a6b08a6273464386b682cb0e9c02889b90d3a05943ab42db96f60224570427b86820d0c5bd416582a20e9c70f848b031e272c1c5836b13320e5415d892f1282000436689b502ca27341be8a6b0f8a220c6cf83c9154211848f641658716272c4cc892f0d9a24b4589800102a211fc0ed848b072a05947c0826f06f6220443141658f2e1e4c4e58999125e)) (q (ReplayFast.packedGroup 6 0x20348378aa310920cb41d493b102f9043608689cc845b15c4116410d938e04ac0a08019137626e40e6892d162631942ec822d039a24b45898c650be61b0c3ba810c845b15ac27387912892160a102c019137505061d389cd0282271c0a2c69d137105060a086430ead0506095856b02820f642458791063634da0a0c9c5137a00643ab892d1626271c2b587911566118409589bb170604364cc89b718ca3fb40a8810c826b06ec083412b977606f42e3410d974207ac72040f38aba1902074c3d70e1e185c050cacb1dad012e2828d8080330e9c4db83f300320c1409589990916028434281350096043488f83ed07ea013c07980e9061904366e28759125e2e644968bd714d6311459289da809702840958019060a2664245937b00960c7466f8b2d10f20fd4086404b860a122c095801901421a1409a937b0e1e03d40ab8a6b13a2073402591e10ea6081456385c91b12117209ac0a10256055c4e3410d94d61dfc38780f50d7211740f984950ee60bd2050c305025629ac09a848b014227040868dc513721d6449b88eb126a229448b825f13850436182812b003202844cc810d149e277c1838a08821b316462d822d1a69028600c8305025604d424586850142137c0a2810c81431a140a089b90ea60a241828999039a24bc5cc8c450256073449b88eb126a245c257869d003229ac4ee82050b160282102c92f17320c144cc848b224d051639289bd009626e20a0c12b003204d44e387b50b260b32086c423138d012e34e814114d500661f98287060a04ac4cc8a6b09161a1400c8205154e1e946c084cb0ea208048f0886104261af4a138bfd0bb60c6c21e80e5125e34dc78f401980320804086842080330c14245812b0d0a0b648f4899914d60d745028a09140e311c8e68e710ef6199449a892d126e23ec5eb883511d61084362858b021a012c4ff8c8f07f229ac00c83ff061608bc29a893305bd006664783f90bb21784292852d0a6a025c4b281791896032431b84ad1bea499400c404b8bb605142f6934326da18bc02584ad29450d7616c812b23d20d7434b900486bb0c14245812b05b21a143ad84210b1647a449a8917126e23ac4528a6b0742097c1ae43a18eb624dc4758935122e29ac5278a4d095e028664284a70c6e178405042d99b02137c2a48200825704ac09a830513f60b644e78d5913de122c3ad892d16263d4c09582d9139e0c144ce848b0eb624bc5cc828b0b12449a16cc12b1c8604ac09a8287082e14744f889ef13f60c14245869705f624b4589866d0c1a2bd436a89f3040b19e416c412b87e61a3c23683a10256081450789e514aa0c1e7ab82fa840b0c142458b03060a04d410285df0eee3b4a102c48b2a42276421a831d1f3e1d62095c68f08da0c14245875b125e04ac5cc8c4513c904ae1828135074211b43478589147a1a543c8831b0d0a0c1c68c892d12722c4c3fd812b0bb215fc19d853323b21ae410284fb0a6a180a095ca3d0b06160409590fd28d90c1e245875b125e24d44968939173221e447d8b1317ae1fec34983071ea2276c4e889d522d61a5c6a1840318763dc41fd874909b21bc433f88c3202a026a347c9cd060a122c33686850eb624b458987770bbe1e6435686d50d1e36c455946ad8d5a1a143368af513891ab61d089c28d5728a46668a068d430a34a9c469ba1e22892336c58908410e86182813509161a54236851d0cda0e8424589e513b21ddc2ef8d728a3b0fb41fa83f3060a2acc55787911a6a04340dc8229044a395c695851d1a7e32a4697466d87da0fd41f98589147a1e448a3822d0cda04ac27d8e590dfa160c9678ee90d191a5609a84171cd90db61b68f928b271ed46708705084620646fc449389261172211c7b516ca33842118f4a8283176c0a0425f8dae097a1ffc6310c5e129c256912086bb47a44e3414194d61d6449b88eb125a2f5c8128885126a245c1ae8140828b05dc2c98bf082832f1c0a283ff02820282349d3d30ef2176441e8b4527a6160c1b895248d1f1e6436a82d88d0b04d44e045c1967a14922b2c4530b0e1236246810523b1120e07f8648826b17045b8813488db0c144cc41358aca0e9c09a85470b8211b426f848288db27342e0813508da10849f38305004a1a1451e91bd23c11a1618285c10f2234641f68547004a359427d94f304121ae4323c6d5160a5002236c1350a8e17044e683050906009451e835f960a18aa09ac5c116fa0e9c2e0835f08da191c7bc879107da0fd409a8031044e1af46bf845c8c8f11b41af85c10f22273418d8305004a1d6c4968b13125e21e4323867987ea2aca323c77726f64f9ca0090290daa3d244ea446d86be17042368f7907ea33ec641446d860a00943ad892d1626191a1afc305004a170451e875b125a2c4c33c879108da273459d8ddb2802176436a85830d7204ac113835e8cf30c14012875b125a320c23693e7162627344e38fed138919b651e812b0c9111b62e08ab308da39ca335ca6306e2277a331c969205225e232bca63205228aa32ac6d5164d193e22e86be8c9b41a43cc85df144919262c38eaf0b05191e31589cc8c8b26f463489b888ab3d447678798878311541e04643925a2c4c315c9bd0bde375a30bc0f50e1e01e22dbc3c30a0d10be2db8a71085d183e0c785470cdd15e60a890ea88db28f42bc8ea508da) (ReplayFast.packedGroup 6 0x24bc0d540198196001453580191bd626ea065c133000901f62c68017899e3312002c3a7139a26dc03e801701960b7c3538725000a0064012875b125a2c4c4dd851b099e27042ef858d22c6303c0fa407d874e2734065800500320c0412889e913de0c7c4e784cf00fa0d2c14a892f182e24b2180c01705de0cf2128c2df002e06ec21780cb0d4e1c9400280190eb624b458989bb0a36133c4e085df0b1a07d48b140cb874e006400b8251067a00144da8e69036615740dc962707ce0fc42bd85af019617644e6848b160a3762165ce5904ee416a159c6fd0d11094616f80170566005c16f848d1566392c2ae82cb04a24b0c5c6425195660c5410582510f210b2e2468ab3019612cc105845b15610ace2c284530aca34042ae40cb8196160c128c58f0061005e00b83a683eb16342ef8777168e0c5c28d883b03d22394497863107361d6a0f4c4cf163a0aca00bc017000a00640f489cd27ce26ec4e084cf168e163463c41e9802e01f44978b1d003226ec26780051bd613da03ec75b20720aec2458bbb08ea2ab200bc9c5139a01f40f480170cca1d0c16f81f509161d6c4968b131bb617644e184e70b422fcc687835c83eb19940dd8303138501f6102807d002d07a64e68017040a01f40f493e70e961d243a18005125e24b458e8879162613dca008ddb0b161ac40fa93d280fb0944245875b125e2c745cc89990e923c1403e84f684a32eec0f3c58f0b0a30320d4c9ef13d63b2c4f84017939a26dc00281a913821dd4165848b0eb624b4589934b0bd617a449c87fb126a23ec5ba892f17320814128899913861b9c5bf9401102e0f94401897d0d32315c7948edf065a44fc130828f03ce23c42878016859726dc0d48775059624b4589934b059600140d489c10bd21dd416f87250f0224bc48189c30dce40dca00836b07260a545dd856f1212163c2c2803104321b4a128c9b70eea0a5c9a5895317220b2a0d4c775040a0b7c00282510616122c3ad892f125a2c4c5eb830d09ce16845f981a91a1e0d742ec857f06760c046ed8adf212615cca3c435d83521604259858f0b0a4be42bd88ae861b26dc5cc8b1d09161dd46ce82970f3233ac4de89990dda3bc45bc8ae511850c2e0dd8303000a10bc3ad892d16261dd414b8ddb137a2b4c5dd430380c21682159c8cb09f20acc40840cb8b0a032a16fc005082e226a165c5bd0eb50ade3bb837684a300144e041e98eb6122c0d5c1bb016905963c587890b0a3daa098c7890f1611d4559412ba7c6276c4d491df0f3608d4a91412985962a1a002c005074d024636a890702510016048800502561f344db875b125e2e644cc8c45136904ae3e68024821b04142be85828123478c002c3a7000a059408693e7025606ac0f480912bae27340128bc113322c5c2ce409183d2001408681650a6e00640d983e1113634643c382b707ce451c0988091003631220f4c005067a04aa0d5c5371756105438880fb050e0fc422e9624825700149f38165021a04ac0d581bb139a009457593670f36254c5c88759069207a458b89c283d34d9c575879b13ea034c4ef41aba7ce27342178aeb26ce1e6c4a98b911402270a095c537082a1a2c3578e2e800b04ac0d389cd000a06ac08684250c4a271c4db9367138629fc3488935125a245c47d8b1319aa27144be8e5b24ca3fb47838267090a0dd42a784b0800b27344db89c70356076c0f481650a12189400c89bb138629fc3488935125a23ec5898cd5138a396c3ba8a9d1fda12145d08375103a42bc267800505bd06ae08681650a6e03ec1f88aaf156606aa0f4c10d02ca1424212834b0c220a540d589cd136e1ddc9b389c7138629fc3488b17125e24d465a89c50dd60dd41b9890311f6199464781f3102e1acc1e99504835710540f481ab04a10b66749849c845b119478042279c0628aa0b2c165034f00940dd842e82cb0e9c4e68b0506062f0416c94011bb61b542ec86b70d7205946d883dd20b600f422e41658d7215ac1168227034e0592181c2d9025704ac08683f107ce2acc2058aaf11da2d9a16cc2d9139a2c1474e940085b30b644e642df94fe24b45898ba1138a266440b86a123910b661af810d103e08b212ec15104b90a1e27385710a49097e0be9102849f153c16c41cb899a1e6c69e825c833f067c0e541eb89ce2a320f4c4150a6e27b4444860b1f0e03ec6c69395155e4fac1278ff5063104ae14a834b177607a45b3410d874e27344db830327ce097c0868303138e0a1c16f877706e60dd43128019137626e40e6892d16261e642f9880d1026212409581cd12721fec34e8595004a26640f5880720de0cb418542df8daa379c35c91890b8e0b7c3c8425f821a0c0c4e3825f125a2c4c9f38019050e0bd4593430b875253bc59843078afa00fa181c9c7021a006417a830312a62e4412f4303997e1e6c3bb82871369097e0e687570eb6097c08342f58daa131a16fc3031cad05960c181650aba16bc2c142d99e021cca160c2131b250a1e134856b045a0b1c2298ab2821b271408689cc845b15ac3c8410d874e04344e3822d020e1a744f38f8912a62e443ad825f858206ec4cf422d821a271c36c9402821b04341d3414189ce1602086c1410c4a00644e3810d14ba27cc5038a190d3a0734496893916261fec11684cf0b2a146c3bb8ba1025626ac24581eb196a))))) (q (q (q (ReplayFast.packedGroup 6 0x133441b822d1c7207ea16fcc5718a640dc11e8f72858b01542fc8bf5029a350a15bc05506722d7c090832485233584485423780aa13347eb828f051a1d5c497816f11860e720fdc0550eb624b45eb8b131a7a018a0fac9bd00aa2eb441b94f9136d07c63ad8dcf125d07ae2b884e70a4d079e59c8ac115be3b320ecc57103d5056e1a1815a835700144e5416597ce273a0a1c1050c3608dc25540558716001600288d700a904c6a8a83ca80ab0e9c002813120ae0152098c3a700aa0014616899900aa00140988aff0356316a098c9cd1382001402a87cf026205940128143072a50144e985df0eee1d6c4968b1319d60d2c5a341ab88ea2caa0a1c00511ae00140a190810f9e0a040d580050f9e345ca4841ab9ada2cac7ef416585f200120add4a90795050e1d3805580aa00143dc889a81bf0b540c4808701c503761f685ae80ab01544e640bb817610542bf8d7680ab015406e81ab000a0ec406f8143020e1d5c4968b1305be00141aa81e70f21050e0dd80dc81bf015400280dd07620d540d58791060a162c0dd80df06160cf206fc1070eae24dc47589c10bbe005c9a040dd938e009458281ab01be39a44da815b06be06ac06f8e690286037402a8005072a0b142c58419004a2714889816509d606d47328e5682cb1d6c3ba8fed18ca24d447d897d052e02a427392650a62270a0adc1ab01be39a44da8005072a06ac06f835f020e00943ad8935122e24b45898143126e23ac162858b02b627147f681650eea39a4a39892d162624d448b8e39015105961ae898282b7319463e8a0681bf050c01280df01ba0154002835f02b606e420c8b051bae17642f289bd09ce14fc2c18d7d094607c20adc143004a037c06e875b125a2c4c6eb85d90b9e0d9a0a1c0dd0616037c0d5932d000a050c0dc815a82870c2cb1340df81ba162406f800481bb271c1c980dd06be050c1d08f270e220fc41f388ed08ba1af20a1c1071e4e1b5464a40dd82ca037402a8005004a0d7c0a18b05056d050e1ca80b30eee177c0a1896f0eb607d4496834f162631945144143828643ca0b2c00500aa0b7406e802506be05940dc801b036607646a885d107ce1e440c491712aa201742c58365026600fc3ad8d7f125a306c10a416586be177c01280dd0eee1d6c4968b1305ea1e6206ec0dd0356009458282de82871b9437187310d3a1fd46588bf502860474751415b88320e6a02ac9c70356056c6f783010eb624bc49a892d163a23ec589830302ca0b7c4e0805515d6375c4dd91110bd64e2c1ad9367136a52dc7c1897d1e76204c34f895f1386271479486c51dda0bdc1484055800a2d0402a83b303f50d6e27385a11efa253c1ad41fb8886506c20c416586060c040fd8165067907ee002830302b637bc3ad892d16261ddc1af85df168e1e641b586d503f60cf2181c1ab02b637bc3ad892d16260ddc6ea829706be06ac180815b1bde1d6c4968b131cd20ddc6ea85e90bd60e8c9b389b50606162c4dd89991bde1d6c49a88fb125e2c7455f959b138627144be84d10d223a4c95343a38746139c180815b035639a42d089b5155e448c20d835b8a220d441ad43a386ee0e4e0d5839313810dde0ad81ab1cd200141bb83a3083216140af89b487470c0c4da43778602056c0d58e691bde1d6c4968b130eee0ddc2ef87990daa3c9a1bbc1ab12da269c50a89d900e2133c85f844286030c140ad8def0eb62c541d1837706010e8e0ad81ab074616244e08303136a50144cc43a387460ddc0ad8def03562c1415b89c08747137c1bb815b1bde1d6c4968b13074616246eb85d90b061604724852d083a343a1d1c1ab02b637bc3ad892d16260b7c1bbcbb90009056e0dd837702b600943ad892d16260c021bbc1ab02b600941af875b125e24b44658b1306ed0e863bb85df192e270a1bbc0dd000a06e41bb830b0832589c1cdc1d90f210dde00287770bbe193409986d50d6e36c421e8b2b1af215a206ec0dd00090a26a3981fe82b70d7c0ad80250eb624b45898377004a06e420c89990eb61684144892f1732449a1c9c0250eb624b458985df1ba90dde2ef8dd682b70d7c0ad8999037200943ad892d16260ddc9bd893d06150dde3ad892d162624bc5cc82a506361e4449e841882b7009400281b9095206cc72b875b051224b449b8b1311d626643b5815b06361e442c584750062163c3bb85df0e59056e012875b125e2e643b582a906361e442c584750062163c64a85df0daa32145d5815b13f90d7e0d589c086bb12bc0ff434b8b1a02a21a2c4e706760c7a0b2c005068a0a540b283030b1e1614018820b1b4e371c1d98f228177139c44480bb0fee39248bb832d88b612ca18fc5530b06041401f4055800a0d5414a805518090c5e72484b2861b139c2c0858321fa4d6a185c303000a163c2c2803102bf082c0af4303a2120012180c1ab27150b7e73a8dd6858b06ac2214251858a10e2113c2dd0745081611e849a83eb286c50883bf20d2254c5c887570eb61a7c4c281bb0049068651585ef1436089c8de885503420904243814d0de907a64d084cd134506ae46b80048267133c6d6408f89fe14bc26f8caf011d001600283a680332c740f48abf1c4500160028a6b0032122c3ad892f163a0814267893b1382175400241038bba1732065c29505da040a00cc3a7000a081400c8a6b152a) (q (ReplayFast.packedGroup 6 0x2a026c04d074d05be2ad8be4809b2734026864d1cd213cc39289b505fa1d6c4978935125a23ec58981a91482269c1ec8a2513de262c2d5859300461a6433286e718ae3ca40b741a996260b140d486790b7a0e6c1d185c90b561a64406882d07e60cb45eb8a071452100c2f282f0873726a41698a4c865b3b2c16989a2858b0f7c16282011e12150a17ec9c10c9a39a402689b50eb6137c1ef892d16260b141f981ab125a2c4c66a89c51372270c49789410d8e24b4589893511f6199437390370d2e19ec4cc92a70ab61b2411e8d98858b0bf436a842f0bb2177c246832d26ad01364e6839d0eb624b458983950c9a39a4205804d07b20e6c33c404d8c9a39a41ce83f313820e543ad840b125a2c4c392839b252a01344d191851b6901363ad892d126a23ec026892f1282156c49b88eb125a2f5c589893516ea4a1c5028a27149a263474486c9055e1a8c5508487029a219431a85170852078a026cb1307461a640a48a071452100c16285e509ae01321d1c98f1d96261a1cdc685147a0e8c1cd815f0b4a00c2205c92d16264f4c4ed89d512fe102c2b784390d320fcc4e882c517a10e761ce89cc819b1644066439d8c9a39a41ce46938eb224d449688fb162605221cec75b072a26d41ce8935125a23ec58989c30d1f27140a4897c815324b458985df0b222d1c2b780a8873b0e744e08b050d0b177c33fc42f0a861b548c481be8cf30f742878d6b083106a60d489f28cdb26744d383fb13364f0417093248c9b26640d586310c870fb45578ca30ea5190607f85a50c9118c63ad86298a9624ba12ed0371ad60974629461b9602063c30791ed006213bc9338c2e868315841d141318fb22c0413f8341026118462fa849088af453c56e8ad5089e115a306cfbd0dfa1f5a02ac5910c05006602a80188257015409540b780aa02da002c0050c51115602a8454826f015409b419d80aa0672301c0551785171600285c484eb015413a41cb80aa072a0cdc005033517ce02a8d9e8b6700142d944d380aa134a2eec0052425175e02a8bf48613015418442ff800a0bfa078c00501e107e600281f882df01540b742e580aa0b92157c055055d0ee602a83b880bf015402f40a980aa02a22eac0551705052602a814881db0014076426f80aa09ba285c0550a15174602a8b5a8b9f01547f545cd80aa331a2e4c055221d171e02a8d3c84b7015412d45bd80aa36722d5c05516fd167602a8b5c8b2701545d1458f80aa2e822c4c055106d161602a8ba88ae701545af456f80aa33aa032c00500c915ae02a8c968ad3001499d4565800a1e3a2afc0051619154e0029416857b001415e454f800a535a2a4c05516c5115e00284568a8b0014ac1454380aa374a1b4c00506d114ce02a90f6888b0154222453180aa439228ec0052975143e002928889f7001496e44f9800a4f9226cc05519b5131e002939a896f00149b744b180aa4722256c0551fc112a602a9110894f01548e944a380aa389224dc05521cd125602a8b84891301547c0448780aa406a23cc055207911b602a881088cb01545ed41df80aa077a22ec0551715110e02a8ed4887f0154467443d80aa33ba21cc055177910d602a8b16885f01543cc442380aa1e6a210c005087d107602a85688833001452d441780aa1e82205c0550f390fa600283e887bf00141ef43ff800a27e21fdc00513610f4600283d087cb00144bb43e1800a287a1eec00514a50f660028a4887af001453443d3800a28321dfc005145d0ece00285d6875b015435943a9800a26521d0c00513c50e7626f83a1091a52a42af839c874b2b2ca7f43938ac20e9418f845b08a608441c943a5947a15842c0402380aa25042ab84690002232c5cc892d12722e445898bd70ff62f9c81e8ba316fe2a2440988ad11a2235442186cf0046440c2d5817d00d212da1c6c7d907190e8e51e848d074211e42c343778fb20dda1d0c39b091a47b4a2f831304162abc018845b0b4a161a1aac5df06a90b5e02a88cf15f60b5c350439d88b212ca1cdc5ad0ac90e4e5578d44871b3efc434438b8fb20eb430791ec86ef14bc2b0857118f6425418643678fb2476439b873909764e0a1b2c0550eb224b458980c1100e0cd445f416b800a1fdc1c6816a86bf015487c42e38ac228f4135428381f632845578f87007e149c8bb821324d109ae0868243841e50b211ad3e702cb1d6c4978b9100020592022c05527a6376a013c00500aa27e44f1936f05160c740698cbf1ea22e2c022952305f20e9411a848910c609ac0118027200621ec17140d18d72034439c824305050d6e37e86b909821cec492916c848326e412089bc86ab015449b88eb125a2c4c2c880b6869f28ac1a5c05517ae2c4c26a85ef20d22e1469e8ceb0de9098649684d50bde1aa48b140778046098489f82ad07520a3c0be91b900ed0c165eb8b1309aa0c142bc9028867b146c2a28fe306e63742181c7d90606130465e430b8afa028a0adc18d02b50c060098300860b2c4c1208fe320d10c0e2a18a232712007456f8d2727063552180c937106a24b45898aa110162114412817f0085090602a8bd71626135481490691a7a3fbc12086f485f3015471842f78da20a6201acdd102a200d411e849d0d02100c77b85970bf50bd602a80351f02093a0bfc05502fd08b602a875b126a245c4978b1d125a) (ReplayFast.packedGroup 6 0x1149f3899902ca06aa039c5610a5e15c451e863f0619011602283a6809715f48ec40458356002c1bb8045019e26641f9875b125e00044f280730095033e3ec8561147a043403e803f04f252a4891863f05d609ec1e3407d8ac228f42ba85810896125a039c7d90ac20fcc51e8341084e01cc2a38c7b07da141c2be870329e501ce3ad892f126a000445289db13a227544bf89610d2e0252022c00b06ee0fcc022875b125e01ac03989e5000226ca039c04b133101ae140814b0fb247b42e5404b925e24d400088fb13b627444ea94d5019e2772022c14b0ac228f41b3830b0af5002e00583a6804f165c2a4400b9382009c0058725008a012c03e85df02220fec1ff83e10eb6480c2c6892f125a24dc1dc807300d6232c58988eb08da303c22180ef10761532088c6710b221d6c09c8549125e373c4d0404b808a009c02583d7136627ec2c88548809706ac00583f307ea011401383df0ce21c940b78bf3098605d42c885df009604420b7c5910eb60ee449781a912823eec13089a280970fcc02540f7849a27aa051c6fd01a101160d589cd0016011405b80271332271416989b6808b009c02280a300fb01f41eb40a38016009c1ef804503561d6c49780a301ee05bc4d0899d072e268a0b7c75b125e25045c8892d1376167c0fa83370ab103de49b88eb125a2c4c497894117e6139c89d833b007e04f408285830b161564221822101ee26844ce85850c1a26aa07bc549136d028e4a093250cda167c145404587ea28f42bd804507ae26cc270875b125e000432089e4808b06ac00583f50af6169451e802701461d6c4968b13008a0b1424140458eb624b4589892f128219b4000804481470fd42bd85a5147a2fcc89d833b014600fa013c9c103560e5400586710e4a03dc01381398eb624bc0d48dcf1441009e005802702de02dc07b875b125e250409c81ad1442157c4d98a5d0fd624c42ac86c7054608842f3843e835b1d6c1ca81ad05e226820d6c3950eb60714a0a83b90359071650c824d145106b60d682ae82732fcc27694a90b7600e42bf813881ef009c00583f507e602dc0b791ed076e0fb45f994a91d0a03dc2e241a98b2224dc475892d16262e442ef842f0ade0ee422186f5055e14f20b7c0270eb618a48b740b791da3962013c00b004e27343ad893711d624b45898281072a0d540b7804d1376167c1268277016e17644de813997e6139ca54803f020a12cc2c1813908de0eca0b7c6fd04920b2a013c28100160fd41f9857b0a0a27343ad83f306aa16940138483009b1d6c3148998804f1bf411d400b874e0134013800b07ae292c03ec55f136615244fd400b93821c94026800b004e05bc73481ab00fa26d20b7c1a91429009e005804d0e4a0e540b78a5514420f5c525855f1366265c977875b0d3217444978935126e15cc58e8b7511f623ac110831b10de009c52e86c7201e49945f28aa11d3e21940e2416f938206ac026800b1cd226ec3ad892d162624d447d892f12822e441ca87250b3e09342ac831b02de08e44d4897b0a7a268c0a485d90bbe26ac273825c847324bc4a0859f0ab20c6c1108b1d126e23ac2ad8027138624bc58e89410b3e15644378395047213a44e2416f8eb624bc4a0859f0ab208844968b13126e23ac22183b9163a24d447d8b751cd225fcaf0899b0d3205242ad890b220213dc27e874900e23b84751400b874e002c4e640278e4a1a9c48584670c5e13dc2ec84cb099e0972005c9c10e4a01340058027035206ac03ec75b126e23ac4968b13125e250458e87250b3e0ee42ac8443044201f44d4899d093616ac2c288131216208488084f709fa05e4a9e407d925e25042cf8559063608844968b13126e23ac22183b9163a240c1778ffd0f3e21bc4f8824d13d601f4a3392e70cca1b9c57a816e80fb24dc475892f163a1c94353807d1216123427384671c9618bc27e85d900ce01c4259896308b62abc42c41a98eb624e43fd892d162624bc5cc894113420f8450b89e901da156c2e4833105a616ac2de85a31026242c410910302f24462013c1a903b61d6c49789410cda0a2c03e80270b3e4c92145c3e10002274a005c9c1009a0a2c3ad892d1626002c4dd82ef05020e541968679049a0d5411c89a2865b1d6c497893711d624b4589894100fa06ac246859f0ab202dc18d85d91c96157412e428b801601344dd828b13810bf624694270d721adc0b48183042211641a18d9685171d6c0d5893711d624b4589892f12820bbc140839506aa167c2738559016e0c6c2ec825d133208e649789410b3e15644968b13126e23ac22183b9163a240c43789c3138a1994373903702df403c0b78bd109a20d8c11c844484bb12340eec4b308b6116455781dc80170e5402681a900161d6c12e828b13420fec178c24d13450a2e3ad892d17ae2c4c1458da907ba0efc28783e11ebe10bc33a84a684bb274c1d0824d13a906a64d383d91b522762005c395009a002c0d489a107f626a44cd89ab0eb6167c497892d172214f436486c712822c4c2f48f5d1c6e40da0d4c3950352274c27c83a113b627743ad83b90cca24bc49a892d055e2c744a088fb162617a40b7940f206e097444b881310de1a5c11e83d5087d002e0268999001606a66d481aa8017274c27c875b036601f449781b9163a13f48d28071260e1164229896105ba))) (q (q (ReplayFast.packedGroup 6 0xd5c2c183f501fe29f4018407995be130405c819d00f102e627881a480f3130456f807907ce0fc405b8a7d006203fc16480b90b0501e61f9807923a215d41e081cf01e502b603580d3011202b401c857d020a05a409c819f80a2394a0b4c185020a15f401d84c10aa20f9c32d8aaf0ace12ac0b48cff08be12cc0da855c815b022456f80ad023200f401f81a5033e12ac0e2c2730e72194439d41a583da15720cfcadf007e0d5c0c0c245030100f6069803d1ca5067653e84aa82d308ac111411995be01e425d8575023209f425540ad87ce02b205cc57508bd02b627880b880f309dc01f406b81a601ac03c807d030e15f41c181050286059c0568aae80fb1f6456f807d031a05a203cc7d901a6063c0e2807d00f2159c20684aa80f304142be845109921cd403c407d8fb22b7c03e81698e6e1ce425f8d2480fb1f642b683430c32181a035c7d901a60fd451e856100d601f48f6810d29522b7c01f829d04f2057e17583c681a715c42738bf301a613b405c8105021a174c2b686fd02d102e605c85ba81a7034c5f984e70ae2076489d803f020a04e698384b281a7139c6c040cf82722662044c3f5147a15842a385070c7e02247b6406b8ac228f41f987d9031e31ec1f6863f0c3215f420f81a5053d01161d389cd1332033c1778045001601ac069815f033a0f7452689f1142e289c5d6875b125e24b45c886c9128216248158be6833b06741ff83e1077e15a420c875b08ca199449a892d094e23ec589828d051e16ac2c982df1ee600dc34c868310a2067a0cec6250e4a07a40e5875b066224bc49a892d12722e444a08b99120623ec58987fb0a62155c2d582f908d2077c37386c91ad605641328be50b7e203c3f78699109e21744338849033a05f411941df9452242c0ef8589220602cc33b41cb93d627cc2668bad0eb619943738465125e24d449684a7128223ec5898bd7051a0a3c29886c90396201c199868283d3189439289e9142228643ad8331125e24d4496893912822e6447d8b130ff6155c36484790b56164c234803711b2219c090811d054e08cc146828f0d320b7a0afc9c302be06aa0efcab712e1057e3ad800b008a033c03580d3137614241778625125e250429889390ff624b4589893511f6240c66a89b7066216ac17c85cf103a27143cb8481090a19943648be5065e0eb2069c06b019e002c2468269292a00fc06983dd13e21d6c2a48b910b162f9c086836b284e1572069c00b019e01ac069804503565254353872503d21d6c0af8b91125a09a4a4a803f0afa12340288583095608640fa415f83be057a0f4c6250e4a27a450880230eb5057e134803f0afa057a0efc75b0d4e02cc497892d127225045cc8b130ff614c44db83310aae16ac17c897d137a11a448586990b12358411b415f891a24bc5c88b1d1282057c5f3855706d6162ca13855d063d057e4f58b7912c5008e011892e81a712342b884e70b0612cc2c5856d0956116c0b4820b155e1b545b3831906360dac62881aa80d7270c00580cf02be01ac177839501a505960b28faa838b1f64603818f144615d42be84ab04e200fa0bac98514321a64349415f891a09a4a5482fd284e47642ae810d0ace057c25540d38eb624b4589893511f61a3a067c9cd074e011400580cf01a606ac31287250eb624d449688a516262f5c31889a11352266c4d181e9133e2aec5d6840308ca171c34b87f1116a12d421540d3819e01140058175038a0fec1ff83e1074212dc3ad831d01a624bc7a88cbf173221e40ef41c58c6226844d4899d1336268c0f483710eb614cc496893916261fec55d90cf03f505d60ba83fb07ba15a41d0812b08321994a98892d0eba1a645ca83a882571f6426083671726061c2be827f025505d63ec84c1165a2c744a0854b134226a44cd89a303d21d6c285892d16262f5c2e38abb00c6086436484ab13560d9c0c3857d0cbd04ae255865e819f011439280cf035604ac09c89a1135226744cd899f06e21a5c3ad853319a224b449c85a716261fec8679037121504e631881aa8257266406793c1001614240228625025604e40ba87590472000411d888b12a229344c689f127c6096c0e24175925e24d4496817512820a2c00088fb162614c44ed897f13ba16ac34c81588257033c9e087250d4e18a43ac8139047200044458951047627c417c812a84771a644be4239939e276c094897e8273033c31493c1001614dc2b885090c4a04e49f389c3000225444458abb136e071617c85ce827313043f483f112c20c3c2bd40cf8a12002c31280cf00e604e44d4899b133e46144d586650d2e2c3c3ab8401125a2c4c0d64139827206aa0d6d43919da2aec1bc881c8273033c1ca804502721d6c0bac92f126a24b400088fb1626276c4bf814913b904e6140800b0fb23574391825517021d6c4978b99051600049bd8c7f12c1033e022800b2c4e01ce3ec857129b22e4c13f84aa808b0e9c022800b07e613cc31280cf14aa0f5c4d989fb141e0cc434b85730eb224bc49a892d1272000447d8bd70ff627942348073027228c452e81e10a721b2446c82b70a661d342bc837e819f002c067875b125a2c4c09c8561147a335489185d907da03ca0b7c69902cb1a5c4c141398ac228f408691d903064d5a039c3f3022201cc0da82da822315842978571061903be0d9863e819f) (ReplayFast.packedGroup 6 0x1745708f750a4e18ec53e401998821562002c3a7007a002c312872500320014022807900d600dc041875b0a9224bc2cb817500462882035c9b31352267c03589a280f301e41eb40378e4a030452a89fb1462283c19884d50d2e100c17d8573125e24d449689390b32166c5cc88fb17ae1fec2f68c3b0be2033c40b8a89006e204c550890f17ca358416b40cf86620784148823e81831c9406780c1144e28143ad8549125a166c0b2834a8183033c27986250e4a008e198875b0a9224bc49a892d12722e4406985990b362e644528b130ff630742d580c1033222cc4038023096a440c4ff82ad017e06c2069c92f125a24e44a08b130ff617cc2ab851b0b5603042cc884304be201a067c9f113d601ac4f3408383e227a2002c00500ef00f4029c0d5035500164cc89c3001614bc00285090032014c0b781ab0eb224bc4a08b99136e0cc42ab858b1552019c1564053801601dc29780050c1600ec00c81ab0a1226dc2a4858b07da2aa40d98bbf00a614aa002c019007a0fcc0028129135100160d5899900160fcc2608077003200f406d8331000a020c4dd8597099e15cc5978130810714dc1f984c10c16033a002c3f30982001406989ba800b14dc3058185014e006c32d80050105036e29b860b00ca27a42678b2f12c6033e0c280a70cb614ac002843701070fc4a4c80da80ef27344cc89c30292011400c80cf007a002c0d5816f0c4a1d644978935125a25045cc88a5162617cc60e80831b9e261403b89e913fa03b419885ab0a363c6c2cc8cb915120ff48e1408382de1d644968b131722020c4db85ab03322712041d1d902b6379c5708b7b150a020a0add1d9231105260a489c282972e447504149808a006401e800b03561894392814902961d6c4978935125a24e45cc88a516261fec60e8dcf12ce27a44fe80ed02da0cc42d586970b32204c1b288b3220612d415680bf0861052e29789b7066226e428486970ae6162c1f68aa90366020c1fa857a8293035426f8139870e03ba022c045133104c634c895a82530f7450b802713e1034e2cb84cf165e257a022c03d0032011203bc9e9130a0cc434c81290ae624bc49689390b322e6458987fb0b56146c03b8364808b0fcc0d5875b125e25044dd8cc1136d00664e680cf007a002c00c83fb135201144d1806b133e05a409c404587f626a41ca82ef001601144cf86970eb224bc4a080d3070606040b3813081a70fec4d4800b008a267c34b8759125e25041ca82ef01a6052c098c9a112ba133c80685951766475200cc0cf007a002c00c815f00f2056c3ad892f125a2f5c0988175029243c46e789fc8293373c508413180f218143ad892f128217cc4968bd7162624d447d8021072a0bbc392819f02920e0c30281870fb219fc098819d1885067e0c387d90c1e103430d415b807a00640af807902b603520bacdcf142d056e01e801902be01e4067800b0c860e5417787250eb624bc49a892d128223ec5898bd70be6056c0a4c149144e28145268165860a2f920a4c165029228a42f786aa82b7476433f815b23121adc2ec8b01089a125a0afc019019e00f4005815f0706182c0c0816702ea0f941ee83d307c2133c5e741758c0a061c3ec839505de1c943ad892f126a250445285f31b9e285c0ba86a7033e0674636419f93fa26144b386970ae60cdc48584671d6d06761c181870fb212fc8f6861482cf182c0c387d90a76029ca49865d02ce12fc09685b28303182c0c387d90a5e19bc32e8b1b1b85057e0d580cf007a034c06a415ba3b200fc13c838c82971f640c780fd04f230aca9640d583e226ea069c00b0fb2052c06985090a5e09ec3ec8afd155200fca54827901aa057a0a5c5090a5e09ec3ec838b01a62bf41f68aa929522abc75283128033002c3ec80cf05de00f41f9814b07ba0f8402283bf0bde056c1b38b95120e04f41d486d50d321d744978935163a23ec79493430032162c51184c682b701141df85ef07e60f8426783dd09f610645ca83a90d3228d43ae874f126a24b4203840511f62c4c5eb8bff03ca105a022c1190089052e00583f3019e00f40ad814b02d3002c08c83830c0a061c3ec81690eb624bc4a0900d06360f2c483827f1f6635a40df416987e61f6450889850bde1a6448386d509b1056e1f98139029707c450b4139808a0d9c21287d9072a0bbc5ca875b126a24b447d8b13012241a45148149130d01163ec80450272056c00e88bd029647b41dd95e482b7011429b83f309821f6421d83f1082216cc01f827902b5052e3ec8c07031e51547c34139808a14dc1f987d902960a045e485b3031a0d340ad4119830e1f64260860b0a6e1982067c0cf074d034e580827f06ce1d0439c87230ca60954ad740b993b61a5c4e840ad8eb215cc49a892d065623ec5898abb02b101e61ee83bf07a601ae34b8bed21e1011629b84c10fb219647c38279172500f61d380450016033c06980ad007a15f4082806b027204342598561260d01ae082857d007601ac06983f30eb624bc58e894100f2162c2b384ab0a8a156418d82070aba12cc0dc835b07ce117a03cc1050afa0434264855d07c60fc422481b306b500f605680d315be01e409c80b90ac212ac08c803d038a00fa09cc55d184a067a05cc079003e2b7c03580b9007e0ba407980b70302343c2c040f383a242ea05cc4bb0aea)) (q (ReplayFast.packedGroup 6 0x1b344968b13126a23ec48b8b99163a1a4436582ef0c4a0e5436e8435196a10bc2ec85f517a2001c550835f05ea063c29d88dd094200d432d81b9160226ea003c69112be2f440e4823d000e199c24e4131831e0b74ac282da821b270c00a80c114d601e44e6850905de18941ca86c1086a0dac098810d137504c621a86910dba136453f892f128203ea086c57109ce0e4c4e240fb81f2033a00fc4cf003d03e636686cb0a622a82067c1511106237412c837a8183266403c80cf018103ce34886dd086a13642fa837b06be071c17a8f0308521a02067c62914fd03066d489da817f0434213803e80ef0fcc0884069947a1584891863e80370b7416840198bf20de42484015802a06aa003c007101500564e0899913860e5400c8015003629ac2c880791c3e214c53f86cb0ae624bc49689370d9a1b0418d8339064e232c5eb88eb0fde20fc0768017136a033c4de401b80f22734734801b1385005600a89c0800f01a40034015938601e403b8a6b0b2226640ed80191c3e0e543488a7f0d9615cc4978935126e1b3419c8b99122e229447d88eb15422004432821d002e26ec1f989b9095e1b4407c86a50c6e08c400a867d017e42ca03bc999138227340ed80191c3e0e5403b82ef0eb624bc4a0855b00f21b344e180c1086903be23085a323da119c0dc862f0062176407f81dc81db180c8128e2117e1036e6e78a1a8037094436e8db504a200144298a010dba10d44978935125a13644a0891711f62c4c2f585e90d9a156c365801b17a103063ad892d162612a449a88fb122e1a4436e856b0d9636d42f5835d15422f4444c823d053100660d589c113860e5400c80b30182266403c8a6b0b2211fc0028853140215cc49689370d9a0ce45eb88eb01b602144de40db803211fc1ca80b301822664535859100f2214c2b9832706361b044da8017019f27144dd81911b0103064e689c1133211fc03c89c30dba36d423f800510a6280436e8435125e24d4496893709b2250448b88fb162623ac2f585e90ab61b343658eff003700a4244823d113a0bda00cc1ab138200644cc8a6b004a076c05980050b2201e43ad892f126a250445285f30a521b2c4058803002a005c00d89ba810b176c70c9024802f005c3ad401b87e6401c35289b8803306ac1ca807705de00144e6802503b6006c7798349134e26a44d684d90eb210d44978935125a2c7448b8b130d9607fc1ae8627133e00641f991d5023e13f44d0401b93820e544e680250eb6006c04280b9937609344de4085800a27341ca802503b60fcc8038085138d006e01281db072a001400d900700f202164e1875b125a2c4c49a8917086a0a242b5401b804a1d6c49789410ab624dc475892d162602cc1ca801b0a7e0fcc04289bb0b3e00641dc833700f21b2c77f8e1b045e18dc01f84a11c9d01e600289c680ef06ac012804c800b009400240538d36280a002c3a700ee03040678053035600143258999278201e49bd876a80f3001432593c114d602e406d82e700f1036e1f9837c80a706ac0028a6b00a6035205ccb2d00172504806800a80a703040028a6b1332033c1f980b902ae2714325805281730304002864b0182033c002899902ae29ac1f980b901a7328c09c40b98eb624bc49a892d1282000447d8bd70be6276c4ee89d113aa25fc05c8be5080617b46c792650be2204a067c1ab000a03043e085150099030606081aa819b164450a40c180ee0014535875b125e250418489b6816f26dca0a854880ef0e9c03b8fdb0009014e4e1937b016e13544ff89d500a625a205bc921125e1d74058c697137101de0d58077000a03545354077835602c4002899902ae29ac05b891100ed02de392800514d6055c4cc80b1016e0fcc06087c307690306060898d140a289c520806b18dd03060b789c10eba199436382f3137902de5218a290b22176c26a875b125e2e444a088cb087a14a420e8463121502c61d381ab000a26643e185150c61027600980cc810713e44e98961099e2cba03bc75b125e00044ec89dd13aa01ae2ed809c80a700044978b96800b0e9c0028076804704cc011875b0bde24b45898bd7092a171c814803d8ade2f42011c13307560efc4d189691422007e2cb8b2e80170a2c4d0400580460014338803d00161c941fa83f300d6007c04182e700f2014c087803106d202c41f6822500722abc0ae40b195be0fcc1fa803107da06d41148a7d155e34fc25d8d2f1a5501e61f9802100f1020e035800507e60fd40118671007a002c39285050af6043c2e180ef00a727341d39039125a2c4c0d589b904822f9419e830513d5007e0358005004600f400f80b700a501e603c83f515be020a029d3e700a62732041c5472172062c01881b5045229f410086230c7d007e03593e7000a0fcc1fa8023007a002c282857b0056170c077801f05d2273407981b3042a3964029c0530bde0eac1df89d51b52268a035c3a7007a0014011806b01061d6c4968b13014b195401c803b07e60fb420f856281070e9c011875b125a2c4c00587d9007a02c4593407980720292029c079125a014a03ccb1309ea2732035c0051b4a002a029c75b074d008e1d3800b000a00f40118052808b0c6c28c4037898214dc20a89ed2435008e26f852f01f6008c30585272c1a45da011cbf303da395c5f981ed15be14bc07d84df2702) (ReplayFast.packedGroup 6 0x32403380971eea149c31e8f8680bb001c02e803280e327b420a860b1aed0176002895f003e26ec29784ff09be0134141908e806b26640038033002a00d40ec80790a1227340198625028a1d6c4978941072a26ec07c875b125a2c4c49789410a6221140bf88dd000224dc41a895f00e2031402e80fb029e11742fd401580f2001c0198395010a0ef404789b3133e1a743ac86cb125e3e644a0899b002a26842678597201a08348ea408f810a01e405489cc802b13fc04794a9002902a6002800700660ef405480c1020e04363ac892f02172c744dd8103899e03ce2cb84f6818325bc16e853b1376133c2cb89310d82019c4e28aa524520f12054c033000e001416d81b9011e4c32042c999000a00cc00381d90a760a1c20d81eb2aa206cc0838759125e02a4000808513c902a60028033000e14ec143841b03d655440d980a7028e00144da8243211d023e29d818f07e613fc26f82db04f60084a54812f0056080c01c83150012042c9f58e86810b15c4273853b0b81020e6cd85d680bb21143ac8937106a24b4589817f09b2175c062814d043d00d62b880050ac2023c7ba40338356001c01a8a6b1332021401280a90eb600cc08180c1021900ce01a8999004a02143ad892f000229ac01989d912da007c0768a14806700140128085000e00d44cc80a90eb624dc475892f0002250458e8a6b00ba020c1c28ebd01b600cc3608f1314321c3c1d2405d800a29ac2c884df01da4ce42fe870f19be1ae43a985d9035e017492c8d210a5903b626f8d8081530094535800507e61d6c497892d126e2504465800117ae23ac07489c7015225b400f8a1481d3494484740c18eb624bc4a086cd14d617cc49b88eb125a2f5c00088cb0b221b0436580e9100e20e40764085806a26645358007072a02cc060802501e61d6c0818085021b1b0430b8a428207001449789410be624dc4758a4514120fbc51585291d1a01ac48540f3818202cc01a8079138200ce00280250eb624bc4a089990d9a29ac2f9893711d6000400383950b221b043658aa101e608bc0198df91c3618dc2578e6f05622742079c103018626e2042ca6b0eb624bc4a085f3126e23ac4968bd70002164429486c1010a03a651480e913a9030601a899914d60014003802507e603043ad892f125a24dc4a088cb0002036c5eb88eb01522702060c7131756105429f8c270e3237e409f40a98be6164429486cb100e20e400b80ed142100d601280a9000a27341ca875b125a24dc5c88b1311d600d44d389ad107a268c21e856f049a26841f9899f178e121c055c6cd017500d60548395006a27043ad892d1626273406083f300f21b3425480ab126e23ac4968b13052e26e42b78f4e818302e44e640ab92ca25a42f284d2806b02a44e68395016600d44e080050eb624bc4968b13126a245c4a080b907e6030201ac75b139a02cc05581db072a01e44968b13126a245c4dc869d006903be36a8db481572704054875b072a27341f980b8815300944cc875b01de02a400289cd125e24d449689371282245c58988eb0156041c03c89c109521b344af897d137212bc71c80cf0bd63d3a055c0ef000e02a4734800507d227341f98bab082a1b543458dd1085e094c1b585d905d61444125910d0712064c055847d09ce0c6404140ab82aa02aa077c0a9139a1d6c0598007000a0e544978935125a250448b8b13077a03060838079138225f44dc84af04ea05ec71c8151019d02a60128999139a03043ad80a900f1033e366855b017712a47b240a9800a24bc4a086cd126e23ac4968b13126a245c0008007072a27044da895f0ab612a405484e7017626e434e84af03b60e541af8f4f0bd60d745448fed154203bc4e240bb8176423a060c9cd0eb6001c4b78395126a24b448b8b1300f205144b780b303b600d2034ccb51ec900d64e089b9095e09d40ff817a802b09ec0984007835600944cc89c3000e01e400a869114fe24bc49a892d128223ec58986cd006a1b2c2f9880b00d226f426a93430d4212c45938555138901a601a8015018201e417780690daa27343e2842c80d329fc49789410be61a4436586cd125a2c4c49a88fb11962e6436086dd086a32d421781511542201c4058a8910720d8c0e4823d09b612743a58667054a0aa42238783095900d653589cd006a01e453f80070182005421a86dd0d8224d447d892f1732250434882ef0c4a0e5403480f3125a2c4c36e842f02a224d447d892f12821a440678531056e28443a5828f08f24d0c16c40cf925a2c4c366893511f6245ca6186dd085e054444180cf06f608f49e182f481e71b343488985130e14c43659343021901a64968b130dba10bc0a885d906d62f5c49a88fb00d228f4079839307e628a4503897128ca11e49a18c311aad00d65358079000e030400a80351399043640586a1094e19a454b82a8806b29fc21a892d16261b7421781510d82076c49789410d9a24d447d8917163a1a441778625072a03cc4dd80f910ca220c46e80cf04de0dec2fb80350a16093a079c92d16261b7421781510bb20dac49a88fb147a0e4c1f98a29140e519411e81c0800f270c00a80c10272043417780790c4a0e5400389cd14fe24bc4a085f30d9a1b2c53f892d162624d447d8b75122e25f4550888301e5001e09c8007139904e61c28e94800f29fc49789410be6)))) (q (q (ReplayFast.packedGroup 6 0x403683f309e60e5439281bb12be26e44e08043800a1d644968b13157624dc41a8935114a2dd449789411eba3f4c2e48a891026208c431897d0026010c0f18329086218b42b9406d80020b5429a832280a30dc429940278b520cac2ac401f944a285443e801e804b001480680e72015008e00085710fb2063c16a853b097a1972008c32b0ae5002ea72881305c9001e2c88498800b0a84000c3a7133206ac003848b000a01b40088023004e009434f869d139a2cb4535833100020014003894100161b046608a19130a05ac4fe4025800a01b40088023004e0cc4003848b00021d642b9892f0d82014453585970016286438780f520960092028c0231399009e041878c8047008c0088051000e122c366875b125a2e440fa89ba804700440368079004601c4042869d141e27f40138a6a810b008c03c8001002201b4198800709161d642b9892f0d822734535859700162864387904b014101c60118001000a03a44e6402380f2008c0a280a900f200440368331000e122c00080050eb215cc042892f0b16139c4a089bb1ffa023c847402380f20004008800700461a7c05b807112f9008e003848b00022eac20a868b04a602a403c801100da0cc42b980850b1607641a287f88023008c000801107e6001430b908e804727341f98079028a008c03c806d0662001c24580010eb215cc042892f125a24e42c58a3d12822c4c3fd86c105f2163c4e280cf011f09ac4e0402380f20fcc0a2808e802303b41f98023028a01b4003848b017a27349bd83310eb215cc0088324817b03b4054c793000e122c11a408f800e1e4c9f3806d0916052c3ac408580da0cc4003848b0eb215cc49689390b362c4c3fd86cd05f201662c7806880a301b419880070916001450d8a2b0eb602f41cb8549125e24b449c8b910b522e6458985890ff63a8417c94f906e60162011c0070916008a012c0f11b122b52000c3a7035600040038025133229ac0948025133201b41988001000e122c53580790d2214042b940018356270c03c8025133201b41988007091629ac34891cd0d9615cc49789351272166c5cc88fb0ff61b34405805d00020a943a586a12c4619ea000c0ed138601449bd8025133201b419880070916000434891cd0ae63954008c92f0b16019c7ba801080a3001c24580511331020e0138a1a800300944cc8331000e122c5358691239a1b2c2b9892f126a24e42cd8b99000223ec3fd86cd13aa017440593430d420a92028c00513be00041f9892f010500961d389cd000e26dc03c81ab1332009431289c30662001c24586dd0d224734366843500a213642b9892f126a0dcc2d385a9173223ec6cc8f050cf50146198800709161a448e686cd0ae624d4496893911f62c4c3fd86cb00a1020e803875880db001c4db405d89ca137408e8aa080b3440c4098ab721a1014619882f90b1e1b74348836500a22364133849e80a30d9446c82b70e960a3424e85cd215d00961d38007133206ac01280b68067163c4db4025800a2734003848b13320fcc8038759125e24d44968941122e2c4c28e89c1137201e42f584af06be033a00ac56708a609a41634007874e001c00a81150065008e0028da913bd00560d580250029006e1bc8610802b273402c801b002a00140198625004626b44d1895d12f61d6c34f892f163a250402680a9133d01363ad8937106a24bc4a0869f0d9a004c041811b0ab2047409082ce8047006c00a800500661894011804d07e61d6c497805101b501360118015003601640028147072a1d6c496805d007b2f5c5898a2b12e6195c26a85ef0a26125401e4023800e00cc3128015003601640268005011e1d6c4978b1d128201e436689bd00a2041c1cf806d0046021428589ba80a31b342128050810b24b45898935122e24bc58e808312ce13340fd856f06be176436084a112e2090c0c38e4718d5020e4968b130baa004c365808315420212011c02313f901b64ad898519ee4ec2026c00525fe0134036408f80b2006c0038015000a00cc1f9808f00db1d6c49b8835125a2c4c4978941000a041c0a393ed25fe25fc4b089d10d9a175400980830d960214550833900da156408e82ce810b24b4589893516ea087c5448dd109120812041c75b126e20d42fc808280b326644e6805900360054019862500f2021402ec005020e017202cc059133102a61f989a10a161b341164059939a006c00a8079015200140838759125e25044968bd71626051c0038033137a26d404792a11376171c07c821f1ba2423c1b5826904860164082802f17ed02a603c8033003600543128085884a0fcc3668051937a25f44dd869f0045013600293ed028e25fc366869f084a0fcc99880238ba208b200dc999139a006c00a8005009a008c1f98085138d008e02683951b52008a026c00700f200cc026875b125e25043668b1d000a26f44af808f00a226ec9508531187e07ec847858b045e02fa047c2e3211d006e4cc89cd002a00cc1138079003602160a2805d8eb21b2c497892d137a25045898bd709aa1b342f98b270b8e2a8410f40359f3226d200dc033000a36a44da801b211d007e28581fa802b00944cc8035002a01e44e68033000a01740a38625072a257c4be89b5003e247c4dd892f125a24dc36583f30a5e137c4a08b13106a26e436685f300262a84422817f182a) (q (ReplayFast.packedGroup 6 0x40de83f10062063401b87d900ae017430c8adf007e09e46a9406f800206f41f8803115d221c40c687d9120e369436a81b7056a024c09d8b27095501763ec81870afa11ea01bc119006e0e3c7c34057972a0c0a00dc001001a086c00d83f300ae1d6c497892d163a2c4c93e829719a5015e1f9801b001a0af420a868b0d5e2b0200dc39507e6006c3ad8051939a02e44e0401b8002003420a8bab03763982006c1ab00ae006c037800c8037006c0068a6b00ae0fcc8038759126a24b449c88fb17ae1fec02889c70d9602444e189b50d9a26e44db8cd1064201741b6895f137a2f2c6ab93430bda19a404d409194ca0002028c00100360fcc8038759125a2f5c028800d14d606ec01089b9012226f426a89c3196e025c2778e288123020c0284057801a01442aa801b211d01460d5801b001a29ac048805700a229145018a150b2e133c66440518002006c04890070eb20034535805700a20d4449b88eb126a22942c889c7137206dc63e84af18d217644de8a830a4a0fe4215405793820004048801b200e1d6449b88eb001a29ac2c8805707da41fc88f8644812300341f9875b125e270458e8a6b0b223cc44dd40578036271a028c1ab0036024402b900700a1015e00d809107a201e40068a6b013a2804497892d126e25044658bd711d627044e3859116161b2c6f18057137a065c30182f302463c8433380c680af000429f896b089e06dc02b40918166006c0068a6b072a009c8038759125e24dc58e894111d6024405086cb0d9a027c4e085911eba26e425780c30c6e178470d40a1946e286a04fc9df13a61b2c01240918002006c01382d5001a027c191401b8356024400d80b11385006e006801b07e601be535806f0eb502760068a6b18820bfa048c01b001a055c53580910eba24bc49a893910f2232c47d87fb138626d44e289b9136e14e4668832103c21b242cc859b01d62a8a04ac9c115de26f2048c01b07e60034535875d00df24bc4a085650a3101460068a6b0eb224bc4a089c10aca2c2a00dc0010376010c00d40278762000200dc9c3000206ec00d8051004e1d7449a88a51372257c4be80951379009e006802714d6020c08640518002003400d81bb02ae29ac1f981f702661d744978935125a2c7447d8bd712be271433289bd15f6144c4dd897d0b2e317c932806f1029009e0068157004e27043ae800d14d6271403589bc809f14e4932809c804f07dc006401b80020b54006801b009e0c8a00dc00d005629aa006c1ab139a270c013800d003626d2006c00d136d006e3ad8371125e24b449c805112822c4c3fd8b77183a006c55d90cf04c5009e4e689c3001a4f9c013800d0c8e01ce000818320fe1d4c0db855c804f2c0c5899480801b06ac00689cc804700040c782d50a760382006c9b5001a02dc4da8023001a02f43ad892f125a250458989bd137600642c48109138d0036011800d004e04cc016c75b125e2c7407989ba804f00040db8cdc801b00340548000801b008c4da8759125e24b44a08b1300e626f404880dd1376009c2c480a1001a00b4060404b88b641fa006c0c5001a4c1c1fb847108ea1adc0258450818b00040628c0c814313345d68019138a028436486ef00c5037606480cf800215840c68353011a04ec0db80dc819338a400040bd800228f46df4091804626d43ac892d00e626f43ec8b13125e250421283f3025626ec0138bad0b120244050cdd11c6e1b244e240738002008c3ac892d162626d42da86d513861b9c03989c503061adc35c907f08a61d4c2ae8a3d041202f2039c0010046270c4da83b10142249c0db855d00e502de042875a815b2ad44c840238002008c054c1bb0085023e194880712160afc7f18dd080e700040de83f107ce0a1403881b7010216bc993404392fa1a644e1404182de2814351898c8047008c021802b946e26ea011c00100861d644968b13126a23ec4978941136a008c4e189c713761b0421a86cd0d96178c01389c51c6e11dc2e686670cd21f9ca0e845b036e0102011c0010eb224b44da8509005618940218b13126a23ec45281bb00e6270c4be89b91576008c4af80a9011e2712054c6e70a7206b2047c50901520fdc5428f1b0daa476420084d9027a2072011c7d90ae2063c29d80230cba27142c580ac8057010c3ac892d162626d4047851d0bb202dc06780c9005603a60db80008057000401584e7234a116c92b40c9819202a41a883b30619033e4e0854f1122271a064c3f100e102de00083e905aa0ec484780b700560d4c0c481bb048d031601784532349023e4e1808f008626d405080b70152030601580bda60e299c1fb40b7800202a460640a18eb224b45898abb125e25044e08f5d014102a601784e708a64e948d2833b001a30842c0408f9386010c4da8759125a2c4c55d83f100e2043c04789c101433f4c2e48a8910122712047c001005606ec273893711d624b4589892f163a24d4b1283e7050a06dc0eb8459008202042d7932722ee25f401f91d9282a27044dd92c304f2095c1dc844309ee07cc54487490e9a13447768e93034501c6606800080871d64021808300e102167cc89c68107000426f852f1c3a38a2038cb91072a2704003c005000d010e03683f30222270c1f9806d09e626d41ca807100f2257c4dc804311222702021c043148901e60dd800080e3) (ReplayFast.packedGroup 6 0x2aec2e48ea3220216d436a82bb00d201cc02f40698002018604580011a9a0d4c064405380821d5c4968bd700c2014c52040619722001a02fc92f125a2c4c4a08f5d1fa6017c2f285e9275e018202fc92d1626017c217859f01ad01760008395001a01e46f780b3076201043ab89cd138204dc0008079001a37bc1d880410eae24bc4a0806d136a3d744968b1301660e543928fd3007217642f4805d0ce6018436389c480c3023ca07405d800200346f781b72c4a139c22d90fd072100e64968b130aa6017a01bc4b90e021cea017c1e7006d00463778422801b06ac006801103de0034008801b800206ec10d87c10599004600081bb003600bc02589390ff6004401c402f80020034017805d002206ec2808097099604cc030875280bb000400d802f036e026c00881bb260e0144255875b125a2c4c4e6855d19a617642c0405187be3cfc3be402f800200bc008801b0376041c3ac89390ff600e69f380b0806b146c034402f80020fd404d8031011a043c017801b0e4a00440dd83ed036e41fc72b93e70eb624bc4968879162600d402489cd018626d418d8b2705262f9201ac3df0ef900be0008035005e004400d92ed248206ec0838759125e24b44a08b131bc61e0c01c95f105c23b3c6a44039800228f401780350022006c0dd81070eb224bc4a08de30b161e0c92092ed125a2c4c22a8f8912721fec9fb80c51bc2177400c85f700721b04026898e8073027452b89f513221b243358172806b00449f389cd00020034017801b0376083c083875907da24b483f8b130b42374420f86d500fd00be0008a3d001a026c06683f5006216941f681b7012500460178039001a00d4008404b800204d43ac4023831e15c429d80230cb6571c26440118002004401c8395003606ec0838759125e2c744a0804b00ba4034110809f0002006c0dd81070eb2271c7cc89cc809700e48478001003600e400681bb020e00bc4e386cb0d9a012c028832b015200e44e389cd0002004400d80390376041c3ac892d16263e0c4dd80af814a26f2054c00109ce15c42d08f7d00f641fc296845b062d029626681fa80f700042738f7d0a760a1a028c78300220e5406e89d28097000401c801b0376041c3ac892d138e24bc4a0802f0022503c2c5804b136a273458989bd003201ea025c00109ce15c42d0804b0b0100be01c800d03de00e4008875b139a24bc4a089c7005e1e0c4da801b0eb624dc475892d162624bc4a08f8328c20d844e0402f8aa6503a008c02f001a00e400880358c12423a008c001000a00bc052800d003600e40dd81070eba014431284f3072a19c401a809d25da49047cc8a0914ae26444b986c90602166c0084035800200d40de8b00806b1a9c49a8b75125a02940578f75015200d44cb8a0f12f2147c3978dec815f00041f681b725c1029600082d50a8e0c8a028c001005e033c714402f800200bc00d8039001a06ec028908e813b1b2c3638a5680a303d438786b9016e092c7c69138805f0004017801b007206ec083875900720e5404e402f803600e4006908f005e000451e83ed1c5206f40db828525c2169472b83990b6d00ee4fe86a3130900e6000800d003602940db80af00a201e40378da5007600e407592df03aa1a343ad86d506b103c64cb86a3141d0146000800d014a06dc0578725072a19c43ad892f163a014405e8f310181014600080a5001a06dc057875b072a0142052c001001a006c0db80af0eb624b458980a480df4c1c03740af80f21f0c057829a81d7000403c80e79506039a028c051000206dc2ae807901cf3df48d5406f81361f646d2857d030e01bc588803081bb00143ac892f163a15cc07384fc815f2b5c0ea40a5800203641fa8ae9013600c40db81bb07da41fc1cc80a51b4a2c040c68632814b00041f6907f1cae080404d83f5006202341e18507025a4c9c05280ae81b300041fa8ae9013600c404681b7040206ec06e85a51a9a141c1f682d520fe16bc1e193270a4246aa066c09b1cb23ba415940c780021f6416a82c3031e09e413f8619079200fc0b0857d01b21144043850c818b0004297924f03f23dd2061c00d0ce20d2c4de40c1944206a450a40bd8b2e033205bc00109be253c35c932b049648b2040c0510eb1008e00082d50a76063c96880228037003400d808107e602dc53580bd03fa1d6a05ec00114d61c3c0de8db10d121a1c7748413081e193a05cc00107e20f9c0de81b70b5e00c205bc01b01024f9c03c875b12721fec058c5650a4502a61a78a6281030004006801b010206ec30e908e8103006c1f9875b125e2c74040810300bb288402e89d2813b2e444e6800713b23e64522408180020034013801b037606f449183f107ce06dc0188ae90aba395c2d78081264e377c057816102aa160c01c856d242a0fa41e5407b8baa04244dd402f947a00bc2d6807a81230684531405d9f32286a00dc00d00360654000800d00f2248c1f9805d0eb624b4589809d036e395c0998091012d0276000805d0eb624b4589801b139a0fc404d83e7036e334c01884ab0aba16bc2ff409b837a000204bc75b125e2c744a084f7281e4cbc4e940938b5e1922048c0650b2e28844e98f8b142101be255857d0c01017600d800d022a017202bc001037a0fc4018856d00ad0176000800d00360ec401b875b125a2c4c1f3806e80af))) (q (q (ReplayFast.packedGroup 6 0x29c43ac892f1282232c04b806b0f9228640b8800280d7008c53880330086011c031806509aa1b3436586c114421404001c0032019012605380e1009101962ee87c9146100d602586cd0066008c03a806500d617bc03c8a71016a136449789bb0dca250424d803480eb00cc02380290046010c006808b01a629c43ac892d162618ac4de85ef20d2150c36a82010aed019602586cb0066011c011800d05de01944f589e90b3a17bc39380d68067012c01480890086008c03c80b5125e24e43fd894114e2003453580630c4a02cc36586cd137600cc4fd84e325da126c133801504861fbc05b813d020a2124058817d19cd00ce0118029011201e453880b5009626ec366892f163a24b4589894100d6142c01980a480d7011c4de406380c6010c8084063812a00ac0314069812a26ea031c095004601e405a8a7114d6012c36689cd008e24bc58e892d1626250401180430a3a26ec4de850b0bf2133401980628097010c4e34047808e00a41de80690086008c03c8a71009624bc465810700f6028436686cb0d8214040358572808f010c03c8047004300840564047801a008c0218029008e01a405086cb0d8201e45388759125e232c2808573044201ae4dd84cf000500d63ac892d162600d202cc51b00b1011e5358421008e026c255404789ce15c429d80470b06196407f846b00e100a6011804300d6025404980bd026601e453880b5125e250446580db0ab21b2c36086cd1376000e0598931023e00a440588b1104a000c03a4093812a008c53589cd00f2024c05a4095811e0032035c02300860f44006806b139a115c847406b80f2008c538806b0eb6024e4968b13125e25040118043136e27044e389bb0aa60ee4366858f093602ea035c08b01c6341c2d280c8808706ac00680430c96010c011807914e229ac3ad892f0216024c0068079008601ac14d86391cbd01ae011804302ae01e453880930eb629ac4e28095144e01ac520409587e601e4011804314e2024c3ad892d17ae025453540938086006c0068043014e447c011807914e229ac04981f100fd001600283008003032c00040eb86de0002073c4330001038e0cd800081c3074c00040498092000206fc11700010376614800081af001452840d590e20002067c503000103365a48000818f556400040c59c3a0002061d44f000102fea0d8000816f428c00040b1993e0002046c08d0001022e045800081572a3c00040a985720002053c295000101d60028074813f0d1c000409d867e0002049c001008629ac0068295223e00aa021c0430355014e00084e707be0a54246949501a22d9c19d86b50965010e000800d00f2008c04d8043012e29c40db875b125e042c255855d00a6184c324404380f2010c04d8092812f00040de829501160fd485180488127008c028408f80020a540db88f480d300040de82da807300e40004061944e018426685c680c32c4c5138a17149a133424a8086807300e42ae8cce80870004006802300d2130404781bb00860182047c0010376026c1f383f1214600c40db800f011e1bf4a27408f80020fc4851809b010a513a043c6c90b0902160009495037a1d9a03fc9850d32285a030c00100c206ec0118a7107e60432030c00d00d2026c03080738956014a034c001001a008c03481bb14e20fcc06a406d93161a64520406980020f7c0dd829500c200e424683e701a21574aac8cf123b1018600083f1037a428c01880ff036e513a029c001052a123401c805280bb03dc4f740538aba161c05f84531821011e2b881408073000424682131c9612948514027a01626ea011c00105aa00345568295067e0ae40db83eb2ab100662478000801b006453b800c8033003403c8def0356000400c8a6b00c20ec44dd89b9099e165c0118cc9138d008e000807900c226ec1d8801914d616e40208a368033003453b800d00f200646f740218d22487a00cc001004e01e402380b3136a27340d583b1020e271c01c89bb13720734497892d00a625045898021137a162400c40218002008429d802301be159c0384053810a06aa01cc1ab139a0e544e08757125e24b4439803880330064084402780f200346f781ab001a0aec03c8047004e008402989cd020e1d5c497892d12822c4c4da89c11fa6271c7ae8f830155014e000818f21e9011e000800d14e60004029800d0576017403c8def076201a4089818f013606dc036870715be01cc25f847508a20fac0b19559008d01ce000818f1a6600c42628087008d01b63ec8dc9000206dc69992450d1101a60008079001a37bc1d8802100a60aec02e80610882037c04d81b7006211c41f595591536038c2a08f9080c3000400682bb00c10176000807900a606dc07340538002003453981ab00020034029805d00f201a46f789cd0762044c0208757125a2f5c51b8a17142243c44fe4069800201e402e80530fb2003415d8def139a0ec40c78021008201a47cb83cd06362ba41b58473097e310c2eb40698002044c13c827f00be12ac06395ad08a1017e2ba830680bb000402987d9001a0aec03c8def139a0ec429d818f0042038405380fd04f20f3c1e6831b15d20dac239885e80a700041ca800d00ba01e46f789cd0762014c000872500ba01e40068def076201043ab892f1282270449b88eb139a02cc1ca89b5125a2c4c7e98f5d1386) (ReplayFast.packedGroup 6 0x1d6c4978b1d128201ac000800500f203c40018def002e003c00980090eb624b4589892f1282003405385a1136e271424d80110d9202ba009c079001e000400a400f8002005c00180791bde0254003875b125e003c6e78012802f025403c803b0009003e006800700b2244404e839501d2026c00e80c301fe16c41f580708003001c00680011222005a000c00f07e2003405b809500f2000c0004017800e0e5400b801d005e0254099800300f237bc016401d800601e46f78725012a001c33880bd0eb624bc54a80c0802f001c04d83f1006202540018079003a003405385a1002603fc2048034801f01e4003800d00b2003a00ac09b00a1001e0d58007000a01e4020800f8006003404d83f107ce02dc01882ed01a9001e00a800500f20104010800f003e01fc2cb8007002d007e006809d01d20f9c30f855d0b62012a007c015001e001403c807f0082001c036875b0b3e24bc58e83e71e62003404e80e90b62026c061400f800a003403c804100420274011809b07e203a41f3803101aa00cc007803f01560ebc01b4015800a01e41f9804080131d6c497800d1b9e018a002c1ab002a0024006800514d6000c053928f125e2c7400f80e700ce009a00fc009000a000c947892f128200540228a6a802b00a4004c015000e1d644978941163a0014535839500120284365800d05de1b3401289ba802b003403c8005070a03740048a99019a027400a87c50796049c05f8b7a802b00e4001800d00f200146f780cd01ca29ac3ac892f119626f402a89c0801300143e18157001a0e1406e80cd14d6000c00a812702a6064c00480df0c4202fc10b4015813a515402d4005800a06aa009c003001a029c02f807c800b0014003c00300f237ba002c00700520014003c02b003d00160028013002a297400392ea802b00141f9800d00f20e5400f801300061d6449682ef000e00e401e86c1000625c400a8a28807303b40064007801a01e400383b6803f273400f80130052003405385a10eb224b4589892f128226dc4e28011137a164c4dd849b0b122052014c003001a029c03c83f501360bb405b8031011a02a200fc013211e007c00280030052015c0374029803e003405385a1072a020200fc00507e6036200ac98f009a281a009c9cd000a00e435386710eb20034009800b002a007c0488e5900f21bf4125808507b61a3200fc759125e250458e800d05de1b2c00f89e913d6035c806401f8eb224b45898052802b1d640028013001624b458989b70086026c00a804f138d0056006806901920234024400b80720034014804701d2026c2ae800b002a12ac05b803101fe012a005c93711d624b4589892f12822c745c889c700ba163c366801f095216f400581770175017602e89e8808f09b4006402980f2018c1ef80a2802700140068759125e250458e82ef072a016402389c70d9600a4002804700721d64496800d000601644e38079162624d445283f300c20dac3318dd12052261c4ff80130e5210c2030c0a7013a0c4405581251ad21adc1f681012451016603c8e590dfa092c00c86b70d1a36c4542849280730034003c0a701d2395a002c039211e273401c8759125a2c4c00680a7000a1d4c00387610a3900a64dd900d04420092003c0e90ab9001602c80390eb224b45898005138e014c4db400580b200ac03c839500b200e43ac8b91000613cc04183f3000e03240148a4512da280c08786cd0d96001202cc0390eb224b4589800d09ce14742ec89c700c201641b58435138501862298d0109660fac2d84059816e029c058831101fe538a029c043009f1b3402c403980ca013c0298039139a1d6449784f3125a2f5c5898941136e01844e28759125a2c4c008892f1282126c49a88fb0cca40dc2e68375102900e6027800300ca1d644978941163a0034053806b0071014e02780650eb2014c4e68759125a2c4c4978941136e126c4e28011138624b4589893511f60562029c92f12822c74001800d014e03a4541805300d7403418d894b01cd014ea4a8079091a018c0298345067612cc23780b6809f26ec027806b137a27343ac892d1626003466a85ef04d9013e03580650eb224dc4758835126a23ec00189bb00f201d404d807707e601cc027407789be14bc0628b7a80eb01940018077139a01ce4db89c11386000c3ac893712721fec475892d162624bc4a08b9112be16ac2e481790b7a440c005404f94aa25e44cb8a5d149627ec5078043009d01ae0328759125a2f5c589892f11960034035808f00f2000c0068a171442259c4f48a110b5611e4039806307be285407780d080e700341778e03237a40d426a85ef0daa026475884a280d726ec0328759125a2c4c04189cd00d3003416289c080cb0194034800d146e00e2032c9cd1386003403c83950eb224b4589893511f60bbc347401186e60042031c073013e029c24682ab00e5017e1c181428097029c8b0805f0b05011e00c800c8087166c19a8572806b02ac69394a8801744040054033813a033c1c182c08053265c003898a80470e0410880dc800706ac01a80030066011c01480230086003403c81a7016a041c27583f107ce026c074892f016e031c01880db0316003c34f813b15a6261201ac0030052010c06983f3020d000e0198063008e00a40118043001a012c36086cb0d9a00d403284d500f2)) (q (ReplayFast.packedGroup 2 0x2f5c589892f12820024002800d014e168400884eb0b12002c26685c7136e021c4e2400f800601e46f780090eb624bc58e8103000e003404e8019001d00460008079000a22e4271400f801a001403c8001020e029c05c80ea8013000404a807914c20012000c0070036003c0008017000601e46f7800d014e) (ReplayFast.packedGroup 1 0xe9c0d5800300f2002400781c30eb624bc58e810314d6000c03c800f0386001c000875b125a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h113 h114 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u98 := (R (R (R (R u114 (R Z2588 u113 113) 114) u116 116) u118 118) u122 122)
  have u82 := (R (R (R (R u114 (R Z2589 u113 113) 114) u116 116) u118 118) u122 122)
  have u18 := (R u82 Z845 82)
  have u34 := (R u98 Z1693 98)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),Z4104,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1752,Z2410⟩,⟨⟨Z453,Z3606,Z453,Z453⟩,Z1207,(R u7 Z1973 7),(R Z2619 u59 59)⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,Z1457,(R u98 Z2154 98),Z2835⟩,⟨⟨Z769,Z4035,Z769,Z769⟩,Z1562,(R Z2323 u125 125),Z3158⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3412,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4122,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1795 u67 67),Z2432⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3653,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1269,Z2011,Z2666⟩,⟨⟨(R u6 Z651 6),Z3835,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2205,Z2857⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1604,Z2342,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z368,Z3456,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4141,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,Z2466⟩,⟨⟨Z539,Z3715,Z539,Z539⟩,Z1388,Z2054,(R u54 Z2755 54)⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2259,(R (R Z2911 u116 116) u118 118)⟩,⟨⟨Z898,(R (R Z4069 u27 27) u91 91),Z898,Z898⟩,Z1628,Z2367,Z3298⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3524,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1174,Z4163,Z1174,Z1174⟩,Z1905,Z2486⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,Z1420,(R u121 Z2096 121),Z2813⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1529,Z2275,Z3097⟩,⟨⟨(R Z973 u18 18),Z4087,(R Z973 u18 18),(R Z973 u18 18)⟩,(R u65 Z1679 65),Z2386,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4109,Z1037,Z1037⟩,(R Z1768 u3 3),Z2414⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,Z1216,(R u7 Z1978 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2170,Z2839⟩,⟨⟨Z777,Z4039,Z777,Z777⟩,Z1570,(R Z2328 u125 125),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3424,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u82 (R u70 Z1095 70) 82),Z4127,(R u82 (R u70 Z1095 70) 82),(R u82 (R u70 Z1095 70) 82)⟩,Z1806,Z2439⟩,⟨⟨Z513,Z3660,Z513,Z513⟩,(R (R Z1293 u18 18) u58 58),Z2022,(R u54 Z2703 54)⟩,⟨⟨(R u70 Z664 70),Z3841,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,(R Z2220 u123 123),(R u54 Z2862 54)⟩,⟨⟨(R u82 (R u65 Z826 65) 82),Z4057,(R u82 (R u65 Z826 65) 82),(R u82 (R u65 Z826 65) 82)⟩,(R Z1613 u64 64),Z2348,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4145,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1876 u5 5),Z2470⟩,⟨⟨(R Z552 u44 44),Z3721,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1392,(R Z2063 u72 72),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,Z2263,(R u57 Z2926 57)⟩,⟨⟨Z911,(R (R Z4074 u27 27) u91 91),Z911,Z911⟩,Z1636,Z2372,Z3302⟩⟩,⟨⟨⟨Z424,Z3563,Z424,Z424⟩,⟨(R Z1184 u8 8),Z4167,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u54 (R u6 Z1925 6) 54),(R u57 Z2503 57)⟩,⟨⟨Z592,Z3761,Z592,Z592⟩,(R Z1424 u91 91),(R u121 Z2104 121),Z2818⟩,⟨⟨Z739,Z4022,Z739,Z739⟩,Z1533,Z2297,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u82 Z979 82),Z4091,(R u82 Z979 82),(R u82 Z979 82)⟩,(R u98 Z1724 98),Z2390,Z3318⟩⟩⟩,⟨⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,Z1777,Z2419⟩,⟨⟨(R Z469 u66 66),Z3619,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1234 57),(R u71 Z1994 71),Z2652⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1476 u125 125),(R (R Z2191 u44 44) u59 59),Z2844⟩,⟨⟨(R Z786 u72 72),Z4044,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1585 u91 91),Z2332,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3434,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1116 7),Z4131,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1825 u34 34) u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3670,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1298,(R Z2033 u8 8),Z2713⟩,⟨⟨(R u70 Z673 70),Z3860,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2251,Z2878⟩,⟨⟨(R u82 Z873 82),Z4061,(R u82 Z873 82),(R u82 Z873 82)⟩,Z1619,Z2358,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z391,Z3505,Z391,Z391⟩,⟨(R u71 Z1153 71),Z4155,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2475⟩,⟨⟨Z562,Z3735,Z562,Z562⟩,(R Z1400 u27 27),(R u57 Z2072 57),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,Z2267,(R u121 Z2944 121)⟩,⟨⟨Z931,Z4078,Z931,Z931⟩,Z1640,Z2378,Z3306⟩⟩,⟨⟨⟨Z437,Z3569,Z437,Z437⟩,Z1191,(R u98 (R u70 Z1944 70) 98),Z2594⟩,⟨⟨(R Z602 u5 5),Z3767,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,Z2112,Z2823⟩,⟨⟨Z749,Z4027,Z749,Z749⟩,Z1538,Z2304,(R u57 Z3111 57)⟩,⟨⟨(R Z1002 u116 116),Z4096,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u114 (R u98 Z1731 98) 114),Z2395,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3386,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1057,Z4118,Z1057,Z1057⟩,Z1784,Z2424⟩,⟨⟨Z478,Z3644,Z478,Z478⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2656⟩,⟨⟨(R u6 Z644 6),Z3830,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1480 u125 125),Z2197,Z2849⟩,⟨⟨(R Z791 u72 72),(R (R Z4048 u27 27) u91 91),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1590,Z2337,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u98 Z1836 98),Z2462⟩,⟨⟨Z530,Z3708,Z530,Z530⟩,(R Z1318 u122 122),Z2043,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3864,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2255,(R (R Z2907 u116 116) u118 118)⟩,⟨⟨(R u114 (R u82 Z884 82) 114),(R (R Z4065 u27 27) u91 91),(R u114 (R u82 Z884 82) 114),(R u114 (R u82 Z884 82) 114)⟩,Z1623,Z2362,Z3294⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3514,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1892,Z2482⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,Z1416,(R u57 Z2080 57),Z2808⟩,⟨⟨(R u71 Z721 71),Z3886,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,Z2271,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4082,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1661 u34 34),Z2382,Z3310⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3591,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1198,(R u7 Z1962 7),Z2613⟩,⟨⟨Z610,Z3787,Z610,Z610⟩,Z1452,(R (R Z2140 u44 44) u58 58),Z2831⟩,⟨⟨Z758,Z4031,Z758,Z758⟩,Z1550,Z2311,(R u57 Z3118 57)⟩,⟨⟨Z1015,Z4100,Z1015,Z1015⟩,Z1746,Z2401,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,Z1754,Z2411⟩,⟨⟨Z454,Z3608,Z454,Z454⟩,(R Z1210 u72 72),(R u7 Z1974 7),(R Z2620 u59 59)⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,Z1459,(R u98 Z2158 98),Z2836⟩,⟨⟨Z771,Z4036,Z771,Z771⟩,Z1563,(R Z2325 u125 125),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u67 67),Z2433⟩,⟨⟨Z501,Z3654,Z501,Z501⟩,Z1275,Z2016,Z2667⟩,⟨⟨(R u6 Z653 6),Z3837,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2214,Z2858⟩,⟨⟨(R Z814 u18 18),Z4053,(R Z814 u18 18),(R Z814 u18 18)⟩,(R Z1609 u64 64),Z2343,Z3245⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4142,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2467⟩,⟨⟨Z544,Z3716,Z544,Z544⟩,Z1389,(R Z2059 u72 72),(R u54 Z2756 54)⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2260,(R u57 Z2923 57)⟩,⟨⟨Z899,(R (R Z4071 u27 27) u91 91),Z899,Z899⟩,Z1630,Z2368,Z3299⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3545,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1176,Z4164,Z1176,Z1176⟩,(R u54 (R u6 Z1915 6) 54),Z2487⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,Z1421,(R u121 Z2098 121),Z2814⟩,⟨⟨(R u71 Z730 71),Z4019,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1530,Z2276,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z975 u18 18),Z4088,(R Z975 u18 18),(R Z975 u18 18)⟩,(R u65 Z1684 65),Z2387,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4110,Z1039,Z1039⟩,(R Z1769 u3 3),Z2415⟩,⟨⟨Z463,Z3615,Z463,Z463⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3817,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,Z2181,Z2840⟩,⟨⟨Z778,Z4040,Z778,Z778⟩,Z1575,Z2329,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1820 u34 34) u44 44),Z2444⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3661,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R Z1294 u18 18) u58 58),Z2023,(R u54 Z2704 54)⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,(R Z2221 u123 123),(R u54 Z2863 54)⟩,⟨⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1614,Z2351,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3473,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1148 71),Z4146,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2471⟩,⟨⟨(R Z553 u44 44),Z3722,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1393,Z2064,(R u54 Z2767 54)⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1514,Z2264,(R u57 Z2927 57)⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4075 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1637,Z2374,Z3303⟩⟩,⟨⟨⟨Z431,Z3564,Z431,Z431⟩,(R Z1186 u8 8),(R u70 Z1935 70),(R u57 Z2505 57)⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,(R Z1425 u91 91),(R u121 Z2106 121),Z2819⟩,⟨⟨Z742,Z4023,Z742,Z742⟩,Z1534,Z2299,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u82 Z980 82),Z4092,(R u82 Z980 82),(R u82 Z980 82)⟩,(R u114 (R u98 Z1725 98) 114),Z2392,Z3319⟩⟩⟩,⟨⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,Z1778,Z2420⟩,⟨⟨(R Z472 u66 66),Z3620,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1235 57),(R u71 Z1997 71),Z2653⟩,⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1477 u125 125),(R (R Z2193 u44 44) u59 59),Z2845⟩,⟨⟨(R Z787 u72 72),Z4045,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1586 u91 91),Z2333,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3436,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u98 Z1826 98),(R Z2459 u64 64)⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,(R u82 Z1306 82),(R Z2034 u8 8),Z2726⟩,⟨⟨(R u70 Z674 70),Z3861,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1496,Z2252,(R Z2884 u64 64)⟩,⟨⟨(R u114 (R u82 Z875 82) 114),Z4062,(R u114 (R u82 Z875 82) 114),(R u114 (R u82 Z875 82) 114)⟩,Z1620,Z2359,Z3291⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4156,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2476⟩,⟨⟨Z563,Z3737,Z563,Z563⟩,Z1412,(R u57 Z2074 57),(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,Z2268,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z937,Z4079,Z937,Z937⟩,(R u1 Z1653 1),Z2379,Z3307⟩⟩,⟨⟨⟨Z440,Z3570,Z440,Z440⟩,Z1193,(R u70 Z1946 70),Z2595⟩,⟨⟨(R Z604 u5 5),Z3769,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1434,Z2117,Z2824⟩,⟨⟨Z751,Z4028,Z751,Z751⟩,Z1543,Z2306,(R u57 Z3112 57)⟩,⟨⟨Z1004,Z4097,Z1004,Z1004⟩,(R u114 (R u98 Z1733 98) 114),Z2396,Z3331⟩⟩⟩,⟨⟨⟨⟨Z187,Z3388,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4119,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2425⟩,⟨⟨Z481,Z3645,Z481,Z481⟩,(R u121 Z1260 121),(R u71 Z2003 71),Z2657⟩,⟨⟨(R u6 Z647 6),Z3831,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2198,Z2850⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1593,Z2339,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4137,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1850 u116 116),Z2463⟩,⟨⟨Z533,Z3710,Z533,Z533⟩,Z1375,Z2045,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z682,Z3866,Z682,Z682⟩,Z1502,Z2256,(R (R Z2908 u116 116) u118 118)⟩,⟨⟨(R u114 (R u82 Z886 82) 114),(R (R Z4066 u27 27) u91 91),(R u114 (R u82 Z886 82) 114),(R u114 (R u82 Z886 82) 114)⟩,Z1624,Z2363,Z3295⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3515,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1168,Z4160,Z1168,Z1168⟩,Z1895,Z2483⟩,⟨⟨Z575,Z3750,Z575,Z575⟩,Z1417,(R u57 Z2081 57),Z2810⟩,⟨⟨(R u71 Z723 71),Z4015,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,Z2272,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z951,Z4084,Z951,Z951⟩,(R u98 (R u65 Z1670 65) 98),Z2383,Z3311⟩⟩,⟨⟨⟨Z448,Z3593,Z448,Z448⟩,Z1200,(R u7 Z1965 7),(R Z2615 u59 59)⟩,⟨⟨Z612,Z3789,Z612,Z612⟩,Z1453,(R (R (R Z2141 u34 34) u44 44) u58 58),Z2832⟩,⟨⟨(R Z760 u8 8),Z4032,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1555 u27 27),Z2313,(R u57 Z3122 57)⟩,⟨⟨Z1019,Z4101,Z1019,Z1019⟩,Z1748,Z2404,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3357,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1034,Z4107,Z1034,Z1034⟩,Z1760,Z2412⟩,⟨⟨Z457,Z3610,Z457,Z457⟩,(R Z1212 u72 72),(R u7 Z1976 7),Z2639⟩,⟨⟨Z622,Z3806,Z622,Z622⟩,Z1460,(R u98 Z2161 98),Z2837⟩,⟨⟨Z772,Z4037,Z772,Z772⟩,Z1564,(R Z2326 u125 125),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u82 (R u70 Z1089 70) 82),Z4124,(R u82 (R u70 Z1089 70) 82),(R u82 (R u70 Z1089 70) 82)⟩,Z1799,Z2435⟩,⟨⟨Z504,Z3656,Z504,Z504⟩,(R (R Z1291 u18 18) u58 58),Z2017,(R Z2673 u50 50)⟩,⟨⟨Z656,Z3839,Z656,Z656⟩,Z1487,(R Z2217 u123 123),Z2859⟩,⟨⟨(R u82 (R u65 Z821 65) 82),Z4054,(R u82 (R u65 Z821 65) 82),(R u82 (R u65 Z821 65) 82)⟩,(R Z1610 u64 64),Z2345,Z3246⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3470,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4143,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2468⟩,⟨⟨(R Z550 u44 44),Z3718,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1390,(R Z2060 u72 72),(R u54 Z2757 54)⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1511,Z2261,(R u57 Z2924 57)⟩,⟨⟨Z902,(R (R Z4072 u27 27) u91 91),Z902,Z902⟩,Z1634,Z2369,Z3300⟩⟩,⟨⟨⟨Z417,Z3546,Z417,Z417⟩,⟨Z1178,Z4165,Z1178,Z1178⟩,(R u6 Z1920 6),(R u57 Z2499 57)⟩,⟨⟨Z580,Z3759,Z580,Z580⟩,(R Z1422 u91 91),(R u121 Z2100 121),Z2815⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,Z2280,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z976,Z4089,Z976,Z976⟩,(R u98 Z1721 98),Z2388,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4111,Z1041,Z1041⟩,Z1774,Z2416⟩,⟨⟨Z466,Z3616,Z466,Z466⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z631 u69 69),Z3823,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1468,Z2183,Z2841⟩,⟨⟨Z781,Z4042,Z781,Z781⟩,Z1576,Z2330,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3427,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u82 (R u70 Z1100 70) 82),Z4129,(R u82 (R u70 Z1100 70) 82),(R u82 (R u70 Z1100 70) 82)⟩,(R (R Z1823 u34 34) u44 44),Z2450⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3663,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R (R Z1295 u18 18) u58 58),Z2025,(R u54 Z2706 54)⟩,⟨⟨(R u70 Z668 70),Z3858,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,(R Z2222 u123 123),Z2865⟩,⟨⟨(R u65 Z832 65),Z4059,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1617,Z2356,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3483,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4153,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2472⟩,⟨⟨Z554,Z3724,Z554,Z554⟩,Z1394,(R u57 Z2067 57),(R u54 Z2768 54)⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,Z2265,(R u57 Z2928 57)⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4076 u27 27) u91 91),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1638,Z2376,Z3304⟩⟩,⟨⟨⟨Z433,Z3566,Z433,Z433⟩,(R Z1187 u8 8),(R u98 (R u70 Z1938 70) 98),(R u57 Z2506 57)⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,(R Z1426 u91 91),(R u121 Z2107 121),Z2820⟩,⟨⟨Z745,Z4024,Z745,Z745⟩,Z1536,Z2301,(R u57 Z3106 57)⟩,⟨⟨Z983,Z4093,Z983,Z983⟩,(R u114 (R u98 Z1727 98) 114),Z2393,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3384,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2421⟩,⟨⟨(R Z473 u66 66),Z3623,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2654⟩,⟨⟨(R u6 Z641 6),Z3828,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1478 u125 125),(R (R Z2194 u44 44) u59 59),Z2846⟩,⟨⟨(R Z789 u72 72),Z4046,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1587,Z2334,Z3227⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3437,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u98 Z1827 98),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,(R u82 Z1309 82),(R Z2035 u8 8),Z2742⟩,⟨⟨(R u70 Z676 70),Z3862,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,Z2253,Z2895⟩,⟨⟨(R u114 (R u82 Z878 82) 114),(R (R Z4063 u27 27) u91 91),(R u114 (R u82 Z878 82) 114),(R u114 (R u82 Z878 82) 114)⟩,Z1621,Z2360,Z3292⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4157,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2477⟩,⟨⟨Z565,Z3739,Z565,Z565⟩,Z1413,(R u57 Z2076 57),Z2806⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1520,Z2269,Z3052⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4080,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u1 Z1655 1),Z2380,Z3308⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3583,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1194,(R u98 (R u70 Z1949 70) 98),Z2606⟩,⟨⟨Z607,Z3784,Z607,Z607⟩,Z1450,Z2124,Z2829⟩,⟨⟨Z752,Z4029,Z752,Z752⟩,Z1544,Z2307,(R u57 Z3116 57)⟩,⟨⟨Z1009,Z4098,Z1009,Z1009⟩,(R u114 (R u98 Z1736 98) 114),Z2398,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3390,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4120,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1789,Z2427⟩,⟨⟨Z487,Z3651,Z487,Z487⟩,(R u121 Z1261 121),(R u71 Z2004 71),Z2664⟩,⟨⟨(R u6 Z648 6),Z3832,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,Z2201,Z2855⟩,⟨⟨(R u1 Z804 1),Z4050,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1599,Z2340,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2464⟩,⟨⟨Z535,Z3712,Z535,Z535⟩,Z1386,Z2049,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1506,Z2257,(R Z2909 u118 118)⟩,⟨⟨(R u114 (R u82 Z889 82) 114),(R (R Z4067 u27 27) u91 91),(R u114 (R u82 Z889 82) 114),(R u114 (R u82 Z889 82) 114)⟩,Z1625,Z2365,Z3296⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3517,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1170,Z4161,Z1170,Z1170⟩,(R Z1900 u69 69),Z2484⟩,⟨⟨Z576,Z3752,Z576,Z576⟩,Z1418,(R u57 Z2083 57),Z2811⟩,⟨⟨(R u71 Z726 71),Z4016,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,Z2273,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z958,Z4085,Z958,Z958⟩,(R u98 (R u65 Z1673 65) 98),Z2384,Z3312⟩⟩,⟨⟨⟨Z450,Z3596,Z450,Z450⟩,Z1202,(R u7 Z1967 7),(R Z2616 u59 59)⟩,⟨⟨Z613,Z3791,Z613,Z613⟩,Z1454,(R (R (R Z2143 u34 34) u44 44) u58 58),Z2833⟩,⟨⟨(R Z761 u8 8),(R (R Z4033 u27 27) u91 91),(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1557 u27 27),Z2315,(R u57 Z3123 57)⟩,⟨⟨Z1022,Z4102,Z1022,Z1022⟩,Z1749,Z2406,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3372,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,Z1763,Z2413⟩,⟨⟨Z459,Z3611,Z459,Z459⟩,(R Z1213 u72 72),(R u7 Z1977 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z625,Z3811,Z625,Z625⟩,Z1462,(R Z2166 u122 122),Z2838⟩,⟨⟨Z775,Z4038,Z775,Z775⟩,Z1569,(R Z2327 u125 125),Z3200⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1805,Z2437⟩,⟨⟨Z507,Z3658,Z507,Z507⟩,(R Z1292 u58 58),Z2019,Z2700⟩,⟨⟨(R u70 Z661 70),Z3840,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,(R Z2219 u123 123),(R u54 Z2860 54)⟩,⟨⟨(R u82 (R u65 Z824 65) 82),Z4055,(R u82 (R u65 Z824 65) 82),(R u82 (R u65 Z824 65) 82)⟩,(R Z1612 u64 64),Z2346,Z3257⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3471,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z4144,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2469⟩,⟨⟨(R Z551 u44 44),Z3719,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1391,(R Z2061 u72 72),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2262,(R u57 Z2925 57)⟩,⟨⟨Z905,(R (R Z4073 u27 27) u91 91),Z905,Z905⟩,Z1635,Z2371,Z3301⟩⟩,⟨⟨⟨Z421,Z3550,Z421,Z421⟩,⟨Z1181,Z4166,Z1181,Z1181⟩,(R u54 (R u6 Z1921 6) 54),(R u57 Z2502 57)⟩,⟨⟨Z590,Z3760,Z590,Z590⟩,(R Z1423 u91 91),(R u121 Z2102 121),Z2817⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1532,Z2283,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z977 u18 18),Z4090,(R Z977 u18 18),(R Z977 u18 18)⟩,(R u114 (R u98 Z1722 98) 114),Z2389,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3378,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1043,Z4112,Z1043,Z1043⟩,Z1775,Z2418⟩,⟨⟨(R Z468 u66 66),Z3617,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,Z1471,Z2188,Z2843⟩,⟨⟨Z784,Z4043,Z784,Z784⟩,(R Z1581 u91 91),Z2331,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,(R Z1824 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3665,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u82 Z1297 82),Z2028,(R u54 Z2707 54)⟩,⟨⟨(R u70 Z670 70),Z3859,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2250,(R u54 Z2875 54)⟩,⟨⟨(R u65 Z835 65),Z4060,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1618,Z2357,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3501,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4154,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2473⟩,⟨⟨Z561,Z3733,Z561,Z561⟩,Z1395,(R u57 Z2070 57),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,Z2266,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z928,Z4077,Z928,Z928⟩,Z1639,Z2377,Z3305⟩⟩,⟨⟨⟨Z434,Z3568,Z434,Z434⟩,(R Z1189 u8 8),(R u70 Z1940 70),(R Z2511 u50 50)⟩,⟨⟨(R Z601 u5 5),Z3764,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,(R u121 Z2109 121),Z2821⟩,⟨⟨Z746,Z4026,Z746,Z746⟩,Z1537,Z2302,(R u57 Z3110 57)⟩,⟨⟨(R u82 Z991 82),Z4094,(R u82 Z991 82),(R u82 Z991 82)⟩,(R u98 Z1730 98),Z2394,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3385,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1053 u69 69),Z4117,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2422⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2655⟩,⟨⟨(R u6 Z642 6),Z3829,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1479 u125 125),(R (R Z2195 u44 44) u59 59),Z2847⟩,⟨⟨(R Z790 u72 72),Z4047,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1588,Z2335,Z3231⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3439,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1122 7),Z4135,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u98 Z1829 98),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z529,Z3707,Z529,Z529⟩,(R u82 Z1312 82),Z2042,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3863,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2254,(R (R Z2906 u116 116) u118 118)⟩,⟨⟨(R u114 (R u82 Z880 82) 114),(R (R Z4064 u27 27) u91 91),(R u114 (R u82 Z880 82) 114),(R u114 (R u82 Z880 82) 114)⟩,Z1622,Z2361,Z3293⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3512,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1158,Z4158,Z1158,Z1158⟩,Z1890,Z2479⟩,⟨⟨Z569,Z3743,Z569,Z569⟩,Z1414,(R u57 Z2078 57),Z2807⟩,⟨⟨(R u71 Z720 71),Z3885,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,Z2270,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4081,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u1 Z1656 1),Z2381,Z3309⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3589,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1196,Z1958,Z2607⟩,⟨⟨Z609,Z3786,Z609,Z609⟩,Z1451,(R (R (R Z2138 u34 34) u44 44) u58 58),Z2830⟩,⟨⟨Z755,Z4030,Z755,Z755⟩,Z1549,Z2309,(R u57 Z3117 57)⟩,⟨⟨Z1013,Z4099,Z1013,Z1013⟩,(R u98 (R Z1741 u66 66) 98),Z2399,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3410,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4121,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1794 u67 67),Z2430⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3652,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1263 u91 91),Z2005,Z2665⟩,⟨⟨(R u6 Z650 6),Z3833,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1483,Z2203,Z2856⟩,⟨⟨(R u1 Z806 1),Z4051,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1601,Z2341,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3446,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,Z2465⟩,⟨⟨Z538,Z3713,Z538,Z538⟩,Z1387,Z2051,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3873,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,Z2258,(R Z2910 u116 116)⟩,⟨⟨(R u82 (R Z892 u66 66) 82),(R (R Z4068 u27 27) u91 91),(R u82 (R Z892 u66 66) 82),(R u82 (R Z892 u66 66) 82)⟩,Z1626,Z2366,Z3297⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3519,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1172,Z4162,Z1172,Z1172⟩,(R Z1901 u69 69),Z2485⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1419,(R u121 Z2093 121),Z2812⟩,⟨⟨(R u71 Z727 71),(R (R Z4017 u27 27) u91 91),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1528,Z2274,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z972 u18 18),Z4086,(R Z972 u18 18),(R Z972 u18 18)⟩,(R u98 (R u65 Z1675 65) 98),Z2385,Z3313⟩⟩,⟨⟨⟨Z451,Z3602,Z451,Z451⟩,Z1204,(R u7 Z1968 7),(R Z2618 u59 59)⟩,⟨⟨Z616,Z3792,Z616,Z616⟩,Z1456,(R u98 Z2145 98),Z2834⟩,⟨⟨(R Z763 u8 8),Z4034,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1560 u27 27),Z2317,(R u57 Z3124 57)⟩,⟨⟨(R Z1025 u5 5),Z4103,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1751,Z2409,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
