import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153054011328954544) (lf 286739) (lf 286739)) (node (lf 3837174995301750308872) (lf 109963645616186) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197728417) (lf 53332555817037)) (node (node (lf 117108525670547) (lf 141304359002361) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 436900847076114464)) (node (node (lf 120409073885339) (lf 3178789) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 114362968260804) (lf 62129454243881)) (node (node (lf 123708011454621) (lf 3219847) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 14497259716) (lf 8389533741))) (node (node (node (lf 13423149193) (lf 17249018089) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123428) (lf 123158187999296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 105181121531399715726917660)) (node (node (lf 87421443301523) (lf 141303419248833) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 131957099724906) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614661) (lf 1153045214162190496)) (node (node (lf 6241361941) (lf 3162419) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 14966972619) (lf 128108608659657)) (node (node (lf 11476967587) (lf 138548666662936) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 14564384919) (lf 61030076833871))) (node (node (node (lf 13825851550) (lf 8255135803) (lf 13825851550) (lf 13825851550)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512800755778) (lf 69825364451359)) (node (node (lf 252219172996677640) (lf 3227913) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751766697) (lf 8560262142083443753096) (lf 7047258181)) (node (node (lf 4228112407) (lf 3211591) (lf 4228112407) (lf 4228112407)) (lf 4501284810151336165402) (lf 114912858317001) (lf 136904835670185)) (node (node (lf 99517413499043) (lf 138549740404776) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 123709622493337) (lf 132507192058031))) (node (node (node (lf 1220629) (lf 69827243532351) (lf 1220629) (lf 1220629)) (node (lf 368677) (lf 126458199326806) (lf 368677) (lf 368677)) (lf 1026937276964864197) (lf 140202699612375)) (node (node (lf 7969822186296669536392) (lf 3227925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 129207314768067) (lf 495452590436827174)) (node (node (lf 35736342749209) (lf 3293535) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 5704933395) (lf 130857655943338)) (node (node (lf 1324083581899038754) (lf 139650057355316) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 292768064666533936) (lf 52233044189211) (lf 62129856716849)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 123157785346106) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 68725718605909)) (node (node (lf 117110136316053) (lf 141304358904033) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 963883583378350274) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 3162407) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 7449747535) (lf 66528037642341)) (node (node (lf 1008911880453079196) (lf 102264782405656) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100906021037) (lf 14295793812) (lf 13429788193594112835628))) (node (node (node (lf 147339658756124) (lf 141303956185305) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 86871620378770) (lf 9482770504547611443392) (lf 86871620378770) (lf 86871620378770)) (node (lf 62126769446957) (lf 136355548954736) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906183) (lf 6778806307)) (node (node (lf 12684861595) (lf 3178813) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 16040845519) (lf 132506789404841)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 14430036119) (lf 69826438291535))) (node (node (node (lf 3422724115) (lf 8389615677) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 105785658228184424664121374)) (node (node (lf 119307280507017) (lf 3244301) (lf 119307280507017) (lf 119307280507017)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 15571132612)) (node (node (lf 10805829783) (lf 3195211) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 132506252353743) (lf 9150666052579047833768)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 136904298930377) (lf 131407411994831))) (node (node (node (lf 46732801122323) (lf 69827176415294) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 138552827412566) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 9371954918371161194702)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (lf 252230719546621972) (lf 1679437) (lf 128108608413863)) (node (node (lf 53328528777241) (lf 3178861) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 6107586627) (lf 8389533803)) (node (node (lf 127005338443943) (lf 1736788) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 3468402267056396386330) (lf 132507192074449)))) (node (node (node (node (lf 1122313) (lf 2089209) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 53332555767885)) (node (node (lf 954862087519248530) (lf 141304224751841) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 1035945575865442498) (lf 141302345490593)) (node (node (lf 2214830107) (lf 3162411) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 6375989319) (lf 66527500738601)) (node (node (lf 2617548835) (lf 117657945423896) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 52232641372183) (lf 69826572574827))) (node (node (node (lf 13691617436) (lf 8389615723) (lf 13691617436) (lf 13691617436)) (node (lf 10994520702001000833058) (lf 116561655005256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 69825498701911)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 139654620758136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 119310502109321) (lf 7181459523)) (node (node (lf 846764701413228692) (lf 3277119) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120764056) (lf 62127843434569) (lf 132506789388489)) (node (node (lf 55528357437477) (lf 117659019165736) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956063) (lf 136903762043093) (lf 110621361578709332299202606))) (node (node (node (lf 5570224147) (lf 17181941948) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 128657088397396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 119307280490633) (lf 3162383) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 120410416455883) (lf 15369535652)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 132506252353737) (lf 7449960523)) (node (node (lf 1026915284316102818) (lf 119858847760436) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019871287689374) (lf 9150593986187843240136) (lf 9372026984762366017742))) (node (node (node (lf 46732801187861) (lf 17249067199) (lf 46732801187861) (lf 46732801187861)) (node (lf 846773498580123812) (lf 126458467762266) (lf 846773498580123812) (lf 846773498580123812)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 10625756950164884652056) (lf 3342701) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570810925) (lf 46734814781461) (lf 7181475917)) (node (node (lf 126455515512999) (lf 1867876) (lf 126455515512999) (lf 126455515512999)) (lf 106115691389105) (lf 4501428942383386017818) (lf 141303419314385)))) (node (node (node (node (lf 145140367032329) (lf 2089175) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521225897) (lf 109964048269376) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 141304224555201) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 468418346611163204) (lf 1013431976446263456)) (node (node (lf 2214830101) (lf 3178801) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 14027448519) (lf 62129453998121)) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 51682885550102) (lf 62129856897071))) (node (node (node (lf 148439304618014) (lf 8523833435) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204361732267) (lf 125357748158536) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 52232909938767)) (node (node (lf 18143619751945) (lf 3326211) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849709) (lf 7969930299079227113608) (lf 7047258211)) (node (node (lf 6375612447) (lf 3195205) (lf 6375612447) (lf 6375612447)) (lf 33539064487963) (lf 62128917192777) (lf 128108474212521)) (node (node (lf 10773348927599370608674) (lf 126455112319016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 11732696719620923932702) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 10134659219) (lf 17181941948) (lf 10134659219) (lf 10134659219)) (node (lf 368683) (lf 139652204838996) (lf 368683) (lf 368683)) (lf 954875284611965122) (lf 123710025162911)) (node (node (lf 119309428007049) (lf 3293455) (lf 119309428007049) (lf 119309428007049)) (lf 3959840787) (lf 129207314784459) (lf 495453140528414790)) (node (node (lf 14966841503) (lf 3277149) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 1080987069898670280) (lf 4501501008774590709802)) (node (node (lf 1368103) (lf 128654940913716) (lf 1368103) (lf 1368103)) (lf 35738356260913) (lf 9150593986187843141784) (lf 9372022478413690945710))) (node (node (node (lf 86321931657363) (lf 17114718399) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 12027736550504854511682) (lf 53332690051105)) (node (node (lf 102815008792731) (lf 3244321) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524820) (lf 761933) (lf 57731273498697)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 95509714816837451367415836) (lf 46734747664404) (lf 8389533797)) (node (node (lf 2066251531580122365960) (lf 2031736) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557171377) (lf 122060489179290) (lf 1153054011731804336))))) (node (node (node (node (node (lf 548883) (lf 1007715) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 116560715481146) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 68725987057755)) (node (node (lf 117110136283283) (lf 141304359002353) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 53332622835744)) (node (node (lf 102815008776339) (lf 3195173) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 1695823) (lf 66527500755017)) (node (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 118761551593620) (lf 8389435469))) (node (node (node (lf 368669) (lf 17249018073) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 125357211287616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 105181121517887267174711324)) (node (node (lf 118207768879251) (lf 9482770506747171700960) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 136355146301546) (lf 62126769446959) (lf 62126769446959)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 6241624093) (lf 3195187) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 16040714443) (lf 128108608659625)) (node (node (lf 11476983971) (lf 139648178307096) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 14967038151) (lf 61030076833839))) (node (node (node (lf 1204243) (lf 114248139091603012690067514) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 138551887888456) (lf 129204361715875) (lf 129204361715875)) (lf 11953940565911115702338) (lf 69825364418639)) (node (node (lf 88520954929301) (lf 3326217) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 1663051) (lf 6778560549)) (node (node (lf 6375596055) (lf 3227975) (lf 6375596055) (lf 6375596055)) (lf 4501275802401721630746) (lf 132505178595533) (lf 9150666052579048063176)) (node (node (lf 125905692565667) (lf 139649252048936) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 136903762026697) (lf 140203907735759))) (node (node (node (lf 29138736029715) (lf 69826438225983) (lf 29138736029715) (lf 29138736029715)) (node (lf 499757) (lf 128657222615126) (lf 499757) (lf 499757)) (lf 1630279) (lf 122610245099679)) (node (node (lf 7969822190145161576584) (lf 3277077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 981897982156300482) (lf 16040927463)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 6107619411) (lf 15772237994)) (node (node (lf 1324114368627269666) (lf 1523770) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 292768064666533920) (lf 51133398278171) (lf 7583965233)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 125356808634426) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545776) (lf 51133398294557)) (node (node (lf 117110136348821) (lf 141304358904001) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 1035941177416278210) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3211559) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 5302214727) (lf 62129454227529)) (node (node (lf 1008911880453079192) (lf 105563317338136) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100906021021) (lf 118761551593620) (lf 13429788190295175299116))) (node (node (node (lf 1417373) (lf 136904835801273) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 117657945956498) (lf 9482761497348356702400) (lf 117657945956498) (lf 117657945956498)) (node (lf 62126769446953) (lf 138554572243056) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013061) (lf 7181492323)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 8781650092566125297862) (lf 136904835915977)) (node (node (lf 55528088969251) (lf 105564391079976) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 999917878962077846) (lf 69826438291503))) (node (node (node (lf 5570207763) (lf 8389369917) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 105785658223678075989245982)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (lf 1080961229026328744) (lf 12175328513094859710530) (lf 15571132580)) (node (node (lf 12819112095) (lf 3244363) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 123709085556937) (lf 9150666052578913616040)) (node (node (lf 125906229469349) (lf 109963242962996) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 123709622395033) (lf 131407411994799))) (node (node (node (lf 29139004497941) (lf 69826371108926) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 8265145767599913156766)) (node (node (lf 32437673615379) (lf 3162395) (lf 32437673615379) (lf 32437673615379)) (lf 270245118056103956) (lf 5167996997) (lf 16040911015)) (node (node (lf 53330676293661) (lf 3195245) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 6107586579) (lf 7584178253)) (node (node (lf 127005338427555) (lf 1753174) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421873) (lf 4501428942933745877018) (lf 132507192074417)))) (node (node (node (node (lf 40134926082057) (lf 2040039) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 68725987057749)) (node (node (lf 954862087519273109) (lf 141304224751809) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 141302345441489)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 7449731143) (lf 57731139051561)) (node (node (lf 2885984291) (lf 119856968712216) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 51682885648454) (lf 62129856929839))) (node (node (node (lf 385055) (lf 8389615707) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 53332690001951)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333661736) (lf 139654889193596) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128106595131529) (lf 7181459491)) (node (node (lf 1302559) (lf 3309887) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 62128917192783) (lf 132506789388457)) (node (node (lf 55528894308389) (lf 119858042454056) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 119311441764505) (lf 110621361574202983892762670))) (node (node (node (lf 3422773267) (lf 17181941948) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 119309428007061) (lf 3211535) (lf 119309428007061) (lf 119309428007061)) (lf 3557187619) (lf 129206509478091) (lf 127558718357668)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 1008921229322191048) (lf 7449960491)) (node (node (lf 1026919682362613922) (lf 123157382692916) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019871287591070) (lf 8265118743802991411352) (lf 9372026984762366017710))) (node (node (node (lf 10182836931263069331474) (lf 141304358887647) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (lf 12027664488512367419458) (lf 9371950412022486253726)) (node (node (lf 10404368998033204142098) (lf 3326235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 663629) (lf 1908841)) (node (node (lf 10625756967207516225564) (lf 3162479) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570810909) (lf 51132995510293) (lf 7181475885)) (node (node (lf 126455515504802) (lf 1884262) (lf 126455515504802) (lf 126455515504802)) (lf 141300197744825) (lf 122610245001371) (lf 141303419314353)))) (node (node (node (node (lf 110512261243017) (lf 1892567) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 116561118134336) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 47830836371475) (lf 141303956250849) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 468414498119122952) (lf 1153045214564909216)) (node (node (lf 4093911069) (lf 3211569) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 14966989007) (lf 66527500509225)) (node (node (lf 6644129827) (lf 128653061865496) (lf 6644129827) (lf 6644129827)) (lf 7084401006900703232156) (lf 423386199232135190) (lf 69826572574799))) (node (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 69825364451415)) (node (node (lf 252219172996694036) (lf 3350935) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751783081) (lf 8560226109437932765320) (lf 6778806341)) (node (node (lf 2080595991) (lf 3227973) (lf 2080595991) (lf 2080595991)) (lf 34638576115755) (lf 12396644407632502292552) (lf 136905372803273)) (node (node (lf 95119098552483) (lf 128654135607336) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719620923834398) (lf 119311441666201) (lf 132507192090799))) (node (node (node (lf 10403094675) (lf 2089087) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 119861129461846) (lf 3288703013) (lf 3288703013)) (lf 1026932878649893058) (lf 140202833862863)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11289668610479358230546) (lf 120410416439491) (lf 495453140528414758)) (node (node (lf 8191210140627843104918) (lf 3342685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 5839167571) (lf 131407411765419)) (node (node (lf 56627600613411) (lf 131953475846196) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 9150593986187708924056) (lf 1974385))) (node (node (node (lf 99516071190675) (lf 17114587327) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 53332555735073)) (node (node (lf 120407194837147) (lf 3277089) (lf 120407194837147) (lf 120407194837147)) (lf 101167217803412) (lf 14027432139) (lf 57731273498665)) (node (node (lf 123708011454623) (lf 3252619) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 414377900465750036) (lf 7584129101)) (node (node (lf 3837174995301750325284) (lf 2064508) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728441) (lf 14698496154) (lf 1085498367650955440))))) (node (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 117660227125306) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695665) (lf 53332555816989)) (node (node (lf 99516339658901) (lf 141304359002337) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 53332488618016)) (node (node (lf 120407194820755) (lf 3227941) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 5436465223) (lf 66527500754985)) (node (node (lf 864779649745649816) (lf 98966247473176) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665309) (lf 14497259668) (lf 8389435437))) (node (node (node (lf 630813) (lf 16712016089) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 126456722931776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 3615931174303144902723) (lf 1826911)) (node (node (lf 118208171548823) (lf 9482770506747171700928) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 138554169589866) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 10805813403) (lf 3227961) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 14966972615) (lf 136905372803303)) (node (node (lf 93469629776035) (lf 98967321215016) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808193998979228) (lf 122609976533143) (lf 69826438324303))) (node (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 139651399532616) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 69825364418591)) (node (node (lf 119307280507029) (lf 3178765) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607917) (lf 58829979623499) (lf 468429893160960036)) (node (node (lf 6375858207) (lf 3342663) (lf 6375858207) (lf 6375858207)) (lf 4501284809600976371738) (lf 123709085573321) (lf 9150666052579048063144)) (node (node (lf 125906229436579) (lf 1474612) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 119311307448473) (lf 140203907735727))) (node (node (node (lf 46730922074131) (lf 69827176546398) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 131955757547606) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986916) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 53330676293663) (lf 3342687) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 5839151171) (lf 130857655943338)) (node (node (lf 96218610196643) (lf 1572928) (lf 96218610196643) (lf 96218610196643)) (lf 292768064398032928) (lf 52232909905947) (lf 508967238012370992)))) (node (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 68725718605901)) (node (node (lf 810733705035423890) (lf 141304358772929) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 1035945575462789314) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 6375989323) (lf 62129454227497)) (node (node (lf 1008911880453062808) (lf 109961363914776) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557138605) (lf 1761367) (lf 1957999))) (node (node (node (lf 1679517) (lf 1153058409375531192) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 138551351017536) (lf 58827831894059) (lf 58827831894059)) (lf 111063963566275) (lf 53332690034719)) (node (node (lf 117658348617879) (lf 3162371) (lf 117658348617879) (lf 117658348617879)) (node (lf 11215908654132681343016) (lf 139654083887216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128107132035269) (lf 6913024067)) (node (node (lf 12684894365) (lf 3162431) (lf 12684894365) (lf 12684894365)) (lf 864792845361676440) (lf 1712209) (lf 128108608430249)) (node (node (lf 55528894275619) (lf 109962437656616) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956091) (lf 123709622509781) (lf 110620845065368920025317422))) (node (node (node (lf 1812127763) (lf 68727664771132) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 125358553464916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 101715631349909) (lf 3293453) (lf 101715631349909) (lf 101715631349909)) (lf 1080969475564880044) (lf 12175328519692063703115) (lf 127558718357668)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 132505178579145) (lf 1925227)) (node (node (lf 125906229502117) (lf 116560312827956) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 136904298930329) (lf 140203773485263))) (node (node (node (lf 46731190542357) (lf 17249067247) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 123159932829786) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 9371954918371161194654)) (node (node (lf 50031738740763) (lf 3195163) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524872212) (lf 630859) (lf 131407143297191)) (node (node (lf 53330676293657) (lf 3244397) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 1744981) (lf 7584178221)) (node (node (lf 95668787273890) (lf 1785946) (lf 95668787273890) (lf 95668787273890)) (lf 106115691421857) (lf 4501428942933745811482) (lf 141303419363537)))) (node (node (node (node (lf 145138219417609) (lf 2040023) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447385737) (lf 138550948364346) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 53332555767837)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 7449862223) (lf 66528037642313)) (node (node (lf 6644080675) (lf 123155503644696) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 51682885648406) (lf 69826572574823))) (node (node (node (lf 647199) (lf 8389615675) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 119860189937736) (lf 96218878664867) (lf 96218878664867)) (lf 46734412128323) (lf 69825498701903)) (node (node (lf 13745439023113) (lf 3227907) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 128107668971721) (lf 106993846205060452603936802)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (lf 1116998273120665752) (lf 53331750395977) (lf 136904835899593)) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 123709622509769) (lf 132507192090855))) (node (node (node (lf 5570256915) (lf 17181941948) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 101715631349897) (lf 3244303) (lf 101715631349897) (lf 101715631349897)) (lf 3557187603) (lf 120410282221763) (lf 1892455)) (node (node (lf 12819095703) (lf 3178845) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 1080978823360118984) (lf 7181459531)) (node (node (lf 1026919682631049378) (lf 125356405981236) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019321196232862) (lf 9150593986187843240088) (lf 8855513644349823500462))) (node (node (node (lf 10182981046451145187346) (lf 141304358756543) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 12027736546106405347394) (lf 1843297)) (node (node (lf 10404369013426501156891) (lf 3178785) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996881045) (lf 6241755205) (lf 62129454243941)) (node (node (lf 123705863954589) (lf 3285391) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 50583239802948) (lf 8389484621)) (node (node (lf 1384489) (lf 1917034) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 14899962058) (lf 132506789224625)))) (node (node (node (node (lf 11275534473) (lf 139654621610198) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160329) (lf 117660629778496) (lf 128105521160329) (lf 128105521160329)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 1252017190694215698) (lf 141303956250817) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 468418346611163144) (lf 1153045214564843680)) (node (node (lf 6241394717) (lf 3244337) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 16040730831) (lf 132506789404901)) (node (node (lf 3615787041520735256611) (lf 131951596797976) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298023808194401697964) (lf 122610110881991) (lf 69826572574767))) (node (node (node (lf 1695903) (lf 8255266907) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 252215324504653832) (lf 3178761) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030849705) (lf 8560262138234951729288) (lf 6778806309)) (node (node (lf 4228112411) (lf 3342661) (lf 4228112411) (lf 4228112411)) (lf 4501284810151336230954) (lf 12396716465226540220488) (lf 136905372803241)) (node (node (lf 99517145063587) (lf 131952670539816) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719070832476190) (lf 123709622493385) (lf 140203907735783))) (node (node (node (lf 10403111059) (lf 69827243663455) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 123159664394326) (lf 401453) (lf 401453)) (lf 1026937276696404162) (lf 140202833862815)) (node (node (lf 7969714099905612644488) (lf 3178773) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 129206509461699) (lf 468430992672604198)) (node (node (lf 1318945) (lf 3162463) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 6107603027) (lf 15973834954)) (node (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 35738356162593) (lf 1794139) (lf 7584211025))) (node (node (node (lf 117108257235091) (lf 140203773386943) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 53332622934096)) (node (node (lf 102814874558611) (lf 3293473) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 13758980293) (lf 66528037642343)) (node (node (lf 106113677893785) (lf 3162491) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 50583239688212) (lf 7584129069)) (node (node (lf 3837174991453258285064) (lf 2080894) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557105825) (lf 122060489179290) (lf 1153054011731607728))))) (node (node (node (node (node (lf 141841429446674) (lf 1007667) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 119859250413626) (lf 92919941079177) (lf 92919941079177)) (lf 141300197630113) (lf 51133398294605)) (node (node (lf 117108525703317) (lf 141304359002305) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 120409073901723) (lf 3309861) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 6376005711) (lf 57731273269289)) (node (node (lf 1008894837821505688) (lf 1245208) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021045) (lf 118761551593620) (lf 13429734147099646853164))) (node (node (node (lf 630829) (lf 16712016057) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 128655746220096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 118208171532435) (lf 9482770506747171569856) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 139653681234026) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 6778806339)) (node (node (lf 10537361557) (lf 3277113) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 16040714439) (lf 132506789404873)) (node (node (lf 1351717) (lf 1376296) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 14967038103) (lf 69826438324271))) (node (node (node (lf 1812111379) (lf 8389615709) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 105784551419033653416149022)) (node (node (lf 119307817394327) (lf 3195149) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3162443) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 132505178595529) (lf 9150634525732254580904)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 136903762026649) (lf 140203773485287))) (node (node (node (lf 46731190509587) (lf 69827176546366) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 136353804124246) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 140202699612319)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (lf 270246767524986900) (lf 1053962173398221003) (lf 15638257831)) (node (node (lf 35736342732825) (lf 3309923) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 5839151123) (lf 7584178277)) (node (node (lf 127004935774371) (lf 1638472) (lf 127004935774371) (lf 127004935774371)) (lf 292766964886405152) (lf 4501428942933745877066) (lf 141303419363561)))) (node (node (node (node (lf 13020446866) (lf 67076786634802) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595480224) (lf 68725718605853)) (node (node (lf 954848893111279762) (lf 141304224751857) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 1035945575865450695) (lf 123710025113761)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 7449731147) (lf 66527500738633)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 52232641470535) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 8523849851) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 139650862661696) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 53332690001999)) (node (node (lf 117658348609682) (lf 3187075) (lf 117658348609682) (lf 117658348609682)) (node (lf 11216124826914795126824) (lf 138555109113976) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 12684861589) (lf 3211583) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 53331750412361) (lf 136905372803301)) (node (node (lf 29140078370853) (lf 116559507521576) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 119311441764553) (lf 110621361578709332567638062))) (node (node (node (lf 3422740499) (lf 2097405) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 126458065109076) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 3326221) (lf 119307817394325) (lf 119307817394325)) (lf 1080969475564863656) (lf 113813212455107) (lf 127558718357668)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 132506252353741) (lf 7449960547)) (node (node (lf 810742502202319010) (lf 117659824472116) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287689390) (lf 136903761928345) (lf 140203773485231))) (node (node (node (lf 46732801155093) (lf 17249067231) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 50031738707987) (lf 3244315) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447589) (lf 5436448837) (lf 15503777959)) (node (node (lf 10625612834976808796184) (lf 3309933) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311901) (lf 51132995624981) (lf 8389484645)) (node (node (lf 126455112851618) (lf 1835104) (lf 126455112851618) (lf 126455112851618)) (lf 141300197744829) (lf 4501419935184131276826) (lf 132507191877809)))) (node (node (node (node (lf 145140366901257) (lf 2089191) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716705222793) (lf 139650460008506) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 141304224686273) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 1153045214564909264)) (node (node (lf 6241361947) (lf 3309867) (lf 6241361947) (lf 6241361947)) (lf 11511308769138242289688) (lf 14027448523) (lf 66528037642281)) (node (node (lf 2886000675) (lf 125354526933016) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 47834259308566) (lf 62129856897103))) (node (node (node (lf 647215) (lf 8523833451) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 69825498701855)) (node (node (lf 18143619768329) (lf 3260675) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 4228128799) (lf 3178821) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 62128917192781) (lf 136904835899561)) (node (node (lf 10773348923201055662114) (lf 125355600674856) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11732417495893935505438) (lf 136904298930391) (lf 140203907735787))) (node (node (node (lf 3025491222364862709779) (lf 2072764) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 119309428072601) (lf 3260687) (lf 119309428072601) (lf 119309428072601)) (lf 3959840803) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 14966579351) (lf 3195229) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1080987069898670284) (lf 7181459499)) (node (node (lf 1026919682631073957) (lf 126455917625396) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1581121) (lf 9150562459341049888920) (lf 9372026984762097385646))) (node (node (node (lf 10182981059645553156114) (lf 17114718431) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 12027736550504854519879) (lf 53332690051153)) (node (node (lf 87421711769747) (lf 3211553) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524836) (lf 630853) (lf 66527500755045)) (node (node (lf 106113677910169) (lf 3309935) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 50583239802900) (lf 8389484589)) (node (node (lf 57727649128487) (lf 1966192) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 14899962010) (lf 1153054011731804368)))) (node (node (node (node (lf 13423018121) (lf 2039929) (lf 13423018121) (lf 13423018121)) (node (lf 6789194545579406164104) (lf 119859653066816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 105180088500219139439820828)) (node (node (lf 1252047977422446610) (lf 141303956119745) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (lf 468418346611146760) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 13893198023) (lf 136904835916005)) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 14967054551) (lf 69826438324327))) (node (node (node (lf 1695919) (lf 8255266875) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918762827842) (lf 69825364451407)) (node (node (lf 252219172996694024) (lf 3211529) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607919) (lf 8560262142083443769480) (lf 55531981545509)) (node (node (lf 6375596059) (lf 3162439) (lf 6375596059) (lf 6375596059)) (lf 4501284810151336230938) (lf 12396716473473078771788) (lf 132506789159081)) (node (node (lf 125905424130211) (lf 136350717116456) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 136904298930389) (lf 132507192058063))) (node (node (node (lf 84672462880915) (lf 69827243663423) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 1026937276964839618) (lf 122610245099727)) (node (node (lf 7969822190145161576596) (lf 3195157) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 129207314800843) (lf 495453140528185382)) (node (node (lf 35736342749213) (lf 3277151) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504349) (lf 5704933443) (lf 15973834922)) (node (node (lf 56628003266595) (lf 138550545711156) (lf 56628003266595) (lf 56628003266595)) (lf 35738221944865) (lf 52233044189259) (lf 7584210993))) (node (node (node (lf 99516339626131) (lf 1153061708313116862) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 53332622934048)) (node (node (lf 120407060603027) (lf 3326241) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 14027432133) (lf 62129454243913)) (node (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 119311307415701) (lf 8389533773)) (node (node (lf 3837174995301750325256) (lf 105565599039546) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728433) (lf 53332555817045) (lf 9445818464106941382832))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33560bd810702b5334e3b38a50998f331c36c4cd1885e14b425c4ccf858e1fe2666c76914a132e65298cb914ad332e26e842c9993158c5244cc79012165a662c8a10aa21ffa661c54d0ff5330662e8864997f00c465ec4530d9132ee01c88d1123124fe4bf893e99731de45264cb78ef2294a65ac86707a30eb44f243cf87a200ec1e74cb388da166263bc61918ee2132658c64510d132be24485190a4e1fea656c293049532ae40382e4995317fc653c62b1859329631786830a0a164a651c02d005e0e6a650c6f70db9327e17d82f7025e023a64eca0f06b6289a24ac4950cf9326e39789f099330af43e287fe992f09b41cd4c9585161fe2649c28b0ff9324616889e28b6316c42c24c8f878a0102646c6a30d4a2a5a468c97f11a1322e21484e492e725fc4b94c898072027446b897511d1321e16882e4990b1bd4641c43b093130464178c109903091c3b14c7f8f6a1fea63ec4e10eb931ee4068576984b118c6124c798fce1d7263bc11b0cfd31d60e586d098e720dc4334c25984a1d72638c3a707c931be41c886498db11b429c849898d71cc456346cf83961c8c3674c69875a219a633c7230d91235646a803898cb11b42cb4c638e3a1b22630c7311001317e44b87fc98bb20142ca4c5b906a31661b0884c98af21dc3ae4b5d906a2d7262ac8311099314e3eb875c98a302240724c4f8f2a2192626c78f18971aac36c4c4988c63092623c08305f931161ed867e98870cbc0448334988310bc2c34c3f83661b1261ec78d10c9308e41b8c22966b2cd401c4c3b80de0ba261cc5390cf930de0d982e4986b034c065805e9867156c5f74c3186ae2132617c1b305d930b60b6867e9857156c2ba4c298a72309e313867c984b1e3436c4c238f222192610c4630975307e3878b28983b0d5c42b4c1b8ab615da60cc1630d05305e4418850982b220c4274c138f3e1b62608c63110c9303e23686dc981b1e7c36d4c0b8866119424d4c098aca22ba603c89510b1301644b8858980710bc2c44c018abe15845724bff8f1a1fea5fec007121622c64c088b097f705ac57acaf500712fe63ac84ed09912fde03582e696bf01bc5af4bf5860e0b441ac82e4918b23140144bf38c4a1a725f8c55b17d92bb616a88af915e2bb25f7c46d0b252fb6037857697d70dac4264be980de0b9a5f3c0390f5a23644b1897697cb131c2628ae4928f25fc4a3439f885213f422f439d873e00ac1ce4be3912e213a5f0c54f10012d061ca8b4097bf13fc3644bdd94be1bd45304bdb86122f6600980c097af2f5451d871313712f5637c86fb13592f4e29185170ffd2f463e185470ffd2f3e192818301c52f362e5869e97970e4417c4bc98f7a1fda5e3c6550d2d2c863e08b20978b0b1c2054bc390022f0614687f6977f06fc3654bbd83ca08925ddc6270cfd2ee60e286ca976f0d5c4284bb5855608025d9c039076e2ec646b897512612bde57b8956975f1aac37e8bad88da1b625a3c1cb168d2396472897f11e92e0e2838b8297570c645b74b4b86322d2a4aec97f12b92ea61bd82f6974f0c64163840891b7259445dc0391176236a5d2c361067d2e8e29c86829743158c31385ea973f20342bc4b9d884e122a5cdc7a910c92e661c38856972f04241aa4b958c6a21aa5c9c03108ae1b425c8c795171f1a8c36c4b8d8d461b725c5c6a30f2a1bd436d4b898c6221a25c3c29500812e1631a8683170714244324b818aa21cfc4004b7f8f2a219a5bec79f0dc12dee228858091d725fc4754b7982b20f4a5bbc8690a2a219a5bac03901e6234c476c98111d92dce2c9851310c92dc63cd886496df0b1c2084b6d870e0d3a5b5c2f50da12da63e185490ff92d9e0e58b658e721b2a5b1c895109d2d8622b803096bf156c2bc4b5d86b621325adc885109d2d6632f84df0bf92d5e1c0885096ab112c2c04b5387862b625a8c62b10d12d3e1c38850969b072c3654b4b858e104a5a4c35906792d1e39986ca968b0e2c42b4b438f8a01025a0c39300612cfe224800e967b180c4264b3b88d61b62486c97b12192ce6443884e966f11c42c985150db12cd646a894392f6250a599c6ab101d2cc6236849a965f158c31c84710b252cb623186d896570b441b082e4965310ec3624b2788ae15fc592c2fd16470e3c1c6803096431efc0204b1f8532010258ec6a50eb12c6e1e583c900812c664ca806f13a52c5e0308576961323145844b15869e05642fb4b13821217da588c3c1069d2c3e2908040961b2014585c43b0ae92c263be8028960f199c3328040960b01a42bb4b038da21b2439b81ce95c7001c0da8ae296030e2c57fc38900612bf626c803095f71f3c57cc7cd00812bde4c088f695eb234c579c029116722cc4634af1852e0102577c78f0db52bb6456800695d713843b14ae980d22b9e0388ae5800e2b8e01488ad12fe2312570c8d112fe253a56fc38910ad2b7626f8adb8cca17d256cc37b069d2b5e21d8a3695ab11ec26d842c95a7001c01c88b11302234a568c8d300712b3e3bc8a82959b10a43ae4acb834e1b42564c44f0da12b1e22a86c8958b02242c34ac393ae1bf44ed4abb95762ae2560c30713c92aee55d81cb157f279418889a6957b293c37e8a5295770c0417b8ab993ca0c1c4e24ab7956e2a4454d86f515512ade55b8a8b0dfa2a3a55bc6f70e122a6255ac1270061) (q (ReplayFast.packedGroup 6 0x399611e875e9cc7156c2ca4e6186b2397e0b283e29cbb0b441af8e5b80e20b9a72cc01303fd395e4888ad09cab25843af4e538026127a728c71d0d9538a60d986a30f5638a26edc7a71bb5044616883ad06b20442727c767155139360d98c869c9719fc34184f10052256c3114b7584fe2dd2088c2e7067e0f846a683e3008e044414f807511c223526ebc521191513ae2ae85750bd6179c434886501da13ac2878dd69c93181c6d84e478e3e1cbc722ca7f0f2a2a0a721c6150c222bca720c30b1c130b447044e3f903629c22b8c2e9101215c43624e3d9c6e369a71dc60115e538e60d481af180138de2ff855d17d938d62af8561115d38ce3088e149c63288c38f8a249c5f15742ff8b0a9c5b15744f44e2b8ad622d2714c6c515a213dc5794e2780c21612712c789005225c2711c6b11c4315a44074e1f82de1a1270ec1dd03b62b4a70dc16311a224da70cc5b30b01385e3008e158a6a19f2709c42f0d9138465ef85529c1f0eb44344e0d85560f82705cb4110b138261ae8e07835e0b92702c20103fe06440f14e038556258a700c9ed1bff18ac4f74dfd954214e451e4dfb8eaa179a6fcc81313e537de2ff85769beb17fc61c4df3834e1b2a6f8c2ab06060f826f7c329105937b622a87350d9137ae39786ca9bd31c843644de78eda23126f2c5531001378e5688de18eda2bca6efc56313d9377615087e49bb72b443b88af29bb30ed46ebc3b315e937562b1880e9ba722dc4714dd1875a2e226e7c0ef15c937365c48ab29b9723844644dc9909e27ea6e3c8e70139371652f862714dd370e31389ec800f1104003893c9b830b444074dbf8ece2aaa6d2cda501e136f609a804d022203c26dac6a30d5236d26ddc83b108229ea472c13501d203bc0b788e5013936e60b78db7917223ea6dac50b08ea001c4a24db38c2236c621e85749b5f274431389ce9b5b292c6d5ca490c4e291a6d4c8f502dd369e2ae85ff0cfa19fc5c188cb11f605bc08885ea9b4b23b45684da38ac616526d0c67f170a184457a4d9f9b3e0c4418389a49b3f26ac18589c89b3b269c18589c49b370d644b54d99907620e45034d97907635b26cacd951b2e29b431d8a5c9b2f18ac3188a5a9b2b2a24535862714f5364e11c87609b232a143018a769b1f146c29284be9b1b0d6c1f04d8b950a2aa44cf867f0cfa05a40b18d898a6e14cc57a4d87895612bc3fd4d8581160e3c17c4d83934e0c544c34d8193ea1dbc4f84d7f862a004c1004d7d829a061a6bdc293052e06926bcc2470ebd35de41a8831141d35d62928521085935ce3b4899c9ae3055c0564d6f8a4a1242606c6ab181935b64f18d6b87a221a26b4c9f71acf308c4fa4d6582a6042a6b1caa70ede2a526accd5915421dbc5474d618a521f5c336c03b0ce119a6336803d0cd1357e41a882f142d357638687171521356e4d3830f130d35663b487791519355e14780409a9f27c44bd89c4986f20cc41a8a0697230b2c4c0c2650ebd25fe016810a92fb1b444b0c1a112c125ee0d98b2a92eb0bec17c826f03a125ae1688303186d259e270842c92c705b418783e692c3099c0e749579132213a4a4c6f5172124d61438d4e805324d40144007926a001a47fc93511fd230e49a88c291e724d4479403992c600e247ec96311f924b64b18960919725d446548b992ea22e245bc975116d22d64bd88b4924b25ec492490592f62412473c97b11cd23864bd88e0918325ec46042db93020b6a491c98112d524864c08956922726044a449119302244a481c9811205237e4c088de908725fc42148cf92fe233a484c97f125923664bf891091af25fc484484392fa210a35ac9670d690b6e49182da919f248416d403991b200e2465c8d7007100a646780289193232401448b9919600a2003c8b9000d22de45b8006916b22d40034ca18d4632825d7c78f175d2df63558b7c99e70cac6794ce9865633a26aac82f10cd33be1338cee9aa7224c5ab4d51863a2ea266cc31919b1322e27e8c8a915b1a8c35686af000e06dc456897f1201353e13282cc9a9b05b418283e29a9700bc1d24d498036038a6a3c4df0be935162a084b89a87197c2fa4d418d3a1a5c0c185d69a7f137c3ae4d3d8a52146c3ff4d3b8ff214744004d3989be1f243ae4ccd999a294a69bc6250d3134d600d80e49a6707243654d31824a1032697c82f1a321e94469c03911a6231e4c088c70eee1dd40144d2d8eba13f43644d2b82a60d3a694c563148d349e2a7869c9a4b018c05d4d23847e0d32690c1211099234646880389a3f134c3ae4d1d88da331a625c46d1895346e24e849f082a110a68cc6191a2f0dcc4264d158c6e21a2689c06b06e60b9a688c12105cd343e68580409a1b06841a64d0b82060d3a466c02912c62332684c63b1a0f158c2c941038206003a682c6031491340e34a88009a031b24217849899ff05342084cb7996e293267ec6a3149933ee3b48a5699f30b1c39f87f897632ec401c48b19162001a67bc2ad116700a4459891a927725ec49d4cf592a224e64c0893899e71d042e7882c99e3016c093809099df06840ea4ced8036036a675c1a3069933a600d85cf01c5339e133834c99cb1dbc52846cd837e1b32671c54b0d3133863cf886499bf14f4570cae1007131be3158c6e99bb091c1a64cdb88921b2266cc1cb1751335e0a38125030d) (ReplayFast.packedGroup 6 0x387c74189a7107621a41d683b3076a21946d083091d2a295c52a8a1b1c82225c529879b17ee3c4e7848ad09d2b0c2441d8869075a0ecc1da88650c2a184420d8aaf1456225c554879b1d293c163c68f00883701bc184883b10d20ecc1da886505a2390417481b303523c144668b9b0f4a38e420d4da1907621a41d683b3076a21941688da114ae295450d830b112e294c3cd88cb11f639047878f1186be3442787c16f1d5b36243414da18c2a27e441d8869075a0ecc1da8e411b413a0e4d386350c6e189441d82d11d060c247568a5714aa390408885f71436039c5fb889714a63c3443383450f1a1e44115875f14a13c3677c8f0989f22bca756c3090c6a18dc2ee883b1cee2abc75688671d0228ac44b8aa90f3a3a5674a8ad09d5b0c2431a8ef91d2b38247214e8393d217744fc86351c82390c77c81f89c3f372470f89f9134e27a474a8e749c3f269c70f89e90bba27e473bc6350c6e3c141d98e769c3f27a42ee89f91dfe387c0fcc30b10763a0c0fc4e1f861618d431b883b07660eb41e889fb112e234475689f711ea14dc70f4e95907621a41d683b3076a0c246c58a5714aa286c720889714a62fdc74a4d8b861220ec43483ad07660ed47848aaf1456225c70480b11b153c2e0d482e89e1320ec7378f0497ef0b441af8bf69e0f3c0419e4e7780de0c2441d82d11cee0ba2782c06f06120b4472082e9035210d2781c1d90dbd3c06115875e9ceb20ec43483ad07660ed47208eff1b4107e6185883b1cea07e277fc30b1cb93bf66c48e1e9df70d8c12c833c9bbb1e746ee4ef9876a0ecc5684ef78a5e11a424e4ef59706144c24e4dc99b922712779c86907660ed4426867d1cde0d8c2798af49de30cf41a082d901e53bbe27d85529ddb05b41f14eeb917223ec09a816e9a0b184c6824dc99b9227ba774ca6d066e357c1b082d118b63b9e19f85e110d13b661b08c8703520b441738e091c9a29b41d983b518b613e43078af3119a2b4448b896f0c7e3b6475b8e2316e21e1a772c6f30d953a9e3048c5a9b933a9c6e4813b13d93b8e737867f1b53234408c8da89dc3293c3ca8a528277180c62d404d827601340794ea79d4e27f276fc141026e02fa76ec6a30df61b1276dc13d1d5d3b66023804b0686203c13e8d249d4f3a9c4f74ed785a2316c27c8e091a263b5630f88b912b13b4e1b082d118b63444767c4f90c3e256c70480289d4f37247538ecf134d1ad61688c87067a219c13086b49d9f0cdc6af8ecd06163b3c4344ed1834a00ec0f84ecf8c623a7c4fc4ecd9a3221a431a863718b6185c7048af315a2219c168836104fe0cf2765cdcb00e93b1e168836118b6346419f88690c2e18dc7574ea79d4e269a70ac6171c293af62cc859300a2027204fc3ad07660ed416883611d7a316c68c8c8705ce185c1308063013e2bcc45c88c5119a219456888f111b225bc697879b01e61e1c1a181ad04653af61b08c5b1a32321c30b82611d813a9e75383371b92357c75e8ec713d20c2418089870b8e3a7c416881313e618c418489870b8e0ecc1da858110ca1e34697879513ea27dc3ae8acd0e5e1cec26c845a9d9301142b385949d832bcc7608ad09d8f372419b8d5f1d323af2762c52f0d053b0e3188e9e9d8318d47378b830c2e3afe6dc86829a4b1d5c11948e989b2154a04fc3b3076a0b4431a86310cf2232c56888f111d22bcc12c834301e6027c6924ebd8bba3aee62d86171a320ecc1da82d106c2321c7048eaf03522bcc466834315a2245c31a82331a5e2192756c3ad07660ed47564eb988aa160275bcc871c123ad60d48ae49d67159c02685949d5b38245798ad10c6a3ab2758c44f0b013abe1688e0905ce22e402388f101e53ab647b8ad1170605bc3414eab826e19fa754c2d106c20cf4433875304561e343af8a809d4f3724752ce9713dd2dce3218b729d47144c2c94ea18c862e6a74fc81513d53a7618582d106c2316c7208c871cba0b9c27c81a900d215bc46288c9116a203c47588d90d6203cc74dc23306853a6618589f89d2f184c62d4e6f8c6a39ba74acd890cf93a4e4ed879513ad3a4603680c080cf23445688e431d0e15dc2ba843d086e231403388b0886b23445688e43086a3a1c2bb443580da0194462843511613a3e4898ad09d1b1aa435388b09d1718c47314e898f3e2a02743c55f0ac222c204fc04d013d3a160d182489d0739dc5fa4e759c12397441d81a91cee39d41da83b310c63682740c3591a9939fe2ad8a6a9ce310ec2bc4da19ce205bc6d041f985a20ba403780691c12397443388690c6e18d473f8e7311a22b4445e88f5123223144768e4302de03cc34283450a6a14dc0cb8017056207e273fc27904fe0a0c0fc834503f603cc38d88ef1182005a73ec43b0e2615d44048b289cf709e414181fa8d6b09fc57a441b901e15e420d86b49cef21a431a863710ce39740d482d11cee06bc0d481b305a218447218e39119a2b4440787a70f5609fc35a841b067a0b8c2bc4e77960a39dc2af85751cf3106c4074e77916e22d447888d501e609fc1a2485590aa17dc1ab80e7067d39d672e886510ce18dc31a83b31ce7234446a8ad1118a390c21a88b5160b158458244358abe10d42ba4e7191ea23dc4688e431cdf2e0c33e4e6d8f2a2892718ca231c621cbc3ca8a289cd7289c3c88a289cd31a945314e67801e))) (q (q (ReplayFast.packedGroup 6 0x20ec7904e9b93ee20ec6278df89d3309fc71f8e9b1d3117861b0883b05a2316c2f0833e9d373e7c74d89f89d5f1da45514e9b86c220ec168830b18b61e041728f7f1b421dfc3b481a91d360cfc773813f1d5d3a6e6d082d106c220ec4628ecd11b2178474d4f9f86c220ec168867515520c2c7268e4118b6368427c88cd12de1e1c77f8f21867a1d4c4334eff98b620ec27c830b1b420ed41d98dd90c7e3a7476744eb87660ed441d8e411dfe3a7430484ea9d3309fc41d89f710d23a6441d88650f36382462d8da11e413c7e78f8c5a9f3b18343078dd89f3723ac0264f9981de03a403a4f578ac620ec62d859310ca0484306846d08d23d5a13fc27f134d3e5e15183e09f2b060c34d4f93860a2fa27c8c55b135d3e3e3b38a629d8f01bc73848db91b6191a13fc27f1d8d3e36215851f09113e1e34d86a10a36155213fc27f1c7e3e1c4fd4f8b9f0227d27c4c46d14613e1e44f884e9f0b1d9c4fa4f8390ca308c3ca8a9684ff09fc4d34f75929e14ea7b8c6590caa010213fcf751ee209fa7c0c76713e13dfe41d83b31efb1e744334f7b82561a827bcc43909313dde10081fd04ea0ac27bac9fb12ae38fa7b9c53b1edf00a44a9427f9ad63dbc7b8883b05a22aa451483ad06b238245fa82e7067e0cf45bb8867035204fc023811304fe00e44658ad11162245c47882331c4603ca5c1cb830a2212727b8c30b060628aa7b7c3d113ca0d647064f6d80de15e27b5c46d1ed31b6440485929ecf070c0184f658f023d847b1c77f11893d8630c8f5f86ca2132741c5391872385434186191d053d7663b8e1511893d6e13c828303fd3d660ff81fd04b60ac27abc3b3076a22ec6ec89790eee1eb27aac6af03b61b6a78ac7211e2a1d7a7a9c5811ea310a47a7c4fd08b53d363be8af29e97362c2c44e3f9c7e27127a4c721158d3d1e3bc8a949e8b1ac43c34f4388da12627a0c16d00e93cfe33e81390d093cf62ae85749e77197c0204f398d6222d279bc4651b913cd60b581210cfd3cce22a8f2e9e6301842c44f2f8b5e1602796c5b30b093cae13b81fe9c7f027c4fe4d259c7e05c20cdc19b1a49027e04f89ee9d9b233448b836105a23b3278fc61b0c3a3c7a794c4f91da93c9e3bc8a7c813f027c4d34f258d961b4439a84589e3b0c245f44edb8c2627a276cce750cfd3b365958edb1e39027e76c883b013e0f44766830313c93b0e22a85869b9315942c9409f813e3b0c6e44f238ef2265a790c77f1bb13c7e3c08dd89b93027c6e4883b10ca22744fb87951bf13c761a181a904653c6e3bc8a389db3269c04f8dc91db227ea774c55b0b253aee0098eba9db3224c4478ec69da7108423a4ec793ee27941d68df09ad720ec6b54ebb9ca6127421884789be30d646f84ea98c5635b2741c16315e932d641d8cb48d6b3a0c2fa409f813e27e2088c2690ebd027e088883b013e26d41858ebb0bba1ad45258ea9076a0ecc74e4ebb90763b6477446b58ada0c2c2ee8ed2813f36740888ebb013e04ec4d9409f9076177404f886916ee18dc41d8d1906c2316c30b86b49d77044441d8f1b0c563aec7634f1b907621a409d8eba9e331b4478bc9610ec53c564b086ca9e2318540388c1a9e1f23344b7878a9dc718147714f0d8ece2a8a6dbc67f0cfa04d40b785371b6d3bf61d68e809deb14e461c811d0d05044608889ee9dc703a42f5411193f204444fd4e958026126a088c111134d3a0e0a985fa9ceb05bc71fc8cb11f5369e34184f10cfd0d7e38d80131de907e604b88b10aca203c2108592822320ec08888691b920d7c6d3830b1c8207e270fc4c30eb90d7e6e4835f06162fdc720883b10ca21a43cd83b3076a362477c8f090cf9362e093805b011907e641d88650f3621a41d683b3076a07e21afc83b1b4e21a20fcce1f1196368447d8f0e822327e44fd835f061a18c4315862503f220ec1688dc9022226cc4d88e750bee16bc07389ad1b1618d431b83b3075a218c01c89ab123e225c4de85390e2a1f9412e82ac82230d7c18686350c6e18ac0fc856d1076372474188671d2a36540888a1f112e29d43ca8e3e9d2b189441d82d10bee039c6c54e839c8237241868bf705a239d41d686310c6a3a0c50e8ef915e613a45ba4e83876618d431b85af1b4e1c5c77c8d8915e613dc72989e69cef279444b89f69ceb161471ec0611c773074173435f83f227ec1af862b13da269c1858da11c8218942fb80e70c6a20ec1688f0d1b15369e4fb889707a136861688f1086bf18ac6e489ed13f618942fb85f501ce269c1858e410c6a18dc2b6883b05a204441af8d8b983a0cfa1afc6350c6e0ecc46588fb13ca0b4444b89f71dfa0d7c17380610b1213f45bacb4110ad07e60fc89ee88370b44173833f067a01a409f8b7483f320ec6e48da103f221a41da83b3075a106c4d98e3d135d106e41d8869075a0ecc1da88651b4e0c2420d8a5714aa292450d88971c82294c3cd8bf71df22bcc6c486010cf9106e71b8d8b14ee1854308841a9b4f20ec43483ad10ca369c52b8a551492286c185889714a61e6c77c8e411c3e181471d4e1f907621a41d983b510ca1e6c46588fb075a0b447878ee306be0b9a6d3c83b10d20eb41d983b51cea369c53b41f98c5618dc31a89b314f2292453b8e771c823bfc0fc83b3075a3be44658a1f1c8623ec44b816f14ea36243424da19b92) (ReplayFast.packedGroup 6 0x42ae32283b110d542a6318867c95c710f421b8ae2a0530a0481450a78f6a1bc2852c4cd08494286351909d213e4282851c5970a221652850ce1d15a207ec12e8af2a13f077473d86daa13b06c40d58ae4a13706b416982e8a1333ffc13188c4a12f01bc38950958e7a20b2849c7cb1fe542460098e5320ae126a83ec63b18451c4e389907ca11f0d9c0da82eca11b11b4845c5630c4e164a5d8cbb10779422604c863d1cc5421e37d846d08763a52838c01320e14216320886880d70dcc03582eca10705ec20850818c1215d283fc40d08121fcc45150778ac641da83ec1b32046202c594507b8f3e31ca219c4330d4e1b1283cc52d097541de31d8594a0eb15243fb50738f1a1d7a423c805108e15d2838c467093541be3099027101a2fb2836c3b115e941ae41c863b10d141a62b186270b29419e293887ea0cb184c61550638bea4186294875ca0bf04dc09c8868a0bb0b5440750598502416282dc19903220b9282cc27507c1415e282853ea0ab1a14283853ca0a71f8c1f35051870e0bf2827c8311665413630488331099412e2ae86090aed412615590478a721f92703c3671c0d41161e4834c84b70d9c172825b07c1015e0348056a0870da40b583e2a08316cc2c3503f8c263faa81ec905036d40ee28886d8a0730a641e95037848a0f241aa50359122213a819c36b07c13ad60d78eb49cb70da472d50318c8611a42c9502f8f2231ca816c46d17de1264312852d0d2d40ae4348b7711b540a64588ee6a04f0dac5f45025913a1cec416502383660ba2810ce8715a1407e3d288d0a03b011c078501b8bd60e9c073834e86ef0ddc495c8b912552f1644b8bc4a0330bec1f482fca02f250c23a5015917224ac1ba50138cce17d27b2c8351ec940460378fa4a01f0f0c1c0834ca01b0dec1a64e6187563982805c83b076a3452804c55d0aed2e563cd8b94a00f1e6c321886aa00b0f9408d83e0a00713bc2788c2aa0033ffc1f1811d0232306a7ffc123023e306a7fecc1d07c13fee0d68e869ff3190c5b848539132214a7fbc1b506ce0b927fac8391ad93fce122875e98d320ec6344ff18ae60ba27f7c80f0d7615d27f6c2e90d8615f27f5c82f17d53fa60c184109fcf1a9c35488ae9fcb1e1435386a915c93f8e34e88290d313f862368c4c82930394070814903113f7e01f83cc9fbb1b7404c8e1c9fb701c47ecc43d086e2b927ebc5210bf53f560a883cc9fa705340c44d978c62365a7e8c5ad0b093f3e04482f89f9b11bc2388ad29f970e5c1cc80309f930e2c0184fc7884e12427e2c5510d413f0e1a7835504d20e927e0c34f04d20d527dfc1470d3109ee13d819704613ef615587170fc93eee40582e49f7305340c24ae3835a2b8a7dbc6a905a6203a7dacaf31dcd3e961b082e69eaf0c6c5d44eff829e02a2773c5111d9f05145684e9d80c60b541734e4d8e72006c25e4e09954e2a7c577c6ab15dd2e0e363850089d7114479741f99f4a3a7c3ed8e3f03f239345c189f90cea390477f84eb1c123b3a5c1c337108a0e7445089f907660ed43ed883b17063a74767c30b18b63684168836105ce390433a8fb31dce16e42e08a4714623b3c77f8f569dcf3ecc62d836109f20c2c6d082d105ce390433a898f131a16b47738ecf1eae26427d9c5cb0b7a263a5c1c83b06c20b44720830b0cea2fa45c185510e621fdc3c68eff10c939364fc8fa51c9a3e944f4836106163eea76bc63f17353a7662d86091d3907e60fc89f91f4a39361d983b51d4e20ec74e41f99f4a0d8474f87db1c7e3ecc0fc8e091c9a170452a830b1f6d39364cf899706163932704c36105a219d41848fb70b7a16b44bd8e0905ce2a4451c8a5f1dfe3d5c76b41f9875a19d40fc8a2b143617042de8b83131507e61b083a70fb60b4433a88a103f227a47dc89f90b8216f42d68e41131a264477f8c5b05ce36847ab8ece83f320ec168867506123ef452a8e411dfe3ed42da8c5b17ee2cac4328a471d9e06a40fc4fbd8cea16f44fc8b8386120ecc1da883b1c82316c5fb8b2b09f2069c7288fbd00261c6c7df88651706316c27c8e411bb13efe1af8af49f7b20ec51d8dd91dce2e6a7d9c3d11d3e38fc4508fa506c20e9c7d98fbd13e23ee47264fbd9f4a0d841848fb71f770b447134fb79c9a29327d9ce9f1c7e22847d283a71f6627a47db8fb986020c2c2068183133d3ede16883611c4f389c1734bc78a922f1a7d9ce3f1d3e0c247d2836105a219d45958e0905ce069c0308fb30b0a3ed6184883b14aa28c477f886518b63b5c1af8f9c9f671cc43654fb184d61b2a7d7c45718c53eb631f88649f57153c3504fa98aba17aa7d3c05901193e9674f8e3f16c627ea7d1c54f00613e7e16287fc83f320ec2b185950b2607e42898ef89e3f0ac40fd4e9f84fe269a74dc33d04af064c12b82329d331c244db45e1832a06da13fc27f1c7e3a6474d89f71e3e178462d87810c3618745798e9f0c8a190c7bf8ad08bc319d41b0883b05a2316c3c085e1067e1dfc08b8ed49e4337cc5954f1f93ee3a6c1b082d10cea3c842e685bf0b6e3e7c1848f1f131d3e7e16883611f3e3c7e78f86431e3a26427cfc98f148e18ec76b4f219d3627dc7cf8f209f4301a445a4f9f9e3e190c74f4f219d363c8418489870c4a0f4444f8f949e433a6c4fb867518b61e043bf8da11dcf3b5431f8dd89d9b)) (q (ReplayFast.packedGroup 6 0x3a72918c8b115e60b4c703522f810a0c6c17c522d91be23da915c6310ab6184c608882f1a3219fc5f68e6f10d2417c1428e74a45319f479a8f6ea44f00c426a85f4815301640544d2b82b234aa70dcd1b1c361a0a912c46b0a5e1272911c00b0012117c01781d4a44316142c485bd08b5487e90f8ab3106629ea90fc82f107229e290ec7630eba0a4c124521b90f21d7290cc2910491485e3188c4ea12b0c9c44e9094a42b003426e824aa4271364908c03101f617da907c1bf1af5337e63785ff0aba1e5466f51c1829e4702906c12b0309482e0ac920899071c3c641520982a217da903c10106a5481611f875ea3b347644ed52038f3e27628d4c73f235147668ec89d4a403228466751ff86b641328f9d1f313b547f63b389d4a3f7060c34f51f98ed227628fbc01b0ba940762f785e7027e40728fac08100bd47ce3b389d8a3e30f1c64740a7814e003a8f7c217003947b61958d34a3d71fdc8f4c5171ddd479e050800ea3cb05ec02051e39c7e271a8f0c2650591477e34787fc80a7014c07851dd82ca36228edc1e7044947663bc89dea3af14945c351d584de0d322cdc64510d205042cd51d38c9e01028e8c86910ca179c142850f17cd473e2a885c90d2d47363b789d8a39728a48e4c7791445471e50581b31351353e6a789a6a38b0c0c4d351c394221de450551c180ba042a8dfc6f90dea28fa837ca4f13ae29fc512906f133134166828a4b0c1229b2573c55f035a2b9a8dec241069946ee28b84fb0aad46e61cf85f4a36f04bc1d251b585221d7a8d9c491236312f425f84ff08bd46be3bc8a64a35b465c4f851ab803608a28d4c01b044d469e3b7877914c61edc5324dbf9b7e2a4a0fcc2dd03f109fe0fa827e9d3f0f5c6cb4be9861a2fa23e9c85b1d3d027e16e809e8fa31f4401f87d29d8320bc76041f983ea07e213fc85b04fd46961688fa49d3f0b7474f4efb906a3bea04fc85b013d440e41b8b32899f133c881501185a24042813c83b1c1d3d8618290269c0f0c0c7034ee3906a3d826dac8411dc5108e2118db49c4720f47114d7f8e3635fa609c6ab1825468e37f8fe09daf20e476b51a1902227f20cdc25903353a161478e84a2a7147c8a950af834242ba77fc05d1dfd467e54b87691531467621784b6a33712f428c84c0a3331de454c51978ef227da6dfcdbf1549393e7278aa2a323184c8c8519594ae2acc7458a68a327073c3685191909a20142ba518f80c20be28c6c6131c2630aa8c5c009038a327a8c4c92315a12fee0b28bfaa30f213433f826320be43828c2c62b0c0619f28c1c2e505da0b5403a518180c60ba28a8cf7d22a145fe3ba8af4a2fb25841a6517b8c62308a8bcc00901192dc631a8b70a2ef16ec26051758c6a2e6a8b9c08922e30c7c17d516f839645b618c82f6925706840e8437992560de2596cb2d097145ae2e28584a2d3018417f5167801202428b2c31f0b8a022469a497987c60f9c13b82ae8f6725e43d94bfd97fa07828b1c38110ad45863d58d550502455a8afc4f706ed4576005808ca2b7097413183e6a2b313e427986849d8b18d476251578d461b6a837c30520dd45561148227033e07528a9c42b0915223e447884ea2a31e743f2514f823a0f8a628c5c118a145362b1914b8c762fba8a4c60f0c1a2bca8a3c009021545164349143828216528a0c36f227f1874426513d8c3610e621c8574a18b0a8c8624e1f9c3e179a89dcfef088144e64b08f2492cb22ec4b28648a26f01bc1765135813219142ca4ea38a2a3a8a899c1c505f92ed638c8013061e2ed2898ce130ae944be04782fca25b0db41f0512b8f2231a2894c4e10be9449e15583e69e9b3d345685125a0a61a0a5cfc30d17d201bc5cf4df78aba37da891c39110ad448612e83e0a23f1f7c7fe511d82120d4a690c37305da32ac690511b83e6087a3a8c5e70ea2219288cc07d0bb13dbe7b7853ca22f0d5c1765115821217ea889c60917d93c2e1698f0aa22340c43cd880510c9443e07180e500b202ba886c0890b09442e40582e8a21312fc7e384c0a20f00e4882c90f03c1440e226875d0a4e10b2880c35b13c543fe1c3834c9e9f2b347a750fd85ee43ee1c18385006125e645d8978a1f318c443285930a2611d2878d0f10bea17dc26f8107008243d6122834d05321d7a878d0f1048a43d42f984df069e43de0ac8040a1eb1d742fd852921e7041c02050f186a617cc3b14f7d84ee3df2877c84d0efe0d944624fdd9ed2164c2cc87a9101215942b38fdca1db0c84191801ca1d71de44f850e98cc6439e08285f69c5715a47154cdf907218ac6378575087a10ec7d488691cde19f409e828519bd36962f885e7027a045c6d250e58aba203a871c5510b7a1a5a870ce150cfa19fc297811b15e9437e4fa90dd8ed227da86dcf610c2e1e0467b50d9912e0b1c40050d7909a435633c83e2a1a7219c5bb905f04f22b42868c55111421a82423c30717d60dac5828807106232ac4238e5b04c22b8c867c4f7219b00a44b88786a1531af47dd4fd79fae17da29bc5370c2242a2865c16b2193185433f50c7825e0232862c2a915e9372620a8dc8a187215c1ab83e6a18320e431d8864a17f171404650bd8b8a037285dc893109d42e627e84e2a16f09b416650b586263bb2859c129021542c622b8588a15f099c12450ad8256103a767c5071d9d) (ReplayFast.packedGroup 6 0x32049ac5373905e20dc552537187e60fc43fe536f86363f3a9b6c6e50dd23f5c1a3933f0696003437985f509a2137c22d87270e7e215c217803f074e07c40d289fb26be069c64686c526d235529b5cc8d10ce1b149b4ca8d0f3e2a2a99fcfd7020200f4006866515b6134428b845b095e12cc39f8819267e4d9e4448696a67f00c41e181890b0a310c8878d8b038243f2374c6e5001a1ba439d872f08b91ba637293670e3a1ba499f865f10394cfe3729367001a1cc422c84fd0e3a1ccc363803f267e17e299bcab1156628bc4f08d9f25591ba639886650f864cdc3745367873e4d6a9b2caa3181a2a6a6a6c869106e27bc51389d91a9a266a9aed35d13c14d8e01f933aa6c34c0c433535f9ac62aca9adcc810bf617d41a386250cca4d6a9aec9c3187e2a529adc3a710ae4d664fd930326af21a46b153558ede2a429a9c2c9114e1ff2989cc4524551b9601f86e51fae0d2c40993130d8e4d4639b933aa68f290c9a38aaaa69f0c8417b534d956629a43188a86a6574cac52f534b94fe18c45305349955a29943188a82a68f29a455291a315394d1653293410b254d0e5568a99181a2a826b9cd7313354d0654c846d147d4cfe1a5933aa67b1d9c54b4c8d991a2a343558a8aa67707c40d25315a67629aa981c82f10622a9a372d315007a4c4c36386e51fae115422b834b068e04040d280310dce4c0c13882c10e911b9698986c7262a1b9432f8521267a2072757ceaf15514cf62fd86e706960692372d313262a4cdc372872110394cee544906514b14ce630985748dcb4cdc3639315001a116437484fd190217e43e8834b0dca069299bc6c7007e00342fa85f7103613441a58459266b069439c81f0a6273f5c1a3931309be4ca2989cfd7068e215c98953338dce0692998c64f265f36fc996c857109e0e04454532b8c6229f2994c8571b7d4c9e3098a7ca64b0bdc17e831f011d4c8e35286c4a6432934528876714a53e3e52f8f8f14c94c7e4cd8767132d4c56332931f10224c5298fd31d09a2495a98ec5f9068e215a98ad3150d8e4c747eb845508ae0d2c1a38101102e1d240d28031041609c298ed3150d8e199401f8817263a1ce40f881a5069617da98ec00d08b213f46409318a6372aac5578a6914862a745d78aa4a633437c4fd531793be47e68fc89da8dd31b1c006845909fa13fc2fc852b0696123437481a4a62b4c541a38fd6a62b205c3a28743262a3f5c228834b020200c40dd82710416069298ac39f262732046dfcd591b7d4c464ed91fda3fa2762987ca9115521de4557530d89564c2e27f8458a613198c020530780624c1626c875ca40f43ec9035303852a0f4a980c14f00ba02ba97fca9d0c1229c297ec02d005e0e8a8fdc8a123f54bee37b9156a5f3072c18c82fe82c7058c33f8143017d4bde0ee92f58f461b6a78fc1db1e3d3eae4508faaa5e713fc35052f1858e1ca41134ae796522c142be8ae70ae94bbe7eb8c8b0bf54bb62c492eb80c20b9a974c7fd0fee0a1c132873305913d3e7a7875ca5cf111425d92e589f610b293bc031164649da971c1bd23b52f362a88bcca5c30b6440752dfa1d627ea96ec1cb0e461b2a96dc5b322194b660e382fea5af029402052d5917e0052969c76713ed47768ee83e4a5a327dc967c77913f5373e3b489fa81d303a46e752cd8ed227d2706c3111c1941060449040a5971d7c6c052c98ede27ea963c39f09754b163b789f4a58736044fd52c1941e1da450852bf91d603c295ec44f0d914aee48f8978a57306b445752b78d121602672ca5719ca293295ac2bb043d4ace7408998a5631da453452af94ca495452f52ad86d60f8a955c16d15114a969528aaca5531a2434387fc963f14a40ac8b1ea54f22bc21880769d23059c74852a5954e1d9c54a52a38f961f2402052a18ede288a94fc90511914a763b78a8aa5371ef4445887ea533138490e52978c0630b294ac7171371415e24d9057093d4a4e00e84bea5231de454e42cd844e089413582cca51f00c422b8580a51b327c047802b03a102f618a801301794a2e13582caa51349b453445198a321222943c5c10b094a160e282faa4db49b45315283804217440705281839a1b4293fc4810b55484e3299212a4fb1eec93dc2bd0ff5407e3d3901e9ef3400c7bc52798ab6165a93bc08505f13116318882f0c2621346228b88a4eb18242f750338fe609c257ec5f70bea040457e4f0986d620bc81983e317d60974869811d1e11348e1c48d22a4e7261c938c31313c949be4cd8313144d3ee63508fb90d2d281e41f883d140d49b63b48a64a4d709a4126526994ca1e545305267837a0bda8a4c76f14bd3e764208f7f22923e74932c79b1f593e761da878110823e7446890eea2933dfc3c0884110d22ddc32088d115a2452487752638f860102121c2430081498642b83ef109d497e3558dc0a4bb1e9c57a525b8fe21a6a92cc37f06fa00c292bcb0110ad49563bc8a68a4a70bdc62182fca4a31dbc531524f90ce2ddc5f3512184c64482926c23b0699492e2948040a4931ee461bc7bb00812cf62ee8c371679491e03e916a936f491c4db87051515491e37b87111371491654987111381490e1319014a483156c407523f85ca0ba4362811f09ee232291ec1b504c60b9291dc7270f7e120c378523985f648de0de800ea46b09bc0ea5233860a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba422a845725de039c9e5881710f22064408887b10e22c940f985f51916145c23080ff00623e7c3a482c104e20fa410f931b002232449c089dd13ae272c4ec8baf139d1ba69d893ef0d8e0e9c217881910f621c42fa85f7191613f4214851701ce4f2c22c84af0d2e27ec59289ef13d6419450189cd19222e921e7c6e9079d4fe61388030a7ef285455987d313bd4fd650287d3139d4fce5228a6b18662a7a740ce8113414fc62368e94a7d74fac558487d944e1da451446e98dd221f49f786650ca2224c43a884f079a0a2c3fe9318a347287450c8a25234628a29f7c03d19164e8a9f4d3b127d2219c7ef920327da3c2450a53ed85a20d6419f53eb954641ec54d53e994b2285c5538a6b153e278416886ab24814f7671f8a16a7b72a9c9abc76915593f7e513907b14491ba62fb85f502a23f7c64543ef87de0834977810908c217d41a3885724160e9c3749356a793229c3fe87428dd30f249e644618852003a1f7c46124161ba442b92ef109e4f2c1f78585095e3d449e485f48dd31ba46df4b31a38e271a374c6e908c2482c59883d505320a2c9ee92a927c9480e90189d696634f6c374846124160f5401f8299052a0a2c9f4857f16614fa690593e4a7cf016400753e58b0a4f8e9e592eea7c3020c00753dfa53a2a5a9eec03f273b322c2fa536b884e1222598c4af27620e9c21786f311261ff49b883ef05f24e74394935f10d2219c9b581a7043e004400f85b326961e7c51e8b3114c54f6e37483cea7af2a943cf8a9c9053224c3fe8829114d1ba697781510dd2199443e88750ca2224c020828b0ffa36fa9d2c31f05f1224e25684ff0aa51ba623092ef02a24f2c2fa84fd08524e92230c39f274611849eb86e9263a213c43a93db11260f4a9edc461073e1ba49eb93db22c64c7442788752746474c45453db88c20e7c374931d109e21d49eb93a3112e0f4a9ecc86926f7201441b8a3d26f62a5a9aeca95154e1a949ae46e9a7ae4f641d393030dd246e29ebc461073e0e9c1e485fb0bea0d1c42b935695832b044fc446188c24f5a9ecc39f27464f329ebc39f27460f541cf93cd95b60102230c46124c20e7c2fa8461279a0f3a9ead0b310ad4f4e09491c0a7a34f4441d8837141d4f4650b883f154d4f3e0948856a79b21d44274461873e17ec2fa84611b7d4f2e02d86e4a76335dc50a883f15493abe7578aae88c300ec230828b05324eec3fe88750e4e1cfc39d93c9274e0fbc9d8939da6be38fc9ce89c692ff01744bf8efea79321d41e7497f8dca0392230c45d08c2002c4bf53bb895a13fc23053b1991a10bc3798747095a4dc417b89f1034e1b129d0c02d005e0e82106c20d241601049d093bb236a4ec29ddc6c727754f1e511836b13a94f160e08270a7634e84977834710ae083464585f5241601041e483a726af27ec981862526ad4e86106920b00824e8436393b0a7331cbc98c459d8b3a122298dd39926354f0e5218aa5153a29a45d78aaaa73335dc9cc8a11174a276a9e0c73f1b7d4efe0c08030a77b1dbc54b53a1a36a00ec9d0800d00124bbc08586e5005a4e969cd845aa743083400693a1274a1b1c58d93bb0082041c0ac85f91916136412384590ebe1c8439887d6a7770a549d7c24103494e969d0820d001a0e9c217845f073e11740178c810bea05640208b8707924ebc0ac8041079209045c3862519020e9c37993a5173206940d381d70e7e4a9464686c526d221aa9d2c3a719024c0c9d281a703494ebe12086250de61cb40d281d7034e2e649818869152a4c8c55353aba67a2a62981d30327554e8610693af0d8e4e8464591b5008205648da920900814ee66af883b14294ede434886726921e549a553b39426280c5f48988a36b0a648da53a1a7424ecc0ac93b0a75b4eb49dac86913f94ece2fc80fb276301045c3829103494ebe006845f073e00b49d053a9a7522a529d6cd5f27574dcc55953a98ef22ab29d3c8a10ff94e9664686f30d8a4dac54a53a1a7424e8e0ac81510bf14e86004810b0bf54e7e01e803f07a94e7604f8a1514161dbc50746e5824e042a106c03d0dca00fc10683d4a6f338fc50a4c0f94d62a7c6078a44841b4de4372803f007a00243328add0bea3f5c268810b0056049c0948125049a08349cdc4af0b094d6e1688ba4841b003422d86c726b6205c408820d0e914e666bb9387174a28045028a0d2346283a9c3c9d7139e27648d189caa7032a6451f8b3114c908360d28871041a082c20983cca6f31b9401f803d001a4de4363938109a2137c29084590e421ce49c35397937228345128df113ad4e565288cfb14a54e4e07080e3025602429c8c6ab0db54e3e5088a2913b62a0c740899ca70f07c49c3538d93d24e2e2ad89eaa673294c2ad8a649633203c9c49339163215e29c4ca510d56293a9c3c009034a0934015810b0bed4e163b48a80a707294c4ed8b5f13394e06372803f007a2b6c1ea537f8ed2156c531537d940a156c501537b97de298a9bcc6e5007e00f4006800908be0e7c016810b26ee0f52993d32714994dde33285f88dd318949bb46e5807e1b947eb834b0dd21b1c9adc7330e3a4cea374c6e5001a1ba439d845b09fa4d6a9bbc86926bd4dd6646933ea6db2a3452f8a8b14724d662368c12a67f1b143b789d9036626ea374c6e91fae0d1c42b86e5074e4cfc9b686250a42) (ReplayFast.packedGroup 6 0x51c9fc54f993e61e544fb54f7a7722192a61c45f073e00b401794c2a9eb536402054f390524b7aa78c1e503494b7e96f89f6a9df0104a76c7cf29d752ec00754e994d2295c4ef8b5f1341539e0dd81a4a9cb285465a8ab2a9c742f407083250311538601d87d7296d537e01d87d6a9bb213441a91c2a9b7284462d89daa9b31f3ca6bc2390ebd535602094d3820a003aa68d30f29a22a4c97d8a9ca9a327c497d9198a99f34e422f839f005e1d8c35a8243243953360e382f6a997229434e81470309084e17c821305f953265678a7ca873148c64551d38ca6474a414c829182a50e439f948317c652c631294a993fa52866b589e2a3733f2ca0c4f4f93d618c44f7482990523d3c8dc842f29621ad426c839f1ea2515c257872729521fac3ad94c7294253142c254c782f64342a62c08b01062c8c01893c5001d52a68dc94b10d6a3d4439384af09b2515c1cf8f4f085e52dc2fb85850ca652a4a5054b1a37252c4a2b873f005a00bc27e9483298717ec6b28009243953061b089c4a97f0d841a154bd9f3e4efaa57c585294e137ca5794bb84861d7aa5cc15700bd20a67a791b92872515c39f802d005e13f422e94830bf6529c35a8d65001249243b082490b0a00fc15e92a9105152de07d81051ccd50e67a791b9294a1c9c25184af29621ad41cf8585287252d6331881ca87317dc09391c1287152c68dc92492372529425794b508a21614a5384df296152d61cf875ca96738fc50a8a171abe2192a50ce3f294152c63af8243295f52aca56c239008152aea4b8030a953022c0418e679cce00c2a53c5f5291a17eaa52cf510e8e527e3da875c9e9f46e43db820d15ba3d3c256949f111621fc3fe866729470afc02054a1941626a45988edd1419527e7a7873f095a12bc8dc87b70eba1d7c26c839f0b0a527443787fd050e4782a4ec5f7156a016c733549ba7c21612a4cd3cb05f9525e040800e9e9f46e43db8f4ea92b29a454e8bef1485524e1a1941713f5324664889c4a92306cc4d3548fa5de1614a46c15327954f962378592a3734b0c8dc862527ca4f445f1948b9ada27f2a44cac11389521e25784ad0d2d521650583ad1445520e7a885f49d3f3a7c5345481942a0eb4516547f941e0eb451354738366277a9f2cc1528e612bc256936710324f9444591b9160e1f14a3ec2bf0ff951ee591936f19ae103a9b3c65126cd4f968dc866727ca27ec217947aa37346e42fa93f9007a322aa3dd4770ede51e65268a5f264e30aaa3bcc9d28eb29448c88a80a8e7205c7a8845b0e8e13fc56d90130bea01043e282bd28e321bc3fe546fa81621343b78c9ca8db219ca34d4690f2a1e4454b546b953228fc5328c4b154151a654c879f1541519e18e82f8a8cb193c2955463902a4e02a30c72f0e76116aa2fc291051609c29c1d38314c9492e2148763236a2b341a585fd02b2492aa2ed32118563e3aa2dc52b0081516641789faa8af1ccc39f845aa8ab298c3188a809cd339a452f545393f6219c4348b77109a480c1b989f520f6497431b8a7ea4bb1dd492e54519dfe16aaa27d40306a5513611f944b8f6e1d7aa24d1b5047e1d7c3b184df0fad511e0378986a88b3204007544382aa0102a20c867287f27d4a1ec79f13e550ee11d800ea7eb4fd453554398b562072a1bc9fb2867509ca198b5d143550d606e821d01bd3c764e189e11e3a268aa19cc2b13d550c65ae8a1ca85b2944a168a58a85f0b445f4542da0f6293a9c3d38713b550ae59192f8a85328dc7a18a7ea84f280c9be8574a84b2c8c17b5423a7fa27f2a10c1a5001d507e5018a590fa62732a0ec35b1435506e8e18a14a83338fc4f1541786c20d6c4e4541580be003aa09cd9f1ab628aaa07c83513c5502e5058b5d14453c9e59182f899270a646494b1f9e4e2a1a1f4c89d1f3d0f3e52b8c2b14d1083610683cf28160fa48da8b1f089e482ca0893cd001d2c7e1e783e9236a502c106940f02b24f3459f940f079e4c6c58f53efa1f60bf21f4c3e92416502ca0793ef279a0f3c1069413088e003aa09cf51163d5046589800ea81f08341e7940b162650321f4c3e9079d2c7e58f875c9ec723447b14d479a8e01021f7d31b07de1162a06d129001d502e9f7920b07aa0f3c90593ef28132b7402053f98bea17dc7a893cb27354fbe8da83cea7470b9c4e3531d942e278416882e687d30e7c9d183e920c601021f7c02f24390fa614c875c879f08341f786c727de0f3c9fc83e9109e215c1c4838b070200c427e931d10ea0f4aa03d2ef280704240075381a1be4d1a1f4c20d07de1b1c1e793f927de0e9c1f493032806501431293cd08c2003c22685fb06960d1c080803104e20b149c05405962611842fa540387d24fbc1e953f9807e0a441458c8b222a17ec0078347020211349fc53cd8082148488a5261a62a2aca1f4c3c9160e0f249f78b1308c24f321e7c3cf24c20fa2a00caa7148a2ab454f8baf14d5311e5918c46a7e328f44dd8a9714c64fc44cd4ecda0f6283416883611d994dfe9bf9338a7ff27bc4fd8ccd909a184c66653fd938a4eb63e989e287d30fa49f783d5007e322c1d393ad0be94fee9ed8ab2a75b18949d65381a70235a4559538190d24f6a064c0c9043d4c6e27e842908b12e96506879514211ba65098ab10fa627721f4c3cf27de0fbc363820d074e10bc37983c504a2)) (q (ReplayFast.packedGroup 6 0x54a49e9865f0c4a0d5ca8b85a70082540c2f9805f025e0e84a95826920e554ae4f494f723222a229e9c5f727a616aaa94c03d29c2198c2fb55278192521ea4395258c9a2072a91c357085e115439c84531646507c71f93f723222822a90d51f0ca653842fb551f89be193c2fa5517aa26090c00755138ebe2bc4a105381a4c24ee49db9381075a28545048a03188a28129c0ca1b145a28848328a1c819320a40648b39109e215c60a8b5b2a2e4e04a8d881910de17d427e8fcb102e544ca8ecc3513f1544e25784b308aa544aa8dc5f70bf61994645551386ae2714648812927964c040c49512aa2f0324427886f2a2d546619e813d01e5545e0648857109e17dc2fa812909fa00c4134951590da1d7aa89c0dd13d227e45f48986a4bf20fc92f4dcb9b9627daa86c25d0fc954065258a5d13a62d7c4ca54bf86860cfc13e8232a73b200c5d65013906a52fa105ca052746316a064c0c90cce20a42039381102e1d3401d803d0d8e1adc21786f3202617dc27e80fb028e0414a5b8031001e1e343ad8253103221b40d2933b03b2082c39c82710aaa0d5c34e939d29f72aac5438a9d14d231b4521539d93de4e745008a0d140a11b436f539d906a3b8c42684f9005225c46e58786a703199c01e939c880f199c01e90130bee13f464587b7296d0326414820d080e115c22a80c90ca217dc9e58fd127022b74a7794f3808203fc9c5d4d900614e0632885f5126a205c9c04d5786d627fa61ac9e713ee27cc4fa8baf13d524d63288889286a09363db887e819320a4203845508ae1b1c106824d15ba53cc40b881918ae1d2449a8c3500821f3ca6c950505761d7c01885851aae03fc0644c35841a20a4363840708aa0934a79881918ae205c3a4893515ba02bc61a85f710ee53aa61ad3cb0216161409481252716176249acadd115653bc02087cf29b254143af887f1d0a161449a85f30193176461a80c900bd372e4f389ef13d614e46e554f3880e093456e889310521b1c3db94bb0ebe53cc2fb886f0ffa4ba416282bf049153ce3db94bb286253d45c9424d9052101c22a824d102e20649c04d31825234c29c5c32501b6086c204424d9052101c22a873300424bbc9e585850d8e083412686610cca1764449886f10ee4c043fe94f327160afc58354f397260ae4020538b8252049417e8251865e036a126c4550e661c7497780e727621b1c21786f30bea322ca1a8819007e140c44581f1049a2e4c085800900860944819835713f621349c58809101a27ac2b289e7134e278c4f989e5067e11b436e83ab1c394e2e4f58dcb13de19dc9bfc9e717de27ca6e5c9e71e8627ca203c4070ca220a4363842f103217d42fb84fd26364f2c25784b3095a1ce439894870d32223409281850062042c8e080b101c2094c021938b13f60cbc9d882dd05fa0d5c4f4884d0c3618749bf85791b9601caa61c9fb24da27bc83289e8a84f184c4f753ff949e291c5f78a30880f20a4106842f1032101c56e92fd08a6315c9c5862510de21dc2f994bb0ebe003c02094d9050e00c4a1390ad00be02549ff94a994ae398c53450ad825e42b29ffc625012a35c40be840f06ae4ffc4f4549d80fe2c929c5cadd25fa114c2fb938b10da51dea5d943129ea00c2a18c0ff001d509e4fd89e913de184c8329431284d4ffe731919114b94e8e52e8613148d4e2e56e820d10fe4c763e7804098af315c2fa52fda6362c66a818040880f0834414931d274610bc40c93b1102e1b1c97e84af09661ce422989fb13de33341ab93ff191650d401f866503e217dc9e59301164a32441268031021600241288271080e037458c937d27160d844e6424d991600fc01580ff049a069423053ff86ae17d42fd94a70c4a21bc9808b2527fe0574425867ea7ff103406e8332a5fb4c6c22c87490bea17eca53866510de542402092fd05764fe6205840f064a335a9d1c817115650d421788190d8e4e8c9fc84af09661ce44fd93ff28ed50d664594390cca21fa9ffc5fb294e4c0417e832f01c241ba9fcc42f263611642e893470e9217d42fd94a7005a51dc7e991c105fa50d483753a3a7620d5c9ff531d903220a4363842f0e621c74399931b08b2174401085f50bf6529c01684ff0cca01048e087c510de1ff415f93a103120bf406e89fb28ee41be648906f271a413a7dfc579024215d2414d4f310524c7401e86b5191613647a88857168212bc256884f274622a43298fbf0bed4e8ea79931d0d6a0e7c7a884af0b0a213c01e8c8b09b2199c436949ca63b53cc414950d298653eca548857109e4fe41ab86890c4a193c2c28061294e04bc26c8f5100623f2c259826d04de09a4a8087450ebe1e34578821f06024c74432880710764e8aa80d4f329525434a6193f9109e1a242c294a709b2193ca8054a9a98653eca79839f0bea18944ab94a8a99f35ac4fe54c3aa1a53cc41494cf0e8612bca61885708a2161442793f916ea3f2c09788a9073621cc08854c3873e530c2fa551182da4492a67d50d1a72533c9fc881b102e19c2a47d48f0d12213aa87c33512e9334e6698a4caa1b20a4969c9f125a627d2a85c61314fd542618c82faaa0f042c12185290bf15416a8184d929761d7c11c94aaaa071d741498762aa030104a7fc7cb29761d7c11c94ab0b0953f61868986a9f71944a4185f50bee12bc256839f0d32) (ReplayFast.packedGroup 6 0x4b6ca7b862513c6304c65a8b27164a118c05485aaa7d320a4aa687330e3a1cc402e80c90d8e4fa4aa2931b27625556a9395538c4a17d2670cce113e95516217931b2a724ec4aa293dcaa7319342fa5499982627d29f4c8292a9a032438e805d085e27f49f495392aad4fa602e88292a9a1c7439980c90e62116427f931b07de5264aa993b113fa27e44f18d9d2a860f442fc80e727d15266064805d1052553439889fd08b213fc1f7949911423504312864f2aa9526622c931b27621b1c9d09498aa8b2acc52c8a890c2615f4aa2884caac31fd4208555f94020eb450c495f8a06304c606879f0d5641ec0ec8759028a0a041158197119606944af800f0c8e010c7e6555d8b824432aadc11d07cd556643295570f3e2a745308a4f20ca29faaabcaa514c62a048328a50a32351d43cf8a9d149e464453f5475a8ea2a92aa9c8a11a82189432795532aab010415f93a70f1a53daaa8c8692aa251faaa9ca17154e2acc54f8e7f13c20b4482755518f3e52baaa7ca591cfe15e2aa6c05d26314f8e9f18fd0aa9733343b48a8287f30bec1fc82fca93335b431294990bf155262788e52aa8f18946b4554586ae018417e55438c4a35b2a56c9ef295a2192aa0d20d0d3554fea348864aa7b28443e989daaa77283c3e989d8aa7327cc3cf89ef295a53daa9bc9fd07a2278aa96caa7153e1aac6075527a87e2192a82c79f13e9532e50a8a090c26280aa57ca0d075a28921f7c05d07dd521e0ab94869e9f3d3c6b454ad8c6227aaa00d4011561521e0a785f8a59b4b344fd4e7f9cfe296297ed4f910c930de60889ee87df00f464586b480bb032441486c7041a01741f784571a86541497e8c370ebe52eca5685f7290e350c3388c370ebe167ca5754879142532a97ed50510520fbc6a180c900ba1b1ca43889325f9541641483ef08ae032402e871d0e661cc43639505296e52d42fb5505807607c435a86f30f1a1d6ca8285f70c4a198ca965505820a508297ecc37114e4bf2a65d4cb1f3e09a416294ff8d1e103aa65c24929560afc9548584a90f350c61b9486a95b50c4a568b92a90f350ca5d875f0082003ca828287047216149548b9301fe17da97ed2e90ebd436e32985f7296e051c3f38e9f8fd21a721f7c82900ba1cc498d83ef0eba1d8c3dc86b50485017606488290d8e3a7c02e87210e4634e497e84570aaa436ca4394ff10361b8c33894bb299617daa7fcd390aaa436c37194bb299617dc02094ff29c2541434581310061532ea18803129c20102623cc47001d521e41486c701923a7c02e87231a72083439092fd08ae155486d94cb11461b8c01d94b7290d532e32985f70dc652daa59c7d31389436e92993f72832436c3129526a0c7194c2fc81470d3901760648e9f10521b1c106805d0e92541c22b8d432966418ca6588a32a6e2074a9c85f70b3e161409580311afa0b04192840aaa734f2c7968cd6aa6f41fc10c840ea997418ca659529aa4a17daa65d3cb1fa22072a59d0632966532c33895170b3e01042c2950301025414018875b051a09c2a65d0630bee545c02080ff299552cea8f85552a4a436a9c0c031010e4a1a86dc8a521b6170434b5063aa52207202ec05d1a87137c831405d841a20a436380c91d3e1ce46a193811146114ca59805d0ce2169ca8b80412a0617cc02f94e10062527403c812b066641faa70c239056e09c2a59c03d007653843eb94879722103c0a685f6a7030324a92951f00bb20a4064805d1039350e4148455019210bca4393812966137c6a154b3819220a4229842f08aa1ce4a4393812a523a7c363805d0c4a54dc9ee8e3f174a52caa9bc2f705fa0cd4042807b0062010411c951280bb114ca9484a3095e1b1c2fb85ab00ba545aa43c0c9114a521a830c4df20c154d65048631140954ce4f08307145d39b67368a28a9cb53849e554cb806208e415a8270a1b722942fb869d024a532a74fc0c910523a7c86d87210e4634e4a7292fd08ae2c8ca0c54e59a724bf42b6845716464fdc3748d9d29c954be13683a2a9cb357c1ab884d192219d42ee952f02420b9c4e252fda6361ad497e50db9d3e032441486f329ca1d24a8384570916436c312953329f227f2a99d4f713f9436e59181f507ae0d5c2fa85f709be53840948041074609cc12982690ebe1e344fd8d5f109a54cc4328a17155a2a2452290db208d54ce6af884d09f254cc433814513de186431a8af4aa67357c50b8aad1512436ca98c6770fc9122ea8f848b2a462072a97cd5f109a13e476a878113ed54b6a7b8a9f14d63dac522552b9b423b52a91c64d0b5a4f4aa83d31b08b20fbc3ae87632a0600b40049507007a1f5aa72ce9f019220a425784a32a4620747ebc64d27a53a7e06488290d8e4e841ce8fd70e421c8c22c94e510361b8c3af8269006204a42fb86252a4e28545438a2d1d3e2acaa93cd5f29155396371875f04d200c404582fb21af4a1c19a4fd7a742032441486c70d6e10bc37995270e921164a9581f5073a4e841ab874d103a54a47eb808305f61614180859f0bee351c09482730742094c134875f0f1a53946af89ef109a13e430c88cd15e6247c4b78787291619dc3f282ad21ae3b9c0a2849915a22dc45224fd7a1663f5ca8b552b873a4e84a8f95212a2e20740418fd0aa4f4e8406488a510521b1c21784af094611544fd95272702))) (q (q (ReplayFast.packedGroup 6 0x1614041808b221a01741069063287655c43938f5108b6520c35a84ff001e193cab580410fe60afc7dc5571841a017406b943b0b0a418c04195711ea21d2ca4186b50c9e55d600781bd03ce21daa1dc58520c6020c886943b2ae23d443a3801f29061ad4327800f2ae706f4020824103ca0af41a682f1043d55c62c294658106022c942543ba0c6020c045930d8e864a1622885f8a0c7020c045872b88ae17e687d803108c350ec1a640d7841a01742308b99222a1cac257930d08ba1164363802d005e44bc41585f90e3e1c7439185d10bae0b3c8318817114a003c06b869d0c9e55aa06bc0cf01ae4a122fcc05d041a118439584af08ba20ac5cc85f90ba21cbcab493189057167c2fa45f98e5612bc22e86c700ba083423091150bf220ac2e68c9e8bf3083402e8461222a1cac257845d0d8e4c3437994652ad24e6400795390bae55c4831952d0bf155c617e80d305ed55be5598a9d14d22a949ac8a42aa5b193c34495528bf354e42fc83492a59559601f81f0aa5b06940ec952d2aca27d2a32d539091a44543a49445001e418c9cc87d128ca01040f28876aadb184c528556b808207ac12095638dc60a6a395c72b00ba08342309562aacf4da44325563a22a003c5cc8c812585554e02088771af60a243fe5479a8f22a4a882d16115e9418e08386530bf11cae02e820d08c244545cc872b0e5e511498c472b8d8e01741068461222a2e643958e510e42116401684ff225e205c8319105085e118440b930327f617d4312881b10ca555c3c889f6a0c71b1c72888a500ba445434b90630c9e4ebe373800f10ef4ebc020472b8d8e01741068461222a2e64217872b0e621ccc22c802d005e13fc89788772ace55a4aa985f50cbe558c3ec8d7b001d558e45392e926a61ff4ab1800eaaa74c0c93095532ab155a688a9444aacf017410684610e564454363873108b200b489788772a722072ab2cc0d13e544be1bd8f57225d21de203873108b213fc363805d222a17d443b866510de003c3fe92e90082558e14481a491ff1edc983472b80ba2e641068461222a1caca2293fb28d24c0c47f554d8ed2555aaa5d46926062192a11c75d2a061f5a395c05d041a118488a8b990e561d243638459005a4c941ab842f0de62064a1194452aae53ec418954aa847083423093998ca217d2395c6c708a643ec9f7834d069e50ec55a446189fa0e7c87d86c7069a0d3c9f78109156a08ec230405da846017439593992ac65532336c03f0cd9558e39d8f51104a529c2c2554da7324b7a395c05d27321174395873b2a9a0e7c6298dbeaa0f27dc4d38df113c94e669cc942380ba2086410884ea7e74fcc52c5399a732017439b872f2a9a508aa72d4a725de322ca31c03d27954e669cc845700ba1b1ca31831d2849518e9cc805d0e3e1cbcaa6946318a61ad4a834c53aa06350c629546380ba5534363872f0e3e1cd49cc845729ca518aa83d2ef279620942c254e589be155441288151042209c2c2910d05ee022ca7283a11f7217dc1348d610ebd4e6602e87350e3e1cbcaa69507273155562ad926caa9b204402e4b1f963e2a0aaa2d4f7149d4e8e9d18a68aa7727eca91d42713d1542e5558613150553dea858a9ca91f0bf417b8323011d4fa641d8dd0a7c7357c42653978f2a31a29a3d4b313c146e66af884d282e285c4e38feb13fd355e51b8a5d14fe312c540495f82ee0cca414c84d282e271c5f589fe8fc3505c6ab89c689174ec49a380c9909a32743b48a1116ba28a2054d40f1099017641480c900ba213c42b848b0fc21c7439180a911522dd41c884fd27a24f74a9e953b0f2223feaa98864815320a43f087230e3a0324245805d109e215c0548357108a226447f84571f9627f480189f891ff1c8c38e8357085e1bcc98d845909d227e42ee86d50cea54e447f93d12a8617d247fca17155a29644e18a45145e29ac73f8311055630ac7df862112aa256c70683e711ae23fc1d583a91c0a004c0b847e193f20324245882900ba213c42b87e112be115c7e58b4111523f5e399941892bf4f44054931b2aaa27f23f0c0c909164f44414805d109e215c05483570d8e10bc37985dd0cea225444c8fd708ae523c7e585f50986322c28f95230fc251a4433886528fe257ca574fd7a63654e461a448b93f2122c41487230e3a032402e884f10ae02a47eb88a916ea13f4882c6e30eb93f5e42b8357109e22647eb84571f9627f4801d53d13c61f4c4e489a5075a38327ebd31b0eba1e344fe8af7996a278a245c82901920174427885701522bdc399950708ae122a69bcbad0dbe00e435791048917213c42b8b41091622a2663c83b204e39b443247e1942e2ab454f8a4514d62784a998a2f08da0b4417380610b0a126c24c85c1134602e405a83e70fc2331a57bc84f10ae02a43a4889518f213f48dc46e99c3a1b72054c357108a10bc2ee84af094612b422a87210e72114c3988fcb168222a47eb86e90cea507c054953d15ee1e54a57939695ef54f46cf8b27135228149be89c713fe30ac5af8fbf055642ac7de83e7200605c457b8620964f1f4c1f7cc69139102a66cf941f142e2ab454f89c314d639fc4f08a2f1be215e464382ab07560ea403481a907ce3f340ae8d370b25017606488290d8e1bcc02e83ef2a9a1c7439993e9103a4f8ca0c89f3103a27f44fa879f08ae) (ReplayFast.packedGroup 6 0x2ff65588a2f2a662ff2607c1e505352ff65228a9f0c4a29ac6078cb31e6e2fbc82c805117f930fe25981eb080e20ac06b86f30c4a10bc9ae8c8d201e20dc54689d9187e26ea807cc8d10ca559c90186c50366334e4dc879f137512b602e84b31bae1ad4312845f03d6101c977818f105608343799303095a1cfc669834d0482010432f864f201e4d7a669c45f095a515c27f802f10561cfc203930301ae01742598dd70bf6040435a862503d64bbc0c7820d0de60d241d282c726be334c32f804103ca30f414d4cd3a6be4c0c669900faade4db43b78785152e298c51e8a8119663cdc5f78f5d00a222ba669cc3d274d12b6203882b01ae12cc0f586f326be4c0c312842f095912ce02e92ef10560834998823b069a0e2496144ad991a559c99f94730d89117e4158dbf10ae017410680d703d620ac977840708be375c2fd81010e861ad46df8389006211441c0834906ae12cc25787d10e8a10bc99680090122193c326804103ca4c0414d8219272606146664407a5de20ac02e820d2a36041c66984070e7e3d4456d80410f8a09040f282bd0535101e669805d25de20ac0f580d7041a1d1c2568407182a546c0808b070f8a09041a68e09074a3cee15c94709c131f14445947c880f01741069331047647542034cd380ba546c080810725de002441581eb01ae08342178743095e12cc40c845f0cca19440208241069a0d5c6df8389201e00c40c4845101223336980931101ba27e49c18cd3173e4c7a22fc45f266120ae0f5805d01ae10bc37986c725de002466687330e6200842038e0917c62d8c42b835707120e2c5c993311fa64c6c04885fb0d6a0d240d281d92aca19c4197882b01ca27f49b289f3181a27645288b9f133538260f586c725de3334399840700ba08347048dd70bf61ad479d823b069a0df440e95390cbe224c45395529e7704046eb842f1726464443b8f3b19d5464631293030cbe193caac92609e770d5c3129303103a54e44fe919110c9101e02e84071c121994328886f1126554a704c5f52662322c11d9362999b017497781eb01ae08346668e09265a215c1c4952526613826363842f26064c5c39c8e09266218946eb85fb0d6a040401884571e7621dc32f864f2ab2500279dc1e51e762072998c5f50bee13f408080309c134c0c379823b25060d340ec837d26624d0c7c18e08a6635224998946913e64e444fa5331953e27845538ab328764e4298bd3030d8e1d2422993170c4a4cbea9f93faa62f17d42fb8c8b020200fc01881f12505333602e92ef0d8e07ac06b820d085e546c40c810702024c5c2fa86650ca221bc43b8041109e33ac0f283570e9212bc259845508a633c44fd803106fa51d40c4832f106203946669500a62f546c08088190d8e13f46458031007e08ec99d930d8e725472977d40700b934e66eb922a88bb2b7c01841eb83d6017422e86e31af111760f5805d212634e4106845d245613f42f9834f06aa09a4018812f0082055ca0a522ba22a003a22ed41100b907ae02e80d7245607ac39387291ea2116c9779115005e075c007845d10ae0d24999445da45607ac37980d70e5210bc4fa89f126461dbca3941eba4560174106845d25de041c0848817001e4c343969483265e079c327804103d609041089562a61b4bbc080874b08a200c422fc23b069a0e246df445da456017406b845f08ba0e7c017872d222a1ad42fa81d7102e003c99881eb90ee07ac020522b80ba1b1c91592ef08ae042408080310dce003c941c23b034948ae390872300ba1c7436380d7085e116498d802d222a17ec35a85f50122205c373922b10ae0d24a10522b903602bc31293af0c9e4fec98b930d25060cbcaab8c2307ae2aac5298a6524562a0aa74caa1242e2a02a52c79f28f720dc432420984120a6aa39d473138151968498040a8774d5c3c888631e1228a29ccc8a11a814c36a74930d14a227645318b5f13354c363b49382a50b542c52951279d5e555ca7d926d224e293c5298baf1461449e2ba90652a1653dc5d78a3699cf4dfc4f54c4380c215e2395caa1144e449c4dd45f9848e0d52230d0fb19ce4fba06bc461104a118440980d70b0a020c2308815001e1184217805d01ae2e642fc910d041a1614a328f51190236fc39e86f313e24b249f845f98d8e115c41390fc88c301745cc80d708c212bc2bf85f91ea2116ca419115005e13fc3958c43001e1ad45cc882b102e17643718671007e48dc94281bd22e14a169a9874aa46f0dec9b74c438e8e511491b87470c4a0beca8491710432176433093c926be4c0c61e472b81ae1184257805d0afe17e4a41845b09fe00bc7a886b5222a2e6421786f32aba193c3958c430e52529494281d112ea0bf41bd8334a50b54b40d38d8115264c8c552506394461dbc5134c43aaea1d2a395c0d700ba1184257857f0bf216b47a89399103917e6363845727dd118602e8b9901ae08342c2808b0106418c23085f9250a1cac39494a525851cae06b85850116418c106805d173211842fc8083250a3d440078c8125a517e604586c708ae1c74391881721fa43ec0188c4311460d341a7826528f5118606b85850106003c02e80d7041a2e6488685850116020c23085f909fa17d4228801f0e8e1ad4395957319022b6c32f86f31b0255ba230c6c708ae2e4c87d84608e571cac986506381ae)) (q (ReplayFast.packedGroup 6 0x130c2c68675066e17741a6826f24b2073c27d84d1033e1a7402083fd05361e344338865028a27cc4fa892d8d56303460987590eee144413d8647125a245a7bcc7310e66017437993431ef14dee83d89f4a66f2dcc57a4f7996261b442fa85f702024d740d3930312c24cfc1a683a727d6367ca169365153e2a9c4e18a45156629ac4f08e7f266e1aac59b8d21213e2fbc2368f7902724db63bb8af4a6cb3f7c433920326ca41ec7848a9ca6cb3c24552534396260174a9c85f702024d0c9b1c6d126bb07340e2803126a3135400753438bee0404399805d26061b444b0933f069a0e9c4fe89fb268652248908fdea68727f4a448867285a3f7c5bb920322824ab44fa905f24b94cfe13783a4a37b22848de83a7077e0f044fe88670f1a3e7c2a4804086a309bc1a85339964609c2999c041020e17f2997c53913cd4c7e3e2887ea6130f444fe425180420942977c4e1001d496e55389d91fd6289a8dec8a1058a4964207840b03060cca8d1c48d28b546463518baca1671edc566506f8d561b727e9ca0118722822259cd6925490f3e1e7954d096521cea9389fc83d720bc432405d80ba10a40f5882110e617d279dc76f150135962df820c9a87197c984487383d620444394c3fa346289a439c05d085221cc06b81eb0c4a30fa666d56d15012c661bd831d133f0d34143840a91270afc207487383d6223c0f5872f00ba10a406b92c28e3f1cbc96141eb83d6017421485f4841b496c34c41eb80ba10a400581eb041a17ec35a93d48437288c51387671451083602e842901ae083410d86510cc236fc217844f2985086e10686510cca224c02e84290d6a010433080d703d6002c2fd8d65024a42cca538e09258610bc37986c70892113c38e87330042174417e930113f60cbc071906f27e10836106805d03d610a406b92c30c4a46f4227800d001610a42fd8d650056093c09286b5216610bc38e91910082086c38f474b8c262d7238fd3b10c4a27f415ad55110c9086e399871d057e103c3f38b1883d7017421485fb020207ac6a186b5041a086c3328041102e30543a18745088a00c41c482b510b221cc38f421b83d6267c99681eb041a017421480d71e7617ec0808d43088a267c42b834906ae10bc57f8b990016024435a864f0c9a01043a1874b03d22e6442786890d221b8c14d821b1999267e02e8f3b088a10a42fd810103d6350c57f8b9901ae1ad421786f325de1ca442b8b63133e00fc40d8670933f04041c08fd306ae008400580910082197c2e8930113ea0374a09931f1522290452a89bf13ba425c4cf531f93e24c8c98b89c503662e7c4c15317939a06cc4d74aff90ae112c57f52ef80ba10a406b862513fa49364fa9127906e50f44324f3b80ba10a42fd810108ba07aa6a1c44d08b907ae02e842901ae17ec08086b503d6199433086510082224c6a18dbf00ba10a42fd810101ae07ac33086510d6a19940208893102e350c312842f224e3cec222924d24c329a452b855b29294936a3c876f0e493cee3e28f3b0061449e6a187c5088e112c3a38031056a51c26a1c42f0892113c22680311a86205c3799557224e53ec3b493389a871f1479d41eb80ba10a406b81eb1a8546f66b493fa9a87551c9fd44b394a64a146158a6483d7017421480d70d6a17ec0f584b30e3a4b0a259c101041a12cc1a492c30fe61f9c006842f089e1ccc8c88d3980822c660f7829a896712cc9614725947a294454b8c3314c51c7e11b820904e112ce21786c7089e11348c88031008208dc81941eb80ba10a406b85fb0d6a07ac96144078ede4c9a0f5d30302021894217844f0e3a1134018919100820ae4a9288930ffa1e3443289fc81af1ad46a18b1880bb07ac02e84070966035c2fa85f7280a4cc427e8c8b0692204c1c4826f28c200fc9a88dbe81af07ac41080d683af20dc4fa40d783d6204402e81eb0966101c6eb85fb1a720d2406b8dbf0c4a1bcc363871f034a076498193431f064fea06bc40700ba035c0f584b31a72375c2fd834902021ad4397873d0e4a518401784ff074a075c9b1889d2aa512ce20381eb00ba083442b84b3280a493499844b39bae445435a84b30cca003c8de8040896718942598c3f90264c0c99744b38c4a1cbc39289f3260633849af440780ba101c2598b130bea17dc57e810704de137ca8b44b3880e017410692ef09660e2c1c49261006112ce203820d00ba4bbc9158c3f041a017406b84fd0be60e7c7a89259095e12ca61fc20d00ba07ac06b873508be4c6c27e85f324b22094259cfc3025e1612203c05d041a3374a08820d00ba3374259922a83d707ac02e820d080e30fc106805d03d6101c977922b041a01742598406a5df32042f985f8a4c313f49154c3f88be13f45fec45f0be617e41aa823f048a00c4097800f29724f32415d423096717cc1a744ad825e017a22fc5fb06921d8a203c1eb00ba08342fa85f715fa137c11f834d047e041c589826f2a2507ae22f87db03d6101c977818f1056323402e80d7041a10bc37984b30c4a375c2fd86b5095a211461f81f50e7e515c274885717c6213c1ab834916c61f9c3f98c0f0082140c32f8bfd24c22a8c5158a9b27d60ebc1d891071819498664693d926da1b14130918926f621928c4d203050a403c3cf8a270f120ec48c4500f94fe289418383b111a22bd448c816b12f1) (ReplayFast.packedGroup 6 0x1ff2931c19f06aa0404083933f27aa01043329262a7ab1f1415f829a8fa34f543e853d98e662584118826f0386447456d936396360d3256dd36315b54f56438834ca75f1f0c3fe52638f8621fa72ac10724c621fa3e8c353069a04041e483c3163600c416487c30a861ff2118c05d04621f443688b99109e39549b693af10ae0e2c01884d92ad1395639987e71ca91f463e889fc90a331cc4fa47d193f208c402e86d110a21f440df81c9109e4cb442b838b00624f54007952516254f568c384d50d1a2e0a3e8c23100ba1b445cc885128d21f443a4896127aa070c0cf884f265a215c44c835707160b3c018854b0a0213445fe83a718e63f7c5508e0d13754f563688b99039e4ebe1378856a4ef0f046a6c3bf008121464fe873300ba08c43688b9912c22d8c5f187310042214400481c3033e213c42b87f10fce1fcc1ab838b006214042688bfd074e0d1c2fb81590c4a19c42cf85a7065e16049c98d4c9a734f649a5907b28a92ff61aa829b21e52146399823100ba1b445cc8961039e09bc88e88510c4a4932428c05d04621b445b187330de6073c13788510fe21f9c0078bfd1a720e9c893c1d7288134e60e7826b12c20d440838d3897fb136c2958463090a526454b934b224d20ae87d834e846349dc11893af20c220ac8da90f690574184a1184e109b22ff441553af80ba08c493b86d116264ebc0e18afca75f0174007936d89c210b43ae852728454d866408247034a137c3af82970fad4d7623e842ca4ef08c498c51878bee17d408084d500612b5656a800e97b71a7425a869a86a325841a881ce84632f6c11894b5230d475618d927697b708c402e8bdb0da2073457e51879d2244f61ee8040a0ff156c6324bdb97b608c27bcc78d1cc93a463dd8ff29c3716e48fd4bdb8e66017436883dd12c21d7c3dd8931808224b608385f6912747540e743dd89be1ee43ae423193fa08c4398873300ba1bcc70d8bdb07ba3de2374c3bf11250f763129303125a1ba454e89b914762984897862510ca1e34434856d0bba19d432786532aba16042c4804113324aa4030831500260afc76f83dd018124b616e8625066e24b432786530dd22a744dc8a3b152e293c53080410ab609cc5b9913d10ca21a47318141203e237449880b126ba306c426811f008a01ca498ca611cc60504465893111aa24344cc831500260edc7028e91054a2bd25edce1b04621cc439986f317b63de654d8a4115464d645334bdb80ba1bcc98186251ef255bc37489b914762a5c4eb8a6110ca21a414283a717b629fc6978133076216042c48671144a1764069851b0a42033c280925920fd2f6e31288650f1a21a4185856d0bba19d432786530b02162402085c1255201844cc82bf00262f6c76f83dc8dd321944348b9b0f3e28f453189bb1e6e11b465986e917dd3de67bc886510d21c9454e8a3b149e275c53082850f4a156c731913d0282461c9aec61d26d9461e60d884d00e20dc457a4f7990ca1e7c3924e1b8462017470d8e578b3e160270dc6f300ba1ccc398930304621894326865f0cc6386c16e8337125b2194434892d050a1e943cf8a9d1476293c53f8c7729ee38cc426867f0eee2bd40b292429c3727e472b8e1b153a26e451d8a9713ae29fc020827310ca34bc43481410b0216242d98061017a266270dce570d6e15b4432886917360a14901879f154a28f44dd8a8118ee38542c085890b6601844cd80bd00262f6c0a08e1b15a219ec5798eab86e22132572c77715c9395e4328869050a480c496879f153a293c53f8d2f29ee3aaa496c86910ca0a145528a3d14a22a043099186846327f47bc82310e621ccc02e892d1cae44be2c085890112176272bc6f32ade395c54d8aa314ce2a143cf8c109caf1bccab793031cae26e454b89d72696298453f830b27b221941d387a71a5e05041d88595144a20342c0858925da17640698357019e41fa72bce57147a298c4dd8a81171218c42368ea119662fbc79b86e9828220242b386e89caf1ddc3cf8c13181a41ec3ba8d571cae219414089cf1a323ed2496c23100ba44bc589892ca6a307349f7492d8bee17d44968588a25f08c402e912ea4bb234448c82b0a25f17dc70c8f4a9ef308c402e85f7162617d42c085890b82362c496c6d1039a07149a88ab487bb004c18a8a97144a059c49683dd203e255430f84f52a910f769b08865075e0f7432188d5121a3812496c84d04c60f6c4338b7724b908c640e8231125a2c4c2fa85f702024d74897492d93fa1bcc7bc873300ba4c0c11885f7020e04042fa8b1312594d8e26d800e925b27ec261858d066e17749b186d112c24ebc01881cf09a2067c02083bf057e0a6c3c6886710ca0514aa289ef125a55b29d7c96104de070c1a683bf001e4d9626d8040a6c71b444b089fb109a0d5c131834d074e514a9a1ccad25d1395e6088d5684631cc4399805d0de62c4c2fa85f7098604049b19303066e27f44fc934313e64934431814513ea1aac4f38c13181a1d642358281032e096472b8230925b3b6c49653439b3e4d928dec34f06a60a441254f7996264c0c39887331ef24d0c9cc854f0bee040401891bd039a44ba9a1cf7916261ccc02e86f32a7217dc080936326061b444fe85f7020e0404a9c88a113f64d0c1d383bf10ce1e34020854909a24e0e7cf8030a68725842fb81072a72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54ce579853d0c3205ac340552d95e60de472f8ad0aa53099c49555259cc649042ad8141009e164c01c8fcd12660b5c1db551b8c2631dc77992431099545e8a0906c85b70b6c4fa5513862218dc31a8863075e3d5403388d50362097413188c10402258c00b54b58c8a2b44a388af280cf18dc03354718c3a3ffc4265117800a076c23986dc85b70b6c4f944c982d61a1216dc4c9017a1d1c3798f0b05b6269a7d0c79f106e4bec609907b0a220ebc0a2803911aa243c4a181e1083e066440742dba94a0b7464684930bba3034609907b028a14440ed81dd0f3e20dc77388d51f42250c634841f05b6203a7d0c1450a22077401c88d51266250c1db841f1f42203a16dc77105b5107e288858f083e11ca7d0c2d90676387420e8b1c85b7244c48882da9e1702f44f84e4191422f360c18bcc899302f464687db0de651c442284c9151a2a5c4ec89bb03660c2c02e86c5222e13dc5288437247e289c44b8aed1c822d5c5074aed86161e244b4896f119a01c47858aed05d1376e0d9830b0d8a10dc84f8f551bb6201c91e8fa0a47f06cc18586c5086e13dc84f923f0f52530c1d89121296a1e24403896f1cb62332a61c30b11a225a43c48023247a0b5485054b5a2421e244b4896f11a2233482f836907c548fe0d9830b0d8a10dc84f8f551bb6201c7038fa1a47e3e841744ddb9eaa1b6436d886510ce14440a28ee71c3a3a1c82e44c9817a51c43a384c91372275c54581b306161dcc3b8805d222e293c5f189d713720c2c54581b31bb5445e2c4885700c2445a6edca25106e530c3d294b510d20ec46ed807106d20bb2a5ac7a50f4e20dc2ee88632a26376c80094b4aa27417c31b83e314fe0d5c60354c3944a20dc4328c73028a0ebca61950996c64d2aa80c14729f704940c254c38c4a17742c694b50c6a29fc44a94b98aa216d434b54b591b62bd403382d31cb51326a388be3099152666098511181a1dcc3b8907b028a0a047da80391cba24cc1db44c98f3e20dc05e87470de6219431284c90bee01742c094758b1217146c544c9981a41ec140879f106e219460985111b3e32342ee89f128ea26944e489cd1dce3d541d687711222244c743880f05b70b6c00184c90eb21dcc13d547585020514288877328ea26bc46880390ee22314487807121360782a3ac7730502144441b81f9036651d2a3ec8650db235547738415127210faa3cc8a10aa216d432686969c531ea471454759dce1b143b889111226105413d84c9163951c605e92c2a8c316b42c0519f88fa003a801d19f15393f5e1888313130530d6506879f141d08c60418588817b27f405e805d1fae08c461a86d120062a6c5548a130f2a51c40df81c9243a13645ba9460a8e3284ca388957224638faa38ca1328c331a4515500380ba02f461a86d11fae08c480181bf0392487426c8857109e2dd445484d9006204a4a94500380ba02f461a86d11fae08c4801912312ae5062801c85706ae400c13781c51f96516e26c921ca8af280ca03cc6914350fbe1f789c6986b27e461a8fd7046202f4a34885707222bda9e9c9f7134e38344f24c35817a3f5c118940728d2213c42b8af7080222641ca83fb2a8e215c2fb873900ba47049e985810b12362c2d98c34a7a71ce402e8cf1186a17d48a993d30bb6036c10a86d0a80f51a49e8940713c5514e32985f69faf02f402e82311fae514c3689455839a071490e885709b23f2aa29c0bd04622f8c4f189f307a24dea7ebc0bd16c608c47eb40bd817a27f29fec61d0c362312562c64d0b6a16aa2d3c5c5158902f69fe8231017a017437985a70e72278c9dc931913f653e44338865134e27dc4f983b30f023d544f989f70efe4db436881cd038a487400784d9008600c408788c91f6a22d4a20c6ad0db14ff611880bd0b4e1ce49fe54018efe2bca2d3c0bd0e92169c118805d277227dc4f9879510ca18949b686d10bea17dc0df81c909b2003c07f80308b4f4c6405ec9fd00ba500405e86d1039a08c40e2881d243a136427085a6a877022c2c4542da86217da2d3c031001e03fc03f805f0b4e17da9fdc8bb12a64fea565cacb16553c1619e8f0510cd500611880bd0e660174a00542186c20b4419e541386160c544c24f2b83ba3caaa00d3b913c65004a03c867134e07e44e254018f1a25f43af53fb89361274277853e817b02f44fe4ecd82ce2bd205ec9fb1d9a08c4398873300ba1bcc4fc89e3134e27cc4fa879f1826303483d89e7189611ac23383b513d6387416c904f0ac2012c02889e9017a41044c34ecd84621ccc2ee8ecd153e2ac450b93dd15662a9c4e189e105a20d8433a830b05ce413c62d8e410ade36847944ecd93f6278c4e289f51d9a07e44d353f1a8b24bf29f5c79513e54f669bb93d5a4c655129bbc7f51485498e5f7855b13d11fd65188613146d1f46118805d0da21f440e287f507920f2c9319343a79a2c4a931cadb00811fd602e86d10fa207140e687310462498c87d837b26861fc428087f510de17da3fad0fb09a20714084810706921fd29a1c23126ee0d549a184fb0bf54dde084810706922b6c3fac73303de01043e2800f053613543fa8b82a4c746f4084810115b600c400784d5085a206424747d180ba1b44399823112c24f643e8926311164cfc080887106a9498e0e7896124c60f241e1834716360b249bb87c30a2e) (ReplayFast.packedGroup 6 0xe446a893312860edc20f9573101e236c16c8fcc9c53219c91f8e3f26f2271c50487851a3218dc714523f90ce1e34a3e4dc7a4b2371c3c6923f10cd3f2637994b5017a1d1c16d80670c4a15cc24987db1f9228b451087850f0655627e4c05d017a1d1c16d80670c4a15cc7e49513075a278aa89c31110ce1e34a3e8e3f26f23c244e3547d8c4a1b962fb912904621624a5b86e4a62f43ec91fc3a72aed3f2637994b50d4602f43a382db00ce18942b9856d09263f241d388632aee43ec4fd87850f0651f4aa98edd0366274a7e4c2db0c4a219c3c68b449b8f18945a2cb132ac62bf22b9c5bd0bee438c106951f22521f9c4508125028e01740c294bb0b0606c603e800e80cf27cc03380bd05b61d1c6e389f100ba55bc24987db16c606c44d789b50ae620144038db32b0226945a28be313552d16422874d0fb6432c183923d1c4915ce4da886517361eacac286110c2a5604aa38e3f04a626a45a2803083632d8c02e956f108a1d343ed86f30362201c2b99581139a4c5ca898aed86220b947038edd06d213dc712457393de201c402874d0fb636cc2b988450fb6560470586a31b3e272491e81b315da1b122b9c6a3108a1d3491f8fc8836327a4ab784932b0621943d58b9b0fb655b4ac286110c2a5604aa381b104c63b742b995871c17225c70555879b3e0bb44e455858cfe19f482f88d1129e13cc29e55838d4621143a687db247e55bc7e4d5811389348eabb8d231f9156067e588569b8f02f46e389f0aaff01bc0b84dc79b8e269a7afc7852a8d371e6e38067017a1d1c24987db0de63d7c52b8a4b105e1e0c63b8785296a2e6caa3557b9736376443455739dc637627afd4591ebd2bb621b8aecaae30d946ec5525a4b209141a64f5f80ce21943c682db260a3d7a9a9c00f20bb016c17e4f5f8de602f43a3849300ce371c9a995710d4621943d587a910d2549416d89fb10d20e9c3c1878520ba546c4e995751412376430e8f5eaae31a8c43287ab0f5221a4a928a2d14421e0c82e951aa6a7371c03380bd05b61d1c24987db0de60174a5a935314ae292c41787850f062e6c43483b115a223444a79532a6a752d4351831107ae1d343ed9353100a20bc4f7923f13be432c6d99383222e55be26c854d0a014e0e813886b22421ea4a96535387ae229c3ed88652ade1e3401784d90a9a4d4c3fe8fb3850e1d826e3c6a300ce02f416d87470aa255a4ab8830106220c547d995730c9a194c327957f1b8d3ece50d898f1f66060c8684dc79b8e22842a8886510d21e341d393830302528c2084dc7943a01042ad8b7304e6398c40788690282371aab9c9fb105e1544ab488650f1a2f6c4f24dc791aa013c6e3557185b602f43a385512ad2019c24986f32ae61934329864f2ae255fcabd89e8aaeb2c8caba8ad8aaff4ee44178a2d0082228492c957d8f760afc1df91df081d55eea5a86a310ca2e6c434878d074e549450e804111420afc8ef840f14d2417459189ceaae31f6c4f494592adf0f5c351874d10d255c43c2956eaae702f416d87470aa255a403395732af6295c50d882f187a2f6aabdd4590de652d435185512ad221945cd88690f1a2f6c516957b2a4a2872abdc869074e2e6c37985512ad2124c2c6905d1ada2724abcd0fb2aef0d3cabac34d020251e2ab9c9e907ae1bcc35185512ad21d343ed95730f0a55bc89055738de61544ab487db28b255c61eb94b50d461d345cd8869119e55be88b923f13bd233e3c1951680cf02f416d87471e16233c03389f2aad72f8c5124067934e019c1888be313c9019e03389e8aa272f8c50d40bb82da4562033c6f3296a1a8c5b184930fb6019c01180270362097476e8201086e544cab686310c6a18dc85088d111aa158445e8943002e11cc03286d90aee217433c880f009e02eaa89c6a3108a1d3491f91212a2655ac4e9406796c6019aab6cbe3144155ae1d68b991411233e46789f29cf739ec6aa8277050207eaab4c05d2a9955263c18af2919f269c4678f0b017a55243a355658a7a1a12aa4c7db13f61e143c1882f0de652d424995491496556631a863715a22344579894f0c3214f4426811b0d0955263c280678de6124c4f794b50d4618c431a863700ce552446a5553905e18d431b8ad115e6376e30c836f1099233e05e87471e160b6c02e8ddb05ba233c4fd54b583ba1eac8ab5117874e520487d834d19ba0d3c11f81d1156a0bf2467c5512a9a27a43c186f322c21e1441786750c4a1774aac886716ee1e34a5a955320be2f6c467831113c9233e3128bdb119e445c50e4bdb8aa222847cf803103022f6aa3cc23f0061445ea3c89e4919f1e1437986a3092645041f18af3118a0d6c4a091171c6a203c4678049109615daab1c23f1cca530e575800ea29f0dbc8a7884c9bb71bcc351874d0fb6558c4ef8a5728e60c2c6ed923f213e1b143d48a2d09ee10dca3c94c30c8a29a2ab1c6f313d220bc2ee86750f0a55645bb878322c2124ca5a905d139e51e46cf9562a0bb1a8c3c18785036644fc3628af3118a232421b8941222e38d482e88b4aac751e44f28f0913895566351878322c2218c0a286d90a22554e41794b511b5554657e823f07122bac88e800f19ba0f74748835302a20102aa6c4d90a0144b6152912ca27f0dcc89f55499286445aaa3c02915e6254c568853d20be1a0aa9cc5bd0b01)) (q (ReplayFast.packedGroup 6 0x19c39f959304a628ec5278a0d0f0a219443483a7050a52bc1da931729ee29fc87093e2ab270b7439f8a39149a282c4349027074e521498b8a7d1c66546a98bd4592ad1094e86493b905ba1d6c3798b9b04a61e0c8b08869262e292c50195738f0a55ca98bc8690f061e14467951b2b2a2822129d0c927721d6c033945904a600c40878b9b10ca21a43d583a72ad21e0c3c28dd92b25094e12993b91736219443487ab074e4c5cac9902714361e0cacacdd90c3a0d949f155939406233c4ff531785864c5aab4c2c706322284591840aa8b3153cab4531786320e34450840aa1931d3405e80670e7e1f6ca2c8a9d1526290c52b86a30876307c13090c9100a2c347df84f91c49432605e80670e7e51645218a5715262a743518c1f04c21d343ad87db1736219498b87ab150e38cc3c4896912de2344466905f21915166033939b0eb620bc43288690f1a0e9cabc802d260d4c5e02e886928b24c5a8b6c37b22d956169bb9585146d1d6e3ad89f8a6d3455c140886695cf10ec5734c018afa15d40388c00a58b4474acb475b817a019c39f81f50de617743ad8c8d26064b1454593691472564454652c58eb64c0c05e8c8d00ce1cfc0fa86f30bba4b1454e8aa514864f5cac8cc0d182641ec14085111dce119c0a288d5122624345fc819703c14b163ad92c4aac705e49e5553387065332a73d05b03c11d6eab1875b223618942fb85f509b200c407d94d781fe53167bc800ea8fb0b440d6896d101e38d427c89690f114ce635189f29ef30f747bc52999f7e23328b4c1a722d1446e0069298a1b706f499250c79c6a15d27bcc0410f7652ea6a3c8a116951d6e02e956327721d3431280bd00ce1cfc3ed825305861d6c5498a0b1a8e29f499586351dc63de486389d518b6185c86650c7941600bc1299041003e431c30b86e52ae654ca863c1c71862502caca94e10632446a7bcc0bd14162a4c993933918b627526a3ca0b04a61d343ed90db149a351c4ea8c5b227e186c8664d47941644a4ac98f7914451d6e3ad89fa984b1384612842c8eb702f431295631a8e436c02e80670e7e1bcc2fb875b218e016c2c450c78bee44a4161802b005e0174085800f296e05440a395950fce0e742088325218e16223adc5f522520b0c01786e5038e44bc3c6875b0b12410413882f1003e5314ac8821ea793282462d89d2a20b271c8828a0ca1b700bc2fb912921b64f2c9104d47aac61894a3e89fb00ce44a49dc93c9001e17dc082924929ae351a9e4c2c32b2a0d5ca91884ca67344a403382c3005e02f439f81c729ce17dc2fa810509be49246a3855304724ce49e454e7a772539ca65800f1cca56543c6838d1969539e6189596a8fb558c312806729ce094c9dc874d0e7e07d43ed86f3153a290c52b8a150d46307ca3e896d13be13e416881ad0f12203c71a8968a8fb28548949593145a3de6a3e8c691ef2003aa73d56300ce539c312947d0c4a44a416195991142003c73283dd0fd21eec8f2869cab330e74acbc00f2b2b06ec11e8270a9cf1894a739593838e00bc591958929c2351aa73c62522521bcca3e800f047a3994a73878d2b2307646aa9157295d51f62fb951f020a010492494d692db2a745218a5713be1a8c21d8c1f0aea06b42b0855f116a38d44b688bd0afa1e24037947cab1f005424f558d864a060c209558b941a2d745125589914205ec5a5558794022d7450c55638c4a558aac1c4d9190155b69cd8afcaac717dc2fa810709be544a882cd19220955661d38354aa2f545c903554789c20f747489332aa671e346aa551789b21d8a903d2070061544e7488040a8fb0054279849ea8b3153caa6539b87060b0c9cd544f8fce2d129e2c247001d4e6e11f81c704e11a0633e8af30a0a25443405383847e3994575944e98fb31f4007537982122c4c5ac83550cc60914020523f9902337426c9258a22f20bc7848fc9875e545a60cc02915e6254c60c4e298f5211c436c4c1995a214f460c4e0f8a7a19f2033c06713f11a06568853d02ca1a02033c0671e1515ce11e93c485b713849ae4067817a1d1c16d80671b8e15cc427805d10ae56042c48895025e00c41c4941895db50ec045939a8ae727cca2c86f3017a1f6c3a382db00ce371c2b9805d1c522bb470789c1136a445c71f89a910d20e9c7e45117892631dc3c191611736551c129943b0061383e05e87db0e8e019c2b98e291c1d3f266e38f5fa4b255da707c4930de652d44fd89ef0f0a1e0c5cd8c772a8d2bb62498aed1c1e27044da89ab1f92260c2d38d9f10ca26943d487ab1e121e0c1d887851a322bd2707caed0926383c6cf88650f521eac88b8a21139228b468c87831ebd445e43483b115a223444a789fb0f061e14579953306de274c42681b302420bb2707caed0926169c5cd8869074e445cabc87830f0a383c510957313fd383e7078a091f922622576c74d100e20bc4f789c1145a52d491f89df28e62bb291fc9c1145a0c4416e91170b4e2684616816d1b4e0f8c09193829f9330b443286190c2e1ea43d58f5e9c53017405e95390e8d15ce05e874705b6019c6e3857313e5371e26c854d08a214022b9d45900ba02f43a382db00ce18942b98dc7136a18c479789b09b8f017435180bd0e8e0b6c03386250ae6124c37985dd296a3f241eb8dc71c52218c7aa86d913f61e143c18511028a) (ReplayFast.packedGroup 6 0x2d665868b290c2a2d62691c05d10d20e9c691937989b214043f8884ea58b2254a2c8b0110b1215629a805100ce02f442a955123eb282c81391f490ab21549bc90e9941a409cab548558de61cfc42a874d108a1f6c3518b63258a201441d89ef26f22804501843b183e38cc8745379a89e213a962c8650f1a2d14894874d0bee17d426c84df2b0252dc4f4906d8aa621a443287ab0f1a2e6c35188450fb641b477c88df12463fec64189e69ff728dc4e98ef708763fea836ca010082307c15e826118be41b295dcd79001d41b65048a0313fe38cc865906c8a6b14d44fc4ffb901e3fec3624535817a0144033853513e14a6607393eca3eb2f8c511510586b20c1c1f045358c4a14d442ac05d0bee17d442b9129109e162426c87e7156a52dc1c493ca8a6b1bcc39f805d10aa5424379874d108a1cfc3ed86a316c631f429a880510ba27bc8c88a470876307c6d990e99f7e2d6229acb630de61cfc29a4ef794120b444e94c7d946618c451b45358d4618943a688450fb617d429a89e709b2219c36c9157232256044f48281139e297460f8ee7036a237c4918c7c9caf051c02048558c4a21542fb85f50b02162426c85b32b02362a42ac85513e525cea5b804090ab18943a688450fb61a8c4b988551afb201441d8a01140610ec60f8b0d1f7e13e45acc2611c492156351858d0bba2d8c4f3853510ce1b648ab8145050227a428888db0876307c0c8826115a23a1c72185748a6b18942fa84d909be154cac085f701ce44a44f386a312e61d3442287db0f1a218c28a87ab296e2d6431b8855183e098446588bb15a2390c47189710a6921562fb80e71406273416893ed10aa225c50d4c838d46307c1308c7d9c8614d25acca0913a601049f682bd18be288229ac6a30876307c2ba857d0f12158474380250a6a45640d6849f017201ca4b9d54715fa0e24161823f25891d6e08e897880a30144981875b017a559c9818973277a4c0c6704973a7ae21924b6c82f173621a4129c7832ae501464fc80bd13e201449dc8c7d04a61d343ad80670e7e1bcc4328869050a25b44b98b59153a28345308a7f204e402c77187851c2a2bd476085131dee2e1405b859896b31bcc02e912f13f62e6c434878316b255cc502878519660504882497392da01449dc875b04a6019c4f98d6d10d20e9c432878d0e9a01744b989fb173621a43c18b592ae6278a5acca091906274a4b9d2db0b12022ca5384d90dca2c8c6be8ba692db01449dc875b04a6019c4f989fb28b221943c6874d1736017428489c51906278a467c9c7204e2722284c5810b12022c01886e505864aa2028c0510a12094c3ad80670e7e1bcc4678a9d0d460174612896d100a52544b99379001e17e40838f7892e70144467875b0de6019c39f82530a122a74351805d184a25b44029495074e21ac3c68d79001e2c4c87493cd077e229c0848b1321d244545ac93cd09b2154c649496d90ca21a43c683a71af2003c0848b1326f23f041a7866d2686395c0ab91f50749233e028850918fa094c3ad806703ea1bcc417886510d21e341d3805d12da395c4f9882f10ca1e344348d79050a15b43ed85dd0d462e6c3c189730f0a233a72bc73f058e395c2c085d9064a496420480cf0b11233e41788cf1eba23441d8814119662872467ca21060e233a4b9c3a712e6273c084911519663f0426c809523ea00c24b6c82f10ca1e3443483a71af225b272bc4d90bf614043b083490fe24fe24b9cc25001d142612980670e7e55b402e8e57225d014663e82530eb6019ca2c85090e7e0174a3094590de64a6454e8051100a5252028c9df0cea1f6c432886917361e343d583a70b0216b42e0897314d22684516846d19660c341d8859327f6014446a8f37016a426c45a529980ba516433a856d03ea1f6c2ee882f10ca21a43c683a7050a16042d685c112e64a644eb8a61133228943c2830d17d613e476a88cf1a2620345b95299905e2194434828517361e0c4e287850cea15b40fa87db0bba53f446789e48a134e6c2844c7d80ce1cfc4f34973858e228492c840f0d2a52f2467c82f06d64aea284c03100ba50ea129c9f90e9a1d6c05e80670e7e07d43ed86f304a6142446789f127721d3428486a312e6290c52b8a1513be307c130947c92e74ee43a68973173631f450189cd19070b441b0878318b61e144348ef91bb22444090811705d606b4a5f4c7d8d464ee45cd843b183e1e0c43487852b2656544e34973940228c44e587830f0a44fcabd450994762a2c5278a9d13ae20bc3c2913f10ca21a41428783118a25cc3d685130a12320a467c73f119e28e45498a4d105e2194434878d074e35e46198a5f12db4de463e48cf8e9a1cfc0fa87db0de61a8c4678a4314ae277c21d8c1f036a06b44b684f90f1225a44b78e352531233e39f87db0de620bcacb9161173656144f4882f10d22e6c3c186a30876307c13088cf2b26546c4e95597905e1cfc379945922c22e6c432886913ce1e34acb89e8a5772fac1d88ed50072047495d5597874e1e0c41786a30876307c13088cf2b262724163925911424e9c1a6840f0a9209148f25593a27e06b44628e35101e4326170857884a71d343ad80bd00ce1cfc3ed90c92772094c54e8a931486295c50a86a31736307c1308869074e520477c931712462a1c719878884a743249dc875b017a))) (q (q (ReplayFast.packedGroup 6 0x2f6c857874705ee08745ac4bf7824a17da5dbc8890f6e1944596c87f243646d43af84e1069717dca5b834b07992b163bd88c521360ba471a86c30af1230e3cc87dd1e7e2b4242cc77b1801014602889fc8e8b529c2c440bda24622a2028c0bd00a227c221ac80d1cb50fbe2c4932d16ea1364a53405180a227e21bbc55b1b81097e461893c80a32cb47868f0b017a01443a281f50e861bcc02e83ef191a4eac2498bf723e63e8412f8589265a362c9e885f70c4a3e0a12fc85907ae21143b38b8b13362a04528830d0ef62b1403786152136097c21a880717d248f41bb4435a8d23e0ca368b710cee18dc140950d086921664548bb710b13e86a34849315423e8441b8f2f269221925fbc4932a7247cc7d0885706ae21641c0876713362944a178a0e90b33e844a48b8b10b20c3482d8e9d17ee2fa45cf8807086e3e0c814946c9f4351a47d08a5307ae43a2562c949158a1d9c4cd50e9933a2a841868837293221925fbca1b277a2942562c30d00de2fb484d88051d0e3e0c4a0841e90b3262c9de899a87df01745968f0d1e1602f4028874307de275c4cc830d158a29845fb90e916ea21625fbd3d72a72293c5af855b24ae28341688dc10d7e30ea562c0bd00a21d0c7858b2d07de3c344eb8999061a2a6402e8f2f149e01bc84d8ac514fe097c9968a0c84bf0c3441d82d120163dfc5fb8b7117d230ec12f8e7290b329fc51288a91dfa21645808a0c958b255c56243ef80ba02f4028874307de43a626c95092a990fbe37980bd00a21d0c3a281f51e163c34596805d29f62dd41f793d727990fbe9e686a32a72215c1ab8b0121d251f43ca8b8b07de501c4ff8a0526fa4ecc8558e29100e4b82a03c2d1280d51f6a3e89daa9f73c2c02894fb16ea548626c8c52a9f702f402887431e162cb49e68ac580ba0b6c9eb864d0b6a54842fb94fb0d32129c562551b938e2fb44c4540797d2501aa8bd1bb0aae14743ae54bd938e0c344c45461851e068c0f94b2d965a3e14a5e4b2d817a01443a18f0b165a51845a084d900ba1404a84c541284552f602889f69b8320ec6e04e4f8146003a596c051297a393c0288b2d2a114cf62e28580965b1bcc02880bd0e8a07d43a18493297a32347d0933d017a01443a185cb28c21bcc3a281f5092652f46468fa128d2006c7858767144e2cb4634854b1602283aa5ecf0b017a01443a194bd15362aa45159461279a1e5402e93d7160231a450954bd80a252f4a84c8a9109e3c2aa5ec0bd00a21d0ca5e946106ae3c3478585dd00ba4f5c58095392a1228944eb8a4f295e2834183883b05a20b9c0388c6910d22ddc20d55098f2a2bdaa5ed4611e1a3c2c05e80510e86276c02e93cd28fb28a49eb8b011e0a2842596c6f30d461e5402e8b2ca8c3215c785544f944a0c1c4eb4f0590760eb41ac82d11e093c367859123017a01443a1946115523c2c786884f289e22a2a30cf0b22463c2c02893cd1e1602f4028874309261d140fa86f328c23234a348fa110ae0e1c9e888670ece51faa30c0bd00a21d0c785944f80ba215c7e593d78a9655329e6c8a9109d3e86a348a9914522a8441b8fa110c92b1677f8ac4a77b3e84a525379838e00c2962c52d0fc93c2e9628f0aa62f48fc00752b583ca4ad2962d2c513f54bae014895b0c414b86433880f0502066488352c580a2465a948c247034947d654c929115154626095812d05f143a64c4898b272e2672836c54b0d2d403e02580749ddf1ff477787609ff715840394e338b8a4432705ce3525c222ba6bec1d10342545a6a1c2d51169014602889fc9a47000416b8193067a0d0c1d580f299070a1c3fe429185220d3a62fc2bf0f76477a612c23706992d661639459262e351cac48b8703020d1c0184ae789a2140242ad259077e103a2b8c571101d14d6004808e868f0c640e3821e80a301444fc406791b209ea028c0bd0a6a014403383470c4a215454594a515192156312885527a22f8c15a48558c4a211439f81f50fb61bcc42a8be316c601745cc88570b120d5c580806109d22b9c54b89d7144a20dc3b9886910ca0ebc3d2900e95cf529451389d9060e4bb4847880710d221945cd918890ab32343ed89f30c4a2b9c42294a514a21c9460f864d04c22a045cc8e3310aa2762573ca3b294a28f21a3c9f30a6a0d1c9e886f3017a019c64681f515ce2d642ee879f2b2252925acc53513e92b9e033873f0a6a28f41a3805117c6557c83d434780a2019c58985f70bea213c08387e70fe6215c1c48b0106920d1c8c384d1001e303c02048558f122b9c4b78615119914d64fc853500a2019c05e885516b247d402e9257005a00bcaa687e9260d2d6639f8c25147643a402e874d108a1f6c3798b99258a275c53f8d23100e2d645278be310ae28942c48357060e4baa5acc8031c662d62612c05d184a2f8c42b884f0b120d5c3f8812f2a9a56040188389119e35b4403883b25da0c1c4ff4c258d461d34422873f0fb630946be873f184a1bcc02e8b6326f2317c50190271c16286a62fd58110ca1e343a68d3f10ca1eac3c68b9b10d21a8c42287db20da154c0998ad111be248c7fd8c832abe0b1c62f4c258d461bcc02e8d23100a4ef49ff86631ef230949e687bb1a85309626c8c2524554f363ae84e1001e4f341228b0122394ef69628d2313de201437986a30e9a21143ed8db313ce) (ReplayFast.packedGroup 6 0x206408887311112259462b89fb1a8240669d89523243135060288c5713f625949d888892a4640ca62bc051022201743988819111244bc088805d0da2069c3998c911b3a162403082e913892596088805d00a21b443f3875f0eba099c0d084e1285a23fa0a1c9fb00a2044402e8c571e7e43a440c87312032050c1e383c51a8217d42a785490b4d050e33a805d1e7e2064398885b0de617744f389eb0bee05441e6827313e627d44f48c4b24c641fc3d0814312c9486690d920796ba278a80cd0e900a2315c40c81110e6217449039219078e0f142fb85f527964d9480c81cd038a003c07f804109a200c290dc2dd13d627cc426826313ea1dd435589e918563ffc60d92411192231480a82d705b2238495389e6a433017479f93b10de6206439883a71256327ca91884d28662edcac5835704c6327427b8c4b0f461e8455d89e524c6453c3198af4a40f2064398873300ba3cfc9d892192a4627ac64883c5078e3cfc01080410f8617d428b87fd26e20fd488789f513d2156c60d904f240d48666cf8acb1051481ea2389d6a1d301747d04f3f8f6e3cfa565d4cb1596273430989d2a0bb20d4a10503380a2222c4144fa18bee16240a893ca9e7f46d4786c75f215e1b42785c8350c262132088c11113f13bbe1d3887e92f70c2c4bd4ccd9f7e4baa43ac875147125ce55289d9144e294442388e9999a2a9243aca8b149a30cc52f4849941a2814500937d17dd04460288c1502211fce5278a47232228c23f8c03d007e1f0c1e6887e8b4f4d942724583a76251bc993876f1999044608892c28a1328b450a89df06970d6418382d125d908760c0869c84130c9420841118222087402887b70222222c814850900ba169c56e81d30ca208240208e09096a1602104c05111161edc3a388e9058e1ff20e9ceef0bed04460e9884f10920144088850903a6082433386510cca169c3db805d06963de41ce80d7001e25cc2c188fe86971d1c2a987fd057a0102104c0510696074e284805d022201443db88830fe221241ce81d30e8e3c2c332866710ea3de406b954d0082003c104803101021622104c7f31e7e08e41044f0b90921fc4284805d00a21edc89485f72a9a3c2a0e9c05111060444424839d1112142402e873f1e1a19943338f7903a6035c0208dc7001e3cfc018858381fe02042c181310b8a062a79fc23920653c362848dc71092017402887b7225217dc785d4b71ddf4f2c2c44b6981ae003a596d44d15f9142602887b70a121cfc596888b058e1ff42d38b6911d323a433285528b4f00b42d348e98f6e21fc90d83dd11d12da63db888b0ca22da48f8887e965b01443db8f0b0a121cfc596834b0cca199c02082bd0ffa3bbc2a98239005a23fa1a5c7b710fe486c3af91b509b20d2a596c0510f6e3c2c328945916590d2e270834a9e172124284873f02220144441888912563c2c31286670cc23de464f8f3701ae003c0218f3f1e1a532c99388350f0a509c4e68a1b14960c1c59592b91eb93cfe54e8c3314ad3c36ac58829100a2fba06bc4e101ad3c2e3db83dd0eba136427085f7296e53cca624c5790e20142424c84900a1305e33286672a2521263db944d0ebe09145838afc8a13044402887470a1208745f18849111623fc88d87b720523de440c875f24320924a18887f1c120afc00786250ca214b4856805f012a52a4a918bf78cfa4f22424c7b7111640a47cf854729e9087602887b7078608743ae88ff09b20dfcabb450980a230540888509182e1d1c02e80512ade00c44248651111215445fb869c909327eca918c56815320a442480a898af367c40c89fb192250dc414940b0d86212441a82e5138d305e088850900a223fc08083dd1d223c32284c0510a121edc3af8269182d1426028850912e71edc0178c5707ba1d7ca6c84e106963e84020450980a208741ce87b71cca074c017903304721edc43783dd225225cc2fb421da89a0142088c21d00ba0444a1d873f00ba014428485a7805e23fa284c7b700624e6c284912f0cc21b92088c05d043a01443db87471b8e54e42d38aed00560444445902916460b147cf81870a8e323c2074aed95da00c2088c051043a1edc088875f04ce494a495ca4326ee561a10ec21d00a21edc495888b20523de4785873f058e1ff479f802d15ba154a814c3c71f43199c43f4f0b80a224ac02e87472ade3e84785802b22360744a4e800e9e170f0caba84d918ad24ae10e8051182a1edc7859029005a00ac88d892b0e7e4b847c4c00f00fe50c400785f700be18943308095193e398c2cc8f89149d327e9038a68925701443db875f1e1640a4015911b125641748748009066a327a874d0e9001d4176814802b00a21edc785911b005a087460a905d25c33de433394b70bed41760429431001e17dc312866100be02544fd905d240f4e8c8f9ca1d16ba2812874c07f2a1d417673189e8a05301447d08f3f91fe1edc73281c707ba1d7c3ae94d904d23cfa7d0c0510f6e01743a3956f006239941ee875f0eba536413482671e7f1384007905d1e1b010433385f6869721ec1a54f0b80a21edc785802d00560404abc9207206e0f2c3ae824726864bba785c05111fe4e6c02e80510f6e1d1cab7803121f64e0a5edd58714852ede5108b5d14112d6603d800e843b01443db86511112516443f83dd236a1d7c5db83c31646)) (q (ReplayFast.packedGroup 6 0x2fc44d053d793c627bc6cbc9fd1b2e27aa9d6c9fd13ce4ae44f55347905a173c982cf431c7e4df4a8d4f439c7e280a642ccf101b51c7e23685391909093e12788110e3d25b65118a0b13aa2a5453e8efd132d1fce351879512da1fcc9a393ad260a10ec29c8f4318d228129d6c9cf2572272a9a3ca3723222972982ca0106ee28ca7e9ce3f14191c7e38f89f29e3b20ec6274f0d8f2a32d2593d54d2b0125b63ca8a192322287238fc24f0e3e223c85d89f713c627949cb89fc8e3f1c7c4f948258612261a38fcf0d260a093c4b6873700ba209438f930d28311c7e127896d0e6e209438f93f7104a093c4b687370e6a1c7c7e98f1d27aa27f49de93ad164d3c76648934713c63c74a0f5347a68e271a9eac89f0b9a3e52593c9c7164e278278ec3610fa63c727e9d3dd1c7e4ef49fa8a09299618c47e94b278f2a2c9a9ded53d15594ece14a81f2a7572aac3ca8ab2a70700f4a6f536da8d21e3c553530d8b7e16028c4c1c50da120964128f0d9022093a412c9fb104a1c7c86f48278a2e13ec2aa4825849e25b438f8815049e1cdc39a802100ba209c412936d25021b440e2921d09be136478680310076003c8c4807f01fe443c056805e9e1b1f5c78652e1887629126a0c26b04da0bf264dc4d90be925b64fd91ad0e3f27cc127881113fa1c7c4fd496b93c627ac4f293e913dd1c7e127872f13e2093c40a89e3049e1c7c6a089eb13de18c44b6471f849e326c127873b0e3e4b8440a881127721cf49d5930d12d628144d48a0326fa28044ff89c708761e1418185751d42186c88b496b8e7a505c4b58c91270525ae4d88a1d12d6273a986c24f0e7a1c7c970873b102a20449dc93ab0de6279c4f586a3113627a45d6878d261a421e4d39087130d4c3619185cd261a0e840bf869aa757093c39d881528b21bcc9b88c9113d64e0e351924113d14dd644d873b0e7a008419481830b9a038c34f910f02aa55829b8c31d16464c344f3534383061734071910f02aa1032986c6a313d20bdc0d38b28a5df067c00747f594321fd45ae4f0ba5de0d6c1d68b891e16291a977ca1b25722872970c24f0e764b8498292ef140a280c50092b914114bbe39d89e70e7a27bc77187850de61e0c9774f919f2226c2977d00b134e1a8ca5a92ef08d62bd2982c815049d4bbe36c87a915e94b8664d824ea57318c461952a79496291c52c903318214a762df805d0b01359621d93749a8317dc2df8d651a821612931d20313c1486e51e879f148940ce528879f14b11c7e38f824e9f432a5c94e8a9c9e773cec5434c8f9f4221fa62bc76f14f921262a78b228fab1f54814424f93f221240289033109201440888c8f24362ce402e884f0bee17d462b926310e2215c09483971f961b44167922709a207140f7824f053653525b5c58916d6215a931c5f7167201749e788570da209bc1cd4c578222323c90d8c5726194986540816d1335486e0888c8f25a548667c089f6a42727543b389daa1d30b944e250e790ae17dc83fc26f025200c2647c051191e2124819c86d109d406698295809f131a8c9204d3f9a7e0102647c0510eba137c26c84e10bee52dca3b4849909227ea3eac03d00761f52424c1111092437a4afca0d142228045028baf141d21260288c8f0f9e257c4248add00ba010456586d104ce070c5758f889e4f1d7426c84e115db51dc2fb4acba42617d24afc95f02224c624afc9fb15da212480c87391e4e01443e787cd00ba04444368879281e010436890af25162bac4af81c51f11257e6ce8acb12bd2bb6028884900ba3c9c3e790190da242bc3b184d92066073457650339d7251d42fb495f9052257c426501990923c9c02e80510f9a1f3c088874918ae123c4b380410da206fc7c4d0e7001d3c9e4fd811121be323e02888491a7e01742fa85f722521364786803b28ed315e40c805097ef0d641734649a14619221d0c75f04d20e824b2c14b02aa038a424c84913f523fe18c8f26909304448d647eb858210223e8d15713e1061e26c94b682871f141e2887e822327e40888051028630540c386650cce544c3e8418780a204440a18b2d0fa1050e0288c1500a2050c32881110e62198433386650c4a1ccc02e88ff0fd64984424883518ae2594647804113d64f6415f884d06ae103c2058e090636154c016818692cb2fdc9bb93d527451fae4fd87eb2762194433086670cca25948978c8f0b1216042ec80d3019e021c208840d058a0e8a5fbcbf7008214b470447eb8ca219843db87eb0ebd23fe02881430ca2044439886610c4a222c4fd88ff18af24ac64f926312e7293ca7b958a91ff0444028805d0e661cc40a1888b0fce23fc9d889658ca219848978d9f1052324442592ed138923fe32886610cce19943af875d297613843f58041047223fc7c4897c8fd744bc4be414380a2305408887310e66017402886f3028620644b2887f0f1a1fa43f587b70da2315c4fd887f0f861edc3e2878d10321f6c4b98d578bee395c34e4973834e4ec44b98d5720320bbc2088e570bed4066207840b0636335c2fb4d57992236746ab895f109a0b9430989cc92bf0d5c4af497393d6279c80c93b112e6355c4148c4b0c26293a62bd03318ae1b424afc041081e257c20550338bee162434e8d41828e4f2a62bc9e713d6069c8978c911b3a162403082e913b2312c4eb496580a2) (ReplayFast.packedGroup 6 0x42ec2ad8de51d2e37045444ea59d4a278a812c3290b9e4092752cbe313d227bc74b89fa86ef278ca6f8ea513d2189416e88111c7e0ddc674948b198e29aaa45ccc7271f30cc5224ce98b9e006c3a08d8f0ce2055c0a68ce886ef0b747c9938f0f2a0dda752c9e329be3a943128811111e28b48138ab29e174f44a454e819d022a1a752c2dd108a3c2c75289e89e17204478554f98e7a1fe2a7ac565101d53ce16081c92355538e2298030a9bf0e8c4fc54d580e218542bb54b59b661df45798e43296701c42bb4d2f8f4e34ba877c78121dd526600d9498a76f216c9db4d77820a35daa54c675013d48be1c7922ea3231be48c852758aba49d202bc2d500ad4db63ed936ca1431bec8504ac58efa2b1220dc5150835474641c91d09f9320bc7e4549d90264cea877c83521dd2f564508bd4a9331714a714d7795ba53ca064cd77019151be6bb946ea223190c888547d83963b920fcc85b03f14dd69ba85b6933f0efc4cf497f829e25fa8efc69123bd473e44e91cea2c31bdc8b050718e0e41c213fc2dd04fd077e35781de98bf1a4462f4b19877e2c62a3ac6fb296911860178460a5ef1aac97b544d90722d4293ac83324e9309e2ff8c2680af158402b52bb8f9e4aea1a3c2c1068d4db636a936ca0270b44809535b906a4d6a0a1c88b02851676292859ca42b00fc90a53b990b64ee285cc4292171511e57988c515a2077c45751ab864a46aa9f2c8c51ce622bc31993e4a86f13dc2204e5f8756397aa19c633285f059433f41df8f32077c36d54278f32416436d541f8f2e2b42949c3af0f5621aa8dfc63129492f7602394be87470e8c81a881525251fce5ee87f3149a4cac4ea855b189e282c4018dc08fe746fc3f94f0d93c63c344f952b38d9210bc85d941f284e50847368e930f2a0eb49598a7ea84f280c502898916be271aa10d0bb19694a4e8d08811074642ec949942086ef31a41bb8a1ca843278c41d9309276d507e9c78a10a81f515436543d187a21b24365845321cd0f462e785f523760f4283cc46320f1502e0179580a77f07343654bdd94c22f743f98a5ea71f28a41d6938e9f27268c4f08f93145d4e164008d3b0aa54a4e44783a3902a0e8a881d1030e0e1bfc4de5103947e1c044d650879772072c1148225057607ca2e9d38515050e8e1d1824f210e440c18e85d3113e20b42e493a08ba727ec4f585d3282e4682604c5671811174e84391031022174a881d0870746440c4fd92931022502c4f1824f113e27f4a598327105a172464d951f0d9615540e493bf0d394a4e12792932817502c4f552938b6e4d1c1ee86c90b9215447e3937d2525502e4f9881113d2357c648855b166627d2881c9fb22062044a058a09140a503c50b540b93d6440c408940b282f27bca07d4f91821502e5448a591d2e27828f6c5cf23d9440e84383a3049e2044a03910313e5501e364934728324df644e9095058e12ac400510399222044a03937d142e440c5075407849e0e8c84388111c7e227416385f517a64fde64586c8a68f4d1c78b53d98b9a4f629fac46f13d54fa62e683231059421e8438811272f278c4f289f313fa4e5c4fb5087a10e4fa41d14f178d921b2c98d8f16a7d3093c68193a0a7b30cac41653a18d924c6c2fa4f9386b20b447c95087a10e27ea9b8c6c90d964c6c0e681c524394d1e36486cb263607240df921ca60b4c6c36451b98d961b2498d9097aa0642bc3b150879022357c7a18a09142e28143188d6c9e8727a44f786131e853c2ea6591b898b3421c84b8c590c263c2a62cca2113a631645445097932a1d2c4c550879496286c52c89cd1dfa263a6f7c1310296062a1d1c3a313f5340e2e48f888b6f227c2e68dee874727c41d1919687a30e7c25b842b0a3e12421d1c81513c627cc4f883a307a2340c4f586a3106a27a42ad85b7064641fe648880e8b6f20d42db8f899136154434b4d0387460f444f489eb0b9220d42e685b79f123244190908713cd0f461e889e286130c2484b43d187a220d42db4bd5858e089c114819f246a340c20945b793e627c412783a3113620b42e685c9003e365c2db8bd5258627a44f58f891922326c9b84d97858e089c114819f03e60a5c14a87ff0d2a104262cc3ad1b2d0f461d1824f113620b42e683d118b217da7a1cb5d13c90f4644d882d0b9a20444e289fd130e27941e88d96874720441d14de595660ddc53443a393f60e8c8d64d97860a3c221d1c3a313dd25ce4b98a9c874720541d14c59811e0be417d93a120fd0e8e6cb85d307460c9c19489ef102a3d0c4fd861326090e8e4f788150ba60e8c5068a9d149e2a2caa289d714c20b446af855b1fdd0e8e127889d105a174c2fb85f507464e8c62c85cf19ae4f644fd4c599bca27ea1d1c89d105a31649a385cf058e335c5e98413082204a40a883a3170e09bc1104c59a75a31644e653d99abe184c52c8f43058e1044953c3a7171137963098f43254e0b1c26c84df1bc9316652b8a031abe31622e9c89d049e0c7440a882d0bee17d42e993d91646136427d93e88ba7174c04782f9164613642a693e989a21fdc400828d0fb1023e02d8127011d4f6617c80cf279605442064f61901a2c5c17c4d979b2e278a785cf0b156628bc4d189e105a23d82785d3b91e1620a49ec4f0b93be2d744e447f59e161fd2740cab3145a520474053d994d2)))) (q (q (q (ReplayFast.packedGroup 6 0x17f48309422a453207c1bb922903a254a41379449069948a640f8377038e2bf48308671284634ac26c90faa08f1384629488190222202723c1c52521220640f83770032411c440872f17724efc7239125a1f600c408091bca18727d48df89f29c8f1b2427e8e46a08f207c1bb801911021cbc9e28e910d960714823957921f6492c1e98d2b2821411e26c8e47889a48aa440c019103e0ddc5cc88809c630c8c674d0fb21fa0be40e68085006122064f789fd0c624fc23c5c6d100ba1b2a00cc01913d512b637f9046803327cc674881f06ee00643c584ad10222a22256c78d0f2a391c3cf8a8315020f743658e910eba1d7c0208267020e48a4983892d1a56055c256478b903e0ddc67480190f1627a44408a2d10221adc5178e312319220640889e9110227f481f89c49103207c1bb8ce9003227ec3c5c78d111e22048618aad0f1651a2861c8810f1a4db43c5c78b0eba1d7c98d823f048e2c0a00cc9e919d2207c1bb80191442430c5168c11102228ba861ca21110228bc318878b186628623c5c73507a31b2412fc45324ad00664f78811138a097c00c89e919d20f4495947018cf6215c1ab912487a30f44370c701134d0f4642283d08a6f431486143d18d6e269c4fe82ab0c6246fc8558865252614dc3f288070a6600e44b78e070f1500664e289e92572006212fc9fd182227ea00cc81113d233a41e8898703ea1adc5f8861116be156ca6a816d060a01bc060801904be22f445f800508de1ab446b8af30dc20d9c82c81e087a327f460889fb111e0f444f352b990224ae2a07c539281d4ae695c89fca81f43143f2540788de510212fc01904be11029e2c72f0d914ed60808354a567223c4fb4f4da06e2b749c74ce993e233a44f2416982d219fa674c9eb13e633a44f744c989922bca674c9e919d24ed44fe86310f2a432c7a64ce9a56627da1e8c74119d20f429dad3b51103220442753b5a5664b7a9c7c041268f0f2c9a352bb96364d1c0209037a576042481b53718076199c9999410a68f00ec3338107162617e4007933389c24cca95dc7cf048a4aec27087649e9b156c2c984710a6e4a4c8558f4ca567223c4e289fb13d220444fe92b313dd4c26432878d1af14ace81f89e4a45313849e24f618b921cd4416468b8746193c18e889f0ca21cbc914882d26e21a2c3438f61057e104414c87fe9ec31f647b05251a4a242ec96f5251a1760e8c329864f063a227c928804126123e82928c9e90746193c85d831d113e194c9598a6914be01049289309857e1eec62f8413164651643fc52b38746193c91486251866279a7c9cf9313c548a639d90ed913617242a8882d21da44227e2c73716993e4e81a83a30ca23e4c41a883b15653e4e1d186510c4a4c249da4f4383962ee41444821a8aa503c02e86d0851308a4112828903e50dde1bb89f88feb0bdc0e691d486ef0ddc41089f30fea42ec4fd89eb10223d0ca0b89fc9ec31cbc7b04f4393d220447a1873b275a27ba7a1cf430746204433885290a363d8644e87f69e8727a444e881121760c741d18159029a10341ab89fb13de3a9630993e28feb0e8c31289c70fea276c4088f1d13c11fd64088e3f0e7a1fd26e6c505245120864f1837707463a944088f431b9a18947b08821281e4f4497e89fc9ec30ddc1d18ea510223d0c6e68d6113e227dc80c8f849e8718944674c31901e30c47b04ea5911e3732467c8cf13c137367a189fa9a7b548c5ae437793f2082ea6f820b1a7a278c328864f0ca618941bb89f30d461aac4f491a11b9a3a947c987d30e6e27d498294229f271a8c4018c4f151d3a9616e8ea50e5e4d1c4fa4ea594be30cc51c4dcd913e17246e687d31d030c9c3a0882c9bcb060c2e6910e86ef200c328862506ee2a7ca57886886ef189432888030c9e0b7435186ab1bca3a041bb87d31d4a1cdc364931b2846313c550437786ee4e3c5354e819d023a94397934728fe21a2752d48510d13a0654a8aa70e5e4d1a6f2c6250ca2193c3298875198e27f243ac875008134f66fc94df0416194432786530c4a34f45028041142e280c81a8de5186628026f2d3b910ea313c5084d3d841640d469e432d865a20b26e8c5c91f8934f669e89fa9b9b2f5439d8cfe9a7b20d44f482d1248227aa67fc5c90aa2425400e910897ab16dc0c183290b9a409439e8021221d2f0e1938bd5212921d644d873b0aa22f0a3f9c2bd29f10dde50d902714b1082ea6f837713e6200c31282dd0d461aac40887f32176082c50b8a0b141e21943ca8a110e5e501a105c875041629a243ac80310221fcc351887513d2189467f8a89282e2a1a67fce9715664eac432487585ba21d439d8cfe90eb189416e88750e5e33fe71f87f5913a0c9c1638d3d0ce2056467f47f393c6204433686ab0d460b743fa8d611c7e1fcc52f8a630e6e3166365896da15e1d7a3f9c81105ba1fd471f88031ba21aac3518c5912da33a43f98737237253a455347f3952a1fcc547496d85ba38fc7c9896d0e6e4aca62cc8031ba218949848c591506313c5444c59900637946e647f590221aac3518803111e0b746e88e3f0e7a316467487f5268e2a9474b8a808feb2a4c54a87f514f9316616e8c591d0137465018a1b148e292c6e88a589bcb200c16e861310510dde4f994df0c4a0ddc75288111bca28145358f1d14c937964f189e91022) (ReplayFast.packedGroup 6 0x2f5c4fd91d3160601043dc8d8097af006439785b7003e21cc78b87d90c9e2b9e29185f481570e8c00c826d11022f0c0108bd71b2e474c58980ab19aa01041f4c54911360fa402e869d03022b9c0184d97a6ea194c6f24bd78032226c2db91d3162602ac66a907500812f0e44d873d17864f6400f48818032226c39785b7003e21cc3fb854f24b245f46f5487391360c9c6cb90948b9b0d3c1a68101021254a4a47426d84da0e8c00c8b63110217343dd92c28fe72f5c4f845cd8b9a189413683a300322d8c7f9930310e517367c1826d007e123c1d1801916c6220458985cd27761fcc9614f8384da0e8c00c85cd0a9e226c2fb8101178300c415c87f88fe735e44b3800e8b9b226c2e6426d8746006444d91d3178209b43f485cc84db00641d187f323a62f04136854924520102136c89b1f060f4c1364f83913609b40a58fe284db09b43fe4d65a4520f4a5c8cd6513e117365c885cd0d2d353652b8a931486277c4e0830913412f063f983a30032226c5e0892d07a52f065e0826d84da0b225e0c7f9160634ec0204b03807a44f43ec47f38746006444d873d27b2007c3f9864f0ca6010415e8b03064220b41138687052e1ffa581c3a30032226c39e93d90fe6193c3298041003e35345b1889b17811fce00c83a311361cf49ec801f16060af43f98321044e08a40f281c708bd1fce1d18b030076006444d8d4d07462c0c00c8b63057a006444d873d27b2007c3f94bc1857a1cf43f9c7f3007600fc1498af106aa0d341118101267d2c0e00c83a311361cf49ec8b03008215245c84b03a45200620bacb130156056c0ba8fc2910300641d1889b0e5e2c0c3278653110249b40208f8323164ccc080808f08c200c42a78bc117c14cce1a7835521f60a1c5f04f838ca61cbc44d832d0d0e3e0c81c828b0ffd49b644080191606194c32783a30e5e226c9f480411f06462e81c8c949f072d8c7c181010d964cfc8be4f83a60a17ea440c3a300322c0c329864f113601044408d4da0721fca440c3a300322c0c44d872f27b2007c329864f00820af45f088810202226c3f9829306a909b6132826d06992e4634e95010bed2c0e58183a286472c4c120823706452c0e39793a091030af439780310fe6072457882228747006440f8b0304163e4c4e292510032207c1058f93138a0c7444f83a30ca6193c31290bb262e007c8c5888113d22e449e889fb24da4fcc2ad8f8326892e466a68b91236a102c146c28d1e4b0a1c3af4b9187aa1f5c5c8840a9a9b2c8c1c6945a96070064581889f16ae3c943128d4d2a964fca98bc5b70652060c2e6910f0e6e00826f2c3291bc935365818f252a420064329864f1a9a3d7a983c89f06524d0a581cb032573006481a92de9607006481a931900323c94329952118a64c6c2f98b02a54f007c1144f2580324ae47928b1322524a9c1e083bf260e0102953cb1322524c5a791cf2313393c9600c9035125a3c946df8b132a3e2bf4a06804121ea09bc9b04f25803240d44969319254e548458995772af244a400785f902024cfc792530789be511295cd03526312c0e58192a7a36a0f4a925d05f07c52c0e2fc95791f822c0a914c10728a544f689e8107162617e4007513d807600f4999511d857e1fe278dcf1b147d440e03782eaa06740cc52750c383e6089a148c29106a5418640087f7051a0b22203c84d080e23a27a1c2bd044d3cee014893d088135f625f84bd09fe155a6b1c61313f534ae48081b691031cdc1908f42883f440c54c89b90e3228ea049c12f0125006640a801913d50bc620f8b7c80332044178801911022f8c6958fa11a5600644408be305e235f44fd8d632a0a3042695c9f313d227bc440801917c6207c1bb89fb113a4eb439d89fd105e30443c687f9058a4c1c01692a71ebd220600c90bb25be0bc600c881f06ee22046a8837b038a073479d872f113a2c6417891bd224a0424364844d001d0bc60e681c507ba4f14178800f1a56010279dc8110032220418e881f06ee0dec17c8d51039a42ec79d9395003242ec40f8377110235440e6831d06f60be479d89fb00c2174c823c61318353cee1bd95212aee2ad41e083bf0082137c2fd488190220064440881f06ee3cec4f790c313f93cee39783dd278a3a443658f3b1e2e258465e844924b24474020800f078248fa79dc89d0e5e0b1c9be8e111001220600c90bb263220444fe801911024edc1d3881f06ee54847af4881910220bc4fe4881803242ec4fd4019803227aa178c44d249655e200cc8810032223c17892c29afb3cec53e472b944e4984395445f96260c8e8c3800e80330bc44408dbf103e0ddc5cc801885e3207c1bb801906460bc41238e910ebe1ee4020810706a6560c87d42f180320c8c440881f06ee3a4422f9047021244f46be906124520bc458a5229a1fa136488a445f903e0ddc00c83231d220c849cd9047227a34ac9a790fd09b2117a695c10920c248a417a8d2b15f948a6084805f1ae22c4a830c07b0142017a823c81f06ee0c8c748800f09c20c8c35a913c8647204419142f1821243ec17884d900be35c42fe4d7daa520744137911c8647220440f837706464d8440f83770032220419181bd038235f2191c81f06ee0064914906105ee0bf4191808f06a60d3c11f824507a6411c01e800f0fae01fc9835061a1f61364823800f0212)) (q (ReplayFast.packedGroup 6 0x372a1fad037160d0ade40c82b707ea22345ea85f50bee205c4088ceb0222050c5e98c8f0f8650e472b8d5703a6153c3f780fb078e00c4207838d1ab1323e44685f5191e21fc5818c8a9cab17047ca4bd3828622341e18e5489171bf43818a3e87eb20444fc8bd5056e17d45ad881710223c84127848b2a3a222478b854f0a92322ca1d8c8f00621e349df8c8d07ea257c3b78bd3152d257e5458a3914be1c0c5d6448b9e422f5415b85f50bee122c4448f170a92322c64787c51cae1a6c2e08f4a89170adc5ad8f210cea205c2b685dd1e4617047af895f27862a844ec926f0f02122c3bf952a9ebf257c9e1848b23f21dd43bb8c3f060e54aa791c58529ca1602790cbd5056e33ac2fb81070bea222478b854f0a9213949b283c9263d3c5e44485f726ce1a742e09500856f0adc740c81113f1365e16181c70451359660789f297ff14b45ff450993f6418c284883113e92f4e5318a3d23222a32284c84d17d647349e343f5953a29a45218aa5181e312a15bc819102e20446b28111056e2f542fb85f51b2e142444593011d025394645943517a616141f882c707ea176401080da9d032f542fb8811225e35640a881d29ab3222c60a85f710fe1f0c72b81d30b12160407d8d8b01a633fa284c8171022359408882b717aa17d42848f512872322c28b8d59277e2d343484d599022365c2848bd50bea3d446b28c15102e04442fb80e7276232444fd89f31ab2272c4e389cf13b21c0ca4987531895356655c8f2113c514264088d65182a44bc40b81111b2e1b242c480610a123244a37884b1ab1365e40b88111aca04445ea85f51b2e3d44a028bd72661365e40b88111aca04443648d4b1ac9303e37b870314710fa6018885704de1b2a15bc81917aa17d401f8c8b0076074c5ea85f5007e322c408912f07d20f140a185f7102e2c4c1918d970b1216043648d8b0e92034c06782bb056e461c007920f181d365e5ea83e916722cfe0a18dbe87d320646b288171022044460a8bd50bea00fc645803b0bee44bc0e987c5007e0f240808323069a0e941f48b3e9acb2064675c81119d535466a9804097ab2f5440b88110222354436484570cce199402086510cca154c3e2886f0fed356655c89f105ce47326a9c7c5111644726a8cbd51a9730549614241808209049b14d0393ae0d8454e4cff881a54bc2084ceb902e547266ac00f17af070c3654bd59022205c330951c97871c5451c470b8e162a42102c2c1081208141384b979b3e0b9a5a7cb4f13e10ade1be82b708112e4688c858096d30b0c3fd4b4f8e1e1c444d64b3f8572154c3fd4b1988fe12da573c16d131126867e38d7c9123224481b9408912300f49b848779452472451648739ea21d823f9d28d12e91d963648dbe8e6b1f2c3b2469185921fea345c9eb271a164a2e6ca3f0f2228f22dbc6ed0ff50fa60168d4a874708ec1a9432d80820afc3e087f88657293452f8a9526563ba2105c813012505d62298b00812720440494109a43628ea055c89b0e7a4f62049c8150032207c055809304163e4c4e2889f063a3d849284093803202ac0498109204a1cec67f864f239d042600c8093113e02ac2e48e81021235441bd831d16324a2c7b0841305f254a40c1808f06a5042600c8093113e02ac2e4810907820efc020864f0a8a1a5a084c0931aa604240ba8dbe84db3c8c4d04175812600641d181750c9e010410bc245172e48fca614175803202ac04985c9113e41b47af41098032024c44f80ab0b923a0439a85b7003a042432786532212152c3479259081e0d3414380408213172444f87351d0241b492c86c9069a112489c4093803202ac2e480930e760424876864f1f11042600c80ab0b92024c39d889b105a1544681864f2212042439d82171001042619680d51ba1024e00c809302124b7c4488b4e8213024c0ba810901561cd41954109821200620bac175012609b42e6838721f627ec6ac84d9222a560c5b4426d812602ac39a826d06571b2c36481c5039a114c892426daa4255e20bac093003202ac2e48741064220b47e2889102ea04246df41758126006405585c91f8a1d04190882d112236fc00c957909b2547ca1140938126006481a89fb21be04268da8d6481274ae40498019206a02ac39a832a812709b4055873502ea00ec05683e90212017c049829087d300ec01f8cdb001e07940df887682eb02ac00c826d0e6a05d4020864f16262efc59f8ad482eb40d4329810702e90e8e329913c84db0064055826d0e6a40d4195c32b22fa1b2a195c6cb12c24ed499f426d8e6a00642e4801b27b20cac136803b221e1a4458980af272509b616681f3037e33ac85b82288157006440f83a30156082c7c989c50d164942055c019074609b40558d5106f60c7417c83e90fe6007c04783532a521cf443947f38b6e4c1c39e802087d3226c18e83e907824c5c04785fb26364f121f4c37b15b210340c1808e815709b41d1801916c6226c05583c1077e2b9c5e189fb0082474c4f487f30f720fa45814ae78032226c39780410c9e2b9c581c5490c9e1ffc440c3f50d3902ae1d1801916c609b4055803b17aa22045e18d4d13d22c0c3dd87f38fe62e444f34b03874609b4055801911360afc9d3854f24b2215434783230699220615f801911361cbc4408be1052649641a640ab874600645b1826d0156) (ReplayFast.packedGroup 6 0x4d1c1188817102220644d047d188a248441278455156e47d4732878d0fa207644fd8afd15be12c42c24afd9b06353c8e14adf8376088c11282c1066126861278455156e10bc2e289a100364c3c8fa8adf00c245aa56fc9f11b3a324435189c50d8a0b9c598836128e51b9603e8081088e53bc082410b80fa02041188451088e041442785f710da042a366cc870b4f52444f8410b846217dc040807d08a24f3c0188adf021508c603e81050102199c332931d088e53aa040c081020a204456e91290bea17dc26c85a7287608c401886cd21e6003c40b81c1047a1b440d281d90dca1e344f889f925f627ca366c03b206e042a2d3c5a70103020458343f58e721b32040c1050f9e0fd42c494a709b213843338665010253aa509d4fd13890206040938a92cf324455c89c513c63e944fd43f587ea04121a5c9f913c627141a589e4820b01f4082845512ce1144ac08dbe820b04144488a13102e093c3644a139b7e259c5b592d292cf01f44b3845525a5259e44885a7830e01f222fc1c90441110e1928d48830f4cf422141059122061c082807d08aa259c58985f50bee041c22f802f07062bf450985a688bf462422f4afd879230920c3c1871b7d2b561919044830f2e64082c07d030e11544488104942700fc03e845515aa1b240e1823b2669259e7a4807c820b17dc58981010209061e4488dbf00fa2c4c0c3925691234c64437884e8c971e3c4f94241a1f6090227ac4f509de19f220fcaa50d4a2a4a15bc47f0859061e0168451020b160485f8588816b0f143e7887e80fb20444fc807d056e17dc56e91290bea136405a87b7030e51da05ac64b056e01f405a91290bee205c20f824f11222b2c0828cd491230adc56e931d00fa17d42fb82b715ba136489494768c970adc05a8add00fa17d426c8555225217dc325803b159604146ab800f047a5452325c07d083e224205ac07d056e205c40880b50f6e04440c3864b07ba1b2469690b315d9192e05a864b00fa2246a4181d28c970adc03e8b2c883f3d3415b40b59032205c05a88110c96107ca3e8ab68c9702d440888171b9610bc89744f1820a17f205ac8190169110e7a585f687772e7436440b592ce0f5c44880b5102e01f412784f110b6284c57e878d008204cc297848b1722110c51f8a37139628047b289090bee039c9ad901304fa0eea221c48b02661e34127856d0bba2f4c2458bd508862994a6d934123223dac54786771a01110e77185390f023d943bc877f12ba2bcc47b84430a723404365846d08d6069c4e7864b16561a0c186816e8887297c236940708852f5652e8a831dee274c9e4919110961dfc3c08a7d0d963b540d3812105d52f4e3c68a09140a284423691910a7212647098a0a97232a1c5218a69155611b48c885391a022a4a57eca1300fa13c415b8af98082061e3ae9129030e17da509cadd056d259e40c807d112202d415b874d0bba259c51f8a43143228dc4e58a011eca1e041ac8bf51dc60b4441a88eb11b217dc69180e7297d259e40b807d11220adc4b389f314261e341278af9225217d42fb84d901f60414018800f17ae27c48c891a695f3224405a89fa942713c415b8af912cf224405a8811115613c403e887f24120f3205ac81700fa093c15b884f0bee44a42fa80b509b221b643694b6912301f415b8afd12ce0f0c1be8cdd1121259e15b807d15fa2b7c278881111560adc4b387cd271d259e15b807d10fe0f2c69f482991a23d92278c2b70f9e00ec01f807d1e4d02d60e9948308ae439c365407d80fa205c40880b5160e13c455487458222354a278c811016a29043288a850a72205c54d86ff056e2c1c81b8a130cc2299c236807d16722abc2b6849909e210bc89789dc89e320d416884f10a72316c30c86170dfe11b4221c4990f0223243bc893b088513c635694f4816b01f440888170cce19943a281111aa101f640882b70cca19445e987b7102e01f458386610cce02d2247cf5108b61d8427f8bd4816b044454d84f11482299c236848f016a259a278ca410e0e1be44df8a91057a38443fd40b5885e290408884990a5a3c943fd407d8cca199c020852f13ce1c0c4088661056e199c40b8bd300fa10bc05a852f09e21edc0888f79001e020c4f5862508da32cc24c80950a5a017c3fd85f31f6514be40b89f289e3035c15b40b580fa10bc15b86650ca22f4c40b88110222305433086670c4a15b41fa80d7172202d4020874d0bba09cc2788a19146628dc4e58a01060e0d6416888351cbe31dc5ed8bf505ce185c1308ec9119a22e448b88f104ae03cc80944f18f6e17744f2870304e613c470a8829140a273c7718bf5060e09847308af315a214bc235849890531c0c2368bef0932201429688290ff649f4425867b053a367c1f344f194ba28244e993c928522fd418384f11b42098476a40b5950e290c5168a69008228544ef870308da32cc139830706b20b441738e5f008a126424d852f016a32225c8c5dd144a28ec5308a7f13ae2a745068d03106a31dc7bc800f17ea3cdc70a804304c223144758d23115d259e4b38f791722003a5eac2870ff52e465c8858897a720444fc874580fa1984328881717a627ca03ec8110cc2194403e85d90b0101f615b88170cc2199424789670cce0fd43a284d9263a01f25e9c42f17a6279a03ec58900fa021c7334bd38e06))) (q (q (ReplayFast.packedGroup 6 0xb3e1e4803f16262b541c5838906464cc491386d1001e067c5fe81bf059d074e1a58817156e074a340c6330ab62b444f894b51389074e81b82730102017c2ee8b1315aa2c041c3838b071217dc274922701ce003c0c781d30d0227bc31989f513ee09cc62685911f9a015c9094681952e29fc54589d70c6618bc3b98f1115e9074e2c681d28167220c64a80b28cc346ec96343d18e720f42059c7c5110621fa040cb070cc227ac1a58081206e02cc59c862513de0f5c13989fb13c620d4332c61318ee306c7748e630cfa19fc28286648167017c0598081206e14264f289e31a7a27ea120c471048102ce1a5881713ca02cc33089eb00be18943308273010240dc1bb89e30f9e27bc4f98471203209067318c91157227141ac8be905ce39847648c888167017c31286610d15020602f8081102e024a040c0810cc2017c40b80b306ee14243a28eae8167205c04087450cc202cc531808114ca2ce495840b3902e02043a2881700be02041eb82730c4a090434080b315062a849428aab153220c4355874b156e1c144de855b209e306c62a806106ae0b7c97c8ac28e97156c63b8c1b166e398c332867e81670f5c6e78a81152e23a460d8e631dd219fc0598471026a36a2340cb39010114264438b568483017c5288a53167233ea040c8110cc227ac40b866100be0204312884713d24ec442189731cc609045408a27141e1d2c552424188de11c42ad82730d56203c027824113f6184c832867f18aa13d42848c771836199609a80b31ce9142630990cb28661992120ca2114122a1c5db82d72282186c57240818102205c448811100be30542848aa3150a28ac52a8aaf10621a044ee824126a91a063098bea8a13017c4488c150102205c08886610a12298c50e93a314d220c45f589cf04824522284c05f112230540408493102e04443ed86250a12090467282731dd227ec9ef84710cce2a045138a8d11d2432c3c187850d01199e418876f144629f4993914120ca3154a1984f50ccb0db457a42418cce199465e93bf04824492284c05f0c4a22443ed8817182a1424040849304e63ba473189ef10de184c832867d0cfe13d4282853d026a2b82437c89110db30544fd4509949629449c48a1b149e273452b836b060e20c43bb877518ee22e446688c511c6247c284880f0b260b54169872588de22ba284c80d0ace302417282e7035201d40b689788103017c3308891182a020464f85dd00be189433088171122305404083770a12156c4958bef12e514269d88a4b148e294450d8a4f140628c452b835b0e0632cc2368f6918ee4ffc3a98777101a0d0c7cd8f5c8103017c4488c150cc209cc312808114ba298c50e8a33274629a4418884d0cfe0db40b290e081030d2c284833700be224460a82dd0cc2205c3ed86250ab61c940408ee9292a184c832883118ee315433e8c1b09ea12543bb8dcd2485211e60a88908a13205c330862500be27a42848a67153630cc520450980be224460a866113d21f6c42388910a12017c60a86250cc2205c4f4811110da0202423c9cf143a4e8c4238a6890db1984312855b231a5252284c05f1122305440b86250cc227a42849377274630cca7b48439dd2327a386c9a70e1a27c23e8c4ab13ed1b96237855b107e203c16c82d7115e3f3446e8937013201cca1b857889571bf44f9439d8ed6379a1a5c05f13d1074e13989f723fa0cdc42d8f8114a22a045318a8d152e1de4788855b1dd2398c3be84711b6611bc4628af51086026c7db88ae8317122c51d8715153104165238a5314623f84527408194fe292c51b8c3314b901f63ee89f680bf01f402f80810ca22224871408181022b74082818b00be1edc57c410580fa074c02f818b0bee020489487b7206e00ec9e58dc70b0a535c08241d3810240dc01d81d30317204403e805f011a02040c58b0700be222c03e8dc70f6e0afc1e28bc10ffe42b42c484ab0b09062e58380810316204403e805f011a371c3db886f1782022ca1d858509561fda0c5cb071d02199c03e805f01020d2c22387d103163054372839d00fa017c0408dc727151f4692394c486971b94408834a873b0e744b38061026217cca8146e580be305c04046cd881e033420542318a8e1fda085c01b2179041601882b91b0d03fe0f4801b0445023639381108103017c03e8c6b0101020e37b89f08103352c02fc05f0ca201f42fb85bd0102016c2c24081820a017c32885f509b201f42fb912915ba16f4a77814710da1a6a02fc07d01021144041810500be1b32041c81100fa020422a805f102e02342288447020a560407f878d0106003c908823d038206940ec94d0810702040419409020903fe040805f0106041403e844708a22b74020800f1cca4842041c10500fa111c56e803b29d9017e046807d0102114408286610cca199c118808300821f3c9238d7100be17cc07f8d9300610236040807d0216041404684510d9b35dc2fb44b18e2226f2085c08100fa115496f81050cca02343338041206e1894004808100fa204459c9247102e27e464884551572215c02e835702161b342588e268d9b276c4e989852a222722085c33113f22ae442b8357246a0a244e286cd13c502360828add102201f404084550462205c2288447020a042c3729347001e4844015930f134202343e849a1820a01f404086e50216) (ReplayFast.packedGroup 6 0x9941fc831b26762bac9f3808f02b51b9602b86510bba017c40b92bb049e13c440c80eb016a192e81480408c934aec4f143c98c3a3ffc7df8e1329b90b3e0888add059d01363c088350ab6013404042cf80ae2224088881713ee015c446888525761944127805f0bba2064075c74d0cea216c4fd89eb13ca278c4f989e9271a20d41ad86fd0f0202043bf91410ef2251c4f8804d10160b6416b8b37115e133423786c9085e1092026c95d11b223ac40786ad0d5e22bca5f804d1d6603ac32441118222015c32882cf0792205c12786e50c961f0c581887e8dcb044402b8651059e0f2428488450fe24c621e4c9f50222205c1e482cf0dca142402b8651049e01044f283c70e161f52372c50902220f2440b80570ca2211498c824f0dca1c2e02b86510ede27c436489350be91b961eb8fd500ae19442fb411193ea0f2428482cf0ed2205c372804113ee015c088870a8e8b1dd43bb88c88e3f26ac18a898a8e1715243e187f68dcb015c328892c8793015c32882cf0a120f2440b824f108a4c643e28c9510fd0f2616780570ca20f2443f87c50c97437c284c9fb09e32d6c02b42cf80ae22144449318841305dc10442cd8e62154a02bc81100ad026e369842f0af9015e40c89f901362b7402b424d81e6064c1a140818f024ff48774057849a015c32589eb102e017c040824f059e27a2126c05f00ae192c28491f100be015c040809b0c96142407a91ad00ae27ea07ac88b049903660d181ec80af026c56e89eb0136020432580d90f8e093c02b8b3910421b2c6488ab9034e215c1ab90e880af2ce404d8081182a03643e38ab700ae192c1a5824f0f1a27944f789f313c601044f8822d2322455c35189e703b21b6423180f5075209d40ee89a71ffa0c04166927281eb020404d855b225227bc4f88db3026627dc56888d511a2243484c84f1062203d2278c05f134e0784191818f09e2003a07ac2ab07ce1df40b58af281b3026c0408b39182a192c02f8057102e1d7412784e1092227a462c89f313ca27bc4fb89e313e21c7c4f380d9064603d44e283a92a0d192e04d80570102192c3e68b1b227a0102325c057010224b469f4633a356067c0f9462f8d4a203a238c0f30685026e4f58817013611c44fb811106960b3c9614471a59a026e59c809a86f340148ee42cd80360b32154c2670495026e04d89f88483072c18f82f68137026c60a89f68137026c4fa422d88e218ba04dc81700be177404d89eb13d212ac2ad89ef13e61e3c3559407166e27944f1883f101e0b6416b88b512961d9c5fc822d0481026e4f588170956026c40b8f8b13ca0e1c55d805f13d227bc2ad86b705ba0cdc422885b13e61e3c3558c4b280e2cdc385900105520de4a1342a9a0021d2c15481650dc90aa66d383e5055254b204dc9e5102e12ac40b8ab901023e2c1a589ef0d6e0cdc02b885b1262140c325870b138a400428189f301361dac8628ffc81374004281855b006618cc0b28e631b4e0f9404d82a916264f940c78ada8e1727cc5d7940715de0a043a58e6302822ec2372cad10ed63782325c8170c951a060d3878a8c5f18bc77446678e2a1c5c4d643798ed61db41bc44b18cce2aa42588a8e8ccf357474c89be89171d9c51e41d383a62aa4547870f147d074e0e9870b14810dde5258ad714f9015e408805686470e7c8dd866123ee12da0e9c7091785020e40c89ea80af20644f589f900be020402b8817010627a40e9824f059f27ec8c689ee83a7020404180570696074c0a189fb13de2794309920683a7015c96f4083902e015c04090370696074c0888083007e4fdc2fa4083a06e0b3c0418fa0859f40dc646808102861f6c2ad858d04e6017c7d08b37059e2a04aab88e9154a2a34513843b087a50cc3c288bb15ea254c0b59564859f02040a182cf254228b2167c55b206e32347d08b370102050c139805f13f620c4333914118ae184c3198c5506da45fa0e9c057102e40dc1a581d3059e40dc4fa42cfa006156c19b8dcf1556542c8278c5518363ffc16f87752485074e02b9037069602041e483d7115621fc149834d06ae27d46e78aab2a163152059c6cb039200c202bc817010202cc02b8b3913c902ce3e281110165015e40b808100ae093c0e98323059e27da191c03b007e1f3c69694d922362bb2167c05f0b1a205c1a5805706ee074c4f786b704e627cc4f189f50483156c37e86ab0f1e2ebc92f8c4d166e501c3a5859521961b920e9c9f704e6017c2c688170696015c040824f06ee4b4c3e789ef01ea27cc01f89f10e3e279c06cc05f0eba46ec1cf84e109b212447e58661096e175406880d905f103d64f989ef01ea18bc34040f58ab60f5c2c9824113c5015e4fc881703a6015c07a848b0dfa1c141e889bc81eb2a6438a871714760f444dc405783a60f2404083d7059e0a4c87f878d069640dc19b881704e617741918745280e210c5418aa113b618cc31786ab2722312c78888cb0db228fc478859107a203d402b8e1d1379210e81b89f5280e156c35b82730d56312c59b89ef0e9718cc45d8ad1127a50dc61586772a1a390a3a2c273152e29fc54c89d70c6618bc788870114760f444dc8fbd0eda3622380c76b281d0c8e81b89f513ee16341a58817206e0f244f790cb0102074c1eb82cf0f1a0a4c87f8ab904e654741e889a71f7a1db438094331b11)) (q (ReplayFast.packedGroup 6 0xc41e7c1c7058246aa057d1230142110c0ae801b064a038403d808900c22f3c1a383cf169a02ba1e7c32500360b1c2a38227235612fc0cf847b001d0d1e39c873f015f1bac58f82950c96291c52485912115014689180a100360c94070808900c201446c785250a361ce439f872d0e821b9425c842f015d0a56325867f1a0a295a057ccb90af2157453c8a6f0ef229d2028c0a1088605dc00d832501c201ec5e780a3018a467c00d83250142110c0bb80c5179e208402880ae818b06f495a8040815f006c19280a116b20382028c0a3001a206c40c88150cde014414492e726f1028e335804d0ce10286192801b018a0f3c05787390e821b940508e33014620841a3839107f2003c23e8bcb05ee030c0e3821100621024222829509ce12e21a3c70b107e0a5605080a501460f3c05787410dca0314410810d064a006c40c884305760a5410f8347037a00c4007844509ae4d72421c04107aa12041bd8353047e091c018800f088a351241fc0af0e724f02410c325010a1f360be8d3489cf4eec21684fb0a2e139a385c0a1014a028c062832500361c2c410847d09724b9406283250f9a34d40be83228f9b0c9404280c30f99208600781bd256a010424084b90a825092385c0a1014a028c1e7832500361c2c061817d104201041918445001e06f495a4821807e48e4006844503e61f561a380308e17028471980af0e7210bc3a083cf014a1b9439f80c5064a006c69a8061010a1f3422293e7031e06f495a8041103232e490f870b11462c7c206837b0af2506c404855d0abe29e453a8e0b1ec91c2e32a8ce2814338cc1e780af0e821b9439f8739018a0254192801b0142443c0ae818301862f2c375cb1f0faa2c7c375870b24aa49e4834846314f234148328cd10d091b960268050814302bc1e780c5064a006c01e80a102ee34d404286e50946129c248842b02aa14043e646e582aa1f34030873f0e72025437293e7088a12e42a584fb290e448c41046e582aa1f340ab87390e7e02541fc8ce30dca12e48dd948710432c7c32587d5948e41a4524464b8f9e192c2bb46e587f202541cf948721b60d5c1bd86e48f9f15742ad8a5a87f306f41c89324815f0f3c0628325003602bc01e80a502ee421c8b283f9001a46ca1fcc0c5064a02bc0bb8d35010a0f3c00d9087029e05549f383f9051212f417a842b174e0d3c84b9328815f080c1e780c5064a006c044807b010a030c3e793e707f212f423e80ae8f9f00340de8bb9177a0104057848123610fe69f38445164600c416083f8879f0314192801b0e5a1d2c3e7804109060f3c03d881b015d1f3e396832500364b8c06280a102aa05dc0078d3508fe021425f84bd09fe1f3659187eb00611d2e0f482bb044d1946a1584530d9d0316328872d018a080a385ca75150641a453246eb94de29f48348a5e8ca30c94062865105f10f262ff862707911946328804d00360c9437780c70b7617142e5809506ae0e441bd86eb0dca0b1c4458bd123522eac1e38b868dd7013439f86e58dca29a4543906914f11b9668294dc8ca3006c19280c50dde16ec2e285cb012a1b9432882ff06ae0e441bd86ea8ddf1ce484346eb99722c7c75291948dcb0b1c39f91ab0ca3072c2dd85c5018a172c04a83251796194439f82028ca34abc65c8b1f0ab616548ca8e8b1e8e4d22325cd050bfe29e21fcd0c307db00fc01d82bb044e2e1c20443cf864a006c69a84bf097a05f427f832396464b640184203864a006c17c8203044e0ffc1fe8cf31a6a16ec1e7881d00360c9417c8203044e0ff406d82bb11fe0bec0de83eb07fe34d41e783ed008216ec057800b064635bc83343ed8142003c97384270856129428043cf864a0be400d8203044e0ff406d82bb058e0bec0de88ff17962d341e7804101420fe400743cf890614243784203864a0bec0de82f906f623fc5e58b4d0036080c1f691ed1a6a172c1e7881703d21bac37792e7001e13c41ea8041082215044518d8709750f3e19282fb037a0f3c01d81f287db0c9417d8203037a0be41c7838d06f623fc5e58b4d0036060c0bb83ed080233cc32580e1293216ec3728651007e0a5c40e804d0cd621fa328ce850082150438584bb0a4e1942385c39f243a20046df46e5864a0bec10182f908022f2c5a6838d06f63a1437586518ebe1fe46df464b8036031c32581e90dde01042a084be8c9707cc01f82970ff235f42d48491001602ba1e7c32505f20e341bd8e851796006c8f680db1a6a16842e5881d03e6013401f82970cd61d7c59f4323864a13c417c838d06f62f2c5a6801b058e0aec1ff83fd008233cc8b280db1a6a15042d085cb09760c8c40e842f009a48741e786499a0a27ea284c7c91b7d13c6050817719d90fe623f92e6879b0c3416a9180879330ac845867d085e41e21a5c51d0a521a7a167c31d1b09093e5718578822315fc5938d8a81d73ffc173405794b24b8454a404d902227e40888add02220b3c02680570ca203ac05a89f70f6e192a075c111059e013402b8651102e4aec12789f70f6e21fc02f8acb236a0f3202fc9810ff1013608882cf00be13c402b8651102e206495d824f0bba14240758c9b016a19243728879069601041fc89f313d632443ed874d00ae19d442d85dd0ab60f24a60804c87f3015c3288acb02f602d440b805f1646103c20682c104d6) (ReplayFast.packedGroup 6 0x99613282ca960f022c0184b039946116a496c5cb003624b257ecf7b1f712be60cf81ec95db1c9c5e44aeb835a000484d82e5023e3b2a572ca2f009a287a570c865050a21a256fc32516dd2b7639c8ac695b727f486089ea95af0c7444f882c8deb27dc4f886f513e52b563ef83e6957718ac813448b891628e2551c803100e32ac36282e9023e098c8af4a418efa33324d0c4f50ae9260600993fa92eb20f45994973835a38ac407496789da17ba4a9c5630c7636942c9841d0995252e1838f08926b1e343b049319cde3b62496c5510e7e12fa495c2c70e7e3312474c2c711422e02455c729214d224641c88858c76313a441c08702fe037243cc5bd1d7121be2368948908f13fc34e48438b823ac241fca590c262aca410c06d0aed1fce8848d8f0d2d1fb618c95328eab035c915429590661574826857504c6047c27b88c5117200a4471893d12e21d543f9807305be1fb414a880e8fe7000c024913a8eab15742ba84f7106610ec21887870fda01cc0248047101e1d5493a47ed8aea13dc5828205115d1f3e4198003008e49d47d487418a1a132a385c8330dd91bbe31886270ddb27f4375c04d13d919e64f989fd0f2a31ba338c82f242d19be0ab80e28cd716fc2c24661a4c2289a328ca5d14d2180c52d405992ea01643f9464b94ba156c52546339cfe013429245cf93ca44044fd45b786a60d340a890388a4b14943e78a468b23290c21d8a928a83071472845258f9e3322284c99114ba30b450e44f1945a182450d44e7807e0b22252cfc1236e0d3a0c4c12d028e0622222c9ef138a261c4f28efd13c510aea66803087f31dec58443cf88ce11ac56941698c0a05a21a3c41508e502f605e884e8657195493f429f901e3edc17682d5115e0da446242959fce3d12102cfb705a61e1c359880e83ab0f841f1829f1d9903160ab80a2815f22ec4a2855b1cc6164c644800308e90286a7994e280f711fc22484ba80a3006c192874b00320b1c97891ab008205dc028802b04ce09bc0e48205082625940aa83c1078e225c45085c50b76036c048922300f61bb42528b6880f712ec3f683a70ebe482c9af93b11b2a21a2028c01b00320b1c19292f12356079c028803103aa01ec97784491bd101ee192807909e10146017854d03aa114c2db84ba80330c9400d80a1088a0314396874b25c60a540188019058e4bc48d58051008205dc06d807b015e11fc97740518a9a1efc3fd40198032171489182950142031400d83250e5a1d2c2e5805100f613c4020865119da120c330832b044e0d1c1bd8e85079e1d846df43cf8036031439683250e96014403d84f1008219448918508868f0c94028807b05f10cae1fe82f880a3111414a8031018a0c9400d872d25c60144195847f001d0cae062832500361cb4971800f0032006c062872d0b8a172c3678661056d0a56062872d079d031689180c48407135c3ae40c581420c94062806119da057400d86ef003217142e785bb0b96080c39f86e5163e0a5452b8a6914f217fc5dd42959a0a19fc6e289ed0c4e46ba101c0c500c2080a062cb670142006c19280c502ba036c03d80190b8a16ec2e5829508c60cac65c92af163e156c6b185768657111419282c70e7e46a405791ab001a4bba14ac0c502ba00642e285bb0b960a5402683f906560b1c1a343f98e7e0d1e58f864b148e422c524432b87f20c8a14ac5bb0b8a172c2e783250656076414a82c723510a5665c92af163e156c2bb86791dd1031600c85bb0b8a172c2e783250036031423184a9094a1bbc14a82c723520764195888b19320c8a195c32b14ce29846508a5e86570cac52a8aaf208e2a12195c32b149a3284527432b8ab60d1c2bb832b0dee55121a3c57706562e34aa24295852a013465c92af163e156c2bb8ee90c264d32062c4450856031401f80190b7617142e585cf064a006c3778346888b0284192808502fa33b2215c32500361bbc00d803b003216ec2e285cb0b9e0d1e215832308560a741638295156e013465c92af163e156c8fa8579085e15dc25d92850c2614b49d587e486470c9400d8633044d031600c85bb0b8a172c2e783250036031403d80410dde0c8c15d834708571cfc3728294868f01041138af1051e330c33087612631031600c85cf068e0314372804107f3028400d832501b60aec1f682f52355031600c85bb0b8a172c06287390e7e0a52062c01b064a031400c85bb0b8a172c0579087052902be192801b1b2e02bc018434780360c9406280190b7617142e580cf0dde0c8c1a382950e7e02ba14acb1f052a192c6d543478b9616ec05185c50b9e006c37280af0cc217d2057c01b0a9a12ec028c445001d00660508325003603845e7882108860184044807b02ba05dc8918051015e03141fc842b0a4a0d1c00c86e509cd149605780a1088605dc00d83250e5a1d2c0204347868e139e88484bd1afa13fc6cb80308857028400d832501c201ec028844302ee02bc06283f9224605740448061179e003c21585f5068e0284221801b064a038403d8821224601440578177018a0fe4007847f22120a2484381c70062153496f43f9a33e16aa057c051014249fc0288821015e0fe4160803109a217d21fcc3f90142006c5e7832501c2022400c86e500f6208411391ab033e003c0e3847b25ce00c21fcc82100361cb424184bf0a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x492a81dc7470fed19be8b091750cde18dc79188d10c32253cab2466f98ee3dbc341404f8c4e180c42682630ac61654337867f101e17ac09a804f118a0ce495f50378eee529483d8fb51825345e3078d16a06b38243e285510e8e1fe2814c5491fc5409615783e48fdf05ec45087ef0a9e2cfa7edc65d1fb53a3e74784caa033157421d90809ffb182460d4ff196422e1c3784fe391164eba7f0c7f91a761f6214ac60905290cb64508b2120ea0cb27edc3c725352ede0de8bb69fab172c8684fc78c8a45127e1c8a11646103420581811f670b140184fa5817e21fa118c727046134160bd8d049f4347ec70480be97f719f433f84f317f513263cb87dd0992230a7a0c04b1e813e6e5cd87a920753e5621d870f10121b140d981b5035a38d445e88c509f213cc2be849f00de00520b9d05f02e53e4e3d48b3a9f171ca41638ccf0ff622848f44f898c820ec44344f838306228456f4f8186d641327bdc6bf1fe13de660d8575160a3f6a7b0c42f093d3d7e2df9095204a00841944f5d8aaa00f428d95409e9b06b42b88fb69db31cc43fb4a079db2281a64dc805166313e46d840eb900e01c407541119076278a05ec83b10b64f446cc93b9100e02f4504895710ae213c0888b310f16115c8738d630d121612598c85706ae213c06b895713fe326ca538f4d09b20c1c5984c9ba44216143448c9a9e9b0184a5382e709b22cc6ac089c6822316242c092b70b821a4c08885f6817b36649dc883b10b64f4440f86751ebe02f47a68588817b207c05e8857109e01747ae89c7297a0d5c4548cab16820ffc0d3845108ae007c1148b309ebf19d46cc93b91422216c9e88805103e3d342c4916b0b0a10bc50085b30e2a14e450286311746127c2ca815d0022025406d8f5d90ae213c1fd88a89e9b529c26c8b7527993d2e28a827911a13d1e26b804299eb110467a853c806b157441985eb0bce1f3c078803509953d1630e88209e4f186c27b8c2a9e4b45043ba88c51f92407c4334f178f563c5a791c78322c22bd2658c3b119613c863ce8f17875e219a77ed05f02dd3bce31b905f0cfd0a5614a904a9db301349e84ecd85aa01a41744571900a202440685709d9723441fc4ec793e21c244fb4cfb911a33ea75cc17b0d393ace2e085851d6206c2709c82f1de5075618781d48837397420d4d5f905e384a64ccd5f1ad91d4641b8750880f4dcc2034583908a160a5cbc2dd172d123e3dd848e98a701346294bfd903e07e2565c83b17f91f1e1828c9881fb194c56540f78f8e1d72007c0fd001d024607b800e80f301e4007405b80b6003a021c043001d002e0058090821b002c086400980120432757c4f1143d3a9636384b8998f17fca1744398aba181c21c4a798aba181c277857494e329e4543862714d1296e53a8a7b14e219c452d4ba590ca331c5d24e99825a049460b4e8980c2412a248c00d09213a060e281a49cff18ec4f54e67a0d627aa730c62b14e1397e97f8a4e9b8f104c6e3840c9caf0e9c20642db88920b6a710c83f1511384e62788298c6a3dfc4144de7812a110a6f2cbb900fe0be26f0c1bf29e1377e2ad8b729633112458c4dcd8306372e2e58698865716d41954dc58b1a19d43138dc52691371e145928a8ccb2b84332466f8236048c33f4329902a0ca40c18de50cde4f526e2c04d14e9370e0cf81ee9b7f00ec0a84daf806600d43d64dab878610326d4ca7f1d122a226c2c73d1b09364e0b586829b0b22746674d7796421bc26b7c987138a0c144f24d5d93de1bbe37789ea9ab73574105472b944e356c3954d63825e09bc17a839a9abb35744278d6329ca208e41185849ac7213c41185809abb27d46ae92b29ab335642c04d5d909e208c2c08f811ab3115c92b4d57944e20dc5174d5393b220dc4f04d51907a27d2412c825134d352e0bd86590d35352682689e89a8b18aca524d3f9d8e260a69ecddf13d50c2618489ce9a4700f401d87d8888b11144fe4d05878e103a503ca07141e21045394d03830622842094cbd8e6232f2347c68f1c11340615f83c5082133ee0c185cb0d4133ce357880f03321b72675c63b204d339651f8a3d2abe40ba66ac9cf1b5e18c402689e099a31134018407f80fe003a5efcbdf20c11286250930a817f196c05f4ccd8e3241223f4c52901450b2e206841305160b2a05fc65d008101de05f80c1008a01da0a6c7e90fce1a840a6869699932f5c55a4cc3a11e0ba484d82ed05aa0da47ec429f860606cc37d86a30d8a423c17484f7086e201c406829e958b01bc186877d198615e45cf880d1589330e037830d21361b0c1e682ed02463f6264fc75f0a461d8a64cc36b226d32566e18592991f046c73a4c5985c215ea62bc81b25f905461a9834d02a20f4a62ac5bf251e16147589496984b49641a748298c6e20a260bc24706a52ff63d583b310cd0876450821c97b71ab471043f588aa0fd225bc47f088e12da5eacbd316c31b2c36481cd16c12f4e04585849793055c8874bc383ce06925e0c3c1069908461088412977b17fc4f74bb78e520b1c110442b86323614591842a973b015c98a4b918f6a1fec5c0c4fb0eb92dbe3048a5896d7153c3fb4b578e52333a59fd2590782103a562c12315892cb652a860914ed2c9e34e869b0aa2175a589c89916821032184c991136228cc523830914bd2c26526870914a5) (q (ReplayFast.packedGroup 6 0x20943a68d81105a287c3e2c88905ba0c046ce82c70e6640a43fc87c500820f1c8414a1f8ada1ddc1b08835109a13e433a8b2b1b423b544b9c7450b6313e441a836105a216c439b880e8b8f20b42e38973106a0d8442684f90fb60b441838bf5101e0b9c6d090ed2152065446490cd0d621d5c1a180471169171e4b9883506c2213427c820b111201341688a1f101e296c2d88a270ebe08ac2e38eef0679171e1688361106a082c4b9805d14b6213427c804d143e203c2d88a270eba2114757865b2172171a2d8c8350d661ddc2d84a5b8f6e1ef4513904f144925ce0268973143e158c40c8a1c92e720d41b0884d09f2082c33a804d00ba0b444b98b2d060e2fd41738da104c215bc52d49738ada20641058675009a01744b9883506c2213427c830717ea36841308a5b9daa1cdc464497394ee158c533496da6fe256e4f986a314bd2206444887f110247c2416c05d13f12096412882d1b01227e7ed832c905b082c444804d10b6017441a836105a20b743db875d0986227c40b881901ea3e9441686250cb6382415f830121721a1c81a82e70b020c94319906d20f2203c2f386a30c12293244fc3a71e024172416c7b7111203d47d28c5f1a012096105888905ba20b441289f4905b082c444882d078e0f1402080bf110340a42a4888090eb109c295482d84162224416814310fe1f0c02086cb111205ec74f482d9ca2082c44486570cb602fc3e28e09057e154434387f90de61b44105804d085e42e43ae8a7314c62a5c51e8563205920963db875f12c21f4e3998cce8e7b148485c86d08b63388c3ab85b08e6f178c715819320251ad629c8d1a8417082c37545c795824bb22d8c0e90685123e41a836105a20c1c5fa90a912e50ca6130929f0bc10c0e22b93848417316c055c60313dd01768d0836105a2082c02e85bf1c4e0174055820b0606211496f85bf113e0c044168ded0e6e0084194882481570c0c105805d0b7e02ac16e8a290ef2288c758848f0fa61cdc3658d6f037e21d2247c2dd1656069c365873720cd0c0e05589e500ba082c2df82dd212a3d7c4128b2b034e37ac6a7405d93de0c0c02e848f034e37aa247c30300ba0d8410582d1190e0bac0308ded05ba16242c284570b8e35bc397889d270a0b1c04f405d93e20d8419b8b3d13da36041b0830304160b4419b80d70e7a0bac03085890b62161402e85c308b63d442479483005a00bc8ab85fb0d6a14a48a3824910e51cf610580ab034e06cc193c9e5064e269a181d19706051a0601980f2860720d41b0884d09f2082c2b682d110260c0c53f8a7d15061e0404f8737102a1b2c52e81a705d604844488ed48607204c1b0885b04160b4419b8b3d13e2027c39b881514b61a042c48457089e437c3c586cb1ac219b44b6420b841627b475389e8815702ac35b8f051b0102ae18187db1fd60eb49ad811709f20b4477d8361108a02ac59582e7119a069c4b787870e9a3604728873d0ada15bc049904f1cbd1cf618187db05a20eb477d8feb09f24d6c08b80ab119a25bc3c38b2b20ba1d5c4838193036e07d4014895b02773fac1d6935b022e13e441a82d1013e203c33a85e30c3d02ae8e28feb06061cf418282d106c2261c05589e913e227bc2e3813b13da1a042c2473d860a21142b691c5130e02aca9d43039fd60eb49ad811709f241741688efb106a0d841818047119a23244628907122e238447589f70ef21cf4643830500ea47fc2b780f30066066c407473d832606dc1d682dd066e07d46f8953c86070b9c1758303032627dc466877922890c9e84a873d064e0b1c2e385c3254d1a06030868105d5178635e85e09cf311542de85868833106473c518b8c1e21328c3c2bf1142060c6498410a3032c142ba94d51fb145fe38b8aaca2fb21540204c7b85be31ea588c107162145ae39486e4a2cb14cc314867ca2bf393ca0a4217877e085a89cd13f100a53523c5d1390f15455e35a80a30be9331e3168cc68a1711cc28585110bcd452635482d785ae203a8a2c907036d44f645c88c911e222d420b901c8183046c08f80c0a06f1dd481b513b84de04bc0185139837e0724a168030a26f29d43158a82a253152c22984c0a24b42bc01f90b8a23b10bc6f4511b8b0a16040438afe9ba310bc3684d8f8a9e3ee243ac1b10b091fce0bd8b3e8a471d7c3b1852309c51f5e6bd87d68b931fcc06ac5c90e76226c41685511ba21a5c06a81791b1e21d23f9c55111361cec2e4801d102620543f951198132025c5694c03807e4daa38cc30f00261c640b685390182394c0308c02a22b02540739414a2030ec40b092ac8917122c51f4c4d93ee27d462689f29ec33d8436450f38f6a1d7a877c4370d892c5603f9414961f2c5414885f7161e17ea58ac107162943b61b882611f7543a61c890e79b8e0bda7d6cf8911a2407c7d650e19b161292572c6270c622b925eec07500022f7286dc4cb0bcd430e41c92649573443455c50bf8dfe3daa755c6031d5542f60179192a16f183c46450ad8f32507a853c9ed213318244f450878532510a082ca4f14a228c437f8104a0f3275c83aca4f20222662836c99300de2922833c7d31391419644d85bf1059418e4d386fb1bf1200639d85510b92200441691ef0fe541262b1863d01321652823c481097d34561d88d148fb3149c3ec42838dba0a0c36c50458762) (ReplayFast.packedGroup 6 0x20d41b0884d09f2233448b88c9120a22e447882d1036e1dbca5f805501e600cc09e8256849b018c41a8361109a13e413088c50766012c16882dd0cea22840c18259065211c44078d9d15be0e9c82e935b0326178c71a8ed48097018c0cd805d106a0d84168804b1552267413f884d08420c345f48d131d3a098427c88b91192093476a404b8e6e20b404f81f50096108441a8361108a2134324856d013e07d427c806304c20b444c98a6d061a344c74e88b9119209363e288f1120a1dbc126404b8e6e017404f8063034e45ac365804a849b06dc805824c80971774416883506c21cdc42680631b021d3402593270d8620943098b9f132920961b0898f061a3a743e2404b8e6e36043a685dd105a027c0fa883506c2213427c806304c20b442b694fd05ce368445c88cd0652238c48b880f17ba012c3e2c83506c2213427c806304c2066c168830d1a2622e44668ed5219a23c448b81ad297e402c079473780ba27e433a883506c2213412c94fd0b8f3684238c83505a2018c1b0884d09f20ca440782610cea0b9c2b784211da909660318261106a0d8442684f903360b444bd8bfd06164d6c1738da1219a171c2b782588843018c130883506c2213427c820b216d0bae06d80df0b96008212cc5e31da9018e168836105d6321c0cd8835109a13e409080630d6e108412c88b9219a23c4471882d061a203c3ab833d068604f4023847101e5171e02e883505a2203c0fc875720b90966168836105d620d44268121190e065402e82591df60d0c09e80470e6e182488180f311de24943e28ab1075a171a3e2c2d106c220d44268efb0e6e184c1d383b3190e2fd4340c2dd0d02367239bc2d106c20bac41a82590686011c77d813d074e213409083b3190e0b7419b882d17ea0c346ce807511ba23ac0798b3d0d0327bc4f28f8329f9171e0fc831688430b441b082eb106a21340908c8700ba15bc025842104b23bec1a1813d0bc603cc47788e10b8d1086025856f024213e445c88e30b8d018e168836105d620d44268121190e0174031856f009610842e3c075061a27e2210c83506c2213427c819505a2237447188eb11721e1412c8efb152a0d0c1da85e301e5018e168836105d620d4426812109f2321c02e880f08420c340318fe5152110861688d810e9a0d84175842113e111c68268074884320d41b0884d024213e416887851f6e22e446688f111c6245c5ee94bf0c1211c21d9c9f70337065402e883506c20b4442687690f0213e40cd856d076617743078421190e0bac0308af311722334471891717ba0c345588d910f8a299c7fc8ef920d510861d98361032a1f6c3b488350f02213427c860f119a245c21085e3120e0b4440785e104fe27f21d9c19b0ada20d41b08195109a13e43c082dd105a0ecc0fa830b1c7e3684247c6751da90ece41683b30ef220d41b0884d0f021da439b419b80ba1a040ca87db14aa020446c88eb106a44fc558848f06c22134168827f0b8e0bac2b7806908e2203c0cd833e8d03123c0ca87db0ef220d43c083610ed221341d9868114b209fc39bc5c7022e404c2108193207a24522e3c779106a0d8442684f90f021da416888b9119a0ca44788907122e203c0db842100aa171a340c3b30ef220d41b0884d09f21e043b482d1227e020446688eb11b2241c210847105ce0c2c0db80010b8f064ca8c4471906a44fc1b0884d05a215bc034880f01e604f42e343b3906a0d840ca884d09f21e043b482d1190e0bac18681211172233447888e3122e2f742b78069101e171c4fe819b87660ed40cd84708b8f41749ad86810335123e41a836100ba06543ed884d09f21e043b482d10bba41343078b2d14b222e446688c911c6245c13f820b190e0bac1868bdc841720d41b0884d0c1e13e416887371049065641a8361108a0b44026820b040a171c42684f9105a25cc59582e71b42098445c88cd11e2245c0ca8eaf091e1da42108047143e35240794a1f80660eac12bc25720b9123e53a904d14a50656026820b040a171c4168973106a0d844268da109f22cac130802912e2232433a856d1daa065451485b1091e1e1a0cac83506c2171c426804d041620b44b98da109f22cac13088cd122e1da40ca8421906a0d84168833f202609f412b4195906a171c026820b105a25cc595826106c221346d082d109f215b433a8ed50bc6203c0ca80e906c2013410585c7105a25cc41a8b2b04c221346d082d109f222e447188cd122e0b9c2b6876917ba3a7421089070bc21c5c3bc8af31216018435684191d2a287c1558df107ce0ea405c8e04943f288c73c8a188843171c026820b105a25cc5958261106a0d844268da109f2233448385e108423ada4b9c83506c221344228307061a3abc4c585c115712096194880e8f8b3f4459645c780ba27e4105820506c2171c3e2881713ee01344f68361106a1e044268da105a213e445c88e305ce233448b904d17ba3a744648b2b0e6e203c0ca88b50d5a27ca3e2c88d05ba0c046ce87c5017e0f1415d8411030653f23e2c88d009a53f44f68e551a91171e10290dc8b6320d41b0884d0c1e25ca102c20b009a20d41b082d10fb6213427c85c7104a1d343bb8d81105a1f1459582e71b421d140148971143e081441a82d10b6229242b780691e72203a102c77709f220d410285b10ade292250fc20b0b8e))) (q (q (ReplayFast.packedGroup 6 0x49e6fc89f10df220544f5846d0949035e2df8811102a00b401585810b0a116c7a8812f024e04ac00680d7159a48741a78b9f02b21a6a2e4c23b13ee024c40a89eb1bf220444fe873b253a279c4f68d3d22950c8611d89f7012620444fe881513d637e4190873b253a279c292d14d13d90c8611d89f7012616fc5e9831d1b0227c444d955d102a27ac6fc881320ca2b5c19088011b1e418c4f3803108da017c252c78d171d0c763978b608477024c40889fd102a27ac6fc88450fb64b7c33889ef0b7e1e54417823b13da19ac986929d1d62115c43286250bee332402d423b902227f440a89eb112237e2049c81113fa20544f58df91026024c4f6823b112227da11dc815102227f440980930476279c4f589ed0c7627a4292882f1bf20c744e285c913e23a8435e89ef1d2e21a457084a50e151af604980d50d791726409809313d227b4304881513d64f142178c2a863b08ec4f38815102227f4409809313d627b431d89e90c120c744f28b5d13c622744f88cbd1f8a38c42e48987185a27ba44ecdf9063a279440a881113fa204c04989e913da14944f584a5905e3a8431d94a515c23e2445d894d1dd218ec304882f08de1e0c86d431d8476279c40a881113fa204c04989eb13da18ec4f486090a4a20bc6fc831d094a27c43518c30894b227439d831d102227f44178cbd277e2c8c018886928ce04ac72b423b902a27ac40889fd1026024c4f6863b13d230cc6fc41c3902a27ac422878d102227f461b85bf261a16147588457094a016c55a823b038635eca4e4b9f869619cc34d4b2d86f62f02583cb0724412cae41d92fc962336647008864961f1c1454c4ab19116013418d837b16a60f0c5588d3102ee04340048ac196b20be2132c28704c92ac61bd8daa94b7251423a493195c231dc4984a4993621c5c5324a1f801a487241ac9af0e2e294a40fc28708111c2e7e38bb28cdf3ffc9214665905e1c2a046c3d7143e27bc04685c50b7627a441a89eb1aba2ac44f6804d13fa29b416dc82f0cc902365248a1f00320c6c1eb8a5b26de0b6c55889ed15822f8c40f89ef009a27f404689e9016227eca9d882f109a39bc17c80610aee15f49c6842f09ee1b24131882f0fb6124c4f8881b13e651d4337905f191d2b06026831b103e215c45190e69563287c4f7936f13d20c6c2ff855d0aee2ac44fd806117950b6e52d82db14db215c4fd42db82ee057450f89ef14b64dbc4f4831b0162207ca91867f1aba29b44fb8ab113da0b6c40d86e49563463c82542db8ed227d418d877913e22ee416d4a6d8cfe1a14283852d0926207c3ed829513da013404689fd105e18dc426915904c614f44a7895111a22bcc139811f008215f4240919c94b738cc41ac39113f60dec4f18835143e0d5ca9d884c943f296c53688a10306172c6718b23143e4b7c2e5818306360bdc0e68ce323a90b6e17c82db16b1296e53688a113ee172c50f89fb14b627f441780b109261894aae8ab103d62ae63ca8ab7903627ca558c9e913d64e346278ddf15c23f1c0574a6d8b96060c53690d113ed29ce1d3886894db1f6c536831b0b96060c00c8a731646152c3504a739b8e0b2c206945f02b2010428d86a094db172c0c1801906361a7c5e6854b1646439a52dc5cb0306223434d888d0636060c05f83c5081a2c8c2a58cfa949300644d347f596461fd232bc88d0cae1a6a515c1cd05ed287e0c180190636226486890e89327060c7ea497ba92e25ce048813092df4efc8ea49598aa23b62493c263219924962d78ec2905b50c4a0a482599aa274a3e2c6f30d922ada07cc247047e040c07c84d700611d5e0bb91e708851d561ff8737844e08a40f392348d7b27ac4c389e913da01bc7fe468ba3d61d722e3cd5d0d1503de26180f68b63186c6d8456f964249ec0204471858e11c2247c1cb05ed11c619291a88843003c01843b38b824a1c043928e8687228469d433d906e21a218bc73317c109fe315953e84b3111c2c042578d961b2484b84fd2b0109367be82ac842f534ca29420b9eaa076c5c6851308e507e682a867e83370c6c6814195847e0d4a0c9c2170326136426f9259162201020c9cc810ea904ee1608030822f16f45bd40f396f600c2031c101161d015636581bf03923152025c5bd21a100060ca89fd0002015441a83610096213416e94a91b3e027c12c85c6800320d41b0805d009621340fa800115823682000c83506c2213427c806304c20b4445c832911e2000202ac05d009620d41b0884d09f2018c130819b05a228ac1d6905d26b6064c08b88cd117223144b7895901e6203c2f18e3500aa07d409d40f384c21af43ab87868097066c079804b00c620d41b0884d04c213e412681f920ba064c10581f5036643343ab8063106a0d8442684f904c223140ca82d105ba16c44078e3f1c6a123a105c83506c2213427c806304c2232416883290416015440741f980c620d41b0884d09f2098402580f3049a22e449388e300ba02c41eb82d103f20ca418b82e7101e15bc807424d80ba066c554883506c2211416882dd066e043c30c81171b422a1419f83011142060c1d38cfe81e70f5c41a836105a221341d980f30c32045c6d0833f074e1a02079c83506c2213427c806304c20b4445c88f1049a027c0fa83290003203c21080550002064c19e8343076a03ca02ac06304c2) (ReplayFast.packedGroup 6 0x34f461bc81719cd0a7e21e8437053e1df45744c31905e31dc33e884d1c2613cc9214bfd8aba25d238fcfd70e3d26ce4d9804d13852f760018f3a979b21348a08263219d259e41989668fbf1f7c8568bcb87c204dc1f34bc18f021b6c464819120791f562a4854f114255a45918b4b029606045c387d4895349243fb8f9f095200c4269852a973f0dbcaad46578b72060c32b47ef862a39621f5c3c5078e01041f58fe28f870f0c7d287c3008205ec3f7869c968b0b1459f4b11858e563257ed0e10b092b964178feb1552183c10b4aa99f123b5c4684a8593b201bc4cd4a7b8c761a8c7ee94751c5244d42f3846f1d1d29de122955894eb49246c049d18ebe47843fe41f18082152432a8e1a8017002c72741ef83de07c414b8d788d9f374c03945eb82ba037a247d11d0ae9044e315886915c245d42f5813d1765011e023811301e1063624786cf08a62c8a095c12b0319265e57e84ff1eb9227669f89ac913710f43038c2a91233e245708ad0911f3f9c362482d887e1b12372d0051ee50a3e007941481b30a3c06c442988521b222c5c58b15050fbe86283e684130f1c1044193a2462f8c4ab8193167242ec99641938326255c5f186e507de274c7498c6f13a10fbe5f190bb12ae0fbc0c986e5105a36644478a3f1506267454c9137142229d4a269175061a05a470b82d11bb248f44cb8a8e911f064c3728d99113520b66cc8a8515522a6c53b862b189d1b961f7801f10ae213c59c90bb12ae1b94416941910df0e4c1ff83fb22a9064e1f7801f16722f8c556819322c6223a0c9d0bb1672213c4ab86e5105a215c0c9839307fe0fec8aa93dc87df227459c895721762f8c0d189f710de2a245228a9f14d631b4846842f07de29ea437cbe30346255c43789d31396275c74989cf19aa42fa437cbe3034602c44378ae5168a42ec5888a671522224441686e514ed2d1659c89572176365499586e510592c465f18c4f22c602f2572cb3912ae42ec5f18a9b15164cb44cb486f913a255c1eb886f14fe28ec9a58a610a7230e45d1811d22222b943ce8e75026a317482f4ae5998254343bd8eea90df22744ab83d70f2a1a8c4378c7d14662b5e6278cc1100a20ec59b8b8b146b21ac1408141176521be3ca8b392176255c5f1886f14ce4cb405e94ac932f42ec5f1882d10ae1d241ab8b4108ae1b440d39097037e135c2c480610362284c176488f9672223c44d489da1762f8c379882d03a5226e59c89fd12ae2f8c97e8b111c8a1e54730488f9b76366450b41a38b66223c59c895721764cb4a0c8325109e42ec42b85810b0a0ffc5a0844b08ae13f40d88763212e068c110881b0e85224e2428cca911f215c2758b4090a7021c3e6482d8d92208e22b8b74902b0c2c81147cd864a1f32409c1f328c21eec3af481191ce2352400c4830a8e12fa0a7c147029e038a3f9c36b05da3eec0308c410d891e2e112826b044d1cee7f98fa48e5f42b47de4707a74e15242a787f300811c063cd8ad08df325844494695807e00ec05140dd82f2479c06e46938d261a546e346bd98ea115c21546719e962312336cb4110a519ae39385510fed17ce0ac91d686f344841bc45c9946a189c51b45c382d6059438045bfa3ce50522c5cdc514c9154e097885685f7022418f81cb05f5139e830938509ce154a292cfb10ff5129604592810061117684b86d088b723447ba43dd9ac61b42193c08702610c8653e8c2d132d0c762e2858a859f06f48b6423b814e505210bc7770eea23120e1cd9d13f1049e0e28f5681fb08f401840d799fa293a049d0f502a1018e924875c80bb28845728a1c80ab20444fe8df900aa27ec44789f70f2a0174a1089e280bb01544fd888f13ee20544f58df9102227f4049805d0716018a06ad08d13cd024e02a89fb111e27dc40a89eb1bf220444fe809300ba223c4098c531ab5024e02a89fb111e27dc6fc881113fa20540498d5b09b21172049c9eb00bb22444f64055902a20444fe882f00aa27bc6ae805d13da34f430180d700aa03546c088151aba20444fe875d0f1a07aa02ec81113fa01544f7881513d601743c68c1080bb0354049823b13ee360440889fd00aa20546ae875f0eba136427080fd006239941338269047e278c02e82fd1c7e361464c405d93c64f8402e89c481fb024c11d89f701aa36043ae84e10ebe03f440889fd00aa205409389e30386068410b808b138a38fc0fa8f05064d085e2c485850b863d420e1c02b049250c433685f6824f2d1412380c5292e20b207ec23b13ee03546c083dd047627dc06a8d810f721d7402a89ef13da180c40a8d3d102227f46ae882f01af130c2f340d5902a08ec4fb8093102227f44f58df91bda279c06a89f501ae0f7429240d7847627dc0498ded13ce1cbc02a881513d637e440889fd1c22149406b8fc5063a4efc04582cf1046418206bc093047627dc06a89f5278a113c22b8deb1022015440a915701ae38fc4b089e30ebe43c492492592416070a06bc78b039206fc06285f30062525ca0a40d580aa27bc40a89eb1bf220448df89fc80ab08ec4fb889b102a204c02a80d5100101562e48321047627dc049881513d637e440889fd13ce035c36486cb00aa115c2278961134e1c1c07e935913e903f6291875f2492085c5eb80fc81af279c2e4823b13ee226c0498d8101ae049c5b5805f0061)) (q (ReplayFast.packedGroup 6 0x16126ccc3071fed3656403836920860b9c4308f349b231c3c402880329aa36cc21d8c1f161a09847b681b31c86389445f85392b1d36260d9881505ca047c1fc472f85561bf4a1383e7179605ac6c4872e9b0b35e43af8c950eba03e41a744c98efe13226bdc67d0b2614145fd4d13860e2fac30c86170eee3c245798d15075e344a6b7c75f18d635863ae91e925d12c4e7e682d516252e3e37b86a3060e48f489081b505aa218c36288b1082a2e3a311cd2d0e6642f229ec53d0cfa364c3114d5b98ee369c46243df875a434c1ef88ed15e609547784d4fa2b2231269fc3ad21aa409a69bc8090d7e15e2698c481008134be73e81f9002e0f7c1004d2790ae0d5c9764bc184c2396c4628f0f0d4606b471a880e86530ca45e04d1399fa18d45684d01836639ea67ecd2f10c92b166c48ebe92d31b6c36f86ad08e5216621d86a30dee14e460f81b3036a06b442c849f158a390c96a42adaa1a0ab2494c2811765230e30b8e750d091e5e3ae91e90ff50dd63cb88c28237098c494894f12d20dd4012811f023633f43c34cff86f60bf417c831903a133f62be843b03f133ee07c875c99c71e147914901860e008c1b48e5b00e20bb440682d305aa15e42bb843b0862047445783e712020aac0db4cd58f2a201c40582d305aa3c841e786d899971df421d8f950aea13e49754cc9885e15e263ec795273a31f2661cfbf00e21b0c6614c998aea1b140da92ea8ee31dcc3b888c4992b43ec22b86d105ea1622647c5ad251d31f63ca8ff908da34da63ac7031a35096617e82f90396435a111c25904452bb62a8888915d931b612c949a98bb446c0d84c53857a1a363fc868d0ff51ffe2a887310ffd2c4e2b3880e8cdb00bc01685c1251d148ea3c852289a72284693866c862f0b1c18b44218e0a4bdc3558f9b20f652940a28bb281f3091411f80f90082134c90a8420827722645a08b130816060409d4c4b914215242a780411646050c1e282bf29fd30de16383190815097612e925c831b0c640c64b558b0213f43b14b4d96aa526a5a5c2f50b0929be0c185c11f562c8c9b749679efe234404049338d463e6c7914931858e340a47ec11f202923be3f2826109e62bca456c919055d221e35788b490db29bc0268a948f8720bc5b98f2715e91ec6192807901b51e8e52b8beb1435061e31281871b291e4e0df872323b5088e2c0858508a252aa07fc01b044603fc0f380410362037238cc3b7176624cc76288fd1df914de7798930898b0b1c5c8842a82970b1c2058b4b199e052c590449b8132126c2e285bd0b5e35744f789f5098a27dc0268d3d13d627d46e789f7130e01544fc804d13da4124427888713ca49c40b68c2d0c0a18046528536898b21b44f789eb009a27b46ae8d3d054f20f430185e7098a0a9a24dc04d13da02644fa883d10b601544fc89e7016a19d42e085ad130e27ac69e828f0fb6126c82487930f463a8c01c89770f621c0c23687190db91e8e3d1852e8f271aac2974719901e06644c09106893701544fc809913ea279c05a85ad13d614bc3818c4a851f02644fa89f7051e373a211c79315a10a3e5ad80b580aa02d4147416382c6234a1f7d50d15e50a9e41e86031bf6013a04cc0990b82171405ac5b30541026602a8099016a0a3e40c85d883fb180c61c40b58132205c4f981fd134e16bc6ae804d1a7a27ac4f7898713da01544fc906920922cbc0b48097016a2ce44f2927102da369c42b8c1506ae0fbc4fb40b593de27ac8458d5d0926108c56e89f0813301544fc85bd13ce0264381852e813314bc04c8b5b13f502662d689eb0b7a279c236898700aa27e40fe80b524e227940268d3d13da19946328095013233cc597871713e20a9c4e2836b0002278c14784998da2069c79882ec851f15fc22b844f0a4608fc123828f00610a9e02a89f913ca49c42de89e703fa269c5a389f703962d34368842f0afe126424d8213016e0d5c82940b593ce205c4f9804d1a7a27ac4c389ed26fe41245978c650c4a025c44680b5167227ec40b89f308da01544fc87030cca269c67982a70d7a27c438bc6a3171a0a0c88342a780aa27e4381846d0cca33cc4468987009a27b44e28a130002278c1e187c310fe27dc3c68781175a501c40588ad116a22bc1748d1311de2314023860d12cd07f602a89f90e3227c40fe87b70ebe31ac4f3871b102e27cc40c89eb08da0a9c4c385d90026222424e8c410a5a189444092e8854f20644f5871913e207f440b89f318d6279c02689ed0b8242344f741fd809a27b438c89f113ee07f44f3805513f21c5c0fa82a70b8216b44c389eb102e27cc3a4846d0d9210bc74a42a7809a27b438c89f113ee07f440c82a19aba31020fec05513f21c5c0fa85c508aa16f42d789871b0627bc4f58d5d209241a48458169012e3d2436889f3034e2cbc2378e1d03f607f415082a7016e3ab238ccc3713ee314c59c89e50e3217142de898713de315660e8e028e3330dc4fb8c531672279402689ed13ce205c4f98b5b13de42344f587190b66261a629d2d1186f206402689ed13d634f461b84930b8a16f44c389ef1aba41a464a8097182a108e4f789fb0cca180c2f387830846013a61bc04d1a7a314c4c385c11aba30da629c9e713d61f6c02a89f90e2201344f680b10bb219d48248c410c72205c4f986a308da0a0c4c04c41809a) (ReplayFast.packedGroup 6 0x203402940c78c32031a0a5c72902950b6e31882da949320eca5649ed90163dea339cd7919f517762ee867280131774004410d8bba0432271c5dd09c519a62ee86688bf717ec4f645f58bea27b22fbc5f713d927e6a6989ec93bb500c4f649bfa86227b226dc4db13d903ee07d89ec820304044f64107820e27b226ac4d513d9198e33189ec8ca7194c4f6464f8c9e27b2326c64d13d9137e26f89ec8cbf197c4f644d189a227b2270c4e113d9136626c89ec92fb21143328d1892a72114332884c912321143328bea906720e44a940358c1200d2027c833009d082e002820a80a7201c02948319062344a3aac8391121052e18c814a87f70fec3aa496d906e3eb23e7c6090f9d101e4228406856b281c15a495f9072369a262c73f098923fe1b19570915320e455447a38cca1e8a082c10514a50c161829100914f20cc755414992be0522452d3d31be903ce2de80f281671ccc05944ef89de33d23f7c71b0fdd228e18a8bd891071c6c7294681860e1a02440c8391f11028639c80a080a31cb402848538b8a214a400c727100121ee4468d0484631efc11848758e422c62438c73929e501ee390807a903b170444140f9848e03e2291ca490a45178613085e090233b1c6fa47f1809a27f226ecb0909b90f1ea2783c68b9349142e447c5957a1372254cac30951128621384a08bdf36742f747998892393227acc391746186430b878115c2417c76043ef8a7205bc47b88f911820054912849f1cea13d43cc83ee8bfb17f44f647b78e0611b47b48ebd0f521eac40847af8dfa1b6a3a4c83b10d11d1e3328aab189e2a7212cce4f1be10746018807f164a23fc0e8405580aa09623a1c0552911070e02a81c289630154258473d80aa1f1239dc055164d074e02a81d284a30154128468780aa44ba32ec0552731196e02a92528ca3015499645d180aa174219ac0550669192602a88a48bdf01544df45db80aa22a22eac0550ba90cc602a8330865f0154197433380aa0cca2ecc0551145175e02a88a68b930154557452f80aa1762291c05514cd148602a85da89bb015452a44a980aa277223dc055103911be02a8748878f015454d420580aa1d0a0a4c055152104fe02a874681eb345457088d080a7179c2f7813f00a5033e24b8282818f05ac33f40ad88de02b4a034099a2424092026cc150132052440c8817009a27b44f989f10cca1a8c4fd89eb0f06013a04cc09913dd02b614187ae813303d44f280c713f61edc056873b13c605244448fa501ea01341028b5d138a429c96580992aba2f4c11c8d8f0061031e444884e815b14bc3ed8149111203d41d380ad1636213c063804d13da033c1e385bd13d218244fd43c78aa2222434b8c93017d033e33289fb0b9e2132063c819009a27b41e38055019e02c433289f113f227942e78d3d13c6279c4f586a307c611b46ea80c718ca328409c82d90c72416464443c780aa01344f680cf016252244fd82952aba27a2067c0cf06a3015493989f8819f0154067866513d627c44fc89e50b9e278c4c389e70d46303c1f1846d018e37546328139016e32848a4863905b21c5c6058e1c819f1994406856314d2281450e835b109a178c19f40c793ce2fbc4f540ad80aa03d43db88891032052401e865b0a921fc434b869d015a031c0c285d7241a00b42c492211ea221d2063c7b71112196c07a87f1018e033c6bc875d19f61374a0a40ad807a172c05681852a02483474c941509ba11ec29540f5911203d41e3887b23e20d442a48697043a12a21a8c05506a203d440b91f10a921edc444814920750d4607a91f1058e40a207ac7b70eba22243db8fa501ea196c39d814912ae205c40c804d21720afc32e86250cca216c70492a90aa2312c64885810c6625b440741498f6e0134a25875d029222241a887d30a4603d47d285210cba382485c8c4b12f9148e3db814906a221ec4404351829222243db875d28960134974854921720d448da804107963cfa1a8c14911121edca2592e90a921d74026854f09c620644ac8817098621fc42786250d0e36c442d86330cca01344f685e713ce27ac5f78e5e829337e439e944b048a1edc3ae81490796010428b887125d1052602a8df90e7a29c4a2587b71af21d7407c88190a461b2436887310e6600841a8834f05de0e1417a81491b0a1742291cdf90e7a29c460a866528961edc6bc875d01f2206402689ed216613f4291834f00f2205c1ab9415012a17244268ded150d172660a8819009a27b4324865118d6158c6d186270b92319453f473da8961edc6bc875d01f201341e1888b0fa62d4c07a83510e7929c660a866510321edc3ae84c30d6e01344f6885b0e9a1f6c57e86330c92179c5388dad00ba2f342ba4afd80aa512c3db8df91af21d7407c8c15103231ac6b785d910e216041a78afd09fa43ea6fcc7b70eba0134a258df90e621c7440c89ed13ce27bc4f9908d13d537e636591250d9137d602a89f899f733ec3af4df180f250526f6d06914d11cee444873a8ccb19944fd4deb8aea15dc0368fd8932f015445289969ba718ac6fa4dcf908220ec3764dc581da0d02154c1a1055108461088dc680cf019c5be4dbb9e92360228ec5290a3a1a626d8cacd0b0136ae57d9038999b26c45198ccd14c9347e68f80309b4f3b5c4484da182ca0ec41f14d9faa6e51344fe4c5d98ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1e43d881bf23ce45ec02089f52546067e26f875c80a337d4509813b038627143a1830107ea31ac43882970e7e11c400d82c70452067c3e987fb112e151c2a689fb2a76014401893b302fa10241bf8c5b13c50fd63a181c31bea284c14b83010e7e11c400d82c70452067c4e29155246a33bc1fa429788e21cfc163829706461efc02843f587ea11c400d82c70e7e08a40cf8b690a8e01449d989fb069a109e00089e287eb11c400d82c70e7e08a40cf87db07ae39dc5e2841319f24ecc0bb8b2083cb37d450981c30e860794163873f08e2222c1048bd115e2333a0f2cdf5142604ec4f786eb042227ec332874303ca05f44fb81c3092627143bc89f110e22b7401889e909d2157430187790f0244fc2ba802917ba24f400084410aee001489e41e583ca084659c874283cb1bac09d81bf13ee070c4fd81e515ba43aa0f2c9ef0dd627ec3018061201227a20dfc13b13de070c1808d3519da16ec04a906913d504ee6fa84270a8a12d410881c300361d0c2e58bcf03060c040f2813b014a010415d8480827707946fa84b503861d0c1808211084e152c09d85cb0036060c0728bcf07ea4b7c39c8799044a06fc9f343f58386006c2e583010e86060c4f58df5084e152c5e7809501ca118c253878b0062021c93c89e883cb070c3a183011bea12d410884270a9604ec2a2801b0b962f3c0c181e5008202941fa8557092207ca1fac1c300361d0c2e58bcf1bea109c2a28301030612d4108854b0276079402080a501ca01841fa872d03ce12f43ab842f088e27a49c6857887eb070c00d87430b962f3c6fa84270a8a0c040c184b50422152c09d81e500820294072806103e64b7c1fa8e4d13d24e3466441e5803600ec0f2910f25be16947274427942612d410881c300361d0c2e58bcf03060c04213855900760aec0f2910f0822393c44c92df0b4b11f43cc45598036172c5e781831b9a055c7b8910e8aaf172c0c1801b1036079c23f8757221d109e2e5801b0306039424082c10aae4b7c39c9129097e08942608031037e109c03c455791321a82240c22708221ce444c92de8423172c18081c300361d0c0c180e5179e055488784810aae12fc25c8dcd0e7219547b892df170e0aec44c92f30421155e0e187430602152c2a2804105762e1c108c227043e1ce489d92df11320842240c1c30036172c180874303062f3c0aa910f08fa12042d28e4f00822e1c15d92b5044e06fc25392df11321a7a25aca1303861d0c5488e41125a17cc23840e1820217ea051c9e90386284c33a852d2376028c01e8559003603840a98c270bf50386509858d01c2025498090690bf9028e33a91bb0a5a27a44fb8a130602163459a80a30a3612d42e889e7184e1bac2fe89fd19e218c42f58ba2896b028c28d89e90a5a19d48dd8b350386284c00d80e193d20c0461386eb13fa18c4341815d190a17f2051c9e90a5a19d48dd8b350386284c3a183010b1a155c2ac8041014600bc00d82bb1b0e455425a80e119e2309c2fe4d878cea15642ab84ff0386361639c86c8966b163433a80951aba398a187c563107243045708fc721f23a8c59a427b85ba0c2c2f74235a4ee0d3a0fbd3e117a63a0411a928e832f00dc35585110a1a304c5be875904f6065c1ad83ad03c20c3c0fb83e09aef27742fb428b85160a64346497ba57a25ea69ec3af11b50b5e16b8e0a9a672b844b64d19897e149c8844d1382f62c8218bc8a1062d343638e832c85270afc14987fc9a0b041c32985f699f71524327869c99eb041c1a746b386661032358c6b10d6533560808cd199a22772630c6e900812f862a88c60967f1ccc45082c702f62f8459f4c8b9646153c70d4c0f81f617f2605c6250bed2fae2a885cb1f411ace3598ae897cb10bc6314bd991420b1415f8031017e060434d4af995f21bc244fc71d113d0c0e6358733058e0c0c36447c185f20bf40e583348e9f20dc407874f10c91ec60be87b0857b1c8c3e081e9057a1bc43fd84a10d912f363998bbe96f71ccc7f087f905320a4c1a6451990b6213c2ed85190c4a529228cc733177e17dc4ee84290be90fde7a48faf0e3a4af492c8e5116f60f041df8b2115f235dc28c8caf07ee1fda5bdc71d1ca2343495e86f9069e003c5b04b3b8e4634ca593cfc920f52c764ee9414963727742fd4b1985f20bdc0478a9a9613115c9f786c7039a139a57ecb7301e92bae56493e0958718ac61845358a6a44ca54dc35305220aa237dcad1122620dc3528b1d17f2001420e8c1316fa1bec88347b38cc6197c02047538bea52342fd46679bae322ca3185f68c03375c27e8f51287217dcac08d870252325a2e1c5c516f5108e41b87531b8a407a1d5c667137a1c6c51f43418c022a6a12ac76d0ed605ac2e18af30845059638a8ba302ca14e46c986eb1c2e216c8458469281e1ecc142911e82bf11cc4a089451162077c45d40ed875603b441e8341067e0f841f18255045e203416c815f02722f942f84abd8d56416497a47a18d561e8459d4aaf8c12157470f4aa98d921b4439c8960953718148624a9194263e0c0e14a71a3ce01021e2c1c3111a0f1415d8a6786023fa450942a78ac60a9a0ddc4f30fc903fe49684830036154425b82c301fe06ec3fd81b101ba2c8252ac04d1b011bfe0bf869885671bfc66a424d849a0aca105c6fb041518661698aea80a7) (ReplayFast.packedGroup 6 0x2314484814f0d0621a4570852d076e1fec0a0872913e6529465989f513d60d3411f824500621ecc0f2c4d90be9053e6fa86250c6e17d47918f8b13e503de4f88df514260c04006874303860b1c68189ef138a102420983a7112e19944fd8b8916ee3bcc3c2897d13d63c8c55b400d9bea27c44e28a1303861d0c00680f713ee1ca44f986a3029e27bc340818303ca27f40f586651142060c5398625041a1a7472a85b90a924e3493b907e83d722845a083810a9e4e7c64990f709a507963a191f10a920faa0a7c1e517c61d0a07bc00d00a2279c6fa89f10e1e271418681c303ea1d0c3ed82050daa053c4f78539259e0e0464889e31b9e03dc2c6881713fa2dc48058f7f11a2235445e8943002a127c24e841908f103de4f18dcf192237d402889e7138a27bc186874307ae27ac6ae8ba31dea07ac4fe86eb0ac641a4472862f0be203dc4fa41eb96e2402c7bf8e74801b27c400681eb13ee4b7c3a183811922278c6e789f30d4601444f38df5138a1d0c14b89eb044a27bc42c89e903263e12112c7431132089214bc80f0b1a27cc02889e71bea1d0c9c68193175e27d2112cdf514261d0c0c185b90cae1a6c4fe86251e3907ae4f8800d13e61a8c02889e71bea1c3c509874307ae070c18087db058e089473b90d916820e4c29684ff0ff245543c680110db211b44f58e1903d508960e18743058e37d44e289fb03ca27bc34088a11a7649dc21341e593f619941ab89c50e861dbc4fa8001109a278c301925909b217ec0838349027749243b0400d93e237d450981c30e8604ec006818302ee10044f7822516422d5a006c13b13e237d450981c30e8600344f781e5044a2b7c1d381c30e860b1c028938503861d0c1638b910ff227d43c687bd18e627f2112c05113ce37d4008870f044a284a0f2c05113ce37d4008870f14260794112c9f70a72127c217843b13d21624068858083cb1d0c1ff89c5112e27ec000876f13c627d45c89258801b27c40288df503861d0c18081e5057607a41109235001a0a5c5488a67044a27da14bc03f05321bc440d8488844b1d0c44c92ce83cb27c43a181e51132228496841e58276004402889e71bea27c43878a1303861d0c0f28a91058e34ec02081590d3a395429681eb93d210ec24f41e593ee053e4f881bf259d04ee4f881c30e860c043a583fb0e6e0a7416382c107fa27dc967813b03ce0894677814f13de06fe4ab8742829f37d44fb805113ce1c3c29c8767029e27d209dc74313e237d44fb92cf070201444f3870f049204ec4f7853925a6053e83987e482771d0c4f88df513ee4b3c1c089e319222d0402889e70e1e284c180881b13d601e42e089e9271a04ec34e88170a5a13ec4fe85f50c7612cc3f2878d0eb904ee02889e7138a189405f89fd107639c440788691ff201a47468ef880f3038c5e4869a80a337d450981c30e860c0400d8079029e27cc3968051037e0ff439b40519bea284c09d81c3029e27cc40d8d5d13d61cb403c805113ee27bc0f289fd138a0c343a183d710e23d244f4815f0cca27eca9d81eb0cfe3c443ce879b20be39d20afc395197d053e03c8df500a227dc509813b13de07944fe81c3138a1d0c3ca815f13e21ce456389e918de053c4f58a492626278c1c089fa829f284c0e1801b0e860c042dd814f052e04bc3e6414f814a05dc4b2814f0cc6056a0afc9ef092637d435b86a325be2d041c08c9113c620ec05189e909d6357462740a38f2a1bf436c880f189e157c2ad85610a2218dc0af40799bea01444fb8a1303ca27f43a1807902ee05f4051881b13e61e5414b885725bd0c8e3d985f4852f1bf450985bb0386006c3a183010e720284726919b08c6010415d8f03044d028e3a18df5142601e40be81c3052e028405142979bea284c09d8d5d13d61d0c03c817702ba01444fb89ef03ca27f40e1801b07ae0c044f8867f0d0614b4299829713e61cb43a580410906215c25f85c52a750a5e36a879517162cac51a8cc080f337d402889f7142604ec0f289fd0e860f5c0df89f30dfa1e5414b89f10d4601e44f58d5d15ad01e6028829725be01e46fa8a130386006c3a183010b76110c07283230017459c00543239bea0144509874303464b4a14bc0791bea284c0e1801b0e860c0439c80a107da028c2dd844323364b5a051c1c30e7237d40288a13027627bc00d89eb1aba2b1c9c680a31842164a0dfcdf5142604ec0e1881b1aba27ac3a181bf08c6171c2cc85c51bcd06fe6fa8a130386206c39680510276006c18081bf0b8a443c01e8d7c837f07946fa8a130276070c40d805113de27f44f5872d00360c044f4938d01460a5c74540799bea0144509813b13de07944fe81c300361d0c180885313d201e40df872d103627ac9c685c701463a2c2318297897602542178c4319d906fe0f28df5142604ec4f787430386214c02889f713fa27c4087801b138a0c341eb830113e619e43ca877d12922e2c3bd8463037e27ac6ae8cc110d605041408ac4837f16ec0728cf10bf60e7c8dd84b880f337d45098743038601444fb81e513fa006c180873907da01e44f983230dfa1e5414e87e50a5a06fc4f585bb088612fc0528d30837f37d4509813b13de1d0c0e1885313d227140f289fd262629b203ccdf514261d0c0e1885300a227dc09d89ef03ca27f400d830110361e4c4f580a300f6)) (q (ReplayFast.packedGroup 6 0x29948958a0489b718ec835902728fe41f4508437d89b60df22e8c9eb0c7635a22d2d44d20d629722c9c9ef2a6e513218ec08906390f767e5838708ae0f742c44559969a00c228ec4d90ea506162d68581169a3d443ae881b0fae4e0c0c2851c8aaf26545a889a28aa714bc2c24311945e0c444e1431d88a20c722a5c54b06a24b6caae8d5d1c6631044fe454b86a24b6caae83010a9625aa2a6c74913fd152e1c38fce8a8b557424e4531830617047d5451b828a450a0b3c167218913f62698d8b0bf617dc27e92b689a716142c4868909fa17d225ec82318cd12ee36881a705d912e63168ad0896b00c42a98584870300bc42b8381017d129ea2684a710ae2d041c080bd10d2219c5c486250bea1364a34881b09690ade22382b6896b162c8178a6289673d442c444a790b612762ed884e8923137c2fa433d867a27d2110c21f04421cfc00f4481a4ce4f8223cc4d90ec5110e3398ad888030dec0cf909324ee33d402043fd87ea35e44ee43fb9f161d721fac4e10eb90d2e1a5870680171cfc4388c6b006205f400541bf82ee06fa1f7c4d9284502fe0cf84d9243a17ec2fa8153017d0fb626f9276841308241f5d3050be90f16a8180410ca617d21dcd0931af21d7426f84e109b249dc02092591a150e7e3ce8700833f1f240cf4297852e1d72156c75d240a0a5e26c803084134af45df8d7683d714e415684ac81cb21945ff867c817f01041218734801716ec00d80bf037e0394020800b025e0fb20e1c0fb0bed06fe05280bf8b76110a028c01b0e7245da006c743038637d4509800d017e27dc163873300a227f4445820901ef222c1638ccf1a762d0a028c1c3001a02fc4fb87330e860b1c02881bf0cea07ac3c687fb1c22070c00680bf13ee1ccc3a182c703d61e343fd851b037e19d402891e90a5a03dc4fd91850be907ae6fa81bf01ee27ec0e1800d017e27dc3a18a1306020a5c0f583a71aa90a5e07b89fb1aaa37d4509874302ee01444f381bf01ee27ec33289c5061a0f5c14b804104e600044be87190c6e219214bc1bf01ee27ec14b89f3103630444f5429780a2279c6fa81bf01ee27ec33280bf13ee2714186874307ae1c0c637800112fa21940a28719050230344fa87b9033d07ae33282c7081221941ab867513f619944e28d5d000221344f1952324b2115c70c41bf9bea03dc4fd81c3001a02fc4fb8743058e2714509830113de340c18b9259084d03de42d81c3001a02fc4fb87330e860b1c0288df5138a284c1eb83011cee436469d80f713de1a040c181eb1a0503de33a8e10817f01444f38df5138a0c343a183d70fb603dc05f89ef037e27f410889fb052e1d2432889e2852f1d0c1eb89c51bea0c3402889e701ee02fc4f781bf13fa08444fd902f13ea513431288570bea13645a04211972a14e441782bb12fa1e046aa86370f3a230c76041bf9bea01444f389c5017e27bc29c830d0e860f5c375821113f6180c0fe897d0f021a14316877f1b7102fe6fa8a130e86060c02889e70e2a271418081bf13fa0f144ab89fb017e223400089e3078610342088fa5053a0a5c3c692c4837f03dc00689c5038606fc33289fb205e355443489f50f1a1e5431289f30e4600044f1881b13d618ec9028d2d02df00c408085f681ef1d0c07b8957001a01444f38df50e2a271418681c303ea1d0c1eb89ef0a720e7c61c8ba3023a04dc0b783ef11f227cc4608723002a3d821cfc9ef07ae35740a782c1903227f207bc05113ce37d438a89c5061a070c0fa874307ae19944fd80f713de14e4000897d0f020aec0a2814f0772500449742bb83fa13d437640f79bea27ec33283a7001a2714509874307ae070c180818301ee00044f182c1081a1fac204888d057627f43b4886515c227d43c6879b176604cc0a08041072a2abc83b89e913d6170414c439589be0df632785f4858337d44fd86650fb60034509874306ae496486f82c113d2413437584d913fa30f43ae42c18b82093214cd28f010e3f42126c37d06fe4a3a07bc1451bea284c3a1818313f619941d389c507ae0c04000878113c603dc4fe83b90dd622344978d17081a2bcc274925881ef19944fd89c50f0200040a281c303ea1d0c1eb80f71efa09341db8909123103de431885b13f6271400089e3028a18946fa8a130e86060c1d3805113ce1c543ed800d07ae0c043f290df0a622ecc139828101ee10241ab92590cda27a482681e481ef14b44fd89c50002278c6fa8a130e86060c02889e70e2a0a5c07b89f30dbe11b44f585b90d310a5e1ff869c81ef03dc02087c90ce60d3a07bc81b15b633d2006c0f713ee27c4967800d10ad053e31b863510c2218c3f2950d1efa32ec12640f7801a27c43a180f713fa01344fa8c05259103de6fa8a13060200343a181c3058e340c4f789c5061a0f5c602866513f600044f182250532102407b83c12a460a5c0a78101064d0a663a183d71bea27141868a13060200340e182c71a0627bc602866513f608940bb817d14ea053a112c62b0c0614da0a7c9f11bea01444f38a13060200343a181c3058e340c4f789c5180a27ec332830d12fa0f5c3c1878515e623dc77e8ec5044a053c5394297801a1d0c6029249258508964f88df500a2279c5098301001a1d0c0e182c71a0627bc4e28c0513f600044f1830d12fa0f5c33287830f0a2bcc47b8efd1d8a) (ReplayFast.packedGroup 6 0x18c095862502a7206ca93412b844617dc2fa85b3096503464fe80d1025604b4a9b85a4825f054c51040d39e6e3edc88c40d181a2056c4fe40d1825615340968063109e215c097839b192e09a413784d30b12160429780d101a61d7c3f382292831056e0958a0702b616247a895430be9056e031812d0e86199c503857f1ada2094a9a82d11a4d04ae2a6812d00c6062442b8b0107160ff433489fd07fa20e42d2872d074e1e346bc8203025616142c4852f1ea213fc439949f048a0d2424694150a5629c2095cd79036214bc0958d8b22ba3e9c2c0815b1ea213fc439949f048a468a1fec4d90bf609461fe8107249106266fa89fd025a062412885850b1214bc21780b1025a018c3a185a510721cb443189c513ea27c435289e70e1e1b1442b83570b260b846ea89ea84a30184096806303121d0c2d288390e5a218c14289c513e227944f789f5211e34cc4f38e170f4a23143028bfa8313018c096854d0aaa215c2ab85850b1214bc7a8871915fe17d40c4810713ba167431287e92602094492685a78e52169a2abc12d10ae0d5c0318557016201843a18d5d0b25169e0f386f08b2715144fa886910ca2b843d289c505ce203416a89e513d60ec464485948aaf14bc6c587190b01155608087190b121604043852e8a9b04b424e454b939e18ec4674545900e355c6a9830705cd04be09781290a3b16247a885fa89fb0a84835883916fe2982096cb5b0259058642089e2825b05840968063001a0f740c28c911c7a4a1a1eec063138906162e1925682c32d8c6fa812d0b82018c0b08f2d1c32021c1ee8857030a328c1cd826909a6210c3b18c9f09c6155432686992ac617da269cf510ec50f7609681611e5a0184031800d07ba324426989e1145e2fdc50b44d387ba54dc0b08a0709a50f7609685c11ab24b4a0b0c9fd025a17040b083dd1ab2018c42b8ca31086170494384b50362136e11e875f0f1a2bda1eec9fd02c204b42e081852a6e02f46b686251cce088e7a985f4830b215c58085c118ba091c5aa4161825a170496989fd1ab21744333412d82c216f40c288950aa23ee4350812d180d06166fa81610b7a018c0c28fd100c2088c4fe8c91001a2bdc40d8e931cda0b9c1ac89e2830b27f4031818502c216f400683892a6e27dc57b906b223e28721c4c5850447215c097838922f2088a0c2c3dd02c216f403185851b1617ec2fb84df0c4a194c020818513fa02f46b64185830a0a421eec1610b7a018c32a8581051316146c5871882c32d8c6fa83dd09b605847e885ad0b020a2442b8eb108ae04bc01882690ec6327c271428980c2007c0318331001a215c1ab812f22f248d440d8205051227142d382ec82c3136c1ee885713fa0d5c031816110723244a9b8af720d61e347838a0482c300341ab8b0109d205844fb834113d613a419b88390e9a158c860863b1f8e1e34142839f2612244c4198f470eb9058641c816720d60a845bb81611439136e1ee8063001a4b4c32a8fd10b5a01842c0845710ae0d5c5808c91140e54dc17389e109a7206ca3643dd80c60f7442b818513fa02f46b68af70c4a1e342fb875f025209a41cd44b39b1612ca1eec06310ae06141ccd53713fa27dc81789f4863b04bc09487190b11061658084fd109d018e4f28df50a96215c7e583dd030a0c740318c1525b62d6c969874d13de27dc4f586eb0c4e279c846816482a72a241d68a0880c7215c7e5818525b6134c1c395370732213c2ed865709b217d42fd815300c50e6642b83872a6e061496d84d30cae215c7e5818501120f741c385450732162430085f50c4a3c2a269d55d03090f7e1f083e307be4aac4d143df90d2219c5bb905f04f2236c0b6816b07be26221ccc6670a3a161204bc09710650e5e55683ad142105861f0816107c5059e4c8906b134505860b081668683430c5228a6b08d218e468342a1955a41ac532418590ae3f2c1ab854b030a1bac60a8397054213ac4f289ef130e27dc0b683e71aba27ac6168563209232941a042a1830a20641cb82a103090e5e5ad8185830a215c1c38681030a136c42b8fcb070e54dc1ab8df50a9613642fa862513de1d2c2a68d6b15ce0f8a0c2c85707320e5c079885709b6134c5b18fcb07ba0e641c385571fa2358c0c24557aa6e399c4fe44d39f960e1c26c875309a5136e42b83872a6e3f2c1ab8df50a96281c26d855709d627bc3a58d6d1712017477689908aaf136c42b8387140e54dc1ab8df50cda164c2ab944d216a28ba336c54b1bea215c1c38fcb09b619b42748357103654dc4f7873f0e9728bc85a89a28e7f281ca9388671fbe18dc61a83e107c605ac1ef466d8a5e19b4333c6670b09136e5b184da8d131e3456d44db90ae0e1c503953707ba136ca3692a489b7206c42b8fcb07ba0e1ca9b835709b6134c34488a489a7134c42746899f960e1c6b186670ea6213c34484d50bee4f849e58bc3007649aa39bca25153229fc4dc8c5513311cd61d390ff2a6d1cb686088650c56297238cc5fb1bae17da33cc5631072169431d901a8a13297433c850889b7136c95246678ea6199c2c0470193d630a44f346ed87960432340cd9f13dd164e2c98a888cff158c9bf46798c4e18ac535466daa6e195e2d289fc8cab17444fe462f9472297c8468a8a8bd7409c735886489b7136c5138a1d20fa28a226dc4db14c6))) (q (q (ReplayFast.packedGroup 6 0x4ee4e289e501df308c817814501dd04b621884c708ca1092068c67500c621145cc8df526221d0c95280d1100e20e441b8d57151a28f45508a511cb6332a068cdf526221d0c952812d01a2027c2ae813b101639a4352889b0c76377c51387551b32396c579413b901e122c60f82e11ce10346988874301a21a945138a3d154229444808cca825b37d498892a514462a3451c8a5f151e29343b58cb11bbe03be79089011bc5034610d848b2642307c21d82611f1e51742ad84f919864baa04fca5114a641f452340639bea2794031809f138a216c096874301a2054c09d84551e92305407786d115ba2aa439e81a70ebe1e3457d813317ea28345048a1113520aac7de81fb0a6607745d8837881df0344031812d0e86027c37589c502a604ec60a8161030e2b745038f4908aa1adc4f182d106b22fd417380610b0e17143958e230e6e1bf457786ab16661db482d856b01dd058656e8f491542284454c82d106b22e5c0308975124a05820c3cadd140e3d2477b8a09150229fc1ac8b97166601842b1892514b9061602689f68277027c40c809f025a04ec4f786eb13d6189c33f4165893616120b0c56314c9054e068809f10ae2c0422b849b0b0104ee40b809f8276054c4ff812d145e018c4e48743013e0b44068854d0e66215c1ab818482a704b409d80d1109e176c0a98c6b1431054e09d812d01a2213c2ed8165144a2884517806302a631bc6a2878d144e35e442b8b0108ae188a0a9c13b025a034442785db02ca28945108703145e018c4e4874302a6215c6ab8a271fbe2c048ba8c0d294a304c140814508ae2354233826e827703442a68c6b04520f74068854d00c604b409d816100c604b406881870e863bdc5048359013e1ccc0c2cdf305c904ee11483dd01a21534031812d0276058650b93dd17ea1ccc6f9413b80c604b40b083dd045203442a6885706ae04ec0c28ca30512189433187b3056a49243af8239096a16cc222428999460d5c2fb85f50252454c8e085ab0b6602cca9b8e3f216a26220c2c743030a36848138a0d140228149498703196611b45f78f6b1e6e20242b387a90dba322482d911884df349c12ac2d31a8508a61ee80d100c61d0c42b83571602115c24c4161825a03442a68e51034e0f740b2816117ea285c504818790723aa20b2c0d11f5e495a0b0c71d257a39447d78f4910ae0fa4137831d025212d487987b50bee167474286f0825f0ea47cb40d181a237d2077c8b1115e1cbc69540d193e227940778063192204bc096874301a22714375856d030e1d346cc89ef26720584402856b0ad205920b0c6eb02c2203a0c3c0ef00c63244097812d0e8603444e289ef030e366437585690ad615b44f1835917ea366c17381ad1c5622dc48e88e304523e144bc422982d63d020c3cc8d140e203a0b2c9e306b22fd417381ad1c5622bc48a88dd297e17942f18c2d1f31056e28f84e281df034440c80ee81eb06b436240ef81a2018c077849b01e904be40b80d082170da41fc40ef9bea279406880ef021627ac375856319cd042e09680d100c630543a181d301de27bc4f586d5182a1bac834908b13ee279c5d1816508d204d412a40ef825a3572068c9fd1bea018c09680ef021603447fa88390c56206c77b8a2114fa28244e9812f14fe1a8c40785e527d90346068810b0b5e018c3a180ef0b0a01840ad8807107638ec4e3415b82b603bcaa1415b81a2042c79784470b5e1614077866709d617dc02d84db1569042e031812d01de0344249810b1072152c2d2872d290a04bc142815b13fe287416883b52116158c751880f11aa1a8c4a18ed282b70a144318839204e2204502908b0ac63a8c7db800302b60c3a085c063025a1d0c07780d10ada21140c288cf030e201440389ef107628144ff8a0b10ae16546ca8d9906ae02547258cab05ce05740b691c700c2042c4c4418780c604b407781868447138415b4185aa6a20ec0c241879ada0616312882500ba54d42fb83ad253103be4fe80d101de16bc03180f5830a0e22077c0ef025a03d44f741699f6e2c4a001c003083a369207ac12d00c6169441c872d050a218c19b80d1092627144f889eb0ac6342428d8fb716e600e44bb80f50e9a213c2ed87db02b61eb207ac83919c227d441c8563061e000c07a415b8d462c4a07ac4c71b4903be068812d00c6054c0c280ef0b5e0a2479740ef825a03440a980ef0276075c068849310ca27d43c887a513ca15b442280f5129e255429e84e924ad054e42785db025704ac42b413b825a27ba095c3fd160103be0318857160211440c340d193fa37d4068813b00c604b47fa8743107218ac77b8a2114fa28244e9812f06b20cfc88283e301de17948698e8d1b8103466fa8063027603440958625001a054ca9b8c910cc621a405e88cf24920fd442b8b031a4d054e5038d6c827727f40a9812d027620e4068815b0b6637fc0b441b194fa1c3c51b416990ca1e346bc8c5c82b7018c096813b02b6215c58084e913de1d0c4f3898713ca05a441c816d1d8a03d40d84153827620e40ad815301a106c68ad88c482b704b46ff813b93fa04b406880630256198c3d9813b02b637d209dc84f048a176c09d818989b2495a0adc063025a1d0c068812b0c4a15b4422815b100e355c6a989ef106e2a346cc8d951c961984796806110ae0d5c2a2415b81a2) (ReplayFast.packedGroup 6 0x52441c870b20d500ce969874d108a27dc10d8169173200cc52f89d50e8643040a486f515160274075810b1e1e0d9c1308caa821713dc27c8c2a813b501c855855b1bbe3c8456888d504aa203c35788b11d9a2c1427c8bc080672e640b4821b13ee4b4c03884930cea1c2404e89cf0e860a7c40188071072396c0a48a610db24bec01980370a2214141fc886b1f7a1f9446b83d929cd00ce97d87090db2042c01983b110d604e41f282ab07f2235c49f81e1000a11ca085d2fb02164a4c323895d07f10a7e384886510ce3c847a683b1056629844ad92fb1f36441c0d9829f1db90ace3be87090daa05242ae90c315a222ec46a894508ee0acc4058e8d1cb63b340348af30d7e181c2bd42b38aba203c12a8437084a1b142ef8c58813b01c42498675218242ac0a482b3100e326c3a18071092619d4422809d13890cfe26c8500813b156c384877d1cb623241bc92eb11ce428c5f68b0501390ace855855b1bbe3c8401c88d111aa243c4a783f9004a3efc29d84371f7a1aec40782a304aa2e2c4eb42a3833207820b4c21b13ee4b4c03884930cea018c26e8a4d148e2e644e687430efa4304855814901ae293c36c92fb1c5205a4403810b075e0a8c3f281bb0dc9042e4688d89220e042c82d416990ca3c842c78168843727dc19b92d300e2124c3ca879b0f3a2e64068821b14be2a2c2ad8149107218ec774888120d6000e45d800314b5086e3cd8795092619d442287090436200c402883910ba217c0a48a611d260f1c800877d1dd2326c64c88c9086e405a10dc79d0f361e5410d8a611d260f1c2ad8cb111a2330c1fc421b8f3a1e6c3ca83370e9a124c0a48881073e244c4f58097910241ac31d8096834310dc5694189943a22145124187901e4324594407180e237d20a4c2b30312194c3279205052e01041c58101052101c64fe89e5029254dc0c38071029227dc1378ab910720ebc1d8867500c627a44f388650c7e232c56888d111f62e6438a8439001a271448088c5218a23bc1b3821a830f01c40c3814913ee54dc03183af075a0ec413781a115b5086e1f3957f05d9068613783a70e9a1e343ca879b073e35e43ae8673240a244c98d8b6d0da21b2442b81cf16021c8c274820314c2010c4194187829227dc038821b2a6e061c06881d30b1a0ebc1d88675108a27c44f3843b034219341a482b310ca27cc46d86a31f25086e4fb81491572061e1d783b101a2018c0c341898f961f240578188830f061c4f341a1907215744328fbf0c7e3b2a0c3c9f113d64e3421d9111030d02be3298040812f0ad405780971cc505264fb807100c605240d08c6910ce20e413789e283431e5455b878d0ebe1d7498d86d104ce215c1ab86c903421e54706821b022221a4312833f20d6298463389b0867f0fd414b8307937e17da10dc26f173241ac0e7872314c10526038821b060e31a4433886b1416200c41c862505660e240a4430780e227dc10d833f03a60c1c634886710d620e44f18625071304ec2fb84d909c203e44ee8b010b6e35e2183c675108a31a443388391936278c1a48a33200e42ac1bc9001060e2e644e54379a18a1df41b4cf730fc90d2664d880508762904586433f80c6293419f806328ae219c43588390c4a04ec2fb849109b203e40838b01069a46d4020433f80c628c4523919128ae21ac8608a4f0c4a0ace0c49205056506263e587c90082041c0c485fc843727dc55c821a856b1574724421b80c601c44fb89e900c60ad410d89f0856f278c41d8cb08437279c4f589e31076086a15ac9f10f1a0ad44408133240a0acc14b864f07160404020824506a50ad63ce879b0cea0e7c4f382b5060200349c6838705f2018473842b591a2211415a843b1242234415b855d1f7e0fe215bc43b205620145868c9b1f7e188215ad00107f10ace2fa84d909c22c040188d770202305a144c2471a1509be1ca8857078a13645804229831204ea038c07113e9086e21d8b771e42156c65881879f7e3b2a038c07113f9054e305882080e301c44fb879115ed01c60388df4827719342fa407180e219d403189f702762a9c5138a3d14a2061c54681530aba10e444088391e422e644ec87431202430c46588d5218a2bd447d836707ce05c47b68be9086209520c3c063027629444fb8a3d144e2a9c33a884517322764480877d199610e4440883921862bcc7908ad0827704ec4fe41538c9a054a09dc9f724322e64038806313d204ec4f341618a763ef209dc063184618940a98c230c7e1dac41b813a82a7215c2fa85f716020d2498d810709a2135440d80411aee3784077c46f0d91034603189e880e337d44fe807113ee1c544f3407180c62e642e88071020a4e1c61f94690e8651ac0688a3314c629843b588370d563e4c07740d1a8d204140688803106e28f45d68a9681a351a4855946b1e423fe442b8b0109d2054c51e8a9712020acc0688c7c82a73fe48558f2111aa2b443b680ef15e628ec72d940704a903467038af480e303440318b990cea211403888071aa620dc6ab8743147a2a845288a631202215c1ab8b01195613a40d386d10d9610bc3918c2b1376381c975407193ea27ac068806313ee308c8178857160213a41ab8145173227a42ad8ff902a6272c50c87430eda3c845688af31f7e01c421784ba82a7018c4fb8857160213a45cc89e91ff2)) (q (ReplayFast.packedGroup 6 0x2e640c482dd00c60a5c4f489e500061bac2ae89ef0aea15dc21b89e31082452440c8d5d13d630b48658ec90d9d0a5e0c480030dd6018c5de89e884ff205c0014201831227ba0ddcc15000506265ad8002825717fc00bc62b0aba20e477991d103ae15d42f38ae11dae105c747400393fa279400b812b03761d343ed800300c627a4440855d13de18ac2ff91d1157606220bac83913d227c44f7855d19be17fc77991d08257018c0dd801702ea04ac100800313c638fc3998bbf23721b242248cbd016626fc2fb8625299d08064278257040231e20bac1751be904ae0dd812b002d09be12885f6849f1a8c37b8f9b1e9a0acc46a82971ce505d64fe80170e9a06ec3ed800300c62114127826f04fe54dc4f489e50e8627bc0ba88051076282c14f89c682eb2bdc68a8b7713e61eac56889e3122205d44e2427f84fe2792159c6a30dee45d47a69021101d09fe0318003049e1d0c00b874d03761f6c422827f100a201c4f782b310c227144f489f104d248f40eb8e248567000c13f89ef100a005c0dd824f0e861d343ed884501a227c44e2829f9b6644841348e2484ff005c13780630006093c3a189ef1a2a27a413f89f3075e27148ba88d515a227c413486f70d463d347438e73101e0a5e0da90ef04a909fe43388690f1a18941fa8d791aed09be001824f0376005c3a687db0daa1ed43af822b04de54dc08889e519222bdc13f8d15249e09e44f19105138909fe5048b4913a509be00b81bb0f6a1d7426c83f504a2424c6bc8b01069e2de46bb424f973204445cc8d6d002e18940f2958084031364ac04017802e37d20ebc611134106262ff862b1072257c44088ed0aba093a00bc9f513fa005c41e800300c627a40c489ef0c56549a0c4c55d037606240018c63085e2ef42ba401793ea27f44f2800303ae27bc41b826f0e86549c31b8635031203444e289f304d21e7c78b8af711aa146446089a70e0a304c7aa8e7306ce381c0d782a505aa08044b183cf002d09be0eb89f30f3e2e6457b41d781a206ec0c480031ca2318c0d3842f03ae09bc40d89e50e8620dc68a8d5d10ca2b844f589c50f4a3a2c5af8ecd191109be40d8003106e35745cc8d6c831306246fa425f8ee21dcc3528f4d1c6a203c16a8fd90af20b84991420b8ac2157c462909d127e38d4594820a831306244fe424f8aee011c7d4422f8bfe38bc7074189831208bc926418993ca27c406881d7045e206c03189f5219627ac9c68db3031108be117862b03ad08be03181d70c6a18dc1378c8d049e286c6ab8a27144628943cf86f70db24e447ef82811dce2ecc37d833b045e3a1c407424f84de075c031827f0e8627a44f8824f10a227cc43089c50dee097a127d263287a2a5c37b824e84ff09bc0eb86370c6a50fc42889f5075e27cc39a89f104561bea137c81b00063572051c8590efa2e2c35186350c6e028c402883b154653540d68ecb230209d4a9840a38c6e18d443380a305020b445d94269886a535212fc6a30db23d344338f171dce3a1c5c794d51b663ed2127c7ab0f5218dc42e88631e9a410c8908e7284531d7c3ae896126361b4210dc83904fd075e00189ee8377000c24e41898c6220dc3b98afd118905d616883591d362fd20b4c06f2466093c176412d8f421aac2ae846d025a30cc837863d1c39058616a8fd921921b120a4c55d0c1652ca084c53f1d7501c63c68959021100ce39489d080072d8c6fa80030066206c9cb4033806601c40b08149173205d49c18dab07a209bc42b8b010716114c85e80090bf105864fe816102d201c4249867513ee2794a3489f30dfa49344fa89a7189a4bdc8178fbd055614441d881bb08b505864fe89e513ee05a40fa8b990006163433a806313d227cc37e924d13ea313441b8aef205e144479083b111b6441c2ae800502c105a640d80028253430453240039bea27f400181112a6e00cc0b4807115ee35b43c686250eba1d7c09484fd0e421b2c6968429215e00fc27141298ebe1d7442b84d904d200c409485f68007000c4fe41758ebe097c554400382d20524137883900060624514400382d209bc19b80710926018c4f489f713d6157441c863b189e3ba46ef8cb110d23c84001416993ca0e644fe806302922e64a3489e913e627dc37e89eb215649342ad94070c86075c0b0cf2113ea271446a825516650526019807110ae05d46f44033806637d204ec145125100ce4f289fd013a00cc4fb953702222dfc55b409d93fa4b4c019822900e227dc2498675029227c403188391e42430c44088d1129e235448693eb13e627a43518b8b0aba02720a4c81b006504e60b8915a812f14142838ee8806727f4019809715ed02764078ecb054600940b0409793e2279401992d3012e49a40318ee102221d3415b8ba50c76190c9f5855b14222a648a487ab0d462b44407891305b23f3404e88b0812f00cc4f582b70daa0444969874d00e2124c03181390c7641ac8138ae1072e280c3cd839f1226025a09cc2b725a627dc3ce879b0f1a04e4765810f0e86502c14b413993ee54dc88f40eb83760da204ec437084a13b426640339bea0cdc969867500c621140198a1b1452288c50e87090ab602748608149173228943a189c90d461df497d8e2902162a8c0758c9b035a4bac7bc410b8ab6219c7e38928813b018c50d8a290ab60cdc736879b0f3a) (ReplayFast.packedGroup 6 0x19440dd41198006064c42b8b4108ae136478c409f93ee08cc0d1809f0146075c08c83410e423c546f486cb0f92114c224896109c61d8a08cc2290f1a31ba04fc119034602f4051800303ae086c1eb80b1107218ac09b801b0e72206c04f83c91846298a09bc13710c904660518003017a04640afc8710e72057a08cc1d70c56028c0d1883910ca1e343ae931b0da2319c0d381191d25068e4fb81a303ae02f405880a300060f5c1008f49043508063158839026e31ba0d1c201107202f405180450006068c396878d0ebe258441186d08403028c0c98045040104de3ce879b0b9a2e8c61c8869026e047473a421f80062d041c983ff08f213647429097043d02f64fb8003224602f2119c045046627ba05ec0bd008a27bc0e989e329522712068c8390e5902f605180d104fe02f4170427f808a02f4051827f03a60cec4f14341907218ac62789f284ff064c00187231676074c8dc815f82be215a0c9c00315ba12f40c940bd90362714255827f001a02f40d381d3192227a461d8986817b02f40eb8d69103607d4051800307ae074c503946d029e14e45b289e6861f0fcc22f42978a4208ba13fc0bd1036075c0fa80a3008a000c1eb8f330316129c4fa8c2304bf4cbc0a742338c56359a05ec1d71036271405e81a70233003408c81d31921046660e82e4817b028c05e80450da21b2c39c85212636508c3ae878d0a52149c637827f0b5502f60018f330325028e4fb89f103ae000c05180bd063602341c881d30466097c5b889e313d2279c7bf900b087614e456888d10efa390c2be868502320fe212fc803100a20ec5018a01183e45a4738423380060e449b741d7808a27ba05ec70903a6028c022800d13de02f45038d690c5606ec4f489c513ea278c72e825e83770b842d98666817b01140e9800d0e1227bc05e89e31b9e27144f48e5d1efe402c5b88f4d1ce60d740da8c86817b01140e980a313de000c1eb8045016202f40d181bb1aba0a5a0ddcb71192218ac5708c4f13c627ac80585631a1223544078db512863b4c73a8ba2825314e40a741118f660812051c0450146074c00191232831034e8248bb2814706ec02280d3022235a44f789f1138a27a44fb80a310363572051c7091ad20034a34876700060f5c4228a8d01462a5a088c0d3008a04a424981d313de04444fb89e31efe20ec524900b16e21e5446a89431aba27a44e2898713d64e345af8dc921f1044602280d303a604a40eb874d022218944f4881b13ee08cc07385f6846701140068c9113de0c3c37a86350c6e000c1eb88451efe271401c8917046627c405189f2846720ec431879508360d14545835d1e9a08ca187c6f500060f5c4228a0b1422271c5068795014504460e9811118ad075e6488493107227bc3158c5703ae27da102c4910bee041c0204129a5a6000c891801f02520814187433b907629245958863276d0c3e001884f10de215a13fceff0bf908be2fa85f722a65142094c003008a034c13f89e9045e04a44ce89951ba62632117c9d313b6374c4e541298aba38dc1bb8f6c81a7034c0c48129045e199c2d782e1808a3d3a117c1290312034c02281bb045e357405e8003052f4bf413fc38116e908be05e85af1036161497e8d8b181504a60dd8189017a034c2498045192227dc09481d6840337fc6b441d78e5a16943ca886313de27c44f58563061e1a9c4074129808a062405e881b1bfe4bf2069c0030252064c0dd881b008a14bc0e980bd13ee075c39685a506820a1443189ef13e227144c389e713d6158c069906883af16042c28f510ea5074e8b180028377448c0014189808a1942094c9f703a607d4022800307ae35a44f889ef094e053c3b38dfc81e3504c2f740d180060e448b7406985021fba031ca650c76294c094906b1dd2398c142851302822f9a022c9570005001e2ae8d28800706ec4f280450006271410086eb01a215742ff8575085e37dc0348cc71c6e09fc03186b70e7a27dc4f980070105025e07885f080c7018c6fa40078bfe45942ae85750c4e41a45f78dc903ae32240ef800680c701140c4800300c6211414b804d0e9a27143758097045e27c215acbdb110e203a117c9e913ca0ad40a4855d0dea0b84401880713de36642ff8cc700522c142ba8971086e1e248b2944713e5025e3758e2d0e8601344e286eb13d2052419d884113de17fc5828575012e288c5148ae30e122a8a04bc6eb138a01344f889ef0bfe15d440381490daa1d3415a8d91086e36644628af312a2206c49f82b50bfe025c8b284750b8d025e2ff858b14ca08bc04b867c867727c4170cfb713de27dc2ff877d23010a7e5748d3705d10a5e00186eb00c601144e2818904fe20644f48d510e8627c44f289ef13ea27cc6ae86f72196097a12bc629097104d619a8b18808b000c40c80030dd603442ae829f052e205c5ad804d0d6e2e6412b89ef0bfe37dc2ba842f08ba1b4426181cb08de27ac249908b20d2309c3138bbb082a04d40228a790bce17a408c8441108203c4479893c852f0a5c40c8002852f2794170820104fe000c37580d10aba0a5c14f8b5b0d6e15d419d87db13d6189c8458c27092a372404b84ee867715742ba8a0713ea27dc4f18d5d13d627cc35590cb1b920b5c1ce42e18402034414b80030dd60e1c6fb806120a22a6c07389f5107a2e844f5429f93e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46430180e484d309a44fb42a594ca09ee08c85630c7643045b98fc715c22f9a134c7291b021ed4900424f8ac618ec3a891d0808f011c4f84233804606bc1528e0705da0f9c16a8171245a01d20d8c5630362146c8354047808e27f210ec1190f061e1468b88b911e2232400081b30866004c12a8619102a0b94715884b2039078e440896d203e0ebc6aa41d7914255f47b84047938a005c2b681e30326011c38889a6808f04643c187850daa000468b8af3118a23ac0eb836b1e1222041d78ad10c7e219428789a7023206cc61782e5008e20342f841d782321e143c18d17119224ec466891f121e075c4d541e3938a1b5400b856d07ae078c0c989a703f704643c28d170f06233448f88c91276243c0eb41e3800617242588711169e1ae43c1881b02e626c402789b483af06cc73d82b103f6078c00286190d5235fc41641238242048c17640ff8b7a1544394801b01fe13042289380817b004c05e41b182c2407c86041738e4e16f44c994c7003a2c8440094a3198902f657988c911ee238405e807682c304642b1906b21823f1c818828517cd052608c904481d704642ae82b4804b12b44b440178006005c0128cb8806f046401b8f7d01d504de08c8932817b04640b94025801a27c40128017032620440b040258006476400bcdf513d200344f88149138a005c375804d0aba36040018a430b22107c3878136802f000c08c8025029227140d88017017a359421d816115662a7454386a3045204dc4068f950566185477941b183ae05840d8870f0c26224450c41d7800604645218591150e28b438782691e9a3e547388db3026e202c3538d9915d1005e0128149138a1f6c0c9800102c206c438786130ede29145008d81002e06ea0b0c785043a202c13d4149801a27a44f88003029201349614149804a05244e281d704661e140b0827b043a1bdc4fe8a7f207e2892119c00302322acc54e8a87145a3c5c68a8269049d075e0a489c50326206c0eb4149804a27142498233017b1f6c17086eb009a360400181190aba2a1c55285ff1f6e1dcc0a480bd0ae90b86001811907ae064c3c2913f02c209ec10e86f714fe53dc54f87831de639bc7f68f6f00de0a7e6dc8684843b046410e41618232000c89f87851016203416982d502c23f6437b94f70ae908ce4e28233032600043c2827b10360a7a13dc8090d5209ea14fc1192482203c502855d04ff06ec6c0427b8d4e16c414f4233823200944e2880d05a60b540c98785227e3f64a918574804b00946fa422982321eac9b4421f9826303483d82811f99058608c8f4d101e1e1489f8160842b046468b864d04dd078608c86f722c23e6c3c2846d00d615942b38b8d101a074c79188d127f638740d688bd061a00520e9c1190c8a21a40a08cb2804b00944f441b582323edc8b087850f06000431d8d1720d623147918da5115e10742cd40f58aca159c07a41ad82320dcc688884c81eb00a4462893d115e10fc07a406b82321bdc8b08f9b0f0a203c7db8fc705aa3f3479185970e2e32240d9830b00d500960128187809a068a078d0ed2199009601289f0814719342da855129721a642fb88a12a0100963ed8675014627140788d65030e00943518d65042a04640068f4c804b28ec21d802510121aa435381d31ce1061e0018d650cea1f6c5218591153a1a8c012cc1f036606b40da8137101a3e5471a8025117a253c600905702462fa400a41378232061a078c0a30022271409b819313fa046410f80a31e9a1e1489f80f113e61e0c8b088cd121e07846508463125a269a10fc74304f6390449684710be63e0a10ecf4d042904de4e280a3001a004409b8192843716d42a894b90d42317c7b8413782321e1489f8f4d042a202440586a30b623fbc09b8998842b04643c2913f0f06231471a8161101d074e3c2878315d1028e6fa8817014627a2078c1190e2206cc7a68785227e1e0c76688c51fb2223a051c81b13e203c40c989c5001a068c3da89fd0f0a05a44508b57023244fc3c28b4f01463d342d881d3040226c451981b30e2610cc574420182323f1c3e141d39a02269a078c193138a068c07889f1016200343ed829503a6075e3c289fd02d327ac08c8f271bbe445c4f240f1902e206c0784137826e2312078cdf513d227c44fe89c5034600340c9898700de03c408c913f13ca4e340b440f191421ed482581d316ae03c20e9c8a10f6a1c9c2a88cc516d6017c15f80310302087467d80ae83771ed41dc41a39b02064a09bc06f213638d42bc89ed026d064e00189fa82d30dac0b44189929627fa078c003023235345a7913f01e2028c44e87850b620c240d988c51f8e2dcc73d88d082bf1ed4450866a826f04644078f4505a60b547ec41198006199205ecb051fb1028e7c881b30ae102863c68b5680231bdc4f9400380062f8c0088df4813f18bc53e401180222ce40014045889e26fa008c9fd0006448c4fb8045002238fc0c489e28023004408c809f017a028c022800303ae04dc6b486250c6227ac2dd85f70bea33c48dd87cd0142014209bc1d703ea004408c809f0146000c1eb81891ad2189409b8d69140e062c4f3812928d904de39183ea802327dc051809f03a6046405e80452832000c192815f03a6213c8dc89e713de14e4008821f10ad00463798011042a374424f4119813e028c08c8045017a) (ReplayFast.packedGroup 6 0xe8222dc003267d114608c914e888f04645fc4445823244fa21fc00327e110d6001934c8867000ca65442982322cca212c1192039107e08c8b70883704649204415823245021ffc11921c90fe608c8b7287db04647be43e98232417a1f2c1191fdd0d7e08c835e87bb046475043d982322dda1e8c1191cdd0f3e08c880e8793046463b43c782322e221dcc11917350ea608c8b84874b04645bf439d823221921cdc11910cd0e660018648872704642f3439180062a921c5c11910d10e2600185d8870f000c2eb4381800628b21bcc00313bd0dde0018a5686d3000c555436780062a721aec003150d0d660018ab28693000c52142b3800629a210ac1190eb107ee00183a483c3000c4e041b380062852025c1fb04a249dc32f804a830f1e14aa4413d8bea081426c95248047046444884f90002252c7508cb11e2e2b4446889131242248c47a87870046456c130861f02e20f34419412384a207ec1f685fa81eb228407a41138c560aca00bc9f10326465c0c3806b008e27cc089801713fa000c08c86f70246277c4e989c90f0a34546ed81368247064c3ed813d023225f41b98a21109a02640d98122827b1bdc3c28137027a28841d8894a827b046437b8785026e34544f24113832607844e2811313f902b608c880f166e02b412a411382321bdc00086a30f0a005c3c18f9b13de25f409b80290c6e253443494a5027a044c4f18349042a36021a4c1190ad2180c26585ec842b046443483a703f5044e08c80170dee1a8c3c2800113de25f409b863707ae203c089811910d20e9c6488d8103f709441fe8c248227046430181128097137c2fe40178326465c0c3806b0326012c00b81e113fa04643ed81f503f602644e480010ede27fc5138d0504a217dc312864f10d229dc020409982321bdc11487830f0a085482f83b1229e22cc04c421582321bdc3518f9b045204dc01c836f123e1d6c42641fb8dee08a43c18785061a279200bc9fd03c2068c02582c711421f6c0c98675008e005c474834901ea271400082150d4607ec502434982321bdc35187851f360b1c4508345138a345c79181330c82492443483a713c64e9c383854f2a490d1608c833b06ca462a19dc1190f0a1bdc3518f9b0f063c8c6ec9084842b341412892490bee17ec8ef864f09b245f20f0c04713e506d64508b110a62496207ac5ad0c9a3954871822e809727f40c981a3138a012c035c00325bd012e0238785136e000400b804b13e601ac07a89a9135608541b58149026d03d62d681b30fe62792035c1190f061a8c7cd82290fb61e1433a856d067606cc0da85c11a4204dc0358a1d060a2642035c6a303c203d4035433b82321e144d889ab19623fac79188d1115a2e7a0dac1b31dba10bc2c0404b9142012c0da821d846204fc03a41b58b5a352a03ac8a124921fdc3fc85492945012e08c87db136e000433a80750d463e6c10e89a9136206d402581e11359087608c89b700ea1e0c3518f9b11420f5c3ed80010e9a15b40d9833b140a0d2409f8a3308660d1408c81b30f0a345c4628af3128e246c265821d1eed0d260d98edd085e54e219dc1b31dba10bc45087db000219d40da9539027e0cec1a2cd0504a249242fb87f90c9e528a19dc6a303f7078450041b582321a8c2b1880f05aa06d203ac3d70fb61e14000856d137228340d987831cf607ec682804b249228ec2198d2115e6232448d88e104aa35e41fa82b1102a010c6bf8074861b046445488c506de462a025c8a11a0a438c025864f18be0102069c0d320d508c6450821a8377046440682d91f8e3f3445d8ad11a12253485288b0808f27c40dd8193008e29544fb4223823245420ddc7790325011e0238097a1d6064a023c003012e011c4fb40ff9a0a03160cf9464808f000c19d81bb008e271400b8729032603fc2eb80c51b021ed43454189aa6e00040c440c5903600041578d8104461ed411882ad0ce635e42fb9497018a5052157c1192a6a35b207fc0ff061a360207fc729002e27143f080ff1b021ed464882af0ca6193c6298040855f17d47a892ec81ff1ca407f85bd0aa20abc329864f008249f46c042af8d3254042fb425b800628b450a948105a20d646349027220a052413c8f4b1232096c157433b8376011c4e2833b151e000c54983450bae0d021a2c00315263604186800114150cee00181190376011c4e280170ada0cec2588aab277a26f451481b306d621346c087850f06048c8498fbb05ca39ec76a88c902221b1412a95531b92299219dc0030376011c19d85d703260d066c087b50ebe1d7402f872723d2320c4e8405f8ebe017c3fc82870591030e061820c867727140c98119002e19d42b68d810f0a1e0c18687e1192221340d68ed4851b1ed43af87270aa21fec14691e0861b1ed40cf83f5212635e40578d768377011c4e2819313ee00040dd430b82323f1c99b41bb9b0206ec4f1426980260302023c9f10006011c04bcab3155a1fc46c040478006064c02389c504d227dc39480970bae36043da87f70a5a0c268c289ee812f206c00086d5002e1dbc04b82e193ce05844f5409782321ca43c28d170aa216f425b86d51b021e0c46688b912ee23c473f811910ca2b846b689eb261236bc3d685630086143c04b42698326011c4fb82c70e5209a436a881b02321cb42d2886305661dbc13d8a5c8567)) (q (ReplayFast.packedGroup 6 0x3ebc0598f4900de206c09581890aa904ae11d8001055d01be4f78193056a002c03781130256206c12c8a590916278455386330aee254c3ba82df04c61ac41e7425987ae0bc412c89cc85e30f5c18595230a1e0bc2185ca5105b6298a178c6ef0a3104ae03782b5001604ac171c81b07ed0506301862b073a126428783d117ce1464618412b80de109c8f14113a1e62584728406f801601bc4fe83d713d20b6c40d89ea80df0b1c15a800b1f5e02cc4fe82b51e921c74089806f01520fcc08085810aaa167c2fb40a9884e2712037c71d0f6a1e5a005cdf5028201bc00583591512027624589e1112228ba005c9ef0fb60ad435b8141001601bc04e8e3f032604ac4f1409d8152292a037c00b02820ad435b87db07ae01bc54f8a5906b22a2424589e113864f74382844512a6098c1ab8c7b013a2a9c3ba904f25ee085c5798e351c72246c78f406f80de27ba12dc6090aba074e5f6829480df064c0a0800b1c7e27a41eb82b50d6e1f6c309895306ae01bc0e989d7134a30c421086250c5606cc4ec41d38c26254c1ab82630d6e25f404e89f30c26254c63d83d703a62ff44fa41a98842260a037c61312a6098c1e8850f1c7e26a47e989c70e0a10844be90cd09ee45642ba857d101201bc171909f1ce9002e6fa800b13f902763ed874d219a13cc27b867d0aea18942ae81b2801727bc3ed82b50282002c04e86b70152064c095c2b50d6e1f6c309850f12a60f44131812b13ae272420a84bd0956234486688dd09ee45642ba857d02da3fea095c61312a60d5c13183d10a1e0cdc81f913918f6289416d8a1d0256496c7ef86ab0f3e35140d4412b8fb61d3409590cd04a213cc27b8c170cfa15f4312806100de17f44c584e122bd02a64e68377149e286c278897d099a0dac41884bd0982185c46890cd11ba456c130816d2305027604e81f504760b4412d861301510b461bb8001140509f63048bf10529039631281b28017002c0a089e901ca27ba11ac2510bf21d7c3ae82ad07ea091426f837f1a1d039615a873303260cdc16383d70226184c4a980e506ae18940d989c503a7184c4a983d10a1e31ec4f989f50d561e7c83d81a9a09e06a45d9855f128e09f422341b384a217f426f823480170f5c0a0809d001606cc0e989cd06f2096616d89ce83a70b440008367056610d41bb8ee9073a1b5c20d41b3940606cc16d8a04813b274c1ae80011411002e1eb8141001602744e6837913ae271c4ec861318621ddc3ba86351dc6376483d409d87ae074c501843303662834507850f0d56146431a81a927c641ec04e893f11a231ec381828105e20f3a005c141138a002c0e9c0010325002e15a874d0e661f6c50184330d921b2c5df812b085e07242be921d00de4c6c26f84d913120c940054141828237d20d4c97d042d05060a089fc83130e1c0d4414193de062471f814113c60ad41c381a918d6064c92689f513ce27cc3ba86ab0f3e41ec38186d9138a4e444be877705023ed20d4cd6f0f1a1eec1ce86250c5608120a0c9fd0a960f5c0c48e3f056a0ee40a0835d08be09620a0c1891c7e152c2ab89ef056a0f5c1dc87db08be34e40a089cf240630420a0c1d312fa4d2c51d8a61152e26e424c8e150eee146438d88c515e60c2c1f481411812246c34185990352125c7bb41d38ac21c142108a3d14c611b40e986311fba1eda2b0c9bb237e26c222fc45f0245155e63582b4877354d45068a05071612641dc8c6b1402074c5d9454b8a9627f20b1c60302c5152e0c48e3f07ae278c2a589f30a9b27d421089a68a97012c4f782b508bf18aca26839d08be0e9c3c692050ce6073c5c9837f069d06260c4847a861f1e346b743039aba493212cc367086a52941c841898312271211dc9c913a60de44e387e11a7e02a20c4c19313fa0ad412c838703120c0c4f78f3308ae113c11d8733270a0b0c01883f30c56493211dc7330d1602cc5df9249001e525c11d43038e661b2212cc9c5032611ec2a582b5084e096418189fd089e115c187842687e7040438c430fa4b20b1c3998bbf270a0fcc4ee835305220d3ca30830f04950c0e15a873306050fce08989ee86071b2415a4259858e1ccc3648303177e4af422b881324b202cc0078259069e007c1f982268a970ad43998ac6813b41eca52809d181915169028d1e864f060c29892590062207498083268a7b19043a440338f6a424c3ae868b23d200ca29dc6030a650ad600b8df48233046415a42d782320b5a1efc11907bd039608c80e48a6f04642f54225823208920cbc119032d14ce08c8ba08577046415d410b8232042a295c1191a2d13d608c84f48007000c944452980061d1a293c003132d147e08c8d5a8a33046467e450f82323bca285c11914f5141608c853689fb04647fc442182321082278c0030f4513be08c91488833046420c44e98232142a271c1192279137608c947089b7046481544d182323e6a266c11922e9131e08c8fc68983046468a44bd82323c5a25dc0031c4112e608c8cb0896b046479044b38232377a136c00304d912ae08c8f24894f000c43b449f82322f6a24ec11919e5126608c8ae0892b000c27844918232313a246c0030b9d122e001883e88ef000ca9d44758006400a239c003283511c600192ae88d3000c3b24465800632e2231c003163d117e08c930888bb046470543a18006) (ReplayFast.packedGroup 6 0x1c0c23689530c1a183c5978bef0c7a03c446a8ad1007223445798977042e43b405640f186d62af4078828282731f6c0e7813914c228ec448860f066609ea09cc1cf0ada19d435b87db00470dac44881390c1a183c76b84bd11522b9449b894f118a008c29f826122b628cc17680b918e904e62958891110212f4454860d11ea04e446241cf944a28748a68a18835f096c50d417993fa01bc0338179035e073c1bc89d71392272c4e686090872254c1b682bc839f06bc03382a3032506be4e289f3001616b415a806f00ce1adc3ed81cf032614ac4f2836b112212f43068ae50b0a43344d38061035e0bb20e7c00b039e16b40bc8659007a0ad43998eb10b0a2f341dd93e70b5505e60c98179138908ce27b836d219905e600582b518d615440e7806f00ce05e41b58d4882f316d432c8495143615745f6898b02f21a620e7c9fd138a27cc119808700de0b7c033800b056a064c06186750fb614ac76b82b904b626bc0e78a1b146213c41b584bd11022604306923315a2119c91842b98572279425e8ae513e90ae62d69249057235e47e8928f1b62525a15ec4bd06190ae69249204846727cc043806f00ce002c0c98675056a1adc3ed823305723b5c12d898f143628c4278830506d612f4381860d11a20c3449b894f22b6098429f82ed0172346a15cc2b50b5a1ccc75885850b022efca4b8457016508ce15a87db016208ec1a44087938a0ad4033806f010d073e50d89af06d6254c30684bd110208cc186408798d6064c4f48f8113c901c64c0801303ba3d6c36f406f93fa0b7c033800b056a0af41bc89d700de273c8a689cb039e01c2037c37907ae0cdc00582b500de272c04382e7063a0d52043c379056a002c03789cb07ae0cdc04382b906ab27344c2855d209a10e47a29242864f05ec4508531168a0c9a1a5c7db06930a544f442bd857a11ea199c1b1042d0c9645085c1036a060c298802124b20c9c37482c50696010215ec2df00160af432c831d056a2cfc0bd88a10d3a0f040bd88a10a9e4964359431d8cb205ec45083178b721a6a173c65902f622842d6869a857b064c16f8067010e0a8a15cc8a10b72060c0f882bf1f562152151c7db04b627a2043c00b056a0a8c2d6824d11422f1c2c2804124ee0afc3668086854716b412688a1036a2f1c2c292771b160d3a0e7c00b05160f0415a8b3f02f61cc445082a3209a0d5c2078959058a348c66e8d0b039e112436942a398d62284523863b12b21e341ce427d949e09f4530407180de1cc403a849311420f5c19b88e900e24304531842113610a2e0bd88a10aa219642da869e850f28343818a00842b254c1b28acb206d08261b382b3229a0d220fdca0d140a45345004197942e268c8088a5880df16d42a888a10d2e3dc415f8be080cf0ad4033800b05be34140378197003e2c84085871d042a0104104833104de044c14381fb02020c741484287a7ee17d2137c1e91e85085638e85490c9e0fac2fb8faf0202149401841978aa22c8438e8197003a01ec65e81130a4a00c408080e104de17da0cbcf49032e48ec327837d03ce35da037c71d00de08543298107050e4c142fe428782f2194c2a88dca842b01bc10a82a304132c8438e80410412042c40d83eb03f604040708f8d0de23fc406c835483f71c74346828b05720a1c0fd834c85471c7432783ea8413065c327871d04110856590806f0e3a15442e58875042a32f4292811300621bfc070826f8c9e139210ac92d0906065e15e804082173414450871d1642065c0c0810a832f228438e8b21013a042e3fb87f90a9e3eca04ec8a106fe33ec63040878666102a037cfaf0b8216147288eb3010e3d9a033cdf513fa271416f8337013a002c15a806f04de019c0858367152e28945278a611e4e1ddc2598fc91295042e085838106ee0acc1c883dd0d56106c16982d5097a12e410f8fcd00721c145be890f0545042e33a86b70fb60b9c085836b088a224425e814909f208543cf8777294a40dc3a28217164e233445c8705121a236448f88fb032e05c44bc421594c6433410a84b322b602c4692410b943a289c79386ab0f3e0f7420d82d305aa11143bb810b118a1c945be42e78cea1f6c50d8a4714a20dac448877707ba12f425c84f900723b5448f8121023a0b9c4bc82d305aa1c1410f406793e6019c0c942159336433413087c680cf002c04e82df00de09bc4f4858d066e19d4222924d13ca0dac25e814909b6236c4fa88630a1a14443558777042e019c10a426f80160b7c11ac3951d220104329826e80df27cc15a800b05be08d4037830b866e0f5c2a64235872a49dc11a8d0524910bc6a3d8c7315960ed446d42df938a109c0c9425991421934a5c409d8016027415a40c38e0a1c0c4d6409d88f631ac2d68fd10c9a093c04e85f50532454c5eb80c30b55093e2d6864d045d08ee5e68eb2813b16b43268eb3045d01be1638317114249645bd400b9bea27bc04e806f00160d644f08a2f0c062242005c1930016027436a87db1036180c28781411fd6093c4e7416985b62872095c7b500bd02760c989fd056a002c04e811300de27144fa883113c90276037812b02d202741ac4169801601bc0958193103605a44e689c9188a273a0b4c9e90c2605a41b8895282570ad40058faf016604ac1ac89e10fe2319c00083f3142d04ae0c982b50016))) (q (q (ReplayFast.packedGroup 6 0x5c35b8337006e1e343c789fd111a0f0c7d28ff313e900de29586fd0efe1e043b48795074a430c1ce814515e6231446688c9125e2b444758947120e077c14080371c561ebc0db880b0d5a0b9417484cb10961092094c083004b27cc00a80a9103204a419b80b30cea0f5c01289fd0a561e043bf89a715e624bc01b40259032005c4fe81f50a561e0437e877f066e1adc1eb8795074a430c1ce86250c822ecc0128223030616e42968698804b1bf44c38bb303be0a0401286ad0f5d04a64f9801501521bac05989fd0ed20e941d3864d027a27d201bc6fd0f2a0e941ce8641076e088c0ee80371e56125c36f41139a0a0e5402040b990f2093a041c6eb08f5014632283b50e91005600a8192804b2334464890700a100564f789c507ae005401286eb0c0602cc3bf89530f020dcc1b088b911e204e40414025816627f471f802513e5005600a89ee80a306dc1e688b4802b27cc05981290dd6180c4e281f500a2284c00b86b707ae1bf43bf89530f021da41b9836122ca2bcc46288cd005222fc48d837511d6251c483893d022627a456e89e70a7212b40f586b50d0a09d40ef80150db606dc05c910a825327144f789fd03ea0f5c16f833712fa02cc3c089f302520e9209cc53320d236f45dd40258f2a30443708795074a0e7431b86350f0225f43bf8025176504a620f86fd0f2a12443bf8c110c6e04a45798bb312820a044b44051832627bc1eb8051016205744e280b30dd6180c4a9878106e6058c09c89ea82c701441eb80b1103205764fe89ef138a02cc4f9879518221b843ca83a5073a18dc31a897d0f021dfc760802580520fb41408945004901460c9805113dd03de3048b0501d50146054833700a22714375800d002e07d405880010c0602cc29588a712a61da48b2877f005222e4464893d129a23c44608015022603dc4f441398c4e36dc83441138aba37dc63d8575084a106426540f78d6e15b456e818b0d6a279a028c19307ae0b7c19b800113fa003400b81f501ee3a4c25489d313ae276c608839d074a273c3bf814f025214b433b89cb00a2254c56e842f2486047c2be89cc81ef27bc1eb89fd01ee044c096c9e905b627aa089c00113fa0f5c006801703ea2b740c5811313ed03de0fa83d7000203dc0c580b3022727cc1d2825f092103de006897d002e02c41eb8739003616ec56e81bf13d2184c4a9850f06e202cc3bf8ec11b7209cc34280410a5a411a059c00113ed021e22b84d917021402000c00d000101e619d803986ca183c9f1400b9dc6402c09b40019bea000440b800a8003064c043800b138a1bac3ed81630272002c3758087056a31ac00087db009a19d44fa81cf0e662f3495e86c90d96115c0e48031292e0592000c139056a31ac043800b111200e44e2804d0dd6216c0008337076600bc01580b313ea1704010832f0a56085c48489e506d61d147598079031e057471583e307ce27ac28d82770779000609c82b5010e002c4e2804d0dd631ac11d80010a5628345078a01140a26a4143821708da2cbc68392f70c7a2342078c603149500e66fa81930272002c15a889f0272021c00589c50dd600e407880f7000e27a4889898681ef27cc375800701ee2fac061897505aa27ac4f489e7025a269a07bc04d13e903c601c8139010e002c4e2804d0dd60ad439980f7192206c407881af20ea044a0d8c2c71f060d0c8f84039827219d4043800b009a1bac15a87db18d606c44fa8039039f27cc35580c313d6158c59b937f0c7a261c4f389a7036b11b4038403982720ad4043800b138a00e464885c10a622f648148183111647c420783571c4d06c609c82b5010e002c4e2804d0dd627d407b81af13e503de3998b3f01ed06be64889750ac6000450241978e06279a0b1c00713d218240e941398326002c40b87db056a1adc00586eb009a2714043813902c605e6530802314fd058e4f786ab0eea013c4f541399502298c30186270ac60f24453839309da4332089ca0d0d560ffc50140f1941e294454291a4810f206400540678026058a011c627054d002e4fe8023066e002c0438067032627a4050860901e222444e240f1800e03c431d83f9098e41ac056c49917650286058834a8047002c04380230daa019c3ed80ad0142324400380f10c761d3c13d40ad80ce002c05887db015a0a540c940f1800e0acc4e789912226291a056c2d1139902861ac819713c1002e04382b500461c7436a806700161f6c7d78f49014202b408980f1021e1b2c018845b0272099c6df413996423d247d7871d0d9600c495e8bd704d6149465785491fe21be2089c0a1056a008c7a48faf010e1b5403387db0166043c078c9fd0326279c170821703c606c450e40ad81420ad4011808700ce03c40899537015a27f2078c0a12a6e0ad40118f491f5e021c38e8067001602cc015823b003e0cc44fe826f0f26092487980ad81e218ec1598a050002273a050c2b500ce008c04380ad01421a2401d803d1e921c7495e8e5109122be2050c0870016008c450806701422b6a078c33d13f902b6011800b1a1a0ad2043c81b004501be1ab8d48807331ac0da832500420c9a011cdf500ce002c33a82b50d6e1f6c0378179010e02b40788039035e2244304827d00462962078c9e113ae272c8a689ce815b08241ac40398d6e1f6c09c8a9f145e29ac522836b0ac6) (ReplayFast.packedGroup 6 0x29c013800b13c62d1c3ed83d71596279c0f28987033a07ac0ee802b03ee1b440d389a72a4627bc6bf850f07a209720fbd31b143e11620f5c0010a4207745918031039a53843d9822e83cb000400589e3063606740efc1dd0fe9067656589ef1dc606720eec4d92a060c8a0edc001164628ac01840a793e6009c00589e30e622b2c65e81d9021e029c4f7819da016133456888c713e9029e0008731168e1b243659097085e11240d381c51b86137c021807f137e505405389a700824924a9189ef13d246d415f829b0a1e0f442ba822b15a22024406855f1d0e38740ce41d980024efc018402793c6002c01381c10392074e7ce89f6839f000422a84a51249072600085ad17a64a3c017838d039a22841628ac904e2518459281f71ee21b2c5e391e5041907061eb81bb93de04860068120804f002c0db8f33049e27cc0058f33036e15b44f183d70d6e06ec0df898713ce009c6af89ee804f009c54141bf8d7a00020ddc001036e3ccc2b683d70d6e1f6c5a3898713ce27bc013c00d15963b8c80584cd15a2234446f8903127224644d380131eb201dc0ed81bb004e0d8c68d867b12a506ee00681b91eed06de96d800083430e945ae814f20f6448427c90cc829f0eb42284149879e13bc37b86a31c520b642638b311596087c0d081ba8017002c23d411b800216f463640a38c3a063a01bca5d1496192c0a7400b93e227f40c9800b13c654dc01b89e902922792005c9f113fa27cc00580370ef2278c4f489f70cea1e0c1a2864d0ef2028c0b7801f130e06c437b86a313ce10ec60f89a7035641c408d90908363000445082c70faa3ae407a41af801a413447e904a82df19344508183062d028e1188d8080170f5c4f889fd13e600dc37b87850016028a0a4c35b16ba114430d8785204e31a40a4867107c103d607a8d80823711744a740f5a4921ff2051c00d08e628345018a090866282c3ed9161099a254c3b7811b0a1e234201bc19313fa028c01b816f01ea278a0b7c0010b5a19342c285811b0217d40f28f5109c217dc5838c6d2796070411e8ed08147028c0c941658002071c0de8558816700041638a6f063216b4ab48c371756153c5a5817b178e4e9c5788220802300444f840a393fa00dc2d680b3014603d64f9834513e102ce00081f508e6283450b8a0b0fb602644ff8a6f0b02000437b82c706321a8c21786c51b02069c47482211ea20764a30893525f5028e0fa8037016600042d685812aba193407a886d0ef217d455680a31ea103d633a858d1b0203d41ad9027029231a41d683e10a2a09e446d40f5800216b42c0955d0c9a17d40f28f510856028c8e540b3806e11cc05980f513fd00de0c9803713c627f44db816481ff1e14005403783ea00dc059835b01fe05ba0d6c35b14fe34fc5ae416f80020d6c1eb95370b1a2d7496d84f907bd00de4f1816f006d063e1b2895282df00040b78d6509d610aa0b7c9fd02cb05944f8400b801627ba0b2c78513de002c4f94163aaa6234428f4129801a2a5453e81218c062b0a07fc9530c06183c53f8a89067629f2059c473141a285c50587db013100de5128a2313fe28bc51086f70f0a002a006c2dd000327140c9800d102e0002006c9fd024202cc0b1836b001a1d0c00080370ed2052425a89f5025203fc4f74121801a216ca9b81630e863c2201bc16306d600343a189530c1e1e040a48017896a00da000cdf5032627cc0598001138a058c1b5800d0e86005c35b86eb0dfa1dfc4a986030c1e1e0457988c9023a23dc0908165093e0b9419482ab1d6a0f9c5e5923302e10596405825527ea1b62090c819000337d44fe800d13ca02cc0c989c5000219d44f9836b001a1d0c3ca86fd0f020e94090839d12a60ebc30d861d11922bcc7da89051d9e1b647de85e11f7504861b5800d0e861e044a9877f0241058e00689e4823b2b543ef811d15e504861b58149096a1e5437e830d02423b541558b9e82430c3476a81ad10160b4c3d784d1220d00060c9800113fa00344e289f70f0210fc4f7897d0c6e046407bc4b513c902b626c83950789005632681e502dd00366fa8015102e00340c940a9876a14f2012c781002600940608953023a0484451406994ca267415085630c7641241fc80ac804b13f4009877f004a2bcc1cf8ad11aaa0fb403440258c8a0092006c9c513fa03dc000800d02c627da006c015001a02a400080ff21bd058e3bf89eb0ac61e042958adb098e2bcc1cf415d9f3a278a0a7c4dd0401011e3a08034804b3b7c1c5400d8326003440b8014801b003407b800113fa00541eb8047004a274c4ed8825139e0f2424c82db139a3d244e58ba307d204f63c08118804b03dc00a83d7004a27bc02389fd029e3d240598781083e04f46ae89e709323a0a0a7c12d13f904f64c689910c6213d2012c0f7002a27f41eb80b1004a27bc0008047025a3d2409e402593fa02c40a781f507ae02cc4f387150049053e4f780f7002a011c1eb89fd1e9204b209ec3ab016627bc4d389e70a720aec1088ddd028a04a63c0897d0233107c7b140f79036005201bd0c31ec500964f789e70a720aec0a78210802b064c00689c513e60094054801701661bf43c081290efe14ac464801513d6158ca038255023210a456d89f5006e03dc4f440378786126c1268cdd1d62010a00ac129002a02a41eb86750166)) (q (ReplayFast.packedGroup 6 0x351a05bc8e902e5008e0058817004501766dd800a8047002c393802301d2020402e8c63085e25ac98a405d816e54dc1c3800b0b061ed43fc87f1053a52846c6805c81d3002c7a48d8100460204a9b87f113de0f1c4f540b7855e285a011c3d70046020404ac9fd025a27ba040c81b0015008e000800b1e92206c04689e313d6261c1eb87db09261b544fe89ef13e235743c28a490f063b8c24c8c1915e61e941d485131216246c4fa85990562131405b89a70e223812005c193001602040a7400b80020844040802300161bac42d8095103218cc4f48609209641342ba806106ae10bc97c80ee812b000410886b70102008c00586eb10b6124c10680e9103218cc04a878113d218242bb877f209a028c2ba806106ae23245ee82fd212e27cc26180eb067249d204ac3d70f020772040c02300161bac10f8215031602044fb877f103227cc4f1878113ce27945ae835b023a04bc4c389eb175a3474a038b2f0d5e4462040c00100460854108808100161bac17d846f0042279c11189eb0ac627cc6328095103a2d82111c00104220bec01181cf0101087e108802300160854000828f037e11bc5ea4215810221e410840e98046437a040c19300161bac4f7808113de03a400586eb0c06083440c870081d30844011800b01d227bc24986b707ae1bac3018b3d04c6077477189f70ed23d948b2877f127e251c57988c9127627cc37e8375042a501c2b1862709960e4a10ad16506ea27a42ae8575068e510422040e993de084400586eb0c06008c59e82631e66278c4fb877f13d6158c313908b0a66013c1c989f3083a1abc0744211a1d6083601189f68413000404485c51d8507de304855d226107ae14a8a5283bb284450181978efe06ba076d2bd158102a678d809f159e423423840238326008c054819713e5008e011800b009a1bac05489f313c627d44f389e50f422d741ad8abd0eee183430780ed15e901c62368b2f00e103564f780d513d502a601180a918d6053e00586eb091a3522040c48d1679008e00080a9168e02040114027811a0002011c9f3000202a45a3800b009a1f6c375814f004619d40ee81eb13ea279c3d08987134e009c4f54071a09201c20f5c1dd0016008c0a780a9009a1bac0e489e3130e27a44fa89e70c1215742ba85770d5610c403682d7042d0776000800b029e02a45a3804d0dd631ac40c8007130e27d435589eb166e41244f489a70c12306c97b806d11a506d614a898e8047002c02681b513de002c37589f5004627aa033c7a125ee019a0dac8190015053e00080b10016053c24d910c829f002c3ed83490dd502a652a800a804f41240da400b832627f44f9800b004e02a44f14027804e2792054c3ad029e2d7476b80a915964484789400b93fa27cc00580272a6e0e944fb41adaa021a72005c9fd13e611ec013953726f6002c0139537034319342c6867515ee52841ec878d0f560fd43af875d11b6136426f81330082090c11c83070061002e0d080270016285c51784bb16b9002e013800b03420e1c0d6953715ee41ec3c681dd13de27a43098953193a35843af41e5968e00020eec027001606841c381ad15ee1e34a9b907b0e6207744f789e90c26254c02f8c9c83bb00045a3800a834327f400081dd2aba002c43c824f0ada1f6c5a380270cea002c35b802b0342283451294af1372562c0a7912d1e51068633a81e51596068450e89ab131628641ee805108da26020d0c3ad0341079633a89ff135226245008a05056e12f4009846d07ba4fea0eec9fd004e06b4a9b838700161adc83d839b0f1a35bc61a81a1144d06b650681ad1449009e0138192839f00042d68bd316c206740e7846e804f009c4fe41db8002060c18d85b901c5067622b802f01e606720e0c4531b0906760008b610da2072c2374027804e11ea0b7c045018605bc0bec00108ae113c3638c4682df00043688589094a4f842a784d5170501160008181071e022c098858922660112061cb610001009e01380c30fa1042658789bc81870004013800b168e0202053c363118a433447f901f1aa902064d3870513e500ae0618a3b0e3626e2013c9e30056074c000802b004e16344f1800b0d6e1f6c5a381c10cea028400e89e901461824826855d06c602040538575052a13dc8668af3042a1d444a08951147626e431f8108814f228439885b50aa22f844ac84bf057e1f62040c7db0d6e1d348678574808702c41a4402b8002009c4f1800b014e1934015843f13e627dc4f48acb0f2a1da41d287810efe020405189f515e63764767850309a21f9435686af053a22bca1184e109b2010c59191330ae62ad42fb402b8002278c2c680a70cea1934013800b168e09644f989a713ce2b2c0b78987033a27d40ee817d164600ac0f5921d0bee13844df419d8f3e1e84178417d800216340ee8031250210bc22c8acd1d2a1e34924846b073a04cc46d40a78002009c4f1800b014e10fc312817d03b60674016802b071e07ac8b7801d03ca07dc07741eb800244cc04785f683cb000401695170056487427084df00fe26fc59294150b4216a47528d7c833b067414b41db93de11d46af89f6833b00040ed8453231206720edc00100624efc94085f7094612bca28417d80020e2418d90df03b600ac1c7808502fa4be416541db83ba076a0cec02f09b24872053c9f30002) (ReplayFast.packedGroup 6 0x27c42668ce2812311dc282407b8c6a094a02bc73119b500f62a387b90ff5008e3d3839a8017064c00588170002015c00592dd004600f406440238016015c0488023007a01ea011c05700460244005803d18c64c6c4fe94a10c4a17d206ec38717be139a048c001012200f402b800b25ba0326a9b80dc8123000400580571f5e1c7406f80310116043c04880230fb600f496e881b2a6e032402a89fd034a278c1ab8adb0846085a064c38709cd0246048812f007a4f6c96080c9109603ec2e98d3f1cd632d207dc0010016015c0978091007a008c96e80c910964b049ed853719ca55740e18d730006014432180fb0ed200944dd40fb82622a8451489bd0eee0e5c0ea4091807a54dc4fe80010016015c01e802325ba02440cf81ed089e206c6aa94a109121e34312875f01b21bc436380fb0bed04be000800b00ae008c38e80df038e3ebc018808b0b12113c2a0812e807b002c40b803c825b060c32685b902e61a6441385fc81fb27ac022c55b040100f601e800b13ee011440d89e313fa27ac028812c808b002c40b8001001a015c07e817d0016008c01e92dd008a19d42b683d70daa057409893db25823e7451f8aa1137a26743bb80bd0c1e063a0aec1e90002115c217874d02fa08447e88b2500fe05740d389c3148a268c44187e31afd084600084571646113c045857f27c200c40e2857305ee10142018f8683d300048c486c90da216242c093e1094a0bcc17a84d703d105f6aae8000808b002c02b80fd008a00f40be90de83d31a4c5c1417d80022d8404881ed006205f411e86e71d0103f607e8817001504c63bf8775154103f607e803d07ae04c207ec023007a015c00590df0002024459181e903da05f489986e7011603f474041ed800212942c441e980021b2c95e93bf038a4f8440d91d50aa50746518871b135d00f6000800b0046015c38e81d11772205c0f4803f01de1b24686803d0076206c9b581ed0d121bc2106c9c30e3629120f4c1d10016205c0edc3d703b50746005802303a2015a077c71d0d924c6c07741dd874e0e2c4fe41db90360252077c71d0d92037c4508d0d0ca605ec0778847006107460008faf16461c7406f8031011644cc8ea81d11a1a06044bd41d180021c7440d80df1f5e00c4045855282df00047d78b230e3a037c018808b226605bc17c85850636206c29741c78e3a037c3da90f31ca21b2474290af1036300c378405780ae360206dc00111420c6c0cd8183057e0b1467d840d0082055432980db0cba02147d141c3800216b496d8fd10a4e16020b0ca0114064064505405780ae46b2040ca3114b2058452340578016020440b87db00ae1d344fe81a580161b540c6c27b13d5050652c8141149503c630480f082ff05044f7405780ae46b20b9c001063616e40c1897f03b5015e005805702e61ed40cf875f2a5203ec2fb86eb00ae52c207dc00107ea1d7426c875f01f600c41d0823d26a503ee1fa80fb297626fa0b9c0570016008c3f8881b2942189408ec7b5033e1d741fa8f8d0b4e22ac0f4804113f217da02bc0010102008c005815f02e61ed43ed86eb0e9a1d743af83f509b254a4591811d05fa01840478057181605fa02bc0572a9d05fe01189e300161b541c5839d0932279c4d38987076a0d7c5f341738046053c005415f8f6a053c00080910ebe0fd4a948b25011603f49f0414f8f6a0fea08ec00116460c6c17f8b59010a03f2011c00b102e008a05fc00108d21b2c2298449039a07144df8030807f4b740004023804600fca9b80bf01bb123445240bf8002002c96e811c80ff0a94556403f8016205c01f405d8a6a000201fc023001602fc02e807f007e1574304848f1b0100fe52c803f1405017602e80bf8046002c36a874d00fe02fc040800700c603746f4842f02ba420452c40dd804603747ce93a8826327f40908a091f3a2a0a03fc0010016009c08e87211bd21b2c9df845308920714018881b137e01fca0a8d710bed04b627e896713d1047601191ac81d7071c0e840dd8046470a05fc00b00463d248d64091805e02fa031c063155900fe7ce8a528047002c0118aed0016037409680eb00460a3401f8d8100f7318c217881b000e0474048403f800203ac005803f01ba0074011828d0aa21c9c6c089fd197a037c03d8bb9294200c44df8c0a807f002c01180eb01ba0a34393803f1b02037e9df8000807f000401185cb0016206c07580dd051a15443938d81197a318c72888750062071401f812e812315d49f1941d140500fe000817f16b21a6401f82c90ff62c848f3809101be0bbc098403f807e00ec2ee412f937e1c6206ec00100164b740978d80803700042a887270b960c7c00d892d25c6200423f856f16b20372097c12d01d6008c2a8800b0e4e1f6c36a874d10361fc4a508625025e09ec08e91f2825f31fc16187b5033e1d742b784d9038600c2096c00b004603ac096828d1b7504b600580231e92360408bc5510e4e16f425b811b00023d240f381bd022e069411e8b06823b12543048a59140633ac52340ef8ca6303a075c0010016008c046855101de063400e807b023902de0008727277e32f401881811036228405b80eb19f62c8402082bf0ffd04760008727277e32f40188b231bca06041968e51038a0bcc4b940ef8016008c0af8d8081d722840bd86530e7503a6000892b1a26)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7e790fb07fa3602059cd65143629345188a4b01ae293c3c287831f2613041148f232aa6031a054c4e102920ab2046c247182e11e487d40278002002c1ab90fb07fa101a00cc00100160dec18d801919d2049c12082f9005a2d6401386eb15622d4c1e1810d201a05dc1328408804f064c000831b00160dec17c8061246e009c046809fa09627a2046c0010636002c1bd801905f2049c5ac808d030634141be92770082207c806408d80020c6c005837b00320be40938b5919d21354120802f05ee113421689fd07120b2c4cf808d02ee4a2c020840b090e133c24283a71a71009e00080190636002c674837b05f2049c5ac844d246e0f5c05887db004e318c04f80a903062284374840d078207c407d89fc813f000400c800b06f60c6c67482f9024e2d642268c6309aa10b423d85a30be90086025847a80330064035401b8802000200cc1930002002c00c8ab10fb60c6c91b837b0162009c010801b030622840cd86e9081a27a41e081f1052a02ca00cc1930002002c1bd831b1262027c91b80190162006e3ed83d71b02006c054c29501c6296204fc001058e0dec5a983c311164fe200dc00100160dec128804b15b22e741d380e50715002e005809f00360d4201ccaeb0001006e04f800b157e064c000803905f6072c4f4800100361bac304800b0602254c1ab8e8905fd027e005809f1b06064c01c809f00361bac0058301015227a42ae860901d622340c180b50aea254c21783571b8e1b4205ac0a913d2006c05880b481d7000405489e9011a279c00d86eb0c12278c05883d713de02d44fb81fd0a72254c21c862d0f020d9414f40b58dd61f6c14a40a9800200e400d8209221a05f405a409f8002006c375809f032627a42ae86090072072c6e88574813f06fc01cc03900d501e604f80a9233100e60c98a550037002c01c801b157d0146253831304d9006e0008079007227f400d8f0d13ed00e6005803900a2360a051c6fd252902464d78315131d014600080a30072006c05889e313fa064c04689f7012227a407580ed13d612cc02840ed804204b2075c1d3032502460c989fd07ae27bc414809080a301444b340db93fa118c23884650c620b6c29440a38072002c6c1819300160c0401c801b004e008405189fd13c627bc80589f71dc63dfc09e40a38002060c6284039800200e403cc01b25ba01aa01cc1f507ae006c06d803900f2062c0c989fd13e627a421f89e301462b2c4fb87950f021dfc1cd8af319ee3b3c3f240db803606fc0354079800245bc0e08b22807301ac00dc001001601e406d8abf25ba002c06d80792a6e27f4075881b157e0d440c9817d003649c401c838b0c4a04746c040eb81b627f403c881b12d5036e000807900160c0409780eb1b0602340768a6f0306036c38e80df177205643df8b2102ba153c631865d089a055c5ac82ea82bb00040c18fc30062421c04282ea82b31c744508b6b00021c744b740db800204bc00580eb1b0602340768a6f0306228401089fd032602c4180803901b503b600080eb0016360c04689fd032601e409783d713de03b404a819281db0004005830102b21c745dc8faf164603b20acc3d70242057c6c040eb80f200fc0758193029e360207fc00109fe1a1a075c079007e002c18081a30f6a0004163872917222c8c0ac80eb08fe1bc410382f681d70b1c3948b9101fe00fc0008b2301d60bda0acc0010e524bc46cb8e8521e5052658a800082631efc2a187fa825f206c03c40ff8002079c5db4081889a318a01cc0790daa1f6c0b08039052a291c51883330101038e14a80a58242292a03cc001001601e455f953713fa02949eb80e3168e278c4f989eb13e24e344f486a30291038e000955d06a10296000800b157e2d1c00580a506a2064c0be92710fb627cc4f4829503423602052c193014a123423b8952814b002c0db835080f726ac4da8c45135d017e3ae875f00be136426f82cd25d101e60c980010fb6002c03d80a500f2038c6c189fd0162023453780fb852a293c523914d1461038e0008079014a01ec450800b0602360c4fe808d0306008406dc0b31a06104459183a70a9e2fcc1c540b3800229bc15f80af01b6212432e40af8c9e02ba03cc001014a01ec5a380b313fa27cc4f888e900f207ea059c001168e01ec0718001058e2284474801f0faa02cc0d840e380022d1c16380a500f622840058301011a29bc4988b230a9e1974059c65301e90296000807b1142002c18080b31b0602342dc81830042038c05281f1057e104c7d58b228193270c18a89a28167000403d800b06022d1c07d89fd016623a40b0803913e60cec4f840b38002032416388a10b5a2f4c0b280b304424e7c5c3817b1f5610aa064c0011f0624c4064815907aa2c8c2a7918681f700045a3807b00160c0432680c911d2007c0d840c98002322c498407b80f611ea027c783009d029e3c2813680f70f5c00580c91b0602c44fe89ef044a03240058d83036e278c771807b0d6e02c41eb87db2016024431a80fb1db6029c3ba89f4814f029c9f140fb8002002c6c1830103bd01ee00080c90016360c046802b13c601ec53f8a7d01fe2a2203dc0010192002c6c1808d027e06dc05889e307ae27f40488d8100f61e343ae922f09b200c4162879680f727c403d839a819300044f18b4713fa27bc771900b13e6) (ReplayFast.packedGroup 6 0x2ce04286eb017a1e044fe807d003200cc21f89e913d61374322855b01ee1f0a042c0b3010a01e4019820908de037c1d940bd806627da059c08500fa00cc00580e1040204f410f81e7034e1b44030842f089a4c6c0e58c81020a55542bc40a38316087c050c0a3021101f6058800b003200cc03c807d014204b40f5877f0ed242644a9826313d2157403940179102005a050c6eb073219342dc813b0bee341434d8697020213ec28b819f03ce00c402080cd029208dc0de827080fb01f40db8033014101f60058019006601e437592d3002a08fc0af809280f301e403e80bd000e03c401980b101a9028605890eb03d501f637589fd014201e601980b3036e01e440b89fd01a201f418440b3801602cc04485850b120894227819b03e2032c58e40b38066002c059808900f214740838083818a4b4a03cc033016202f403c808301e2001c06ac1eb12a61dfc3b4878113d201ce0588577023e00a4464894d11c21f3c03940838dd602f423d4079817a01e404180d513de00cc104846f0112180c4a98357257a07c407f9069222a14ca07fc0190066180c4a9826314ca287453084c91999035601980bd01065324019800b066e180c23885330272254c3138563022a23c4131839309da22e203cc089017a00cc0058201034a02cc0df813725a6067c03c80ff09b20cfc2258b1a817b0b040db80a1803200cc4f289ef13ee27a423b850f0f0212d420a8118810b00cc035405fa35a00ce0c9803300be05f405086ea80bf00cc37587db01620d2401988170066013404286eb13ea05e402f82090066021406a86ea801b003405e4001826a000211cd189000108c62218000845f1204000422b8f820002112cc950001088e5a68000844330dc000421f96ce000210acc6d0001084e67f80008297052c000405580aa0002108cc4b0001081e167800084030bec00041fda01a00020fdc213000107c6899800083db003433741e799d200020efcde500010756596800083a72d4c00041cda7c200020e5cb590001071e5e9800080ef003403b41c5885600020e1c7ed00010706415800080b3016400041bfa2e600020decd41000106e6723800083634e6c00041ab88c200020d3d171000106969d280008347196c00041a1801a490a0cfd0fb0001066e7e78000831f43f40004183977200020bdccd9000105de5d4800082eb2e9c000408b81160002044c089000105ce56c800082d300340dc416585fa00020b0c2f9000101ce006807282bf0e0c000415d870a00020acc37b0001055e17a800082ab0bcc0004149839a00020a2c1c5000104f60e58000826f06f4000412f86320002070c31f0001021640c803280bf064c52a8033832627f40008085001600cc0f280190fb602c402f86f30056037c070813d17720d24631823519aa1c62070c03303ca021402f86f301be04ba02fc00b006600643ed80b100be038409b8349027b00040448faf21f6015209bc0010066038438e93bf010a0794097c01901b9038602f800b00661f6c070804308f604b600085b90112410414c845726a10386000805f006600643ed838700864b6c181830f01a1017e0008085001600cc0f2801900be1c749df8e5118c603740e2817d263608d438c80e119a1017e23d800b010a006402f812d07361e348939205002904b633a858d00160e9c4f9812d13ea49344f289e70f42051469e412d84a23f0400a405f803200cc0f28abf010a0e1c096812f07b20e6c3c6805f20663f7c6d48cd3098244b425589f4825f27a44f283af076210544f7847707a2254c468826307b6353a096c0010016079400c80891612410207dc777095503ae0008e91277e1a42055c9af0e0a293a042c08501d600ca042c00b006602ac11a80848157002c00c8033015603ae10480a081c726d43828a7e815700041c38b67010a0234128805700be2d642df9248810b00043988cbd277e43ec0188101010a44cc8de4033832627f407d80ab01d62d3c01987db0162002c071909912a636041ab8263025a1ed4339834f074e41ac40d8295148d04b6058812d052a2932096c01901620a5450d80ed949e220407640fb82fa00ca075c033015603ec09689fd003203ac00c89b7024e27c400c895304c62794440836f026e27ca096c0010066172c88641278c12125430689af149a293c08ec78528ea0c3207dc0e3006503ae1468d8081cb26bc3888a4c806700643ed80b100160e1c07280eb01f60a546c0803314b103ae05580e5169e00643ed80fb018e00640588a95138628bc18880ea81f702ac00c83870682000496d847a81cb03944fe40eb95121e0c25d8a590f0a254c20a8187118a22fc4a88d2f0d8606ac86340e58fb60394075804281db0dbc09b40eb816206dc2d280d1050a218c4f789eb13e2180c11285630f0a35ea072c0190166031a03dc07b136102d60b48a20816738cc00040ab832602ac05a80012aba0282055c001016a0c7c3ed80b101562a243018953052a0d5c7e78a588157039405a80ab00320e1c3ed80b10016360414a8033806602ca055c001063e3f3c1ab80ab12a5039605a89fd000238cc4f78d810fb61d343158174816b064c05a80e3801608d46c040b5803202d44fe80c79b0202a60058027011b0004128808c804f002c128802705220d3c1d38b7907a635542fe81550f1a02a205ac001063e)) (q (ReplayFast.packedGroup 6 0x6ec4fe40658032002c19b89a3133206a44cd405f8aba054a011c3af004500160028192803f002c0918032800b007c40b800480b30a4405785f680a30e640d640438036002a00fcd810086001440d874d003e001436a90eb00fd010e0058005003e020c00d9093020e08142fd8b7909b2070200fc01f1b01009e307836f12a5007e021874d003e013c01389e8809f1fc40058235015101263da8d7902350116393812a8087007c019800510361d343ed86d5031a1fc2019c00b006601ca00fc01f1b0100d60b9880124ed007e3a6801f13d2009c044401f803e3602014c00b02b2006439481c5058e04c40a592771142010c1a7401f801600143da9205046235e493b821301161512002d1ad14aa3604002806a802b45640b140058e9a001400c801f002a00a40038045004e00d44c78a4d149e26bc52383d70f06013c28540458032001452c89c3152a2a7c4d180c914d618246158c1b0d4610f421b806d00ca427484f9089165e061c56840358032002c19b8027131e296452680d7149e291c71480448053002c11a8029000a006438f801f002a00d452c89c3152a2a7c4d18a89145e29ac25d931518361054351822d286602ec20d843700924282014c00b003e00541eb815900fa06cc0578094802b007c3a6800500520054027895304c6009c50d8a5901da2932027c12716dd00560058251009e00540af8194809f00a400280190b1a007c3ed803514b2270c54a8a9f13462a2451784bb0f0a1a8c616816d0176105410586851616141c7b74035803e031a014c00b02b200143a6801f07ae012c01a81d7114200a403e801912a6098c027828b0aa216d4924804101ea1a7c6bc832b08060162027c0050e9a007c1eb80350fb6006409f8027036a01d40488a59149a293c4d78a3102663b5c00980c11e4500d601380a514b100a6005804b07ae006430480f10c061834307898f0122296452689af1142086c01a8a30803f1f6c005874d0032001400e80290e3e007c039805100be013c33a80790c1a023403884bd061a1e1452f914d147101c600c89c3134629ac0388a44811b16f42a882151af249240a68d18809f014400c800b011a254c28483570cf22a5454486a3009d0236301860f14ba29f454484b9014d01ce1fe8251033e01cc1a9401f8052002c002808d0b5a071c0f78fd10b02007c94882471d22055c0a8408d8016011c014800500f2180c3068a2114fe29f44da811d151101e6002800b12a60d5c87a815100e754a40d1404787fa09440cf8291022100a6014847a805b05640ea83c1051100a6002800b07ae012c0238953005a01cc2d7802880e700646c1805300160cdc0948783034201cc09089fc80e726541348a3680a7270c09089b4808f002c02580191b060f5c2b686030c1a183c01485af0b5a28dc53e89b51512265401ac785001900b6173821c8053002c2c085850116007c6bc824703aa492200fc223042a00c411f84d2800b360400286eb0e9a007c013c55d0c12002c19b807912a615d41b7836d209613dc01488b9129a23c42128417008d007e00f8005009a32da002cd8100d601cc00f808d0e9a07d400587db005a009c00c800b066e014400386092096413402f81b5082a0db42ba806509ee138c86680291172001424e83e5129a23c401a851100a50236035858d0e9a01cc00f81f50fb6023401686090aba4134131829500f2412c79e841500ca13dc8668deb11922c2c1f286bb086e06644a184e90dba27ca016c019131e286c52c8a4d005a293a029c4cb00a502360058073003e009e11a808d004e27f2039cd81001601f400f807313d20f5c03c80890226036a044c00b02b209440d981730c4a0772039c0731b0101f61df824503f901ce00f89e907ae01cc03cc55d0c12002c19b89530aea098c03bc4f7035d01ce005804b00d5007e04b8d81030a007c4fb402d8626026200fcd81005a11ec00c801f06a100b6016847a80bf298413d8a9e80a300640058337145e262c5118a1d144a3b5c022c22901a5010e66b8174805b3604021801f13e6002c6c081b10ada07d400c89e500a22a544d187850f061a8c02f802d12a60d5c1b78187119223840398045151101ce4a8816d185a01dc0fc8685019e095a016c02d1b02180c54485ad01e6088c2c08f511901017e3c180191346002c0cf8031021e022c0c3816502c207ec7e88951041e0e1c54493850c0605b424981f880a302644f840459fa2002c0498247039a112c26b8203189210b200fc00b036200640ac812f058e081c0e28213045e3a4422584d7085a07cc449847d24ee007c1108c79044d010e6c081f50032002c0198a99151e4ea40218051013228a2021c159025e081c0e281c3042608bc1f790f5040a112c6ba40338016006411a81b107fa09440cf81c500620d3c0458dee8033064c02180790032002c05e804500be022440b803300fa010c05885630f021dfc3b48a59213201cc82640898112015611280548163205c5354085892a287450d81ed12a500ce05e807902fa00cc00c8085157e002c37580430cea02c43bf878113d2011451789b327b6105415580ad018a22e40cf8133020e23ec1a7817118e1011600c807902fa02f44f487810166137407b8044816701f44f54085808600fc02f404380fa02140598007008642643b4877f0f02254c039808513d1) (ReplayFast.packedGroup 6 0x1bcc00c800b01be32f402b819f00620cd40ef4017800a04f4772800280270794002400f8026000c002800b02f600ac0508017004a02ac304855d001e0f5c19b857700ca01b479e807112a50096005815900323414012805d00ae277402c40258302027200bc0050026003c001800b02f602ac01580a107ae0cdc071861312a6098c02b801700ee3cf200bc00b02b2005c0f8816513ba05248de40178016056400c808f002e2a6c0bb401780061bcc03081550135003e0018005001605ec01580a102b21bcc03e80df03de32f40dc80570062077c016800f008205cc1f8803c80270014001801303162b740504013800a000c0f28c6b0055004604580c28013000c005874d046a182414a8f3d209a017c27b86c1124d001600880038006205c0c980090026000c37580050032005c1158061013d005e001800900de1baa004c00b0006005c00980190dd60014112822b004a022c09e802f079600e400483a3004d00be00b80130016001400c8225004a04f4115808b069a518401c9283004f00c422b8238804b002c002800300320cd401786eb0456068c0458145004a2a6c376805a804b1bac1a6834f0496016c01d810c802f004c00180050032002c0268017004a08ac045819d018600c40a4823f005e09c410c81a2804b067c0ae819c802f004c001804d10321bac4fb89e50f021dfc01388b911e2005c6ae80030dd64a5c4f740178032002c19b8991132a180c09c4013802e000c37583d70026018c3bf800b066e1e040d789e8802f0014005817b00060f0c0fe801304ca074c0ac86eb002e223443d840f024a002408681cd035642c40184017802e002c00181d301ce1bac4f5853b13dd005e40c80028027002c00183c303fa074c0ac80050032013440c888b0026023c0f88165035632b4154887f0dd21a3c34a40138006222c026800b078607f40e986eb000a00640098125028e335c004810d04220a4c12581cd0355004e0ac840f0dd20b14154816501162e4a001c00303250036085800a8007000c002800d00320d42006c00b003205ec6c14003802e000c009800d27b6011c01b400d802600940018017000a003435b87db00a6009c0258a590c1201565f28f3c809701540258a5080a701d450d4013804a000c00b8019000a003435b8f4900a600fc43e8027008e268c4e18aad148a0aac5da877f0f02004c0ff8191119224140b44047804e011c550805583c6085a012c003002e0f5c0128055006f018c3b4803680c701d452940378032002c19b8aa1133629443bf803680ab00941eb80030fb601d44f44025801a001400b8025154e01449ab4025800a00347a4800b007e0f5c001801700320cdc028881b00d21da400c899b004a298a028c00b007e0b8a001c9fd00060034002801700a2206c4f289f5004627ac25c89e9082a12cc4694051903600647a480531ad218940288f4e80a70064005871d03ca3ebc06f8335033e00c4045816080070034002801700062a9c029935714b2206c53580190e3a463402a8a8880a700340028003002e2a9c7a4816f26ad000e00b90df00060034002801900a6015605b80ee80a700340ed8003801a001440d803f002e3d240b789f70006014c3b480259376009451e4053802e00646b94037a09a017c0d0401793fa0014006881b0e9a1b540058053002a005c01b806321e61c740f287b501b21b2407584a10de100de00583370efe011c0424017800a0034029801513ca009c01b801713ed00de005871d00d6030c0458054802b206c00c800b00ce01fc01f8335005e0054056819f0062040402c401593ee020c25a8781006e107c260801502d60462041c0b5143501fe0058019007e0cd4017807f02ba022c115407f818600c4371808680cf1c740f28235070e04aa029c005001a002c19b83d70042010c4fb877f00a6003402180051036002c1eb8019024227bc01089f721861dfc01f86b70ada3d2403383a702ce35541c5906b0f3a19044d88a331176004c49e87dd1a35019e0ac834d02e603e466e803f03d21d7422781032545008601f90f30e3a1ed406c86c900361d743788d2d159a056a006c02121be27f4006847a80a727a48268263035d012e304904d04663cf2006c04b004200344fb804713c90036025800b066e0f5c00689e9209a098c0cb8074801b0014005817b07ae012c01080190ada073c799846f0242030c0298a83132a28dc08787810efe0032025c021000a002c21f862513ee019c02583a7074a27ca033c4d907de32042fe84cf13b9012e0cf804a80a317dc2fa882700a1012e1a7834d020251e2023c027002f1e0400b402188f6012c0108005008e27f44f2841513ea008c81b89f2808f00640058047209a0d5c744822a809711ec0258021000a006400589e903ca020c19a802f01123ccc03f8066811316b40e38c8e805f00bc0a4818e810700840028019017227f403fc9e513de27cc00c8987097a13340b684c122b60052033ca9f1346270c5538a89145e2914013806680f3180c653404b88f627a400281e50042002c0f781b9009601ac4fe404b8b5a071c025858480d7002c0c489ee809700e40a48c8e804301ac025800b07ae1f6c010807580160cdc039c6090aba413414a8f3d1e8a01c627b81a08097012c035c9fd13e6002c002817b0615012e4f4800508f6072400583d70096))) (q (q (ReplayFast.packedGroup 4 0x640058f4907563ebc008819f02c2014419a4013801e000c2588a551b02003c00189fd0e1a12c400280191036007c0728013001201ec0418711264e4cac1904013801e000c00f80e5096227f438683d70012009c009401f801e000c2588b4f000a27f4386800b003e012401383d7070e0112007c005007e003c4088002802f3cf408f8070801f001401f8a551b0200a400b8005001e1fc440d874d0fb6001436a801904f627944f48991195200244f740299b02005c007804e802f005c6c0814f0009005e005800502b20f5c07480171b021f6c3f88027800a1b540bf4017801609fc002401380860012007c013001e3604002881b004d003e0098d81001e00643f8801713ca01e44c340278fb6001436a80030e9a1fc413d89f10e1e28ca00bc005022e27ba009c00f00663602007c029000b000c002800f06ce1bf4382836903ca0782007c00b001e1bac0018019002602840268017004e02ac000860906ae254a013c013000602840158c6b0009005e007800301420134015800b000a1bcc00c815903a60f0c40c81fd18d6023c0b281f103560aa465682bf0286331434a4013801e1bac0028003027a004c01387c50aba18248268357002d009e001818b15ba001200bcb1702c9003e0c980050006028c00780050006005c01580258006) (ReplayFast.packedGroup 3 0x1f6c0068009103627944fa841500461ddc07e400d801e004c0038001003d001e00080190fb60014009800b066e0f5c003807300190066008800f03a2000a003c00b00260014010881702b20f5c00186f30306037c01391bd0202277404081d88003001c0128013197a002c0cf8011001e0064000400780061bcc009800501be32f4018810f07ae007440d8011000e002c19b89e90c1215d4038904c804f1f6c008800500261b5407880550281007600186f30026001406f8cbd0062004400c800f003a002c40d800d0202175401a40258026003c002800b0042009200fc0030de6037c06e40118026003c00280030de6)) (q (ReplayFast.packedGroup 2 0x140098001000e000c40d800d0a4612cc00a855b098e279407d89f480130f5c003800b066e0024304904d002e412a004c0050016056400d8008801b0004007800322fe26ca004c00b0006003c00083ab00261bcc05f8a9b0d95001e0008011001e20d40014001800a205c0008003001e083400c8005000e) (ReplayFast.packedGroup 0 0xdf50326000c3798013000e07dc375800f0012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h110 h122 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2911 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z977 u148 148),Z4078,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1629,Z2331⟩,⟨⟨Z454,Z3291,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z616,Z3488,Z616,Z616⟩,Z1375,(R (R Z1952 u110 110) u118 118),Z2654⟩,⟨⟨Z781,Z3868,Z781,Z781⟩,Z1511,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u123 Z3083 123),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z999,Z4094,Z999,Z999⟩,(R u1 Z1656 1),Z2353⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨Z1170,Z4158,Z1170,Z1170⟩,Z1826,(R Z2487 u110 110)⟩,⟨⟨(R u6 Z651 6),Z3553,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u71 Z1999 71),Z2676⟩,⟨⟨(R u65 Z824 65),Z4030,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,(R u123 Z2206 123),Z2818⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z3124 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,(R Z1716 u2 2),Z2398⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3353,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1200,Z1851,(R u54 Z2553 54)⟩,⟨⟨(R u7 Z703 7),Z3644,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u157 157),Z2038,Z2693⟩,⟨⟨Z876,Z4046,Z876,Z876⟩,Z1563,Z2262,Z2839⟩⟩,⟨⟨⟨Z421,Z3227,Z421,Z421⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4126,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1745 u66 66),Z2420⟩,⟨⟨Z577,Z3415,Z577,Z577⟩,Z1277,Z1895,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z745,Z3755,Z745,Z745⟩,Z1488,(R u57 Z2074 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4062,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R Z1609 u64 64) u160 160),Z2280,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4082,Z981,Z981⟩,Z1634,Z2335⟩,⟨⟨Z463,Z3298,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1794 u67 67),Z2467⟩,⟨⟨Z625,Z3498,Z625,Z625⟩,Z1389,(R u7 Z1968 7),Z2658⟩,⟨⟨(R Z789 u72 72),Z4018,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1516,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3095,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3315,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1178,Z4162,Z1178,Z1178⟩,Z1833,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3598,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R u71 Z2004 71),Z2680⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,Z1536,(R u123 Z2216 123),Z2823⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u54 Z3167 54),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2406⟩,⟨⟨Z562,Z3375,Z562,Z562⟩,(R Z1210 u72 72),(R Z1874 u5 5),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3663,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,Z2045,Z2698⟩,⟨⟨Z884,Z4050,Z884,Z884⟩,Z1575,Z2266,Z2844⟩⟩,⟨⟨⟨Z431,(R (R (R Z3234 u59 59) u64 64) u191 191),Z431,Z431⟩,⟨(R u70 Z1091 70),Z4130,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2429⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,(R (R Z1293 u58 58) u154 154),Z1905,Z2630⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,Z1493,(R u57 Z2081 57),(R u54 Z2755 54)⟩,⟨⟨Z931,(R (R Z4066 u27 27) u91 91),Z931,Z931⟩,Z1614,(R Z2298 u173 173),Z2891⟩⟩⟩,⟨⟨⟨⟨Z141,(R u123 (R u121 Z3026 121) 123),Z141,Z141⟩,⟨Z990,Z4086,Z990,Z990⟩,Z1638,Z2340⟩,⟨⟨(R Z472 u66 66),Z3302,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u67 67),Z2471⟩,⟨⟨(R u6 Z635 6),Z3517,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,(R u7 Z1976 7),Z2662⟩,⟨⟨(R u1 Z795 1),Z4022,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,Z2188,Z2808⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z3110 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1025 u5 5),Z4102,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,Z2388⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,⟨(R Z1187 u8 8),Z4166,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1840,(R u57 Z2505 57)⟩,⟨⟨(R Z682 u110 110),Z3610,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1424 u91 91),Z2017,Z2685⟩,⟨⟨Z858,Z4038,Z858,Z858⟩,Z1544,Z2252,Z2831⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4118,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2411⟩,⟨⟨Z568,Z3382,Z568,Z568⟩,(R u57 Z1223 57),Z1880,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2054,(R u54 Z2703 54)⟩,⟨⟨(R Z894 u66 66),Z4054,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1583 u91 91),Z2270,Z2853⟩⟩,⟨⟨⟨Z440,(R u123 Z3244 123),Z440,Z440⟩,⟨(R Z1105 u118 118),Z4134,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1763,Z2433⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨(R Z761 u8 8),Z3817,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1499,Z2126,(R u54 Z2759 54)⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4070 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1618,(R Z2302 u173 173),Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u123 (R u121 Z3037 121) 123),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z995,Z4090,Z995,Z995⟩,(R u1 Z1649 1),Z2345⟩,⟨⟨Z481,Z3306,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u44 44) u164 164),(R Z2483 u110 110)⟩,⟨⟨(R u6 Z644 6),Z3545,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,(R u71 Z1991 71),Z2666⟩,⟨⟨(R u1 Z806 1),Z4026,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2813⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z3117 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1034,Z4106,Z1034,Z1034⟩,Z1704,Z2393⟩,⟨⟨Z538,Z3327,Z538,Z538⟩,Z1193,Z1847,(R u54 Z2542 54)⟩,⟨⟨(R u7 Z695 7),Z3633,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1434,Z2028,Z2689⟩,⟨⟨(R Z870 u2 2),Z4042,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1557 u27 27),Z2256,Z2835⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R Z3210 u110 110) u118 118) u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4122,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1741 u66 66),Z2415⟩,⟨⟨Z573,Z3388,Z573,Z573⟩,(R u57 Z1235 57),Z1886,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3746,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,(R Z2062 u72 72),(R Z2726 u181 181)⟩,⟨⟨Z898,Z4058,Z898,Z898⟩,Z1589,Z2274,Z2858⟩⟩,⟨⟨⟨Z448,(R u123 Z3255 123),Z448,Z448⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1772 u3 3),Z2439⟩,⟨⟨Z609,Z3471,Z609,Z609⟩,(R (R Z1318 u89 89) u122 122),(R u54 (R u6 Z1925 6) 54),Z2650⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,Z1506,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u54 Z2764 54)⟩,⟨⟨(R Z972 u148 148),(R (R Z4074 u27 27) u91 91),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1624,(R (R Z2326 u110 110) u125 125),(R Z2907 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2923 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z4079,Z978,Z978⟩,Z1630,Z2332⟩,⟨⟨Z457,Z3292,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z618,Z3489,Z618,Z618⟩,Z1386,Z1958,Z2655⟩,⟨⟨Z784,Z4015,Z784,Z784⟩,Z1512,(R (R Z2165 u105 105) u110 110),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3084 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4095,Z1000,Z1000⟩,(R u1 Z1659 1),Z2354⟩,⟨⟨Z504,Z3311,Z504,Z504⟩,⟨Z1172,Z4159,Z1172,Z1172⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3555,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u71 Z2000 71),Z2677⟩,⟨⟨(R u65 Z830 65),Z4031,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,(R u123 Z2213 123),Z2819⟩⟩,⟨⟨⟨Z368,Z3129,Z368,Z368⟩,⟨Z1043,Z4111,Z1043,Z1043⟩,(R Z1718 u2 2),Z2399⟩,⟨⟨Z554,Z3359,Z554,Z554⟩,Z1202,Z1852,(R u54 Z2560 54)⟩,⟨⟨(R u7 Z704 7),Z3645,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u157 157),Z2040,Z2694⟩,⟨⟨Z878,Z4047,Z878,Z878⟩,Z1564,Z2263,Z2840⟩⟩,⟨⟨⟨Z424,Z3231,Z424,Z424⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4127,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1746,Z2421⟩,⟨⟨Z578,Z3417,Z578,Z578⟩,Z1286,(R Z1900 u69 69),(R u123 Z2625 123)⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,Z1490,(R u57 Z2076 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4063 u27 27) u91 91),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R Z1610 u64 64) u160 160),Z2283,(R u54 Z2875 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4083,Z984,Z984⟩,Z1635,Z2336⟩,⟨⟨Z466,Z3299,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u67 67),Z2468⟩,⟨⟨(R Z627 u69 69),Z3500,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u7 Z1971 7),Z2659⟩,⟨⟨(R Z790 u72 72),Z4019,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1517,(R (R Z2169 u110 110) u122 122),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3098,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4099,Z1004,Z1004⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3316,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1181,Z4163,Z1181,Z1181⟩,Z1836,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2005,Z2681⟩,⟨⟨Z849,Z4035,Z849,Z849⟩,Z1537,(R Z2218 u105 105),Z2824⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u54 Z3178 54),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2408⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,(R Z1212 u72 72),(R Z1875 u5 5),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3665,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2048,Z2699⟩,⟨⟨Z886,Z4051,Z886,Z886⟩,Z1576,Z2267,Z2845⟩⟩,⟨⟨⟨Z433,(R (R (R Z3236 u59 59) u64 64) u191 191),Z433,Z433⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2430⟩,⟨⟨Z592,Z3441,Z592,Z592⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1912 6),(R u123 Z2638 123)⟩,⟨⟨Z755,Z3811,Z755,Z755⟩,Z1494,(R u57 Z2083 57),(R u54 Z2756 54)⟩,⟨⟨Z937,(R (R Z4067 u27 27) u91 91),Z937,Z937⟩,Z1615,(R Z2299 u173 173),Z2892⟩⟩⟩,⟨⟨⟨⟨Z161,(R u123 (R u121 Z3027 121) 123),Z161,Z161⟩,⟨Z992,Z4087,Z992,Z992⟩,Z1639,Z2341⟩,⟨⟨(R Z473 u66 66),Z3303,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2478⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R u7 Z1977 7),Z2663⟩,⟨⟨(R u1 Z798 1),Z4023,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2810⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3111 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4103,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,Z2389⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,⟨(R Z1189 u8 8),Z4167,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1841,(R u57 Z2506 57)⟩,⟨⟨Z686,Z3611,Z686,Z686⟩,(R Z1425 u91 91),Z2019,Z2686⟩,⟨⟨Z860,Z4039,Z860,Z860⟩,Z1549,Z2253,Z2832⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4119,Z1057,Z1057⟩,Z1731,Z2412⟩,⟨⟨Z569,Z3384,Z569,Z569⟩,(R u57 Z1225 57),Z1881,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2059 u72 72),(R u54 Z2704 54)⟩,⟨⟨(R Z895 u66 66),Z4055,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1585 u91 91),Z2271,Z2854⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3245,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1110,Z4135,Z1110,Z1110⟩,(R Z1768 u3 3),Z2434⟩,⟨⟨(R Z602 u5 5),Z3449,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,(R u54 (R u6 Z1921 6) 54),Z2647⟩,⟨⟨(R Z763 u8 8),Z3818,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1500,Z2135,(R u54 Z2760 54)⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4071 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1620,Z2317,Z2903⟩⟩⟩,⟨⟨⟨⟨Z187,(R u123 (R u121 Z3039 121) 123),Z187,Z187⟩,⟨Z996,Z4091,Z996,Z996⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨Z487,Z3307,Z487,Z487⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R (R Z1823 u44 44) u164 164),(R Z2484 u110 110)⟩,⟨⟨(R u6 Z647 6),Z3546,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R u71 Z1993 71),Z2667⟩,⟨⟨(R u1 Z811 1),Z4027,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1528,(R (R Z2196 u59 59) u171 171),Z2814⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4107,Z1035,Z1035⟩,Z1707,Z2394⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3328,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1194,Z1848,(R u54 Z2547 54)⟩,⟨⟨(R u7 Z697 7),Z3635,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1439,(R Z2033 u8 8),Z2690⟩,⟨⟨Z872,Z4043,Z872,Z872⟩,(R Z1559 u27 27),Z2258,Z2836⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3211,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4123,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1742 u66 66),Z2416⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,(R Z1237 u27 27),Z1889,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z735,Z3749,Z735,Z735⟩,Z1485,(R u57 Z2067 57),Z2742⟩,⟨⟨Z902,Z4059,Z902,Z902⟩,Z1590,Z2275,Z2859⟩⟩,⟨⟨⟨Z450,(R u123 Z3256 123),Z450,Z450⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2450⟩,⟨⟨Z610,Z3472,Z610,Z610⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2651⟩,⟨⟨Z775,Z3854,Z775,Z775⟩,Z1508,(R (R Z2142 u58 58) u170 170),(R u54 Z2765 54)⟩,⟨⟨(R Z973 u148 148),(R (R Z4075 u27 27) u91 91),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1626,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z2908 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z4080,Z979,Z979⟩,Z1631,Z2333⟩,⟨⟨Z459,Z3293,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z619,Z3491,Z619,Z619⟩,Z1387,(R u7 Z1965 7),Z2656⟩,⟨⟨(R Z786 u72 72),Z4016,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1513,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3086 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4096,Z1001,Z1001⟩,(R Z1661 u161 161),Z2382⟩,⟨⟨Z507,Z3312,Z507,Z507⟩,⟨Z1174,Z4160,Z1174,Z1174⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3583,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R u71 Z2002 71),Z2678⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4032,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1533,Z2214,Z2820⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4112,Z1045,Z1045⟩,Z1720,Z2401⟩,⟨⟨Z557,Z3372,Z557,Z557⟩,Z1204,Z1860,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3651,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u157 157),Z2042,Z2695⟩,⟨⟨Z880,(R (R Z4048 u27 27) u91 91),Z880,Z880⟩,Z1569,Z2264,Z2841⟩⟩,⟨⟨⟨Z425,(R (R (R Z3232 u59 59) u64 64) u191 191),Z425,Z425⟩,⟨(R u70 Z1086 70),Z4128,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2422⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,(R (R Z1291 u58 58) u154 154),(R Z1901 u69 69),Z2627⟩,⟨⟨Z749,Z3757,Z749,Z749⟩,Z1491,(R u57 Z2078 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z925,(R (R Z4064 u27 27) u91 91),Z925,Z925⟩,(R (R Z1612 u64 64) u160 160),Z2289,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4084,Z986,Z986⟩,Z1636,Z2337⟩,⟨⟨(R Z468 u66 66),Z3300,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u67 67),Z2469⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u7 Z1973 7),Z2660⟩,⟨⟨(R Z791 u72 72),Z4020,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1518,Z2170,Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3104 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4100,Z1019,Z1019⟩,(R (R Z1687 u105 105) u113 113),Z2386⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3317,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4164,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1837,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3606,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1422 u91 91),Z2011,Z2683⟩,⟨⟨Z854,Z4036,Z854,Z854⟩,Z1538,Z2250,Z2829⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4116,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2409⟩,⟨⟨Z565,Z3378,Z565,Z565⟩,(R Z1213 u72 72),(R Z1876 u5 5),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),Z2049,Z2700⟩,⟨⟨Z889,Z4052,Z889,Z889⟩,(R Z1581 u91 91),Z2268,Z2846⟩⟩,⟨⟨⟨Z434,(R u123 Z3242 123),Z434,Z434⟩,⟨(R u70 Z1097 70),Z4132,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2431⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,(R (R Z1295 u58 58) u154 154),(R u54 (R u6 Z1915 6) 54),Z2639⟩,⟨⟨Z758,Z3813,Z758,Z758⟩,Z1496,Z2117,(R u54 Z2757 54)⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4068 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1616,(R Z2300 u173 173),Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u123 (R u121 Z3028 121) 123),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z993,Z4088,Z993,Z993⟩,(R u1 Z1644 1),Z2342⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,Z2479⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R u7 Z1978 7),Z2664⟩,⟨⟨(R u1 Z802 1),Z4024,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2811⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z3112 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,Z4104,Z1031,Z1031⟩,Z1698,Z2390⟩,⟨⟨Z529,Z3321,Z529,Z529⟩,Z1190,Z1842,Z2511⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u91 91),Z2022,Z2687⟩,⟨⟨Z863,Z4040,Z863,Z863⟩,Z1550,Z2254,Z2833⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R Z3208 u110 110) u118 118) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4120,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2413⟩,⟨⟨Z570,Z3385,Z570,Z570⟩,(R u57 Z1226 57),Z1883,Z2594⟩,⟨⟨(R u71 Z729 71),Z3742,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2060 u72 72),(R u54 Z2706 54)⟩,⟨⟨(R Z896 u66 66),Z4056,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1586 u91 91),Z2272,Z2855⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3247,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1769 u3 3),Z2435⟩,⟨⟨(R Z604 u5 5),Z3469,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1312,(R u6 Z1923 6),Z2648⟩,⟨⟨Z769,Z3823,Z769,Z769⟩,Z1502,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u54 Z2761 54)⟩,⟨⟨Z951,(R (R Z4072 u27 27) u91 91),Z951,Z951⟩,Z1621,(R (R (R Z2323 u105 105) u110 110) u125 125),Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u123 (R Z3050 u91 91) 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z997,Z4092,Z997,Z997⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3308,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,(R (R Z1824 u44 44) u164 164),(R Z2485 u110 110)⟩,⟨⟨(R u6 Z648 6),Z3547,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,(R u71 Z1994 71),Z2674⟩,⟨⟨(R Z814 u145 145),Z4028,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1529,Z2201,Z2815⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3122 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4108,Z1037,Z1037⟩,Z1710,Z2395⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3351,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1196,Z1849,(R u54 Z2548 54)⟩,⟨⟨(R u7 Z700 7),Z3641,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u157 157),(R Z2034 u8 8),Z2691⟩,⟨⟨Z873,Z4044,Z873,Z873⟩,(R Z1560 u27 27),Z2260,Z2837⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3225,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4124,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1743 u66 66),Z2418⟩,⟨⟨Z575,Z3412,Z575,Z575⟩,Z1269,Z1890,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z739,Z3750,Z739,Z739⟩,Z1486,(R u57 Z2070 57),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z905,Z4060,Z905,Z905⟩,Z1595,Z2276,(R u54 Z2862 54)⟩⟩,⟨⟨⟨Z451,Z3257,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4140,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z612,Z3473,Z612,Z612⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2652⟩,⟨⟨Z777,Z3865,Z777,Z777⟩,Z1509,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u54 Z2766 54)⟩,⟨⟨(R Z975 u148 148),(R (R Z4076 u27 27) u91 91),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1627,(R (R Z2328 u105 105) u125 125),(R Z2909 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z2925 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z4081,Z980,Z980⟩,Z1633,Z2334⟩,⟨⟨Z460,Z3294,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4145,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2466⟩,⟨⟨Z622,Z3495,Z622,Z622⟩,Z1388,(R u7 Z1967 7),Z2657⟩,⟨⟨(R Z787 u72 72),(R (R Z4017 u27 27) u91 91),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1514,(R (R Z2167 u105 105) u122 122),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3087 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z4097,Z1002,Z1002⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨Z513,Z3313,Z513,Z513⟩,⟨Z1176,Z4161,Z1176,Z1176⟩,Z1831,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3585,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R u71 Z2003 71),Z2679⟩,⟨⟨Z845,(R (R Z4033 u27 27) u91 91),Z845,Z845⟩,Z1534,(R u123 Z2215 123),Z2821⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u54 Z3166 54),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4113,Z1048,Z1048⟩,Z1721,Z2404⟩,⟨⟨Z560,Z3373,Z560,Z560⟩,Z1207,Z1869,Z2583⟩,⟨⟨(R u71 Z714 71),Z3661,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2043,Z2697⟩,⟨⟨Z882,Z4049,Z882,Z882⟩,Z1570,Z2265,Z2843⟩⟩,⟨⟨⟨Z428,(R (R (R Z3233 u59 59) u64 64) u191 191),Z428,Z428⟩,⟨(R u70 Z1089 70),Z4129,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2424⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,(R (R Z1292 u58 58) u154 154),(R Z1902 u69 69),(R u123 Z2629 123)⟩,⟨⟨Z751,Z3773,Z751,Z751⟩,Z1492,(R u57 Z2080 57),(R u54 Z2754 54)⟩,⟨⟨Z928,(R (R Z4065 u27 27) u91 91),Z928,Z928⟩,(R (R Z1613 u64 64) u160 160),(R Z2297 u173 173),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z988,Z4085,Z988,Z988⟩,Z1637,Z2339⟩,⟨⟨(R Z469 u66 66),Z3301,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u67 67),Z2470⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,Z1392,(R u7 Z1974 7),Z2661⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,Z1519,Z2181,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3106 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4101,Z1022,Z1022⟩,Z1693,Z2387⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3318,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4165,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3608,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u91 91),Z2016,Z2684⟩,⟨⟨Z856,Z4037,Z856,Z856⟩,Z1543,Z2251,Z2830⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1055 u69 69),Z4117,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,Z2410⟩,⟨⟨Z566,Z3380,Z566,Z566⟩,(R Z1215 u72 72),Z1879,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),Z2051,(R u54 Z2701 54)⟩,⟨⟨(R Z892 u66 66),Z4053,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1582 u91 91),Z2269,Z2847⟩⟩,⟨⟨⟨Z437,(R u123 Z3243 123),Z437,Z437⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2432⟩,⟨⟨Z599,Z3445,Z599,Z599⟩,Z1306,(R u6 Z1918 6),(R u123 Z2640 123)⟩,⟨⟨(R Z760 u8 8),Z3816,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1497,Z2124,(R u54 Z2758 54)⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4069 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1617,(R Z2301 u173 173),Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u123 (R u121 Z3036 121) 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z994,Z4089,Z994,Z994⟩,(R u1 Z1647 1),Z2343⟩,⟨⟨Z478,Z3305,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4153,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,(R Z2482 u110 110)⟩,⟨⟨(R u6 Z642 6),Z3524,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1400 u27 27),(R u71 Z1988 71),Z2665⟩,⟨⟨(R u1 Z804 1),Z4025,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z3116 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,Z1701,Z2392⟩,⟨⟨Z532,Z3323,Z532,Z532⟩,Z1191,Z1846,Z2541⟩,⟨⟨(R u7 Z694 7),Z3632,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2025,Z2688⟩,⟨⟨(R Z868 u2 2),Z4041,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1555 u27 27),Z2255,Z2834⟩⟩,⟨⟨⟨(R Z391 u137 137),(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2414⟩,⟨⟨Z572,Z3386,Z572,Z572⟩,(R u57 Z1234 57),Z1884,Z2606⟩,⟨⟨(R u71 Z730 71),Z3743,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R Z2061 u72 72),(R u54 Z2707 54)⟩,⟨⟨(R Z897 u66 66),Z4057,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1587,Z2273,Z2857⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u123 Z3254 123),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1771 u3 3),Z2437⟩,⟨⟨Z607,Z3470,Z607,Z607⟩,(R (R Z1317 u89 89) u122 122),(R u54 (R u6 Z1924 6) 54),Z2649⟩,⟨⟨Z771,Z3824,Z771,Z771⟩,Z1505,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u54 Z2762 54)⟩,⟨⟨Z958,(R (R Z4073 u27 27) u91 91),Z958,Z958⟩,Z1622,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z2906 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3052,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z998,Z4093,Z998,Z998⟩,(R u1 Z1655 1),Z2351⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3309,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1168,Z4157,Z1168,Z1168⟩,(R (R Z1825 u44 44) u164 164),Z2486⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u71 Z1997 71),Z2675⟩,⟨⟨(R u65 Z821 65),Z4029,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,(R u123 Z2202 123),Z2817⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3123 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,(R Z1715 u2 2),Z2396⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3352,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1198,Z1850,Z2551⟩,⟨⟨(R u7 Z701 7),Z3642,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u157 157),(R Z2035 u8 8),Z2692⟩,⟨⟨Z875,Z4045,Z875,Z875⟩,Z1562,Z2261,Z2838⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3226,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4125,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u66 66),Z2419⟩,⟨⟨Z576,Z3413,Z576,Z576⟩,Z1275,Z1892,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z742,Z3754,Z742,Z742⟩,Z1487,(R u57 Z2072 57),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z911,Z4061,Z911,Z911⟩,Z1601,Z2278,(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z453,(R Z3261 u125 125),Z453,Z453⟩,⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3475,Z613,Z613⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2653⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,Z1510,Z2158,(R u54 Z2767 54)⟩,⟨⟨(R Z976 u148 148),Z4077,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1628,Z2330,Z2910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
