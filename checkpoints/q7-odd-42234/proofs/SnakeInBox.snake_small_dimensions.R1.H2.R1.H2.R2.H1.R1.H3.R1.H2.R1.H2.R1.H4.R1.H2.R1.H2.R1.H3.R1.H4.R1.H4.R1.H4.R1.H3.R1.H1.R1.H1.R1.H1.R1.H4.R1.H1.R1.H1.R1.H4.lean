import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2464131 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 126454038577176) (lf 11342766243) (lf 11342766243)) (lf 69823216705567) (lf 7181459523)) (node (node (lf 1302663) (lf 3277113) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 66528037642313)) (node (node (lf 84626873552489231146975240) (lf 3375473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12550824099) (lf 16040714443) (lf 61030076833871)) (node (node (lf 14966579351) (lf 10200743943) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 68725718605853) (lf 8523849851))) (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 136350717116456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866527) (lf 13134550210374361710628)) (node (node (lf 1812111379) (lf 3424579) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 99135754491495030974873608) (lf 1117020816129425576)) (node (node (lf 120407194837147) (lf 3539321) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 6107586579) (lf 140203773485287)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 14832803997) (lf 140754468700348))) (node (node (node (lf 40134926082057) (lf 3277089) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 12482838586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 13208364209366475784230)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 1818822) (lf 7584210993)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 1826975) (lf 140754603065566))) (node (node (node (lf 1417373) (lf 3195179) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 131954281152576) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 62129454243941)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8855234388183685070992) (lf 5436465227) (lf 8389533741)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526425) (lf 104576584825608357357961242) (lf 1007699)) (node (node (lf 99517413531813) (lf 16107044881) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 17248788689) (lf 17249050865)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 138548666662936) (lf 15503532199) (lf 15503532199)) (lf 106115691405487) (lf 15772459235)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 132506789404901)) (node (node (lf 720660063086346376) (lf 3539313) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661834789) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 35736342749209) (lf 12482723847) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124558541550665754) (lf 12839492372788570325020) (lf 8523833451))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 105565196386356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 128108474179749)) (node (node (lf 5570256915) (lf 3375433) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 50033081278531) (lf 7449960547)) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (lf 12416606359) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 139103053717661) (lf 2089087))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 126456320278586) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 3440987) (lf 86321931657363) (lf 86321931657363)) (lf 91882494649641645491191824) (lf 630859) (lf 8389533803)) (node (node (lf 6241624093) (lf 11274616837) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 14899789974) (lf 132507192074449)) (node (node (lf 29140078370853) (lf 589841) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 17114587355) (lf 140203706269886))) (node (node (node (lf 253969) (lf 3440943) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 14227767368) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 66528037642343)) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 5302214727) (lf 13429788193594112835628)) (node (node (lf 6375612447) (lf 15704342533) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 122610379350171) (lf 679987)) (node (node (lf 6641602578041397330052) (lf 16912449553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697964) (lf 140752388325536) (lf 141303956250817)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 105564391079976) (lf 15503581351) (lf 15503581351)) (lf 12953575583) (lf 15504007363)) (node (node (lf 139273) (lf 3326271) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 132506789404841)) (node (node (lf 828750302635262088) (lf 3539315) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363446580124630417428) (lf 14027448525) (lf 140203907735787)) (node (node (lf 10805829785) (lf 1105992) (lf 10805829785) (lf 10805829785)) (lf 103916399648939) (lf 14832853149) (lf 8255266875))) (node (node (node (lf 1613957) (lf 3424537) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 125356405981236) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238511067168) (lf 125909249589412)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 12013854871) (lf 12544200348022960848916) (lf 9372026984762366017710)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 69825364451359) (lf 1720444884831944766))) (node (node (node (lf 630789) (lf 3309863) (lf 630789) (lf 630789)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 127008828350631)) (node (node (lf 117108525670547) (lf 3162463) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 761933) (lf 7181475917)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 8120770585) (lf 132507191877809)) (node (node (lf 88253503491431971867082756) (lf 14630469649) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 17114587343) (lf 141304358969585))) (node (node (node (lf 647175) (lf 3227955) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 15704342600) (lf 3288703013) (lf 3288703013)) (lf 1017924579749298371) (lf 66527500754985)) (node (node (lf 10671546515) (lf 3391851) (lf 10671546515) (lf 10671546515)) (lf 11289668610479358230546) (lf 7449862223) (lf 69826572574827)) (node (node (lf 10805829787) (lf 16643981317) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 122060556427418) (lf 2039929)) (node (node (lf 8412526040113757855876) (lf 92369177608216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808193998979228) (lf 1859683) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 125355600674856) (lf 31338833174565) (lf 31338833174565)) (lf 12819325103) (lf 8634112179769926238370)) (node (node (lf 1187977) (lf 3440961) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 15503843527) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3424633) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 6107603027) (lf 132507192058063)) (node (node (lf 12953329821) (lf 14630838362) (lf 12953329821) (lf 12953329821)) (lf 102816351084699) (lf 139103053766861) (lf 1711436586065559612))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 136351522422836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421857) (lf 13208364209916567371846)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622121) (lf 138554572243056) (lf 35737416622121) (lf 35737416622121)) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 2214830107) (lf 3441023) (lf 2214830107) (lf 2214830107)) (lf 101167016493206) (lf 14295793812) (lf 9372022478413690945710)) (node (node (lf 15235080355) (lf 11274616849) (lf 15235080355) (lf 15235080355)) (lf 35738221977645) (lf 17114587355) (lf 141304358887647))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 119859653066816) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 1044962122311188646)) (node (node (lf 117110136316053) (lf 3162467) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 14027432133) (lf 8389533797)) (node (node (lf 14832378013) (lf 14227767301) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 52233044189211) (lf 1085498367650955440)) (node (node (lf 125905424130211) (lf 15435874321) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 14967087265) (lf 17249067201))) (node (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 499757) (lf 17046683720) (lf 499757) (lf 499757)) (lf 55531042054213) (lf 62129454227497)) (node (node (lf 18143619751945) (lf 3342701) (lf 18143619751945) (lf 18143619751945)) (lf 12148170899) (lf 14966989007) (lf 62129856897071)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 51133398294605) (lf 140754200363192)) (node (node (lf 56628003266595) (lf 10201137176) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956091) (lf 6778806307) (lf 3227907))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 128653061865496) (lf 127004935774371) (lf 127004935774371)) (lf 11732417495893935505438) (lf 7181459491)) (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 66528037642281)) (node (node (lf 88520954929301) (lf 3441009) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 14966972615) (lf 61030076833839)) (node (node (lf 14966841503) (lf 10201653272) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 68725718556749) (lf 8389615723))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 138549740404776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 17114325167) (lf 128108474425541)) (node (node (lf 3422724115) (lf 3490115) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 1117024664621465768)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 1744981) (lf 131407411994831)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 16980353229) (lf 140754468700348))) (node (node (node (lf 79791760533807327459983364) (lf 3293473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 128108608643271)) (node (node (lf 46732801187861) (lf 3293529) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446953) (lf 1053955576194228418) (lf 129207784521898)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 1818774) (lf 7584161873)) (node (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 17114587343) (lf 140754603065534))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 136352327729216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 66527500755045)) (node (node (lf 7822230220957885309060) (lf 3457381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8855301943827497320592) (lf 5436465223) (lf 8389435469)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 16711688377) (lf 104576584816600607743361050) (lf 1007667)) (node (node (lf 125905692598437) (lf 16107315312) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 14832771233) (lf 141304224686273)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 139648178307096) (lf 11745419427) (lf 11745419427)) (lf 106115691405471) (lf 15369789635)) (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 136904835916005)) (node (node (lf 828750302635278484) (lf 3359091) (lf 828750302635278484) (lf 828750302635278484)) (lf 29140480991253) (lf 1712209) (lf 69826438291503)) (node (node (lf 35736342732825) (lf 12885426183) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550600218) (lf 14832853205) (lf 8523833435))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 12080185396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738221944865) (lf 127558718603460)) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 7449960523)) (node (node (lf 120407194820755) (lf 3416479) (lf 120407194820755) (lf 120407194820755)) (lf 12819308711) (lf 6241820693) (lf 140203773452495)) (node (node (lf 6644097059) (lf 16644104312) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 9298154428528259072156) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3309861) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728417) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (lf 91882494649641645356941328) (lf 6241787981) (lf 7584178253)) (node (node (lf 85837127663781805736280084) (lf 11275378728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 8120868937) (lf 132507192074417)) (node (node (lf 55528357437477) (lf 1187912) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 14967070879) (lf 141304359002361))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 14630469704) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 62129454243913)) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (lf 3557187603) (lf 7449731147) (lf 13429788190295175299116)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 121510733373595) (lf 1666398938913718322)) (node (node (lf 8412490009117514285188) (lf 16912621692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697948) (lf 1153043565163184288) (lf 17249018049)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 11274879016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114341567) (lf 15504007331)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (lf 12027628456416746422278) (lf 136904835915945)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 16174948559) (lf 132507192090831)) (node (node (lf 12953329823) (lf 14227767303) (lf 12953329823) (lf 12953329823)) (lf 103916399648923) (lf 121510733455565) (lf 8255135803))) (node (node (node (lf 73735) (lf 3490073) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 126455917625396) (lf 128104447402121) (lf 128104447402121)) (lf 11806208974138999439392) (lf 127558718357668)) (node (node (lf 12013723795) (lf 3342667) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 138554169589866) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 109412288176132714901618730)) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819161239) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 12013838499) (lf 17046757502) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 1576312102422429726) (lf 14093884496544365527102))) (node (node (node (lf 368669) (lf 3375401) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 131407143297191)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 14027432139) (lf 7181475885)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 1549304248150851608) (lf 132506789224625)) (node (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 17114587295) (lf 17249067257))) (node (node (node (lf 385055) (lf 3277107) (lf 385055) (lf 385055)) (node (lf 401453) (lf 16107044936) (lf 401453) (lf 401453)) (lf 1613893) (lf 57731273269289)) (node (node (lf 1237139) (lf 3457387) (lf 1237139) (lf 1237139)) (lf 1482931) (lf 100949364644900102929465414) (lf 62129856929839)) (node (node (lf 10805829783) (lf 16644087928) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 120960977551514) (lf 206716307046456)) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 6913040483) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 126455112319016) (lf 31339370061861) (lf 31339370061861)) (lf 12819325087) (lf 1876069)) (node (node (lf 1319057) (lf 3473729) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 1035941177349128326) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 3449251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 5704933443) (lf 132507192058031)) (node (node (lf 12953329817) (lf 15301640199) (lf 12953329817) (lf 12953329817)) (lf 855787295844221098) (lf 139103053766813) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 138550545711156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 13208364209916567371814)) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 139654083887216) (lf 62125695688745) (lf 62125695688745)) (lf 129206509461699) (lf 129207851638955)) (node (node (lf 1946378261) (lf 3473791) (lf 1946378261) (lf 1946378261)) (lf 104465954029718) (lf 120960574849172) (lf 1974385)) (node (node (lf 12013887651) (lf 11275477032) (lf 12013887651) (lf 12013887651)) (lf 35738221977629) (lf 14967070879) (lf 141304358887615))) (node (node (node (lf 1286289) (lf 3506473) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 125357211287616) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 1071984270166769830)) (node (node (lf 117110136348821) (lf 3260771) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 14832771277) (lf 7584129101)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 51133398278171) (lf 1153054011731607728)) (node (node (lf 99517413499043) (lf 15436226662) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 17248805073) (lf 141304224751857))) (node (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 66527500738633)) (node (node (lf 2214797333) (lf 3285391) (lf 2214797333) (lf 2214797333)) (lf 1532083) (lf 16040730831) (lf 69826572574799)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 68725718605909) (lf 17181909176)) (node (node (lf 10846892702916925472774) (lf 116558433779736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956079) (lf 7181492323) (lf 3260675))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 131951596797976) (lf 11745435815) (lf 11745435815)) (lf 11732696719070832476190) (lf 106993846205060452603936802)) (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 62129453998121)) (node (node (lf 101715094462613) (lf 3457393) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 16040714439) (lf 69826438324303)) (node (node (lf 8191210140627843104918) (lf 11274616839) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94902964506261946789871642) (lf 68725718556701) (lf 8389615707))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 139649252048936) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17114325151) (lf 128108474425509)) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 1117024664621449384)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 5704933397) (lf 131407411994799)) (node (node (lf 6644080675) (lf 16107044871) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 16980353181) (lf 16980345020))) (node (node (node (lf 684626317392527492) (lf 3178789) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 128108608643239)) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91880723694654925561987088) (lf 1053962173398221003) (lf 1071985919098699946)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 1622166) (lf 7583965233)) (node (node (lf 55528088969251) (lf 12885426193) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 17114587295) (lf 140754602934462))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 138551351017536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 57731273498697)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 6376005711) (lf 8389435437)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 104576584825607806998102042) (lf 811091)) (node (node (lf 125906229469349) (lf 16643981329) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 140752388325584) (lf 17249050817)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 15369789603)) (node (node (lf 927837191354318982) (lf 3211583) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 128108608659625)) (node (node (lf 828746454143238280) (lf 3391859) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608782372) (lf 62127843434569) (lf 110620845065368920025317422)) (node (node (lf 10625473221738958618640) (lf 12886007872) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 94905178115550791936065562) (lf 14832853197) (lf 8523833403))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 127558718603428)) (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 7449960491)) (node (node (lf 120409073901723) (lf 3441021) (lf 120409073901723) (lf 120409073901723)) (lf 12819308695) (lf 5704818709) (lf 140203773452463)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 1826911) (lf 1720444884832075870))) (node (node (node (lf 630801) (lf 3211559) (lf 630801) (lf 630801)) (node (lf 96218878664867) (lf 131953878499386) (lf 96218878664867) (lf 96218878664867)) (lf 106115288670369) (lf 131407143526599)) (node (node (lf 117108257235091) (lf 3277149) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 663629) (lf 7584178221)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 5704851481) (lf 141303419363537)) (node (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 140202699612367) (lf 141304359002353))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 15301640264) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 62129454243881)) (node (node (lf 10671562903) (lf 3457383) (lf 10671562903) (lf 10671562903)) (lf 3959840803) (lf 6375989319) (lf 1957999)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 122610245001371) (lf 1859763)) (node (node (lf 8412526037914533249156) (lf 17046683665) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401632412) (lf 140752388227232) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 15772442819)) (node (node (lf 401425) (lf 3375425) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 13893165251) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 16174948557) (lf 132507192090799)) (node (node (lf 106113677893785) (lf 14228185172) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 139103053766869) (lf 2072701))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 128654940913716) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 1892455)) (node (node (lf 801725406134829203) (lf 3359055) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8781505959783715651750) (lf 139653681234026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 131407411962059)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954128038) (lf 14765695172) (lf 9372026984762365821102)) (node (node (lf 11476983971) (lf 10200743953) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 1827035) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3408169) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 12885491776) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 1071984270166999238)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 13758980293) (lf 8389484621)) (node (node (lf 10805813397) (lf 589829) (lf 10805813397) (lf 10805813397)) (lf 11511308769138242289688) (lf 1794139) (lf 1153054011731804368)) (node (node (lf 88255274414894044026257412) (lf 15301640209) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 14967087313) (lf 17249067249))) (node (node (node (lf 647199) (lf 3375413) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 16643981384) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 66528037642341)) (node (node (lf 1302679) (lf 3178861) (lf 1302679) (lf 1302679)) (lf 12550840499) (lf 14027448523) (lf 69826572574823)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 122060489179290) (lf 141303956185273)) (node (node (lf 56627600613411) (lf 102264782405656) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244527) (lf 7181475939) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 128654135607336) (lf 57727649128485) (lf 57727649128485)) (lf 17114325179) (lf 6778806309)) (node (node (lf 1450129) (lf 3522881) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 5436416071) (lf 1117024664621465828)) (node (node (lf 10404368998033204142098) (lf 3473785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 5704933395) (lf 140203907735759)) (node (node (lf 7084274890716363292816) (lf 15301927012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844221082) (lf 14832804045) (lf 17181941980))) (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 13208337187768711561254)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 138555109113976) (lf 62126769446959) (lf 62126769446959)) (lf 129207314800843) (lf 130857656139978)) (node (node (lf 6241361947) (lf 3506559) (lf 6241361947) (lf 6241361947)) (lf 104465551376534) (lf 120960574849172) (lf 7584211049)) (node (node (lf 15235113123) (lf 12080021521) (lf 15235113123) (lf 15235113123)) (lf 68723839311925) (lf 1827023) (lf 141304358756543))) (node (node (node (lf 1417361) (lf 3522857) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 126456722931776) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 1071983720075411622)) (node (node (lf 6641530511650192507012) (lf 3375461) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607913) (lf 14832738501) (lf 7584129069)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 52232909905947) (lf 1153054011328954544)) (node (node (lf 125905692565667) (lf 15704342545) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 14966988961) (lf 17249050873))) (node (node (node (lf 1433745) (lf 3522869) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 66527500738601)) (node (node (lf 1677893641) (lf 3309935) (lf 1677893641) (lf 1677893641)) (lf 1466531) (lf 13893198023) (lf 69826572574767)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 51133398294557) (lf 16712007864)) (node (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823350956063) (lf 6913024067) (lf 3293443))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 12953575611) (lf 15504023779)) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 138552693194836) (lf 846773498580123812) (lf 846773498580123812)) (lf 954875284410613892) (lf 66527500509225)) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (lf 31339638579237) (lf 16040845519) (lf 69826438324271)) (node (node (lf 1318945) (lf 12080021511) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665770) (lf 12839352759550854397980) (lf 8389615675))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 102266661453876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751483038) (lf 125909316706469)) (node (node (lf 3422773267) (lf 3227975) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 1925227)) (node (node (lf 120409073885339) (lf 3375485) (lf 120409073885339) (lf 120409073885339)) (lf 12819308723) (lf 51132995624981) (lf 140203773485263)) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 139103053717709) (lf 140754468700348))) (node (node (node (lf 756683911430455428) (lf 3195173) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 131407277777095)) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 1679437) (lf 7584178277)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 14899789974) (lf 13577312605488242360368)) (node (node (lf 55528894275619) (lf 12886089792) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 14967070927) (lf 1153061708313116862))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 139650862661696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 57731273498665)) (node (node (lf 10268893331) (lf 3359079) (lf 10268893331) (lf 10268893331)) (lf 3959857203) (lf 7449747535) (lf 13429734147099646853164)) (node (node (lf 4228128799) (lf 15436128358) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 122610379350219) (lf 811059)) (node (node (lf 125906229502117) (lf 16644186232) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 122060556337312) (lf 17249018097)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 102265856147496) (lf 15503515811) (lf 15503515811)) (lf 12953575599) (lf 15772475619)) (node (node (lf 1187857) (lf 3277119) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 136905372803303)) (node (node (lf 828750302635278472) (lf 3424627) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363464596172608782356) (lf 12396576851988690042896) (lf 132507192090855)) (node (node (lf 106113677910169) (lf 589831) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559979) (lf 16980353243) (lf 8255266907))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 119858847760436) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 1044961022799544484)) (node (node (lf 12013707411) (lf 3162443) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 131957099724906) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 7181459499)) (node (node (lf 120409073868947) (lf 3473789) (lf 120409073868947) (lf 120409073868947)) (lf 12416508055) (lf 51132995510293) (lf 9372026984762366017742)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 69825364451407) (lf 1720444884832075838))) (node (node (node (lf 368645) (lf 3227943) (lf 368645) (lf 368645)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 131407143526567)) (node (node (lf 99516339626131) (lf 3342685) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 630853) (lf 8389484645)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 8120868889) (lf 141303419363505)) (node (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 140202699612319) (lf 17249067261))) (node (node (node (lf 253959) (lf 3309873) (lf 253959) (lf 253959)) (node (lf 368683) (lf 15435874376) (lf 368683) (lf 368683)) (lf 15235375299) (lf 66527500755017)) (node (node (lf 1253527) (lf 3539303) (lf 1253527) (lf 1253527)) (lf 3959840787) (lf 7449731143) (lf 62129856929895)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 122060556427466) (lf 1851570)) (node (node (lf 8412526040113556504708) (lf 17046839422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 140752254009504) (lf 9482770506747171700928)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 15772442787)) (node (node (lf 663569) (lf 3408193) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 15503777987) (lf 132506789388457)) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995749) (lf 1080978823360118928) (lf 140203907735783)) (node (node (lf 10805813401) (lf 14630469639) (lf 10805813401) (lf 10805813401)) (lf 105015911276715) (lf 121510733455517) (lf 8389369917))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 131953475846196) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 56631493189671)) (node (node (lf 1220629) (lf 3457359) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 131407411962027)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 104465954128022) (lf 14765695124) (lf 9372026984762097385646)) (node (node (lf 12013854883) (lf 10201735192) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 14967070927) (lf 14093884496544365527102))) (node (node (node (lf 630829) (lf 3424553) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 1071984270166999206)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 14832738507) (lf 8389484589)) (node (node (lf 12684894365) (lf 1089608) (lf 12684894365) (lf 12684894365)) (lf 12953526453) (lf 52233044189267) (lf 1153054011731804336)) (node (node (lf 99517145063587) (lf 15302008932) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 17248805085) (lf 141304358904001))) (node (node (node (lf 647215) (lf 3391797) (lf 647215) (lf 647215)) (node (lf 368677) (lf 16912449608) (lf 368677) (lf 368677)) (lf 55531042021443) (lf 62129454227529)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 14027448519) (lf 62129856897103)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 1810525) (lf 17181909224)) (node (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 6778806339) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866543) (lf 6778560549)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 136354743648356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 44535120453641) (lf 1080992019110461608)) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 6107586627) (lf 140203907735727)) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 16980353237) (lf 17181941948))) (node (node (node (lf 1630343) (lf 3211553) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 105565599039546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 13208364209916567142438)) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 139654620758136) (lf 35737416605737) (lf 35737416605737)) (lf 129207314768067) (lf 130857656139946)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 14966907031) (lf 7584211025)) (node (node (lf 8338730055520019054755) (lf 12080783412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311917) (lf 2089183) (lf 140203773386943))) (node (node (node (lf 1679505) (lf 3162411) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 128655746220096) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 1908841)) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7084346957107568115856) (lf 1695823) (lf 8389533773)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 12953526441) (lf 104576584825608357357961290) (lf 1007715)) (node (node (lf 125906229436579) (lf 15704662122) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 17248805025) (lf 141304224751809))) (node (node (node (lf 1695889) (lf 3211577) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 57731139051561)) (node (node (lf 3825410069) (lf 3342703) (lf 3825410069) (lf 3825410069)) (lf 1466515) (lf 14966972619) (lf 69826438324327)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 68725718605901) (lf 140754200363192)) (node (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 6913024035) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2464131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc1b1835d138e26fc1de8799124e203449987ad0f621bb41fc89c305f631e44f187e718d531e662386f513be31de57989da98eb1b644eb4c7381360264638c0ef06d2043a632c59f18c931be37785fb0c712c4e30b8b1298db0fcc3e14aed816e2bb262ac09b01320cfc1a88c5498d7027c04e875a98d31adc1d14c478f12311a633c0c1062131964e785d718b2279c3bd89cb06d215344db4c63936e15344e54c61927223ae48d88ea8a5b21d446e83110a5a188262fc0ef06c2043a62ec6f50de2276c4ef8c5b8c1e1af262cc9cf18af152c4e54c55936e03bc0874c5380b6250c07780f301bd2c364bf89430c222c32628c2f3189f181c3b74c4d8136026419f8351021e26da625c1cd062931261618228837b06f43b74c478de21eb2622c3670671310e1d287a498830dcc3bc4c3f841e197261ec4c30ae930ee3e6879e98731f343ce4c378c321dba61ac93f113b10bc405c80b113930ce37f863898630d74179831c985f027404c8209047130b637f863a95e316543ce47f5924a1fd23fbc7f708ee2bc240fc81f00f112b635984c9095930ae05e830e98530d1417383a70619309e104833c984b204402c4ae787e60e6a3f9c7f315cd308e1de87989843030418748af80f21c3441288d311f91ece1fc87b287d7248c45743e987d601841f44c1f8fc630763cf8b6707c1306e28a875c9693082412043e187c22d2260cc71b041a195a60bc35f0669304e6098c158b461e72609c79d0f3e16945a44c11962a1302601c4991805303e26e848692cf125c32a85490e361c6407a808c8c5f197c017803112ae19cc33f896712c6181c3174c0d8f3a1e7c1ef85988b37166c537867f1435166e3328667142516662cd85989817104c3e24bef87ba0c7a43bcbef10ed2f662de85e490fb21f45ec877298130764603c60d0c59301610083389157241c4554c038e321952600c5df021d2ffe241862a976f2edc4b44bfd850a019a5fdc3750ef52fe619f877a97ef0cfc3be4bf59676249a5f9c6f516952fc61d2879e97df24ac42a4bed804e008c3368beb858608aa59bc965166e2582447c0790806208c47d888e97d307cc31f4be787c61e7a5f2c6090edd2f8e0f2869717c3182431644e789ca139a5efc36b17192d4e1b58b5297bb167c3d34bdb8b3e1e725ecc80b1241234649188d097af0b44227482785ea0f1c18e480180f220044134bd587660e225e9c76d0d7d2f460978574979f119424d4bcd8e121eb25e5c35d0ef92f261e987a4978f04bc1d1485d9016217242bc91b10ad2f1656c8798978712143184b378052009c59b4bc188262d6a56ccad910f12efe37a8bbd8be618e25ddc5f30c792ee62f986f50cc218ea5dbc6cf12c121662038858976b082432b4afd85f62bf25d9c5d117631cac3e04baf855e02325d6c6950eed2eae347877697530d743bd4ba79746225a273c4e70f592e961b7877a974724ac43b4b9997321eb25d0c5b50a85237e49588de9067235c4194b3f95a61bd459f4b9f972a1dca5cec6ff0c812e6e5698805900a24625cccb3d15a52e5e4358835924620d25cac919123622625c9c74108612e463d884f10f5d20de4928836971f21d440689330f612e3616e845697170f4c1ce485985f60cda403c859085a201c44d4b898e8210b25c3c5130eb52e16476863a97071f843ce4b81890a019a5bfc2f306ba0cda5bec3ad0f312dee403885896f3167c5bbc7cf0f392dd63b58875126a242a5b9c5c7097a15d25b8c5b50ae12dbe1e6879e96db11fc29a4b6b90ea203449987ac96d3125c2a44b678b4e1e725b2c79916c7245c5b0c92b12512d7e3f5877696132c244994b5d8b82150a5adc2f306ae0cda5acc5bf0a852cd659a885896af0f4c3cf4b5583ca18b25a9c2dd08b12d463768656969f1f7c3cf4b4d901621f25a5c80d12661eba5a4c3df00cd2d1e48b892b10ee0c425a2c7df0ef52d0e3ee877a917f24ac45f4b4191c621ea59fc7af167b245459dc9351265239e47389149673123c31c4b378be6188259ac90712392cce3ee879e9663144c2f5484f9226213a597c3630ef12cb61c38883901a220a595c2e71653009c0128310964f0d8c3bd485b89161512404c80910b522b634587769013202445648a79226229a592c5fb0ed52bfe57f887696470bcc1ae833896431a3c58fc7e70eed219641d88fb10c92c7617383b30619239e49a88e6963713740334b1988f2188258bc7d30ef52c5626b879c961f14145874b1384be1b12588c70f0d892c3e159808c961b184c0104b0b91ce2c2649a8852960f093c1cf4b058a0a1502581c60d0edd2c0638e87cd0f812bfe495891691db241c4764afd883a0e7257bc81115ed2bee1ce81830ae12be6097857091c7201c4714af78dba016257ac41d0f912bce307876e95e31fd40064aef8c6218ac34c81e88b3316640334aed88e614e240fc81f102701643fb881295d71bbc31d4ae98fe602ec573c7f100192b9630a84bf0d852b8e30a861700412b8600680590fe2248c4084adf85ea0f1c1ce4add801a01e43fa8925103d2b6e40f807895b320144964ad788d2119c35e4ad581de1512569c6690ee52b461048658959f0c34566c1c10c612b2e2418630959319d43b94ac781b214e2562ca330cd228da561cac3153e2aa43308ab695872b0c54c866915392b0e3318675154d) (ReplayFast.packedGroup 6 0xbc0f741eb805e07aa0f6c02f03d907a601781e89a0300b46804c9789aa325a3f8c5f30bfa17fc00681d30fe2248c4224d3784f60b8a69ac2fb19b134ce03283f09a63171c2b74c6b89321972592cc6b0f5d2436495890d164934be25e86bc9a5b1d5c27d875c9a57181c6014d29897a183c39186bc9a4f1a4c3be48f3920e23ca673cce7150534962d685e69a47141c28285489a43078c1214d1f861a21e648d887891e324ac4784d1d8cbe1df268dc14d08a534660be839c9a2f095c1cd45098932142240ec81d00f134562df87c49a270f143cc4d11817a0f141874d0f828e0c3a686c4fd0d79206602c88d31031336e66d8a7c9a1711ac35e4d098d321df2683c19908a934162f98a7c8feb1fd40064bd397a60e6a452c9131149340e12e839a9a0302b40a780e099ff06c40f741b7836e06d41cd4cfd8dda1f2267dc6cf150133e637f87ac99ef097c1cd4cf585ea0e6a413c1e5104d33ce2d6854099e317243e44cef8fda1d5a676c6c715011de634d877899d71a643bc4ce985ba1d5a673c6c9150133962de854099c72a0c66e8a8699c312ec35e4cdf8c1e1afa66ec6d914f9336e36c8a8299b3082419a4cd7841e0cf266ac17f0306150a669c41b161d16a62d485a700cd33462d185a500cd333e031806507cd33360c184269997198c3b988e70c793326190831d02b6037a663c41101d60cda662ca4b075a297a661c90d0ed533060ec862c997f1f445d54baf807a2eba65dc71f083e1f0a65cc02d006214e261cc7d1187232ec38e871f197232d40464cbd8d2a18ca65dc7d118721f0c3e085d10ba6108c0468cb9807600fc2a24cb7854a1d6a61ccb3d187132d62128ca38ba61f12650c5f30bea2a9240ec9231039325e23384c298fb0b9c1864c798f961f0263bc25f0d85230648d88c098c71b244f548e192362382418c91b106124a6494893a98bb1fa45d54c598fd22e9259ecb3d13ce016c2c589cf18a731cc6314c4d8d2a1df259ecc590b16016a494c8ed0c71246630481e50c611e6e3c487ae8d771aec1d146b785f61dba047c377089d016e401809f0136026402d805f13a61adc4eb808f139e16ac2f687e1192e326c3f2879b13c627bc4f389c70cea1e2c65089290f5e24e448d89190a9e1dcc4db833f189a314c088492980fe017c37a892913b6328c260497d839a0c424a0cb3d0f5924ce65287b0811f167c04749298dda3172408cc610f59023e35b89d71006027c04d89eb0bda023c63c87ed0fce271c62a89e6811f200c04f809b0bda1adc40889e7011e197c4f586b713ae1b6433189e313b6027c04e86cf0eb21c3c4ef481193d620444eb408f9006027c04d85ed13d61adc4eb808f13ce20463f38c788407080c32b408f90061adc4eb89eb0aee027c04d85ed13a61e144be808f12821dcc36c89171232278c495891b0fda1f544948939138e27bc611879916fa26fc37286e30d9e0e941e089c300b2277c17a88111246328440e87af0f6213c42d880790e1631da35bc803013e026c2bb8c9f13d617b449989ef0fa61f543ec86b713ce278c4e389c318fa3154659cb7d195b2d8c3b94933993e274c4f588030aee24cc4018cac996303646554caf85e61dba656c9e71396150c2a880ef136d32ae2a889b69267027c04d85ed0fce1fac2a18933138d32a61f983349267278c3c289331386278c17d86c917ca277a653c68b0cad24ce1fc8b7d124e24d449987af0dda1bc437a89df13b618243458657065e1df264fcc9f1395329659e8772993f327c4f3859f0a96273a650c3f31941328e24b8540994301ec02d83f913860bec1ce81330162150a64fc803013e026c64d4c9d92761d1c482c9071209326e3ee85ec99331f743bb4c978f9e17b264ac2f90edd324e1fc87ae99231a343154821904201e2647c607191b1a2431546b7883a1ada645c60919130bd43b74c3d98fa1dca586c01d025e30f235bc7d50d6d2b8e26086bc8d6f2c34401807d00f6017402d87c905f60e6c1ce8ae30266006c35b876e95c704bc571876e990f245c5694399897e15d41cc8ae498eb18ac3238470961b017402d879b161a0bd43ec83f0961b1e6c3ea88030f9227ac4f1807f00fa1dbc58689df0e661b1c30389d6961b31d44f14ae380fe01f44bf8943161a2b8c39946b78d6e098a63ac60918e932163458c838c0e18b2640c36308ad31fe3c383b30f312df63c38b7c98fb1a044e54c7b98c218fa63cc6d913c531ae49989351201319617a839c9737036408848038b7e27bc63289eb0b5a15dc63589e710060cfc62a89c70bae1e0404e809b08ae11641f983a50f6220365fa87989007203440189e318d6279c04f809d0ee6197c2eb875c901b200c4f185bf18ca27ac4f787810b5a027c04e8915101a24cc3d686ed0bae1d6a401c5bf18ca27ac63589e713de1e042d6857712fe250c2eb8803067e31e417982fb05fa0bfc19489bf138600842a283b3092e1e644ed8b9b125931e619f878118f6271c1af89bb0d061dcc63c891498f71e0463d8c79901a24cc63c87ac98f70cfc3c08915124e1dcc6118683137e0d644dd48038f02027404d8c7b124e24a440688031266245c3d883f308ae271c4e58c550d021dca63dc09d01361e641d286d90d9211644eb89df138e1824611876f05e626fa635cc6b0bae1dea635c5bf13de31944f587810b5a)) (q (ReplayFast.packedGroup 6 0x2d845d1888518fe36e463e8dd9061e13440e180bb0a4e309440a87f910d220d442f8601023a380e125838c9c0328dc37a8a329bff28d43788a368fef37fc434862105da1fda6ffc5f90bee1fd246ac80111aa16ca6fec1b504c137ee3d88df98b5a36626fbc4870c6137d610784991bad37ce0488095045537c6148829b044537be40288869bdb36645034deb9bbe092a639cc73136d37a637a8a5c90cb0474432824a9bcf296c6d786950dea29826f2ca9d0de22a6a6f1ca5f0de229826f0c0c11acd377e28d8ddd8c0221c26edc61704aa1afa6ecc2e70762030c1874dd78032005401e46b389921aca6eac83710c2092c1c680a10239374e4308ada9ba307cc1114dcf8c1218c26e6c6070d1218b26e5c1cd0cfa21f463e4dc9861e371e05b85369b8b0d1c6b34dc389fe325a6e0c28503d136fe345862a9b7b21cc49f4dbb88e62b326dcc3491b070b9c6c14db7862214a63b285290c4136d617f876e9b430fe46d04db3836218c26d8c51b0a3a1fca6d7ca5b0d1629726d6c93910f22fc463e4dab81de042a6d4cd971142369e29087f89b4b0fe41a789329b471ba402c88f89b432c9c5324d9f9ac627c26cec9d9133e207a6cdc68714d92bb646f8ba30c422bb41884d9981de150a6cbc6011b2b147c4504d9383ee07d456e4d918d0e1dca4a0c9410ee5363e2458ad49b1b30a410e842c9b1728846b78ab69b130b0c2164d878a6a1e9c24283e09b0b03bc19b4d83875e36060e4830c9aff08ac11481a103f935e66bc85a90f3935f6290851f022e2b726bdc36314a935e6304879f050a09fc31886bf0d86120c2808c109aef14dc05b8d65061d35d6405893e9ae707043164d718d2a18b26b7c2c3068210b26b6c37b0efd35ae303868b0ca911c624184708d9b2b6c36688129ad310041ff881e9acf1dec1b1836913ed35961d287a69ac70da43bd4d6182322b824e9c82d102922d64e98019002a005c45a4d5f85ce22826aec37b0ef5356e3638ab89ab31e343c98a969aaf0bf41094d558aee1e725c7c3f9171e24aa6a9cd53069e0d145064d5394220d24514492b874e24aa6a8c78d0f1629126a7c2510d81353629c84650a89352e2e885d30031352669d846d0a89351e06d83db063d35161a980410455350e551867d1449350615682b1037d0836106865c9a7f097c35f4d3d8f0e1e0c5254d3b807e00ec2a24d398f0a1e0c5474c2d8bf630b267fcab50d9e2a8a4d5c9ab155e1b3c54e4cd78c2e330e17b876e981f1e1c3c08a52977f18543b74ae38c2219524d9c099007126be01c811093571b2436c8a9a934f1b6454f49a38a72057429a499d81e60cda4ccc7850f0e29124cac2e1132309ec35f498d807600f419d4983807e00f432e491b8362246a4bfc6830ee525ee30486bf0c5a06ec48d4967839a2c724afc6611435250e190831f050a07aa49ac4bf0972159c244853492570b9c1a081cd0619249617e82ff1189248e25f8470923709f40f4491395ae18242428ae2922318444b3490f8fca304a485c661177d00864b7802091f7256c47d48db92a6236a46cc97711b1235e4b988d691a725ec46948c792d6231a462c9571189230e4a388c2916f258c45b48b592be22d2449c9431125241e0178cfe811b0a846074039805600e2022c02b0089008e04880330045006600c808c802f005c0464015802a0232010c9a7004123ee4ca802091b7263401048d9935e008246bc9ab0041234e4d98020918f268c01048c593220082461c983004122de4ce8020916b2664010489392fe0082041c083004102060408020807f00fc010403d807a0082042c085004100ee01d802080b3224c02c400d91260032448c893112101e646980788ffb234c3fe48b191a6230a421c8d3108520f647d883c902f23ec40b47ff91f61ffa3fdc8fb0ff5206e489881a8ff3244c3fc484992262122416c9131059203e489880e914724944584861924a2182423c925108d20ae492882a8c0b248c302488b9246222a42fc92310bd21c648d887088c7246c23148a19256330a44fc92b118d2216495888490d324d44344825926a2092444c9351189052e44f814a90e7227c444482391ae208a279c90709e51dae488876a90e3243c3b5486992161daa302c8d90c0920f646d860489e722dc2794825916a13ca231c8a108c5208e451846285e321cc178481b90e20bc214fc869053d052e41e814a80f3209403c4817904601e202cc81b00b1205640a80588fff205c02c400d8ffe00323fec7fd00191fee3fd800c8ff31fe40064c758c2231d24b3c01912cd1fc601387f0999717cc66547b38f1a1eca5cec5fb1739334e01f8cd2998f0bf466b4c1986c2331a5c5c2f51715143e3098c188593025416442c7812a0b1a165c09505950636049818c818f009406342c5812a0b120eac02703a9074601381d083a7009c0e941fb806a07ea0fec03503f9124e01b849288fb00a423e4043812e143a011c0230085031601280c49a6f1e043d74cff84fa33fa5b7c7df16dd303e04e8d36904f0dac4134bcf807e2f3a24dc031181d011e01f849a807300e40234517813e145a06ec02d01b9037e01680de81c300b407042e1813a0b8216fc09d05bd067604d819c808b00e40224b0f807e2c3a243c031090d038e01680e285c7027417141f1805e07c2109c03d04251226018848883df) (q (ReplayFast.packedGroup 6 0x152c53d4ef994d2317c2a789f89b0f148c77185ad1dba361a4b5c5ad12d63b7c77bca710a962a024b5c59f12d6026c04f85ea92d73b7c4b58d869deb1e341ff8ef38dfa1eba778cdf3039a2752777c9fb1ddb066c1b084529d6f3adc7674eeb868e317c5034ee582aa17ba6c3c59f1b0d3ade4d9878d069225fc48b891d122a2e8c5bd8b3b0f621eb437d8ee51366200c76f8eb7183b148c7718c1c9d6f36e41a482e716521a0c7738dd91dd2073475b86db1be635a462f89809dd3152c5364ee794fa3adc62f89fa9dbf243c3048ede9dcb0d244bf89151676311c5388c5f0aa2280a401c8031db93b8e016803112b6167c29e48038136027c40185ee9d73152c5414ae98bee17e45744da58b3e14da5cacab914ca3ae41fc8b951d853636763878d14c20fe46d287b1127224fc43c8d8c9dc3163c3ce4edf805e00c43184edd8136027c2f64ed19da22ae276ac22b044e0a341644ed192de278c4874ecf92e6279c4874ae985ce360c6ec831115d230925f8cbf11d1d3ade1a38c2b05ce2ca46c181cd1be60c4406089931d6d3b167628d651b953b164b189d71839254e3c682e71d9e1fbc76388db91b6254c7688ed51352279453183f91d893b562d6897f1242202c76a8ec31ca13b6e2a58a569dab16b41fc8e509da3254c763878d05ce3b444d489e514c629d41fc83a705861a140208d8b1132225c44a885710f2221459d822b0452360c1c4838717221ebc0e1829b02da3a52768c97f1242202c7688ec31da53b461fc8ed292a73b1c3c682e7156e26944b689e114c229cc1fc83a70d0e1dcc48b89151746221459d8d8318520c3c1c4838717221ebc0e1816d014204ec14b8079102e2b6c3fa88671076092c6cb811c91b73b1c3c683811da23b645318953138e25fc76a891513ee2cec3d887ad188e0fcc37686f514be297476d80ef092e236c19e82110a8617046fa4edb8c1e197432a8211041e1a9435f891b04c218c4032827f15ae1e942cf84869db31e341fc8ec31daf35d43d84ed58f1a1a0c6d28ed38aa22952768c78d156e298453986871b493b3e3f28eca9d9b162c2b785e7097a12e428b4ecb94ee2af4764c9b30aa2282462fc19b18bd3b1e1a4834114c53b166c583a71d2f226444b889510f2221459d8d8318fa0e2474b83869d870e9c6c44ec194ae24ac53e4ebf94b23af64958a8a9b1b202c6c64ebb834e092a6c5ca63074e362a6c6cab71b1a298275ccabd15720d244bf4eb78db635a275ac68f0ef9327637e82bb19393ace13982c89d6308a41138271059123fe1ff8401100235a447f86d70e19327664e87ae9d5f15dc6214ead8db6204a5f4c48b17d13aae2ff81f50c753aa629a8ea788ce13542444ea58db22a8a751c6010dcd3a8630386a29d3f0a3c1144e9d8b2a14da72dce5b03193a6e41d88670c122b9436184b91bee070418980bb0a4e047443880731c3306b470c4e2585ce15dc2ac8537071202dc7124e9990f20c3a716c81910ce0ecc1738e2c9cff1e3443a8b4d167624c43d68c7f0df6160c2c28e7e9d2f2e443d781c302da0a5c74acadb0de2392a749c6d914313a4632f862a95b32b6463f4e8f868e3082746cad9061d39f637d8a729c5b2c747168e7c9d171c24247892917993a2636f8e72875f001c05083af04953a1e5e785389d0b1b644ff4e83804a009c1894e819b32281273fc6e11ad1337e12286ed0dfa092c433881913ba337c4ec4e7d871a070c1254e7b8db229b2718c0b71c6125ee345897a9cf31a2c3be4e779b3227c273ac3690ef9236e17f82fd11b539ce1a38c2b1b06204a738c3f91adf0e9c6b74e6f9b3227f270ec3f90f610ebe17383af1c39397e72f856e9cdb37345544b6396c631fa735c63112361b0a734c1c11b9925f605b897c9ccf1a045094d8d874e3632732c2fd1cc7185c3b74b0385fa2c0a730c17d0169397e0be85729cbb06042a24e5b902e210272cc2ff05fa12fc46d4e578422197272acd991301394e0a780ad01b9343e1738d0e9ca336644fb4d0f8762343a727c4d11025393656d8e4b90c2092a615c2e7076230aa724c91d11da18fa723c38d1c8b091435f4e43876a09bc1c34e4188020ffc56d438b870e0e2c177811c92f725ec3b74e3f894a157a71ecb6118fd38ee48b8915110a2cec1c485590f6138a64428e289c731b145584e378cbe18b271ac3b305ce0c3c05b8e3398fe38c62bb85369c5f17cc33386209c5b05ac7064e2b85ce3722714c0a1014a0e3445082951c31389e17383b318fe134459688cb027a051c1c48e25861e388e43c88869197161c3ff88cc90ef07246c1827310ee08aa41ec4d105ce0ecc2c388cb119e233441a80591b0609bc36b8875169a0e34490811d0ee6001c00480a90ce220f44344e21802e235a596c2e71659274e4e980c6965f1a545974e1f8dfe2aa270ec1c90625386e07783370a8a0cec17e82ff0a6a119401e4e198d5e092a70bc98b1aba2602086c0ef0219385629b8a849c2731f46c18e1183862b82707c4830a6938361738d83061e1ffc050883b0239382617383b31c162e4449c893710f22d844428dd91b0631fc1c485831c1220d46124e0b85ce0ecc40b881d1076382c63f85830b0a3094596cd8304de2cb443a4e0b85ce24b4493887911060e24704c2e71bb20c3c05d811c9c0f1b8c5704e0586920b9c1d98917122a) (ReplayFast.packedGroup 6 0x2d845d18885120a2cec63f86e11d060c3477a8d0f0dbe1b240e18d8d070e1ebc37a8cde9b1b343c17383b31d061e343d58efd184a38b442f85591c0535fe1c386ad0f5d327648b8b6118fe1e341d984d117460d2468788851b9610041ff8d690b5e381441e49a7934e2ada610c2e707662d2e295830e934f16b4740897d8aa229ca294c2170a521e3476389a71aca25f453189c512fe245459d87b118421eb24d3cd8d156d252e3fb8a068a53085c1d9878d05ce14a44a587b1127224dc42b8879100a2d844428c7f0dc20e1c1c486df0d922d2c09e82e707663a0c3c68b1d061e25fc0e081c313ca269c5588813184a1ffc30488bb10be20bc316824b0cbe01cc03b82bb193a0a4c7068043045215ec02088da9297252c5a5c34913ce00e601c8eea92970ffc1d9878d05ce25f4594830f1b0602dc4a58939126e20145b0888512fe31fc4f285771a1e1b7c3648e2d0af638524a5c2e7076625f418780b707fe10043c687ad188e1bd46bf89e5129625fc5a5891716c238ca6bfc6fb05ce2ca461089a91c8226cc62f8d559d12281a610c6fb0dea360c1738b2907fe1a0c4bf8917123a2d845bd8c7f1a1e1b7c3a088151ad22fe642780331afd2fce2c285831ad12d8e2bf85811ad12d2e4f289cd12fe15ec5b1494b963a070c6c189e5129625fc0fe8917169621325c7c87312612d2e17383b3061e2d844428c7f1a1e37524bec3b30f1a0b9c43a8b4d11062cec49889210f621eb46238c7f0dc225fc37686fb15621b7c4b889a913ca269c3048d69027a391a4a5c091012a279447fc68312fe2cd411448db82320454063480990121282294c78d156e26944b689e1069214a454188db10ea2d3459d893112421ec43d68c7f0ee616142c186870ce239f447f48db86920ecc173830f1d1e02dc50287f783360d846d5452986920ecc17387f7061e02dc29b857718fe29cc49686870a511fde1a48b4d12421dcc3d0c68714e514a64028772842f14a410b8a23143e1e842d687dd130a26e43c682e711b6284477083f9074e2fe450b85af0b622e3c50a85190fee21d45d18883167621a444b83871dea1ebc0d6842d15b61bc41608e4a8fef0e9c17387f7061d238e0cd85e891470d0c61047a18f4228441d383f90f1a0b9c3d8893910f21f745fc830f016e369450a87f78182367a3d0c7dd1295085e294878d05ce085c57487f7135a27a455c8a6507f20e9c1a087a08fef36b43ee85ad0f1a3b845fc897d10f621d45d188e311122cec44b8ef517e225444e2898b14b22d2c2d785b114b62b6c0e686790d8e228c5c78a570a321b6c3fb8009023212bc6aa8562971f1f742cf8da50a862e3c08185e897e30fe47614b4b8fba22b42d68bf91ac6359c52a8b8f0a9a2d2a5c7c7dd0b3e36942a185e90156055406e497d8fba0b9c5f98b8f12fa3b045f883a712563a3c6b189fe97e30b9c52d81cd1bc20c424bec2e712fa0e9c18780b71b4925f652d897d1b492e3e2d885af1b061f743c682e7115a2e3c5a5851917e20fe41d38ec318fa226444b8895038621c44428b3b070e3bd43d786b10dea092c4cf89d91ba52fc66b382e717e12d2e3c68a5714fe0fe476186f5169622525c7c2e70fba2e3a5f9c78d14b23afc1fc8ec3115a22545f98a8c9b5b29841a083a707f227844d287dd0f1a0b9c7708a910b5e16c46d688751746220c59d8897070e0e243d7842d0aba0a5c15f886915b61ac40d68e4a9b5b1f741a083a705ce2e3c5418e8f1ac628126c3c5370a7216746bdc46509112e563c68adb1c8232724b7c58b0a6d085e2948b95042e2ae46b28a64842f085c6b287dd1ace085c6b2896f14b607343ee878d05ce0d1c6d683470cf207343ee87ad14aa01045ed8a5701820c4443d8b7b0e8208aa6bbc5e90bde13e428b4d6586823b624b7c7dd0c3625bc49c887905ce1dec19f8ed91ace35ec5c78c138a9a295a5c7c59f1aed25be3c687b10f5a0fe46f38776842f1f743c682e714c20fe41d38341171e1ec454e8939127e21e4475880b18fa0c3c216821d042e25bc4f18d630eee281434580c1154e2a0c6168af11af22aba5cac52915d31fac59348438fd622b2294c78d05ce14a45108a1f15d228446a983f9074e210c3d786ed0de21bd450e8a1b0c1e1afc50982450d020e1c6f7877290870e9c1738939126e24fc43c8805110a202c614830f15920e1c1c4842f034609b409d816501f6074c0c6884310952ba629488db144525ae45c80429297252c4dd8c1292a717042de8dd691b7252c4dd890e8a5314a47638b951d8e1e3417388da8f433a5c761452992a63b447658eb71d9e26cc1a4868312fe24745bd87a11de2245459d891717461e344b5852915d21ebc2a58ee70b5e0d244b58a7d14f6372c2c78d6495d30d244bf896b122a2cec77a84f115d216c42a58d869ce700cc01a899b039a089a6c3c3490d0625fc48e8b7b1de2245c5d18db905ce2ca453e89931b962b6c1d88eac95d325ac2a58ee114f514a61738ba31652237c4c78a6d14d2073436d83110a522ba4450496b8692167c76247a18b5a3b741a4897f122a2cec48b8ba3123a2414341878d05ce25ac37887af0802361c77e8ef90d9639cc77d858f181a1e844ad8c5f074a3a3c4a34efd812e02543a34e738b5e0d244bf891516763bd448b8ba305ce2ca42a5899315b6317c73989fa9df7)))) (q (q (ReplayFast.packedGroup 6 0x1b643648a19143a182400487ad127221e4402830d0ee6070471b40098dbe1bec39e8d690ee62bfc6874005842e00e400480fd08c200141a082ba89e70ecc3c682e716c2221463f86e110e60e2436f813d1195001629484f30c0a0ecc3c682e70e86154c2798605000a21d43a2400598fe16143c686e10b06206443383b30d9215ec17388831676367c1c38ef5000a092a3a2c4f3184231fa3a1c78d00ea01c403b85af1c1113ce302852909e518161738b291746337c44b8bf08a531b643c689d50a522764456868b0fd627145f888990c0e21e46b98b1c8a5319b437a8b251df913ce1d9878d05ce13cc2948553925a249c498887911062cec4058b1d1b060e1c1c48ef50f5e2fc40e1816d0de2092c4338bf900f114a61d9878d18fe389c4398e25132513ce3c685af17222fd47134461801203f423084f307f20ffc3c686d919be2fe40d38529125a249c43c88831bb2360c36f86c91ad216bc71645298b5a31fc2bb857b0d922ba41fc8a5b14be2964304876f1cb215ba230c00908c213ce1fc82bb868e16b415d446180120fe407e85ad07660b9c66f8bf9034e0a4c230892d10f20c3c05b896f09e616bc7208e8905770aec72844f395d22962230c3f90526069c5fc8cdf0b5a31fc37085770dbe086c10fc137043d0ebe3f58d5c85771fac6b3429395d2295a10fc5370a8602ac6cc80dc8437232c2d78d6881fb00244a589e112da269407e852907661e34173821b125a249c43c888316762c741878d83070e0e243d78b91038602ec0b68297104201e43fc88671bd5086e1d9878d05ce31fc2c18585165a206440988f704361b9c4b3887511062cec1c383890f5e2e440b6829715b5086e3c682e7043221e46ef830f0176384a10cc78d110e24e46bf40fd8a522a0c4f0896d134a0ecc3c682e701fa24b4493887911062cec58e830f1b060e1c1c487af1722070c05b80a102da0a5c41080790ff225bc4338a91049615746ee40fd950627844b683b30f1a31fc7128e2680130ecc3c682e7134e359407e87b1127224dc49d887911d62d8444289051d0631fc370838707121b7c36c86c9027a069c3ff88191026309410c883b10ce22ec5fc821b0af6087c15d824b1b6201cc37e829310e2047400486050cda18fc5ca849d00850aee43c81c3035a0c4c2938870843f01d403b83af0239086e6b28bf9027a069c61288eb0f1a0b9c23088cb0cda1bd4755821a843321e417383b3061e2c740e181c1027a3a0c42b878d0ffe2064409882f10ce22ec125807300ee1bf415d82931c1a15ec2ad88db10e217c410c865f0e8e08a40208042843318b43bb87eb14b503f64d382190f1a249c59d87ad0dea03f46b286d908c1086607e833f07fe35941d9878d05ce31fc37086df0db21b245fc8cdf034e08642c08b631032309437d88670f5a34742308939126e23ac4428eab04960e3410dc1190ab61fcc2fe8870843335941d986d9034e337c5fc86c90dbe1b8463f80fd07fe100410f858517e639fc3ff88191076219c3c686fb0f5a24ec4828937110a24e4475833f1aca0b9c68e84611d56092c1c6811d01760c4c10c821b0c7e138c3a3421f9aca069c66f8bf9067e1e3417388cb028e04f468e84610dea1eb449c893710f223ac44283131d560e3410f8e4c88c30d1c19f84611acd087e10d81c3043e0d1c3b8878d05ce1bec3d6893712762214482838d0e8e092c28688671162154a230c77d0fd636ba07ec3ff080235941d9878d05ce2fe466f81a701fa24b449388791106222459d8b1d061e360c3d68c4703861bec56d886104960e3409d80a1102637543fa857f1afa38fa0d3cae9138903f63c683b30d921b7c63f86e11aca337c5fc83ff05ce069c6b487ff102a206437d882f109e219c3d68939126e24ec42b8879110a2c741878e2d038638a42bd87f9018e147c254887108c217f427981fd0e861d1407e822899bf2ba44a84bf995d2262a0d3c3ff08021e341738d0f027a21ec43a8b7b11062cec1c687ad0dea1bec3a0873d034e092c433886317f201e20d3c1c3034e088a4d3c3b30f1a0b9c4d2896d13c2252c3d88939126e2d844428c7f1c860e1c1c489a70a530d0429449a7827a134440c88f7102a21e41d982e712ce2c7418786e70386028435787f91b52377c465494b87f214a65748a608073085c29489a719be279c4a580391d8d252e6aa89a719be27944d4897107661e34173894b0b5e16c4439892d124e21e44418b3b163a360c1c38ef50f5e070c74a48738b6216bc1d9878d05ce31fc37085590afe16041c4881310e62b6c49f8ef49297269c66f89e5135225c41d982e71526252c496892710f2367c1878a85016e25ba4a5c9a719be27944d4897107661e341738e271b3e225443a8d8b061e3a3c05b894a9b3f0ecc3c682e711062cec1c48ef5172205b47054d55934e337c2d68d55068e37b26c6c6c9156135564d38cdf13ca26a44b883b305ce355443a8b4d110624c463f86e10dbe1b246c68a930b5e2d8a6c6cab10aee0fe453183ff13ca25cc4b885ad0f1a36342c28c2510be2e842a0856f0ae203cc235811300760e340cf824a9b1b2a1470a85711ca6066c7664d5599be27944d485ad076636342d78e4113ca25c46cc8d549b1b0b9c18780b707f2298c549896f150a3a3c4a54cdf87661e3417383490d0625fc48b891d122a) (ReplayFast.packedGroup 6 0x129424685fd08c52e562d78bcc8c4f03dc3138a8490ef0d1c07b80090056086c2a88a690c4e24b443c8805163a39a45f846278f2a0e0463f85770a6e14d40ad80dd07de02ac14285430a8a37345f9421b84360fe41f98009172a189c53187ed10ed189e1fc83f30012152c52a87ed0c4d2e5610d8b4b8a9e2bfe2a68a74934f121c319483d940e27fc354c3491b95155e3878656843700ac1d983f90802002439d878d0aae3b1c4e2898b14c625446e58a5b14aa36443438917122a2d845d18885167631fc58e8d831a1e20f45b1821b0382327474589a68aaf00243f6802b07660fe41f9855716222bfc3548dcb10ed2c46004802b07f20ffc39d8b11068e0ecc3c682e710f621d45a68b7b110624c44908c7f09a22d2c4b889e514ea2a7c02081cd0d9e19fc372822704563acc435886d10be204c09e8ebb07192d2e1d98dcb1b2229b2588c34712ce2a7c2a88a6c8aaf00243f6802b07e6155c77786270d5221dc6c88917124b2d845d18e3490ef3bb450346a9867e0d24229819b140d18be17383b31b91189e77689f88aaf00ac1a38557005a00c44b9895b0a7a15dc3178cad18fd155e5a580090fda03dc0158b95169a24c463f85770f1a248443a8b3b068e186c39d82e70aae21a42f88627008214dc29a8e53090612145b886a90cbe1dcc43b897113522794549858104351aa602085f1169a24c463f887516760d1c30d873b0c5a246c2a8897113522794549858104361b5c43b8ab10d5219cc55446a998061304588421b89a21e3440c821b11ee1eb435486e68c4f2fc4344862b090624922abc02b169a24c463f85770f1a248443a8b3b068e03dc00485370a6a394c24184850c4e197c344877317e22aa44b889a913ca010443b8b711526155c5e68b629823144c2f2462781ee394c01583b3169a24c463f857710ea2cec441800905ce304448d8627124a15446108bd98a262f62610c5770f1a2dc42608a930aae156c3d6838d0dda1ab471c4925924a1dba608cdcd0c5a183469d80ab17f3150c2a28bf38a062f3a5f8ca7514de2f763388772972b00243f68803068e00ac1d983f305ce2c7418781c1016e2d2c6e685370a7216842ce806705b611542ec85e30eb615042828bce96972a14149c55114d100e630487388057002401580390fce368201ccb4b05260fe401c87e70f390a4e1fc8b4b05252dae140862c96971f9c1fc82e71756211c52e8d670eee0d1c060869514b629540e68479135f0c445a08e2e908f1f9c59342938fce2f7414941ad890a323202dc5af0f5900e62cf85a30b1e016c4ad83e114ad00ae1fc80090f1a0b9c0d6802b12e6279c55e8a630fc200e41d283e10b4614542f285ef0b5a11240cd875b140e1bb45b58e8e80570fe41f98381108e153c01589eb14ca28243f6894783360d8422b828307de056c4d7402b86920e942a78dcb07f2251c3f0880314b6258c4ff83df0056066c66889d98a2a17ba4a3c7e110060b9c1a483a50a9e0fe43c683811706168c2c7815f005629641f3851904fe0a146e68a5d0ce21dcc48b89d91142297c2f88dcf0d861afc2808467182100ae1f0802b005a251c596c19b06c20442592c4490bdd2bfe52d8eed13fd27665d188a1061a17ec0e089a79b9a2972423c3f907e600e42a7884692f7153c4ff49778a3215820d6c3f9001206b44b989e7157a2a1460f8a62929702ac06e48bb8a2a17923a1c743141122c648b8772835b0fe40d68a87139e256c4878a56835b0fe41f98009070206b43a2897714ca1fb43a18a0903360d8422b828307de168470d47458fc22f6a0d6c3f907e61d140d6884794ca28243f68eec8e8b06b43a1c55114ed085e16d875a835b1f845ee40398fc21e7a004c217000a287c004803881fb21cc1c340398f1a00e407e8a210e86148c4a489b907660b9c49c893710f22d844428c7f0dc20e1c1c4857b0b06161436c86c9048a285c3ff881914323a6c50e40fd807226144dc83b30f1a0b9c0d680fd125a249c43c880511062cec1c383891dea1ebc5c8816d0de22b6c42388610e8a21cc6a9834b062627c4444c0b70fed03f62d68985129226e41d982e718fe1b842c185851026222443c80fd169522263c6888712720e2477a8b9102da2b6a279caff061d06b601c894913720ecc3c682e70f6224e449b8879100a2d844428c7f0dc20e1c2bd85830b0a285c40c884b0e8a0d2c2a989f0807326144a489b90f1a00e451081ad09e624dc3a1c7af0dda1bc437a8a1d0e86286a439c1a304da092a3a1c60f0db225ec50c41ad929226e41d9878d05ce1ec449c893710f22d844428c7f0dc20e1c1c4813d0dbe1b6446587ff1032156c417884b10e206b40e98b1d062603fc46d4039930a25244dc878d00721ec43d784f3122e1d0a3a2cac9061a068c13681d28e871cf43b986059aa60d2c15d89f080730ecc1738939126e21e45b0888518fe1b841c383890dbe1b6409e87ff1032232c417884b0ab621c40d681d3061a0c4c1a588da80130fe45088ae9144200242d68a1f007203f61a58e76807300e42d68d990a9e27c201cc0fd130a25244dc8c7f0dc21b7c10d8d0f169a248401c45538b6a3662294c1a503a500265108a1f00120d2c4f883f905762842230ce93143d0aee4d98c5e8013002407ec92d100a00e67338772801326144a489b907661e341738c7f0dc2)) (q (ReplayFast.packedGroup 6 0x30f419f834f068a26ec4df81e5048630bc179831d0472197c4ed873707a607cc6fe8c2d0d7e277a03dc05f00fa01ec03f8c470f621ed44ef878d0f161bb44e188b50d7e163c3d2839516e13c564f187e5138e2cf433a809f013601f403d807f0bce16d445a878b18aa1dcc48a8b3b0f620fe44e18f1385f6017c3b74f11864202ac6644f0f88da011a785c273085937763a08ddc84630cf4118833698c70624217405f967a017a449c12f0741017e4e58c6313ce017c2a58551139e26dc29a8537019a11a4782860d11253946728842e98c7200c63187e713c5318e63189d710063c2636c8f0898c718243038803013e027403e807f18c6278c3e886950e721d62631c60913be3c2c6314f0d825e15ca785c7dd10053c263ee89ea9e0f31843d74f0588d21222178c7fb05e13c0e06c85369e0318843b383109dff101c77c814f15bd3be61ab831e99eb0f4c67a4ef3901610b2777c33900620cda776c15d09363bae00e80de9dcf0bd418e8ee3879e0f440334edd851e3bca76cc7990dbe0edc6124da78a3e369a768c79d19a23b3e1ea879e9d9b238443c8cad0c413b2e10386569d8b105c3e24ec18e5a10543e14ebf85ba1d7275dc2f705f234ea75bc7af172205a41488ada9d67016447c86e69d5b18746564d8b9b1615c258dc6ef14690b06160881e801f003c58d4d7f801e35fa4a9c00f12a5086e007821a97fb003c5fe4627801e189a70dc00f1c3537d60078df49baf003c6eb4d79801e35e2041c00f0105020600780808077003c01d498d801e2632042c00f010900f6007803c807f003c01f4983801e260a6a4c00f1a9116a600785a899a3003c6684cc9801e332260fc00f183d30360078c0c87c3003c1f04599801e1662577c00f15dd019e00780669d37135426042e385060b8a6d6c151026134ee0078d3a9a6b003c01d803f0a912c4613e826092c7055422a44e589ca2c42487c60f0cb923ee007890e91af0d7c2038d34918b071c17483108ef30d7c19d402181ea0cda009c3670ef100462098b80801f004c008800f11f6235c462802112c6004c008800f0ef61f746d648c591f6004c008800f06d2231274bc69b163d2b6656c8b1c9d2b183c3928c928f9b1f343e14e938d222ed2744c3b9039e0c520e5c2bf0396088a741c18b017e052a740c5b10f6139fe07a833c9cfb0f1405e83149cef1bfc3cd447588ea17dc3104e698a261d526d6cdad11b1399e20e87c29cb30ff440f4cbd8f9a1f12575c69315d5255e1048cd912ae08e25a2c5fd0bfe1fe24b9c56f0a0e1af20b4c16702d21ec24abc2a505c5230e1b0802d81de2162010c02d12e60084009800f0022255c5a28369118615347714b45805a25cc5a1802080630abc109402f86c62d12010c011001e004c46c8021005a25cc018802f197939465b088969c9b0d840cd844e805b004c008800f0059392e109833c9c8f064c2f3428d85320a326cfc1a903420c32146c28d08590316298854f0189008601080130022003c36486d91b3e231c30489629c7f1e0c4864e398af61e143cc4d818772360271bc3b9061a09c6138842c9c6b09741d14e339092074a716c4ed0c7138a644b8b611845389e12e841f074538961de842c9c2307247084e0d8de21e6a705c7b117222352704c70510393816050811a9c071a5c3194def8fc61e7a47dc011001e004c47d48c5918615344624435864210d41914ded8d9200826f5c8691229379e15382e09bc31f943cf4141886205042164ddf8f9e1f026eecc43085937662dc87c49bab0814207833a9b3f00c40178d9e9973073c1dc830c9927097435f495b8f1a324a016c031005a14e465c895a9ba71e046114b018b862c0246bc8d71973152c46248fb997223ea6e5c5f70bf21fca4d7c1cd135d36be1be877a9b5b004c008800f0fce36a2570c6e50bee17e45704ba58fd62e926d5c6c7004136a636c80209b43030c23dc47b08ee2b826cfc6d90c62258a6c5c4ff0ae5360e06c831e9aff0f8c1f2806696371e7c3ce83e307ca2c6a5fec79f0f3a18b40af8bfc9acb0a140a883f09aab0e7413f83a29a3b0b0c341874699bf0f040c58432995b1d9c186493592de162c7298571126a15ca0bbc1770339327620e839a991b17e417488a098430d7419a4b2f806e204c5974bf18ba21cac3e44b818fb234525a5c6110c26231a597c4ed162305bc56d4aeb84120d9c11f494781720bac1874877877a0d0c43c88e1062a0c3405e80b90ece0ba431086e30dca11d4570483d8fd22cba313c5370a72057c5c044a58bf62baa231c67d0ee5086e00b8019007500ae2318009070200ac3ca821b07d21fb440183b307e612944a3883c894b2c44231c009070200ac3ca821b07d21fb440183f308c612944a38a06894b118c004838100561e5410d83e90fda0fcc25289b30a96189c4fc44a58692118c004838100561e5410d83e90fda0ecc1f982e7136621dc252892d10f220141878d91016e2cb44fc487787d227ec313c3610336115c08882830c4d12961a483810f2a0fa42528b4d124236444fc8bf106c2066c6e68111050a189e0ad83ee894b31fc1d98577069238aa231cb4b001200ac10d834707661e34173887712e226a44f28a8514ea189c496892710f22cec6158b1d1b060c3c0e081c3016e02e44b78a930a7211cc6e68aa9172a39046b487f50a3e) (q (ReplayFast.packedGroup 6 0x2e9e5d3830c9a2f0f5468b4fcb8f9e34527e4ca0306a2297a0bbc5ef02ee17927e3c7910f1e29127e2c191084a03ac0c248118dfe20446164fc38fbe307278ac1d706392dd649585f316e92d8e3c98917122a2d8459d8ef51e2a2d8c37d805a96c71004370879316c6207476c4f15922a2cec77a891716c21b843c987b1172216c440e8adb1e2a3b627e0c581103d3efe12d80169bd717ec6f54fbd8a26179a7ddc3cb0792019a7dcc7a51f6f0f5c1ea80669e171f8476848af880e0cd213cc7af172222ba13ac2791e1509c613a82709f6b3ed450c867115313ed6331867d14353b9e550867d1445017602e8ee69da30174768400f80ba003a6bfc05d1afd254e02e89528437017410d4c1d80ba307276fc05d1dbd2ff602e8bfc8c4f01743134df580ba37d26bcc05d1af1005e02e8016802b017400a401980ba00626a5c05d1a9516a602e85a899a701746694cd180ba3342488c05d1221307e02e8c1e91f7017447d43e180ba0f822ccc05d0b31011602e8044961f0174587406780ba019a7d9c1cf04f20c327d8c05d1bae005400c8017007e196a2cbc05d0b2e164c0334faf868a2b4a7d6c2e7068a37ae6f58ad29f570a140f74f9180ba3e427cec2fb16b216fc07980f50f9215042828f391f3a0ab41d1815102653ea61b28d849f4f0d0c4a34fa58faa3452710c05d003238827d1c7c31e460cf226dc5e90bda136c28b4ee380ba3b8a7d0c82b107d3c9602e83390cb23c9432b4f9f8d922a927cec41f07360ab43e44d19830634627cdc05d0b3a16840334f999f2e2b043c28a969f2f1e043c58a949f2b2ae43c08aba9f271b0c35e82ad04c13e460228238981b01743ef8c0c9cc31db40c08e6089fb13f423584c09f1f007c25d82629f1b017425c80670b2204842b84f8b81e60cf27c4c1d91a813e1e39687c89e7f05e479f410382063e160aa819c9f071a2432b4f8184ae1afa7bfc66314653df615287589ef715445154f799eea28da7bbc6ff14693dd67a98a309ee71fb46744f71875a38e27b7c6c714613db60cd85ec9ed71b2451a4e058ac6157c0b68e049ed31c743e04f67859e1d6a7b2c05d042e33427b1c05d0eae1d5416d851519a20f843d340f181e202027b0c1930bd13d7e13d82de9ebb17743ad4c17840a305a7adc0a702353d6610886569eaf22847aac9370f6d3d4e36c8a3a9ea3140c5d74f4f97ea38727a6c6cf14693d2e26b84c29e9329847a3c6d914b53d1652381cd141d3d0e5268f418db2291a79fc0b102613cf602e87c51e4a1f0279dc6650cc229ca79cc05d002a086a79bc5f31e6d2c6e51b8b1b14653cde31c86670cc2287a79ac20506693cce0ad83f09e630aac35f4ec392562e9c7614f2f88463caa796c5d10e4e1f02795c7290f853ca602e80170032005446c4f278d7a26aa792c17f161d3c8e1588dd69e4303d42a14dd780ba375a6adcd5b1541267602e85d31a96005c00a803d00760cf2015c3050055001610a800480131ea4004473185fe2672397c72f01161cc2015c215005500163d480049c771e3471d4009860a0022721c7871c85364e01a8d929b3b25946ce4e1d8f1a38726c0c3411b01365e3c78d969a8b1a1c6a24c338bf630ca272c09709c92e563c58b94841b184c1064c778c2e31da6eac35f1ba9327617d8c9c9c3309bc70c44718c1611c203ec4fd00f92c460d88b109697183c5a54f1f954a1b245534f1d8db22a9a6adcd5b15653c6e02e80150032005c4c14f1983020cf278bca2104122aa25d7c05d175d375e00b8dd68f470f343d14f1386ae104c19a4db38036077c6644cb186021dba655c30d062a0bac0634c7381720c4203dcedd00f53156020834d0455314e17980ef06b60ce261ec01b01b930861798cc91e22006c7774b51803a04c259ec69913cd27be06c8371064127ae1b5831c93cf0df43be49e385f62f924efc1f316a1275e0d881ea939f03bc5e049cb84020cd24e3c01b01c1270e2178433051e0b1a4dfc40d0f8526ee00d81af199126de2098c1692271c2c69b82990135200e00e80dc813f20343d7409d84e609e4219409b8be618ea04cc2f3184101fe1a7846280fb11ac023407b8dfa1d1a02ec9cb18a6273c78989c3013a279c02e82e7137e2cf4658853680bb02744f3805d1955017e0a1842e80bb01ec4f589b71e26270c3c38803167a314c4e7805f013e026c03e805d00fe179c2d68099127238744f787d50f7216e44f186c90db2277c4eb86bf122636cc130409998a6273c4db809d13ce315403d89eb1e26270c1d6809b013221e440289c70ee6044434383651375271e05b830f01b226fa04ecf13138626dc40187d313de0fe404d8b3d013e179c2d687e713c601ec4f583ad0f0e271c63989bb013a0b0c76b842c938f200c3f389e306ce342461e49b7900602644e387eb13ce154462f89b69e2b16042bf88129e130f046fec5850f31315e405843298a7314c62b89e685830af41604d57866e355c19d4d258b7e179a04ec09d01320cfc1a68343137626fc36c89d703ca1a641214c9f81820c5261ecf0913ad30be3428beb80820d345f5407b813e026c64f88030fba1f843e789e71a4a01ea568c4bf0add276e3468ad0916b0b0c219407b8fca271c4f7805f00f60fe435b89c280f727bc78a89d70fca271c4f1805f013a026403e805d00fe01ec49c88eb100a) (ReplayFast.packedGroup 6 0x4c2891c5b52245449e38d82d5212d449652383f914b5448e753848909ba15ba890ca5107f2299288fca4b07f2297a88ec1cd1475446e16a875aa1ef43dc3cc86cf1989446688c86f50de22a9288ccaa70dfe2aba88bc2570d8544563b7911386060c0469d50f98eda185c87c511182fe060c2a350b9802e42e2887c5c90a8143be17a90eea21b05fc79c4ecf9d9e1662885ca4f18fe28e2884c59100cd441e0c185c7175e0064159865ca20b2ebc32e499d94962674528443d86b2432a21dc43b087a17b2844c2f32111440e5218a89001228b2880c35b219543fe7a18a50a1930bcc86450fd82fe05ec04082ff016936a600b8da8a1f70ecc1d68a28a1f302d40404da99e5200546d450f7948e2df452d50f59af6150265bc2b3196d43ce26e84889abb1f7c6ae50f18f4a0f541eb838f00ce135436150ef9dc60c8a876cad115f234d2875cc611ced43a68668ac0a1cf1cd478d50d9a1b229426ffcdff1479439626a8467090d43162a190c50a81438e52486f5149943865278abf001228e286fcd530ee543765278a3905ce0e2286dca51158243660048a3aa1af1b2454150d585e63c4419c50d394be1b2453050d185ce0e9c1c450cf88ca1502866cab50d922aea595cb2b129d432e17983209e8b3d145134f779eee28ca864c3571285431e2a185411e7243160798495007d3ffe7ff8aa4a1872acc37f8aaaa18315cc85fc12f1a7536ae6d488d8916f36ac45b4bef85e62fba85eca4b148e1b1c52650bb8d9e22da85cc5c7216f006400a8d3aa16b42d43c68789149542d65298791156904c60568130a167363455e50b180c601941f650af8832005a856ca5b077a28c2855c1db050d42a6180907ea14f060c0bd8570a14b0b0c52d50a38c2e3cc2850c259037d427e20f8421002d421e3c19086a13b303c3c68a50a137153c4fa4f3185663cc2843d0871581426636c8abaa12f1fb43ad50958d9e292a849c6d9149904c60a7813097ab0b9c5ea5091955e2a743678ab8a11f17ec31d508d950217ec53f508b87c21e92844ce4f06ae0c72843c7810f122aca842c36d1b05420e5588a9f0d9e2af270fce1f156133fe67f8ac0a1030dcc18e48118f122042650cca1153617ec54c47838f021e0c55a4d8d9b1a2ada83fc6130edd41f651d8f6b9ed628da83dc60d196141e652b854f13ed41de4d58d5aa0eb2acc3638aa09edf28dc7b78a34a0e72a7c55b86d9157941c61eb8066a0df13642434da99b5222da836c06709721af2835c17f02f20e8a834caab0af62a32833c1cd0682089a7b6c7ed1ed94196331809b11cf239c3b950638c0e41862a285430a063c3a82fc1f70e071c0c31d505d8b8216f4809c017202527663f689d8a0b7136426e85eea0b30b4482bc40f08ad415616e86910481414e6c58c970ae53f567ea8322a0a31c4c38a8f38a09f1d6c3aa82a104f61a5c16f4fd180ce393c7e8504d979e1502825c7210f9141263b683209983181c3468cc0a08f0be417b902ca08b0794346862ca087078419250418a82150c24c903f81da3ce281ec65d0cb6181c352502b8c0e1a3432b4d61822a3582814c34f1b11375e2e985d11bad3fe6073837e9feb0bfc7d1c2fd1a75352e21285c50f9135260be82fb0746346413f8262933b1b24526421b9fea08362e985d104361ef43dc820d133a1db478d420d8ba617446a48211041a1db417e902d0cb90836108833d205214fc1064d4985fe00541088f8a84373fd42e885d3043603cc17f801508463e8a10dcff50ba2174c6a587c308463fe410d8d491e35352e7fa85d30e5a352c7fc8d3a9feb40ac7fa903ca057006c808902b084610947fd502ba0220bfc3e486531f153fd67fa87c92056331c81685489feb108c21287bb1ff23fec7fa80850c2240bc199865c9feb086c7fa503d8f8a1f04212902b161e151a81dc2fd0101345607785471a2a1f042128b0ea07303bc1b0833a8f9b1c7c3e65037840a0cf206ec5391346037281ac205067540ce2eb85349bbf170c6ef4cfb99f629f2818c6c9147540be00c84951fad40b624b803ea05703d47ed50299cfe0cf47c58fdb1992406c01d50278a9e152c4fc4e7f884a39fa812c3bd085d276e30389daa04703d4208833ca0171264208840f201540863648ac0a03f2a8c80ec6d91581406e24b865ca033101c1ce501781e6332280ac3e10f3d403e8078abaa027005400c88d2a01f403c55a501181e61522807c6c7154540362088baf05e60d5c2078f390671402e00b8ffaa0131c943918f38a00f212440a50058d922872801cb7b045140062e980f50ca615227ffc6cf15313ff638b87d70f8d3bce77989309bdb0bcc1ac8cd8918f37b44634ffb892e126400a803e9ff3083c30980170e5631aa0abc15703393fde17983591f9d3fd67d88f1b0c8615227f9c2111bea15227f8c15d01bd3fbe79c84231e461f227f6c7270f913fae17983591e693fa603384850a693f9e03181550a2e179a664c6130c2200ea0f5ccc901be01840f54fe594da29dc7f1c6cf14e13f8653886c914e53f7e7cd85369fbb077c1904fdb8e561cb479c4fd983ce18c27ebcd4b0a913e362dd8f8c9fab0be417b88d29c131c1c7044fd399761f0c38e8f389fa3035418f4fcf84120ce2727c3db07b2019a139c3bd0f02226449689391c4a10bc61182731d6e050c7274fcd885a))))) (q (q (q (ReplayFast.packedGroup 6 0x242a93ac9070d8149ce09780849abf1e346af5271850a0a0c11c526f94ba0d14519526d9506153c502526b84be06fa934c617037d499e1a289f2a4cb0294063525fa4be2afa931c34b141549860f99064a4bf152c53c525d86020e8292dc4010f6d4966155839ca4af0b9c434525585aa1c547ae4d4f8e2a353a6dbcfbb0812115267cc8df174636dc45045678f1233e21eac5990ace15a41ea8257222e1db41d0498d86be272c398898ca4a70e9c1a2842ca4a3050c4e149cb85fa272a910ca271c3a28a28ebd1d72441488e7dd9222a44348849288a848137026c14c87aea4a329d42a68553140d493e1e781e105ea0c728eec61723ba493600b871522652d4e3f68b52a49701f42a452498a9628b2923c37703361162922d21b0a962df452a5243897231da920c4b902ba019a91fc3f3074548f61e782d904ae078414351e5825e0c0c8f28b730746172c12e80149a7f185c69f523b98ee33dc91cc4b91f7505c61fd8170a46f35d470e523585e60d5c19a5233813648c60f983349c43106c20c8e20a1570954855522f81b614da916c093012a10c2297c52f0c4141c69118d1720e148ae6bf87a4a4533eec12e8bd2a4470e741cd812724450a3e6f88d37051e0a6411149238c2a248a913c1f70e16026a912c54f1411488e12b806680bf2484405891716c20f0402f87989cb300dc01a863c9bfb0f146fe49d784fa275a0b8cf091cb105360b8814d033914be2978314a443154c149d027052627ea78fcf1f1555487e3f683570a2a1d4c2898e4f201a114290ed00d066d486e520854b148548661a7835113e1485e52b92158a9629528f4d1e914f1484e521895b14ad45be8b78a26a42316142c18c24a41f418c906c60b0c1a482e0798d3a81cf039c01d518185e618c4190860b0c1a4602566cba3159948262a0854300fa481e2b785750b223cfa902c609195d2b365668b1ca4070ecc1738386a4030d241a989f2a3ff15444f951fd8aa227d274fc1f71d3d47ee0c5881ea3f3154450451f78b163c0a8fac55313e547ce4a08cf3891633ca8f8cfbb20330bec80c51ef8b9a3da28f6c71d0eb547ae38e87c69d9f3b3c3ce51e98a962a22857c41b215d224e1818892a3cf2acc6378ab8a3cb04bc57c8d552211478e8678630a3c3179422585e6a397246c8e581e89fa30db47e84e21802a38828efc7151925340e7988d02a213163488451dd897a1c4c35e51b1881246c25e8c5b517a1476e20c801497a31adc305860d17a2474e80891d2a3b3207443582c8a3af433c8eac58b0a69474e8e48548a3a347243b751cf8a26085a21dc51308752f4603e8bd1007d47362ba812f04a6093c01f849521e9472e142839ea393182c306803aa2471a2c83b50f5803204b42ba50cfa246137486785b521e9471e53183bd147146e655f8a4f17ea298a867c6290c4646e42da912309ba433c6fb51c58bc611528e1cab5146a374c52f51aba1de0bd413e91aaa38309fc36151bf943e2ae454e8a4d146e28140e6834715b146f615682a90cb93ae675c8a72960f0f5458351bb94de152c53f51b98b16448a8dbc2fb1aa936b63d285731cbe1dbc1c98daca36b141c39a45b78b6e16ec00c4fe39fc629b28d9c39b054211428d8c2d508a946be5368a7d0a9a27fa8a2c2dd06be113a891d12308ce45128d6ca2d039a28528d5cee307350b361e4824f059946a610282b49e9b3d3451d51a789f2141c3ad51a59cbe25cc8d1d143003146863e88cbaa33f3d3451846bb860634ea2b6c76d0ada1aea67bc30119ed462e180918aa33b286c37f8a1ca33744643d6511b8e3e1f5c88d51999512465e2a78a0aa32b1e244a0519386061dba8c8c5030a0e197288ed11d1445463e04180850102439a8c6cab90de22b0245acaaf14be22d450e518b84be0e8a45bc8b71695421617a83c72109462652d86cf14bd42868508016a30f1af48a18736a30b152c53b518384220cd28c0d1351ddd45fe37a863e992f44a48298c97011204c28bec0470a8945ee54c8a1b14ba24ac5194dd98fa637628bccebb0edd3d3e7a78b7ca21f01f42a04bf596fa2fd44ad50fb981e1e6487d8a53144e374c51f4cf1a21e33c42828046a29343ec8a48a26998b1e6466286c9149a2df453051779aea256a891d12322eb188c8b9cff50edd45c63c68e1d1bd21eb28b7c95b145145b61798d851841041619a8105067945ae52083f914a945a60a18432a2cf15148b2c54322c7140c023512b833644aa8b0cf850bd1457e88c8940a2bb29340048a36816302c401d515b94920fe452e515982f2150a4b9c4bd12e5455e12882cd859a0a1a8aaca3d068a299a6f4cde914c1454e17983590639454614183eea29f172c2b84d31897a34c28a6c38702d6047262bc2c318ae24828a5ca5d116a286a125c38d07120a5412551398f0e44e28a4c3bd147d26361af898c9a37054468d496382b6258a0e8d00703a142968528a1889e713cc3b951479d4e44a28a2c5b50add33b66768a7ca2871af415686c2a28307fc0df513f810e1cda89ec2510d7d04ae0958080a0770bfc81d513b83c20c7289cc3b3071944de2a29135815634ea899c61722633efc35f4ddba25214da090c1210256376c0334ff9867a0cd47fc803aa25f31844ad512d8a8a1dbc0798617007544a62b791290ae5376e6ed8080a2570db4087512982fa) (ReplayFast.packedGroup 6 0x16dc34593471d2a36a409692f1010212fc35e90cf0c8e248a9a3c5b722462f429a2d02d221d4bc60c0818325e14c1e3cc86d921594bde97b83a28b6f2f4499a88d90b76443c85d85b7268a4d0483b8bc7260d4d16392825d0d8a2f1c25f803e8b6f16ec2db801500794d0e15382a30cad4d0615482ad0cad4cfe2eb8776a66b171c46ccbd10d6e4cd4767860f0c0e184c308933f15f2236299acbd10d6e183c3039334a67f1a3c3f387191cd14cf6502854d14e547368e68a829bcb29cc3788a70961b37945514af9825e2c3457c4d3380c634ca195c65b06561df2944c25307412c369448b0ca177443c5d78b0f0cad2d2e159873491b32d2c85d88d8807b00f401f8658a67712642a05339951229e4980c54d14154a9669f8725002d47363788a80916f184c30888b6a21f19647918654a0a3195c2828658962f0dd458b4c45a0a2311279cd2a514dd311679c8c44a0a30d9c79a4bd195d216d49048bd10b6a150403e85750fce1adc9808f0f029a144c2f64daba0a21b025e8c5b524123b3c5e890770b6a48242a0807d0aea04bc8879109239a3b3c5e88e631b554cde7428a08a66b3b3c83b4893a4b2224c1808082918f00544634bc786062f1a999c25d0c121afa95cc59b14da4ae454c533185461d5a997ca87255629da04fc781013d4cb616f827b05060e6a0b0c19902c14cae3049116988b0bec1b38c45175e0cda742ce8514094ca688b9108a3871b248e153278cd643aa992c169085d4c8e0f383229d9f1f747675321881a1f1298fc2d50ead4c763058caea6374a8c53f53198d9e4c5e4b489a113ba207a98ac9611336275440f4dab95ca36aa989c0ef06d24c0c6c2424185a6081412053118d36279a92cd25907414c3e0658d3aa61b03d479c4e638602398a985ca030d9e27fa983d307007d4c26292830ea59b4b345538a1b0d0a29ba675c36719d53d2e2ba8f4b0ae142e62e385cb21713cd617d84191e6943ae8758c329b5b36b43d284b51f6d4c1e232862a980b03bc6025305850a340a981cbaf06710f5618083031a7646941ea8398a603366407786b70b8e3c3c2a24e8d9d1a1e62840c1e521014bfe34d877ca5fb079c3164f0d9e1a234a97dc2f51dc6017418f81e701aa019a97cc631219e18b297bcd5504c54bd617d8334a5e70d9c6844ec588421f12622c2fb1889389e7628303025e389a87ac4bf21e93b16394825d1d8a185425f86c4a5e30c0c68c8d551e6602d2977c7ad0dda34fa976c7870f1a2b021b9c3731a114bae36c8a50a5d307cc04c52e786ca40d2972c7dd0f394b8e52d88a313fd4b8649b8e1c9e57105479552df874e0b9c451892b13e14b76141875aa5b71f6c5d652d9926e256a93dcc25102a1fcc42480bb061e0c4c1a081d2a3030fdc8684eb78dc23ada7f7c0f51fdd2f6e3ee8bda8c4b188c3124d4983063522883c497220d43e630a90f89f171cec8c04eff85fe3e2a6bcc3d11dfd2bc65788d7897cf1f845f38cd10f393c6e39087d31db31f0430785c30f86060c7988f1a82e31e040b84eb78f0e3b6269ec0951d6d331669e8cc4a1ef34f487b402b8f5200aa6dec78d1b7918963038624a3b302548ec51b3881246ca6d4c0191b5135260438d489fcf05747f34f658fda3d927aec5df1eb9244e3318912800b0c1400241f98bfe07e292ac5df24a9489e3339226a35701948d54c978a66325a883c611220d428618090a0a0bf17ec82f4f638fda3d8a7cec41d1f393b16394927a8b8b171476251818c6a460289cc2e722712f563c38bd49f8b17147e24c3f8c2630fa82cc35f20b134562df8d149f1318347c44eff85e63bfa6fac2111be94a2e3eb928aa53f183494f4bef86ae2fba82ec5bf20b93f7617b8fdc9f1f022c7c74eed8a663bb20d6c607035942763d4909c9d37119c74d52d78126025421941f98df207e431d52d58df20a3431d52d38dee2b6a968c0a104954b3e3638a6c9b7b0fe44ad8dbd21a14746187928510e903ce07991d0a59b4b34339866b143d4b36539866d142512b612484aca59707948a952c983be301a963c6ff1c7e24dc3cd414f87f2053a962c6090c5a18ac961d0e52583450c58886c2a25f29945608ab9255e44bc48552bf8fa61dda95ec5430a821f4c79e414f875a0b9c0a751bf82e6067274cc6d9237d053e1a180c101bf3a6413940ad815a053c06f52bb94aa15344fb52b98ce6286295bc7dd17514ad61618fcca5671a6400450118a92404401d52b1a2ba2aea957cab90dea2b02956ca9d0dea2a8a89fc089227d330e3068cc2a30344643778ab48c4b18948c052ab8a9a2822954c4f509a6145a6d9c2f71b654a9e21f90969eef3ddc51e52a594e21bfc53c52a395021bfc54452a185020a1422a529f83ba18c294ec1e508794a5e1f19296a537108c3e44865885a10bc145816510c94a6651885f314654a5e0f09152a52b022404387329d8b1f647625293874e13ca948c6bf04fe0fb20bac17502fe043a947d03f0a854a3648e8fae824312e4090528b8e3e10543e3528989ae15d2901c78724054a1e3048f310d7e2c4431852858f22495a941c71f1e714a061f987c6a4ff0d244b3510fa21e15ba93ec4230f8549ee69f8082972f04745cb82c6a34b185425f91a49a6b34d40748542a4ef095c93b8ae511a530d661a8e76a4f3289c1a589f4a4ef095c4494c6198c2)) (q (ReplayFast.packedGroup 6 0x16a45e4536d8f1a1e4c533801914b140ee854803d0412276c587817f0672125c81d536b8ba64da62e88016a6cf1eb414e87b0971b0ddc5c653658f3a18ac971c4dd17f94b7e3a08432a1f3109400b4c9b860a0e9c1868c9b25be46b275eca591d7a285a730c54d148105363ee879d0b46163c3cf8cd1050609fc23787130e2a005c0a6876f06522d7264dd2e314f905363ee879d0b46163c3cf8cd1050609fc23787130e1e1c549b280170c2e185478791370c2a185c69d88fb1cc2326c0c8814d02e643e29b2c7dd0e921dda237c6c10d7e1d6c237851309814d8e2d485369e773cec31d53618c161dba9afc3d316654d767958ca39e5a005c20b8ca28cef19dc53644ed979a1c24276863ea6b71d9c17482eb0ff2364c410870b0c7547be3e78b7723de1e7a486c78f121939ae3048e6aa6b3071c6d388a0a6af13242b150b7868a09ca6bac7af1aea38925bac2e716e9241e06b81970211005e00b90b6811b241c0468238807703b4074850f00754d5629f8181221d39762b48e5d221d3e2636c8a94807b276c24b82090d1a181c82890a91dfe00f417e8cc71f124c320acc5e50bda05640ce4b6596ca1dca8e0c15f0c2a18c426e84672382019a786d1a51e194d4e4e8801913d94d4664a8cc3191234ec24191e31c1d0ea61d583a8807f250c055803ea69f2a2c54a86cf151d4d36532857b14ad4d2e3478bcaa69316fc2f253038a06335498149b7840a26da799cd551e660e72068c0d11a754d1e7db911307394d163c4878b151d4a261809288a68344ec03351678fb61dda06ec53901ba02ac00e916695ef1b6c57b48d38aee14dc29a80cd01ae121424188d3116e019a99ac1e700cd4bc6246848f15b94af63ee8ed09d47372c75140df877a037a8fdc42d085e0ae48fd52a58d8241da94dc6d915214a560eb8201047d31ce1a582eb18e549ce06d80611fbd484606d835d1796432c18f862902be14f2904c2df05420a941cd52078a322a5a5a7c3dd169d47be2d18d7ea3cb16fc95e4f3d96b23cf42a04e29877a0b0c714842ca3c7182431881e703be3e4c26b8066a3b711e4542499193221d5a72dc729253504e60b281391cb546f617388a2a36b19bc52a51a98daa1b5c40a51a194220d4c4fb51938e3e49f2800d0011cfd463e30386890ca945ee08e81a307193ade37092111d6d441e5598ab90cd2423a87ac11d0719032e065929ca1cf1cec83b50cf83ca0dc418e50a9841240aa822c6072089427e08e88390d8e38ca81ac6810d06284a33bc6c714e117262e48ab7153a19ec53945c98cee172453a447994ea11e454f4f838c0e3e0a33bc6750ced3d2e31681e300cd0ea61d488129e8f183c349812e9e830cfc81a8d529e53478c5f04f1b95f229bc778c67b15313b3e2a58a409d972854761c3a70d51389e942891497632ec45378681154d041e22a810708a137667da87729b7f0b641434dad8846082c17e833c9b53245c86f4d2f937a3bc44dc4d2185a646a2678cf4114a132c65508bbd155502be0578d3a82f74a540bd87c8968f2d1c3b94c0d999e1e92588c2a116212b4620a87290f8d04865688120980f3c3c5e7862a824315bc0908570978f2be433786710c122d54509498382b6260a5d8c6690cde29ca5b7c2d71a412c1e0c78a3a95f3198c3378a6c918f19a4463498380ce1e94142862c91b3114c8a88456918f1a0453748b783ba301a33bc68114d9172633b8a9e831f29448688a64811f063c04744c38cf619f4509446d840e40aa20fcfbb0735006623685c90a86150424c84970032107c3908af3209602cc69d8cd52265107e90384c31e96018c79f401988da17242a08497093242a400c8af91a7500662368af30e42183c7318e270606107c4c1801921e9173e303876f0d1642a418185ce8fa3181c6df45cf97fe00f22e6c2fd20fd11b62e485412412107435b846d19e1172e5328a23154229447618a3a8b730d044f840198b9a173c00c441f8b9a1c9c25e8d2f0aea185493943d594c23d1c532432b9d4e1b020f5d17b149104be3928eca810b08241b38f2519b1020e5208a4d0d0a283a01fc1eb1285005600a803f0842376201fc01517a200fc34787d1234247bc38b8fb0807f00545e88f1b0fa616e46ec8bb11d9e107c84f8f290032231a00acbd111b2005430886130c1e00fc0968183010100fe5e88b2117a2005430388d9007e191445b85c723b63bfa01fcbd1002a184c308876d11b2020c3268503007e3ec4097853f24b202d43be831902b64c4c071408397a2005430786130c221db446c80830116141c042812f06564bda041c083175e2d2c32d408387aa3ec432d808305522f1a1ead1b5055a2f1c041401597a2005462e83d48103021c040830325ed143e287801687ab23642e583d4901b1e0440687ac8b6f09ec13143d597a2236400a83d5181a16dc3458e951a5236a22dbc5692176443c24b91e5254a34ea1eac01516de2f448918bd121522f4446c85692176439c9a08bc72689005646c8bd107aa1a3c2b480150a1e172c00b401597a223641ea85cb0d1e15a485d85b7007a00549a08bc68b6f1a3c2b4801d268915a628185070ca90f5665885b7266a23642e5876f07aa2f4446c9193231e439c8169107237a15a4583839f0b32433c7db4569a32615a46d650cf896a15ca2dbcbd121522f44644933511b2) (q (ReplayFast.packedGroup 6 0x45c40f470d9b420c5203ac07300ea1c32074c0e919912f165e2830ca05b09cc1de8d1e85ff0da46cc8ad5093240b40c182ff0eda4c4a816c73120590bfe56a84991b32060c9898b0f05fa0bfc9c753dfa17641442b483331fe540b6816853f198d4f760c190ba99e73a5c9ee4b498ace2bae6798c3285031a4c1b38aeb16920a040f753dda0ee163c9724d2786ce349a571c49715c50f9e0ad828506360f9a77fcd391dfe2aca9edd345156a1e3c54b53d98d922a3a9ebc71127ab16fc3e053d18e4a41da9e6c0890326170426d45cb8b962ae296dc8971ce14a8e2a693b0a40f153451551e3877a228c1738e608b73478c4fb85b913e5478e8f18347068628428f1ca29069a28328b3cd6507453f4e00489f49f474aec52b4f698ba23da277fc78f15292c9e3938729002d1f6e3ed8b27240a1f744494c0d89363032593cc990d162f94593853501ba268c9af91e2964f1a2c2418bf901663e8a3edc699193115e677f8d3a829b1f6c59387db17523c2c3ed8d630af205349ea91670d1e1a6c96d8fd30ef64f6c06e4fd3a7ae290a2bcc8fb0af12d065a08a1298cf168c1f04c3983023f4a2bccc3922ce1a6c2bc93d514d629e43c5868f25b605343ed8f0b17524f622bccbe70a464b6c3ed8d63235e1f6c6b193d522ce1a3c63385790a9a27f2633c54d140115e68b3869b0fb6358c2bc8b418a9a27c22bcc14d0a461f6c6b193390f164f342bc854d13e515e62a68b751e1627d20a6d3d50af21f6c0a68ba927a105369ea85790fb6358c9ee916727c64b6c9f0869b27be1da43b2865f068e07340a68b191682319a0a6d1670d364f542bc93df0fb6358c9ee834727ce1a3c9f292db27c230e490387690ec2197c4ac89cd132629ec52b851f1e16290c3bd8c9b07f2053443d887515024a8c47688830da61b447558d6121a14f9e3ed8b26a7cb2a3428c8a7ea7c729ac28c8a68a7c32a2c28c8a7ca7bf285c28c8a14a7bb27ec28c89fc8af31f6c59387db25b6459c3478d63175203742bc877b27b72fe4194879f0ede333c78253d794f61e4c9eb53d994da28ac5208a1314aa2dd453753d794fa290c50a8a7f145a2dd452b53d5a2ce1a3c5e845798fb615e43cf53d394d627f42a68a7aa7a328bc28c8a2ca79f0224043873896032c043e6919321f14f3660989f6a79729641fc8a44997b283c33f8a40816b02d469d47cd8f9a4dac65e53c98f86060c3e053c7882e11529e1ca5305ce28f27e3cfc714961e4c5475207a40e2a22971d2e30f394cc61589330a46f1514352869f278648dc55087dd16ba46bc6d2859f1f0a4f1629a905b1af54f0e3e985bf0f82191c2a3523793fe2a7455189ab14b60d34161854316ba15142d68503002e3a545239125075a48dc21653c183361fb422c4ffd85e6104c19a93c126d61f1c7fe871d1e46084c0c981af08ae422461087510b3a17aa9e0d28b202e177488d4ff1a3263fc29dec78516c2227c3cc8561074a044c1cf5395943a1b3c50c46058c0a28329b4c60f272945ae0048a0ea0af0bec6c2501785aa415a7f8cc0b0b8a4da265aca7314e245ac70642f985ee0be258acf2d1e5e32d400b489391262c52240c62b0902019a620c699188139ae14082de81573fc400e80ab22ca44da5abccd116ed003e5ab879d0f3e003c0af91e2819f033c69d48078d0a0d3416183ad07f2201c5f542f985ea0be47c984671a7535c63048d70962b18243cf879d02be019c14291c11bed224e3ce8b1509ba39aa35dc89324b206ec35d4f258302005a4c1c55114f1234e104869119b23f3c80b8f2486f74bcc30483050c5612141bd8ac1277a165474e89830f490dee304862d03824bcc5128a532782282c1bd8a670682234c56c53c194a60ecc304862d03824bcc512877714f20b9c1a3830d10f62dec9dfc7e70fd62aec6178a66a77b1824315862d2582246c9ddce9b0a021afa181caa30c12398c5f2862b0606120c69d4b118eaa1d5c2898e9b16221b029dcc7130e2a005a7c6cf8d1cbd4ede3ee8d62a76b0bd41d053b38d7e14043614c6b8e4631aa96ac183002d327e1de8c9e9c6b0d7c42c4b67883238d2330c2c30cf2088a2bccfb70fb62d9a1bdc37b0ef90c26044808b084d0c1e0d486610be615e42be86dd102a11ec427862103a20c240d481d1060e4b540fd4f899f122a429d8ca731cf629da27ecf891515135e26b84fca75f1ca49b553ad9fd214dc70780d0a7572efc69d53a986ba18943b7525d84be49729d3c70b07fe1eba9d2c4fd0d8136562fe8d94a747105c9d0c415002d46e68dc8abc9c8f1704723539f8c22125c72ece5d0a814d562a293550a813fa67cd8fe8a73b05cc2f3539b89fe13129ccc62d0c56079c2428066a72f282c3788a02a72b402435e8e950966005a57fc569221d0a4e1498a0715fe2a129c4d38915154e4e3918725002d4e462058016a71f40b432e9111175d4e3603382d7248d1cd632b90510e694e2e6a887aca71319d454853878de22ada806d00d1bd94d061b58d471c9e4d029c2ce69002d4e0e28a8754a7031c3c3ab537f9f76102c22a537d84121a442ab537b950a15ec54953798e361c6400b537792a615222abc60f0aad454622984571a364542760c7d91d814dd61ad8d84a6e71f549b8c5bf0f8d3b967728176a6df15444fb49d3838e001c462830d028a274a927c359249e) (ReplayFast.packedGroup 6 0x20e0c38b211a9a283c6788a3f149a0b0c0c38cbd0d16326479f89f51882289c1a18a512292267495f8a531ba624c44058433125a21e442b85951c520fcc3038a410106010462480fb03e60c3c82882e5273e1f4c19e4d4d9a4e061a65ec1871a4e32f265fc60f1b6932f66208f451e7e283c5138a4713ea33c451f894f138226247a18d4d1f86294465f892d148232f443b4d4d830e07cc6208f45141e289c5238f3f13ea33c451f8343126232fc0a68a4d0d8e198452588550c1e2e8c8b9876f05ca0cc418880b71a993d0e7a1893117b632fe6788a3f1882289c4ce818714a24bac6e98a4d197e294a7a1c1871f8629449758a4d0d1e3d0a7e1c85d1e7e27d46788a3f029a29346178a4099e33f0c0c38843030e33c462e8a4c9e87155c84a4f3f85fe061a620cbdb030e2c845288f430d162dfe3038b178c5a4e640f381df2755173617985cd0ede1844069499d830e26745218b21149a15dc58b8a510db2291c7078ff5189d2d0e6fa833c962f26745ed8a42933b061c4ce868b148e1a3c52685770db24b94528499d830e32649cf8a510af629142da8ba126761f4e0c3920b01ea184c107850f0cae40244ce462983323cfa2cbc48b0c7d061e3148bd1148a290c0c3857b213a29420c3c62917a22914521818706ba1f4c2cb83a51c722d0c5284597830e0bcc1ae8a410c52290c2cb8c312102077c777854d01de27d23e9c35d242229345748a3f148218a42cb892d10ae2dfc52987d3162e31044fa90b518412dfe4938b3b125a215c179835d0b2a48445268ae9147e2904314859714921bd43d783f316fe2fac9798f1113ea42d650781c1185d061e2ca9211149a2ba451f86291486289c84e8a512292308c496893110f2202c8f189f5216a283c4d982c30682061a908d3ff0b2d18a631492111b424f82908d2110b2e500406e8609090645ca908c59728021824179921126a150062cb93ff0c521f744ce46298b2e1ddc6b1877b17524ffc5ed899d0c12037424284830c522fe40aa80671f820cbc12a8ff5037d4ffe34a8b1e830f061c2194fc1a4162fe26edc60926a12d565aa929d2592353e30580d28b2f4794a00814d1d3a29445248a53148e253c4e089890b2e29144238a3f0fce2ea46b1801314824ae45138f4513ea16e443b86e5125a24e413986e318462e541fe83fb1f81165e5239401029a294484a93ff2802500c30a84bf1bb6165c35e8d4f277242e479054039cca431490585430b8e011aa00cf4314a22f6c9ffd3ff1cc327d47308a42a7ff4edc5288f4327fb1f9c6b153fb8fce1dfa638c54d13e9061e0c38c70a71f1a6431650b5a16a29448b0c7dd1b5d42d698892f31e85427652187dd1ac639844fa45178a2e022427c91609f8f3fd45f24761838e1d846464f2983360d8422b4b018f9e2c022cace9d0b2a3b869c78fc69d3b29446078019133116562ca937514a516566a8858f25ca293c77087e10b2a3a72770cee11aa13a763c68d51213a163c972921b149d16563c68a4d0f5242d46a8909d0ec6165447d87a51d3a182479483e71b493a762ca87a5074a23ec51f8a470cea3a7489493fd09720d149fd53fd816e44a427984b927f748ac51344f189e20a4440e53f998a636641028952a7ef306c1f08dcd0f4e078c66853f58e164e6a40fc6e31226207a9d3c6fd27370fec3d7538f803242d267cc2eb01760c423b0c7610eca1da467c53758f9e2c52787c6110c2644d2321c6431e1d43760b6816f21b949de7cd8534971f2e3c90151fb83024022672c5371c1e033227bc51709ee33928e4c4971c1e11c42a0859d27353a8e1a691fa8007000c7514c9b8852326a7fccff51ff11cc696687309e1b0064786512d803249da862cff5225938a61a08e28a05f1dc40154f3b8be63cea0bdc17d02f53fce00c91869fdf1e349d34c9f8686327a602c2fd18090206070808087330e648894f9d85ee4e3a69dc0191f392d9e17d8b6697d70bcc9ba41298e42316a069c0d31a75048e0918d3a81c304a469d40c9819234ea066c0cd1a7502ce0598d3a803b00740704133803a04ca00dc01b02651cc650d8a0114de2a9c5f58a5c8ba70bcc7f785d30ba22ebc19b8731239232ba7f7cff3205e0bcc7f78336a05f10945d74ff3819636cc8624dd793f627f471c8a0899874d3452c40cb85e64dd40778c53084a108c8178dd71fe6330c10980cb1a754fce55493f194fe4fbe2a78a00a7db07647c853eb8a16061c2f353e995a61dcc3388a1ea7cf182479887c89aef4abc2df8cfc82ab168429b81551aed4d763ec935ca2e3444c5f2430386060dea871c7ad22e2438a9f2cdf914093b1676280169aaf03d46ab53ab8b424eb29c7c1df037d325664a93aaa6272a4450b8a9713fa291452c880714d541a68348a7e9b6b36d47328d3aa5db1cc44e58d3a9f1b44247c64125824a34ea607d2ed181e29428a0c1d922813f4e7e989f286f70dec51e4df9a76e47946fc4dfb8b7e3cf26fcc3af1bf628dc5308ab91bf20bcc17f938f15062f445488abb26ea15ec7a78a4d08364c4c82bc5bd1b3137ee5308abb06d237ec1f983f920ae29326fdcab914c22aec9c78a8305fe2f44548857b1ba6249c59d8f951bf54f8e2df854090b7216c31f4f9595721e147ca801915214e3e9c793e11ac5440606c9100a7c340cc6cc538f85fe36860778bf89993)))) (q (q (ReplayFast.packedGroup 6 0x14d475384db0fba1fac2a08545180216f42e0806300c2005c2448f05003e07bc04683290ef9023602287750d26081411c808d054e4a92349cc450d3d136e26d85410b8216f400b87770ef617341198ae906ce1a7c349859d0b42167c60085391e0a31169e88e569803200c61e91368d2708cc29a85371f0a17bc82d84f689b71dec19f87770b9a08cc6c38ae906ce194434f8f850932125c32584db002e3fd429f833d07e610649e285770b3e172c74c8692967b02bc3b745cd975249cc11980450b9a15042a285bd0b82175c81980170a6e0d741798bcb167a1a7c10891831e1e335432e4b3d840a3fac152823903c2075c033847f241517365e58233008a1dd459e90330a7214d47cd86511802173434f4c0185e644ec93882050402431a59ec2331af611942ce84d91d760ebc2de86430edd1a4e91b8a18875f49cc5d28543237e179a1becc0527f108ce9db8f3d046619446cc85bd188908ce59e91e51cea0ebc79e8693010608cc5508aab1b1e44ba119cb3d1cea3cf4349837d1b5e19440778ad51b32300403e85bd0466190c19d8b0f1e4d3cf659e8e7505fe1a7a59ecb3d1ce93bc60d9876e967b2cf44d98d630eea03bc60045978b2e1502600cc010a85377e2c088148df31be49694cfb80ce3e6c2f284d90a693356159910c997b377c9e4927d002d2fce28981589127003c4494bb79eb235325c7c00914512bfe5c78c7e91c7183c35b47839ca614e231ec7d51bf50b4e7f182d30f2a2bfc8418ef10a9633ec31e8bf30ee518f63ca8aff2106152c67d8551261618f43c18cff0f7e46245db8915100a238c59d806900de0ff485b87b1233e16c484e48e391c61efc8c4879515fe420c31e878319fe245459d93f505a63bc4650891d11da310448b8b6119aa42041e087990b024d3c2da8d99197918f62df89ab0faa3cf214dc63d053618e28d3c3fd2649360e1ad8d8297e71e5457f90830f7e46241698351068a4c2c8cf8d9917e62b1a65ec79515fe32f2728ce510f312bfe1698aff1b42469a5f9cbf315a9469e3df8aff05a626ac3f390f71e0a2fe43bd832986521dba87bc0630a2a13740bb4aff93564ff457f4fff8fce1dea57fcfff05a64c2c06e8afe9fff26ac716c7e71751344e1b4835d01b91efe3ca87bf1c592cbe36b85671cee2cbc61947bf9fc61efc87b4c7186be3cd2483c5811a25238e1698ffe8f7f26ac3f6879503364eac67d87bf272a238c7b682db0aee162c2898eff120e31c47a28b8c98e30b4c7f18ef10ee226ac3ca8c590d422d943ab9211074a0acc22a49078f2a4eac67d89ab0fda1efc471858b1dfe0b4c7f18ef11eda144c2bb939505b6066c9458017082e31c45c683a518b22d923dfc19b13561fb43b882d30f7e4dac16a8415171a4c7a3dfc9ab05a61fb40cd87bf0b5a4eac67d87710f2a33fc3c191a718b2250437689070bde085c7cd49078fda145428986a113661d5c16d82d500ce005c0c08906a34f26ac3f6819b05ba2e3475fd1a71e891efe32f8fb51d7e2e3467484fb05661efc39c53ab8a963f8a9cacf9b11c54c7e38f86a10ead47b628991eca5d71f5465d91f7a6d61f0244ec3c11a6e027c49f8143113944461638430a13b47dc9a74f7d8bda1d460c987ed0ea214549bf4cd58dc61b5454d42d385a6444424b8ff51fc626ac3ca86511bea0cf484e80ef0d1e32f67be930a8e9f1adc04142d3a22212641698cd5002d0b4e888900b07e626ac3ca82890422108c20c8cff0f060b4c97589ab0f2a1a443a7868f21051d3e3ca8c59272a46243a78fe31b22245c48a892100be2d8459d880b197a2e443cb84d1264a4202975d09d0a850b4e8888795084633fc3c1821107e6125c7fa8fe3135616b429f8339067e2c8484187b1127220143b98d910aa2197c16952bf987e482c19986110cb948762de85c1002d2b8e61f8ae32416487232dc6910412196a888c74f187e3f8c4d587950a8a03bc905930b15c61a3c7bec55121050b4e33d82d314311d3e4d593790ca303d45ae464d93561db430986110ca21d649bc864d0c9e03c4888833c8ca326ac3a786110c261db44d5920b243a194419e8b5d1ef9487632d821126ed3df69bc8f7d002d415602290549de32be477851ed8fae47b2908c7571a5a1ce275fc65f1d7e3ed285ac2db1f3539a63f693791cd242d287bc551261542d69bc931f002d427624b849901ea143c9054aff8a9a33ea169d30b0f2a0b4c4f3908285a74c2c0748fe3092e12642a1854b19f617049bc80170a1e0b4c06687570bae14da074c5450a8203b40748afe8077125c24c803aa12b3f3c24b8ff4a1033f0c54d86e5262d3f0e36b86cf26293d162078411002d3d0e179921c98b326cc62c8c5f18b241dc7a18a2314ca0d3c1a090831e7e28ea7a1cc59272a3d147a18a5a9e8b4e5462c86cf14be3d0e1a783412106467c83b8f3f8fce2fea62ccc59272a4c2c1a6918918b24c2c9ca83531c5b420c423907698b341dc5118a09068e0d341a98a3b14ca31648414db58fda393c229845103320b6c0334d4da6d61f1a4dfc7d70e2e26fa678ccf102f2006a678c0b102f204ca65eccc51f0643da638c193278d2f365e687091c5931063848b38933b16c41fe87b08503066c3f68b8c830f0ef471c40838106290c0c38a4105fe31c2042c693010a39d417e82f3008a0a023e9cb21030d) (q (ReplayFast.packedGroup 6 0x2d841d982e7010a273431789e5203a27148198dd3204215dc4f086d90d9227544ee85370c1202dc1878313068207049c789b8a06747944f65021a03a271404289cd0c5e27945d18b6107660b9c6e98577204226e434d8537016e0c3c19f93faa0430fe4036806b00d20134049804900960ecc495834113aa2c740e08d711b9a4c5c61a8d9ca03b18bc57489e49fc717cc2ad88a09c7b1b644f04c97816e0c4c0e092f90c66182464b4e2b8aee2e8c715462f9c7a15dc3178345138a0d241a589b91fbb35d44da462f810a27345d1862e810b2d8463f8ba30af627447ee89e517a202140608cf385fe26d2042cbd100da01ac034804d0092012c1d982e7061e0c4c19f8e79262a07344dc8cf30c1e02127eec57b0a9e26d42a989d08a5318742944d659aca308a7e6c58116c930763f28c1c80630bcc62980311b093d1e5df80d29e0f4bcc12d4ecd9b6e005a762c25b144a0d2455f4df78762092a6d7c409228612e49114d658aee14f2681c5f905da21a2379c84b03a50fd63cf8dcf0f3a470424d429f9242202c40282bd051a0fd43798247053d2b3e3b682e5159d32a6077833d0422194400b4b7fa30640fc19b4b0992b62c246174b2f942e28bc0028a44962f007c30b8d8895df1b5459748938e2a1afc128906c9013489c38583fb1e0d1f4e7cc8015181d1c36547857b15011b36336893911d6417c36645338c122f8448d862b075f4eec361437b839a0d041de8c23178a24b437282eb05d221e43868ecc85fb4cb43ac425b84b62aec3f38ba905f90c0e28a8dae85fb289451e825b15760bf458f8695154607340a68ac116422ab43f3877b067e0c0c06e84731c5e23945a68ae912ce43dc3e98f050d6d0c0e12d93fd15750bf612d8abb0fce358c99c425b9fc61cec5bf8f471546224c5608ec50fd6299c1d78a3d077a28941a088090586182417e825b0382246c0d781b306064f0c1bd8fcd0eea32a2181c1b318ee1afc28087370566340c6b2918a85fb2a8c345830284b7202400f873b16fe3d1c551860925f218c4242825b04be362212dcf4715461cec5bf86090c621214762862d0eea4be4404801f0fd60bf46c4825b036a0cd419c817f084d0ebe4048ec50fd61cec5bf8f471546224c30481df05ee18b431887751fba0c740ad8aef090a03642998fe904aa3e7410584f720ba0eba577c6090c62007c6fb90e518ee42c2404cec50e762dfc7a38aa30c1220247f19273162e3fa43ba81e70c4e18c424180d295cf033429b48098e7608cc39d8b7f1e8e2a8c4498ac11d8a1fac5338a3d077a28941a082c30c1229e4505880915de18c4142827d03824efc42a8b7b17462b3444d830d010610b41728ae69013282c39d8b7f1e8e2a8c53c901d1012120c8b8501d94f2202439d8b7f1e8e2a8c241837b0d163f02762cf4715463f8c39d8b7f0ef622b468984831d893f8e53c8a8926021cec11948938fba2bc44494f478e7629e451286d915824af447d92b70106299c51e81cd125621ec5bd8c2f0466282a79ec19326fd37fe55187dd203936be2ce81769b131afc3618501098135ae1fc895b001224fc506880b1b1131e61cd841b17f3106400b4b7f96fe2a245ed90e896ff43345608a79276e4c02404c54d15111cfe8f2822d1fc61cfc810822d23ca2ad239fcf3d045b31e488c87a9161a08b46ff8b7f011908b61169119060a37e43768daf0c0e329c1078bf8845b3d1c586877d16be378c3d4822d272d1cf61fe8189204908b63788fe31566446458686ed13561cfc39e8d6b0c0e1f442458ca70c5a3794239822d03822874617804110110dbe1b7877c9fc72c3464c4f479cea2c367a38b0d22321a2c0464f8b95221bc45474f47961a31e688c91cd18f21bc4538854d05fe280a63ccdf9267919de33b8a72961b2c347a386ed18f21f2c93e936a961b2aec55a8f8b0d161b1c5864f47a24644647a391e51f173e2c5564f7b827e36727a3d1191e7b479455d4f2795562ae43778ab29e1f482c8b290c49d8b39947e0456d85f62efc2b64d8ba55e2aaa2b6c6b71cca43b485f8b670ae6362c00b90a70ad9048685c8121002d3a6638786be9bcf11dc3104dd58c36350c331937d15592bee57d92590ae215cc27f801695f704b457d41ff811607fc85043c3878609dc6564d7581de19446cc8dd50b7a005a170c41306c2066c794845305060b846f3927c85730d0415c83fb0e0e35d202dc99d103a382402d4daf97b642426c3ce531e652fe66c385431b5e120c5fc8e990a6e02bc6274e998d164cfa6d7c5430a6a4cfc34580dc9b0f361c29c89a3100644d26c3c4832415189e32681e70c4e14e418f84831d75193632683209a9f031c00392d0988b1e2c37d85af12812d7619f85371c1e30140664acba226313a34fc60b159517362d483e30b991a4e3068d4e8b9b16a40f385cd064619363b68acb1d7517362d481e70a6618c494f8d4e8b974dac76244db9ef627ca194c54d145907be90389f2811b08cc2e684db011a175c2ce85a10a8615044a58d7b0a7102362e684db0fba08cc29a8537011a11942448063187a44d45fc8b5d1ff607bc7a3907683df14d404684650a6e08cc2e6848900c630f489a8bf916ba3fec26d80af09b23a9c3f585b90a862d742de87eb0fba37d419c833d0eea0fcc20c8b0f05564f742e586c10c99023611985cd0a6e) (ReplayFast.packedGroup 6 0x18be5b087871bfa0ecc3cc888505ce149c05d88a1023a05ac317494996c21e1c1d981030f2a1cec3cc857709a21b843648085110a2e8c173830518fa0c4c19f8349069600940a386050ffe206440a883b105e219c6a785270176228431783f311b626c48748a97234a3fd466c8b451559236e1ff84011c3243d2317d20317aa18bc70c470d96c21e1c1d987b302061cec3cc84d10dc21b24042888517460b9c2aa8e390b024dec544895913261ffc40c8815105e219c002841518fa0c4c1a58d4e882b2d843c383b30f3216042688085110a0b9c6368acc82071ecc042888517462d843c383b30f2a0b9c00c8103082a1e64268870d15a22ca458e830f1a1e09dc3ff8819107620bc42588671292330c5ae86c9052a02845db811d1c72156c46d8993114203dc2948e130bfa086c9f94bb780e60fdc5c7c87324052d765488e39150525265d182e716c2006408184150e1a2b44594878707661e64687808509a22c7413b805911f2205429188cb16ba2694530817312921b9a5aecb610f0e0ecc08184150f322e8c00c870d15a2343c04282e71652134458e82770a46232c40c886710961ffc417830f110a1b246a782950ab622842a880fb0a52295462b897e852b1e1c1d982e7071244e414a887295a31e1c1d987990aee1e5418283451aa60d2c5308cc313ee1b645ae8a5a8e1b1c345c783f315a12e3e5b0878707661ecc3cc8019176d2b463d9841514c62d843c383b30f3200649bd8577067e0d0c70d8a06959b1f44450470d82061e543d9841500322adc36c8a9f21661824531888524062f5412281130d7e1b0c39387291d36005c56683431f8a281a20ac7b302060b5c55b87d90b7e1b245588ad108290b5e5c782d7082b1f6465142d797460ecc173878716c20b5c20a830f016e00643864b8f97460ecc173878716c20b5c20a830f016e00645c7870d8f3215dc29b870c971f1f6479544158fb20c1419f8349069618145c7936b082a0b4422b819b1e5e280a5c7c7d918150b5e3ec81030f2a0c141c086c9171e0cfc1a4834b143e2814209819b1e524544229905905ae3f141f7936b002e35340af84fb0bd52e3e08186c912da269400c8a9117462c740b9c08516c21e1c1d987990b0205cc8d441039fc6040a0b9c4d1010a22143c383b305ce180c63688a082071ecc0b98103171e2d843c383b30f3200643d98103176f38ac9bd4b8f8faa0d0c68a8a0687871f549eb410382e6040c5b0878707661e6426887d50e7602144428ba305ce0d1461488a116520c3c68783c31d5a06942f888151d661a9c71f86010d5e0b4c1c3838d07e602843fc899f0e2e1a245db417382062d843c383b30f3213443ea8019010a221417389511316296445085f102e6180c52f86bf048a2e3c9408386971f0b9c1d98787110a1f545b0810302e602143cc84d112a2262c00c8a591142180c52f8c4d0f2a330c2bb85c31d3614d2301c7870c061b5c5c741738e221c5c52f8e3f14b9040e5b0878707661e642bb87d500322214173810314b2156c1c485bf16b20fcc9a485e926e6144c0b9928282072d843c383b30f32134400c87b3010a22145d182e702064dec1a28c2916520c3c68782770a4e232c40a899318d9040e5b0878707661e642bb87d50b7e2d642f48173020614da56ec9a912e22b725c0cb81082a47da7f1c7d51fe13af620b8415002e4dac8f68513087e17b2718c69719d133263d9897113520214442920317aa091c08a8cc89b8b38fc5544d978d2e0b741af8242971f22146cb86af171d31b62ad8da7034644e2626c6c1048a31b41c34b8f9ac20e324a4cba30f0e0ecc173834518523ab49ac47b3a3ca1eca3e8c277200e14a23d9c37903d62a8c12d86d91d2e2aea2b4c56927b90de60f592f323ca096a0f5c1eb0fd61ecc3bd837900110ebe12283ae83d71ecc0f58ba314c21b2436c8a5f14b618243e8833f1a1200223e8c305163a07043168699171d1ece0f58ae90f664ffc52d47b383d62ba43f38ba31d2e28446e289668c5f01cc08e45598fa24b0c97c41eb85ce2d846e9888507f2480c12285590c5e186c16987b3174624ac5ea813d09a2390c04281eb0aaa31344a488ca83d72d846e9888507f2480c12285590c5e186c16988cf17aa10a4626861b17461e1c173830507023af47f181ea989b3a5c2ac47b388522e8c5b083b305ce148c4518e390f662f44467c60f1d311ece5d18b6107661e5475e93111bad18be2ac873b16c2374c44283f917aa04f426882e71c8602145d183b30f2a18bc5948b1d061e20640e088f70dce1a9c1698dcd0f66148c2938bd1258e41a23d9cb610ab21cec173888507f2390c6e984d1010a2f5409e8ba30c5e2ca440c88f70dce480c3578059119e1bce5b08dd3110a0fe45ea813d09a21e1c17388a10ab6161a317c559067e0d043178c4d143118be2ac833f25fd15665b08dd3110a0fe45ea813d09a2480c1738e43010a2e8c3c383b30c5e00940508819102a30944258867105a20d437987b30db2156463e8343018e3dc4293811d00e638644504559834615640e947b39506228c9f245599ba604f41fc8305070208548ae86c91ade21cc44a80730dfa2cec08e85590f651bce5b08dd309a222141fc8bd5027a0b9c721808507662e8c9018e310c5f0c3c18983410686009c0d193e510321b6437940859746))) (q (ReplayFast.packedGroup 6 0x2e45b082770f0e0ecc3cc84d1004e0a54042888517460b9c93f902f06922f541878d0f1d6614ac293852880e302e40138295010a2e8c5b0878707660b9c32f87fd0f32134413b807124fe40bc1a48d0f0ee63acc402821880e31ecc0388981104a475c4fe482581722d8413b878707661e642688027010a10546ef407181722d8413b878707661e642688027010a2e8c173834b0a9e344441688cb102a01c420a47fd8ff602e401387b3010a22143c383b305ce26a450391d715261ff451086970d222a7c55481cf038e36542f988a10dc6369c6b088630d9e092a3fec7b30172475c549865f010a2e8c3c383b305ce07341a38a9f1a22251c34487fd14ea2aa42678041099a1324429848f0b5e1c2441288a90941214e3d980b923ae2e8c17383b3039a2a7c3c38a93010a0d1c68889470ffa070436a8ab10c1218c474d81c9004e26a40e18689155236543fc8863110a092c08b87f514ea010432f87ed1c82364c56e920305120a2c3858245002e08a4360819310a61d2459d87b70b5a17b23fec9a9004e07347088a9f0d12365455447fb8fda144c3fd87fd0f6626a426f80890172009c14a808516c21e1c1d9879909a209dc8eb8a930b0235a46648ab11d664ee40e6875b05ba28823fec65f09be02e401382950f6602145b0878707661e64268827723ae1ff4291882d130227f40b985811d6620540e68414905b02e45b082770f0e0ecc3cc84d10cbe009c3d9808517460b9c1a58d110ee6232c48e8e3b11da10040158d6907fe1f4472c89850d2236723fec0b916c209dc3c383b30f321344013808517461e541738dd70696153c6888773132629ec6b48e3a8ff7144c3f68b610f0e0ecc3cc85770eaa1c3628385e48c5f144c28387548a53156c465431385ba3d1422b8193002e09be022824081732e8c17383b30626009463e8295010a22145b087870f3213440a380b90c3618bc13787ff1d6620ec4178529069622843578387071a05ac050870d023914a617387b30c5e021414a8b610f0e0ecc3cc84d117460c4c01280b90c36051c1378eb31b8a18d42948c7d067e1ff453187fb140e0d1c5108f1720a91ff608187b3157e021414a8b610f0e0ecc3cc84d117460b9c18980250172186c0a3826f1d6618bc63e833f07f20d049638a2120762aa23fdc0f702061ecc55f8b610f0e0ecc3cc84d117460b9c1898025028e0214137881310fe0a5405c861b1d6618bc63e83550a571ecc442878705ce228401586af240509be5d182e707660c4c5b087870f3214ac5d182e707660c4c3c3888516c209bc1c680a10226390c0b583f30dae18bc05c8799028e14a405b8c7d060a1fec1a48c290696228430280c70be220a441a811d0aaa1ff44fd828114ad20ae3f68f288ffb1a5c1c0862d0c5607642418ff5016a039c0788a0313ee4ee43f68b108ff72e8c17383b306261e1c4428b6104de0e340508e430f32051c63e81030f662afc54283f90ff6031c415887f00560d523fdc52901721ecc36b8ab10c120b9c4428e4302062afc1fc8a6307fe2e8c1d983130f0e09bc1c680a1022605ac31780b718fa0cfc04280f7068e01145108d970d2e4df40ec862b04822aa424188a10bfe17f47fa8add016a137c07880168c5f2e8c17383b306262d843c38799028e15dc05b8c7d0f6602144428527014a1fec1378e43071a05ac2ad811d107220b431747fb814a149c0a3857709a202dc01287ff105e18be063834b1c2903fe90580b481732e8c17383b306262d843c38799028e009463e80b90a4e029431780ff018d18be5b0878707661e642688103010a22141738829105e20d43ff86e504de390c551838d0802156c08e40b997460b9c1d9831316c21e1c3cc814709a2009463e87b3010a2284317834b017226a45708a9e8c5f1e1c17388a116c20b4c3538ba307660c4c3cc814709a214a40128c7d052a040c3d98085110a0c143178a9f13362a8c759834904de390c302937d071a2a6405085ff0bfa1fec3fe883b105e219c46d870d9c72031a317cb610f0e0ecc3cc814709a20094042888505ce1b9464687ff103220ec41788671a9e092c2bd862e8a530a541d98ba318fa1ecc55b834b140a30a453082e711120c4a14ac085110a2e8c5b0878707660b9c3cc86c90dc2134438685231292160414a8c7d062600943ff8819105e219c07f8d4e852b25244428b610766040c39d86c90f0e1b843cc84d1010a1604013881910ce0a542ad884b0e1a15dc5d182e7114214a410a80051d8a37224a4c70d0a462d843c383b30f321344370808517462b344a48027163a0d2468788ca963b2b344a48b610db21e1c1d987990dc21b244428b1c95a3182497c4acd87022d843d986d90f0e0ecc3cc85770e1a148c5d182e715262a7c8eb8c971c291c365b080850f662b444b881030e762a1475b885f106a1e1c6fe8abf0e1a0ecc3cc888517460b9c0028acd0626149c05d862f1142236c1c44ad18e1a2d84081873b0db21e1c37083b30d921e64442894915a22a240028b1d959a04f489c8295034638cc4314acd804e2d8436c878707661e6426886e10d92021444282e70ffe20643e8883b1096219c45081d3052a02a45664ad19292009c5b086d90f0e0ecc3cc84d10dc21b24042888517460b9c6fe8eb7103220d442f884b052a18bc187834903a6001c566c1a32299) (q (ReplayFast.packedGroup 6 0x48455d8683047a28f40b981610c12185c35a9129219105860038abf0072294c512812115761a0c11e8a3d047605cc89f8d311fe612e47278737055a3c8c8eb91a504b60984551825502c10986090909884b73e74752423b800e2afc01c8a53144a048455d8683047a28f40b9823a84a304ac809825102c104ae095914e8477183c8d2917882c3019c067812502c10486512803914a6001c55f823b0c1e1c3c35f8121147a246c11e865f0c5a350a090c23b0c1e1c3c35f8d2902e6096c128812084b708ec307870f02e641b49178072847728940b9803914a6001c55f8aad23ae19c411e8a3d0476098425c912904b509868d28ebb000e2afc7e8807084b7469475d8e5f23ba4ee47c986c10c12098415089d712861d5c2238fd48477001c55f803914a628945568671047a28f40b982db047601ca12ac60925f908f60018349116108ee03291a51c9e42ac10cc0d30a6d070e1798ef882e7162c039413d9d5607d45dd84ef092502e60c985e32772425a039ca89000e497a01cc0390602185c91d8c771b5e102c25e9012807302e40399109222642fc01c923915f5040e12b83a081730f2489640738c2a12fc99491a480df01bc2c0857f103101be3cc83c10dc62062003cf07000e2aec6ff877b06ce096a01ccc771e19001e74b825a80070ecc1738ba30206001c01c8ec5061e02dc03780031856282c4d98b2c800701bc5d183b305ce040c00380390f662afc512927f154602e40e18db9052a2aec4d88027038202143c3800300e620546d388a10c063aca039c5551d8a0c3c05b86d5156a47a43048a79136618c424185511416066c08480e701da3f7c12a93b905b636ac84b84f51d35000e5d18103000e00e43d98abf144a49fc55180b903822a5c00186d515a22ad2001c103000e2e8c3d98abf0072289414a8a9707660b9c762830f016e02e46dc89b1010a1e1c001896f1511000e013881911ee30940e18db1017622840018e1080df1ecc0818007157e00e45d183b305ce3b1418780b9144a070c6dc927f1362009c14a808516c21e1c533879909a2051c3ff8eb3119a05cc1aa85870c0249ea01cc1030f66001c55f8305042a01bc01c91550a5100e60818295000e2aec16e806f0f662afc05c8085110a1e1c17387ed00720d2c50582811e8a0fcc696920317aa475c0d1826d152e046409e403982060a540038abb05ba02e40e0807315461a5c10c8045047a1a5c3f682dd0c5a33a49988d2d1b9a00e210cc103052a001c55d807315461a5c1d980b903822e8c173830f016e1fb416e823a80e7040c00383b30f0e02e40e087b3052a2aec5d182e7061e01cc05080b70fda0b740378085039e071c09e8219141608ee0cd8377050234b411d8baf02fe042a10cc7b30206001c4c18abe80e70ecc1738103052a001c55d87b3110a1e1c1c483f300e505ae239853c827b26c401391d70d2e1a4409e8a9680e70a04039413d95462ab46ca8e0680e72afc038c983141501be0818295000e2aec3d98abf110a2e8c5b0878707660b9c1828799027a343c1c4834b22aa0fcc1408a0a800f2d843c3806f042a01cc6fe800680df01c45b08787076601bc3cc8ba3060a354c10c87fc80e701c45b08787076601bc3cc8577110a2e8c1738215000e04f46878389067e0d2c1a283f313ee386c52b400796c201bc3c383b30f32134405c8277004e021444282e70ffe1f4441d88a102d610041fc898b104a01cc003917a82d72d843c383b30f3202e4442920317aa068c2ad807280e32d843d9806f0f0e0ecc3cc84d1017209dc0138295010a221417389a914c60fe49018bd5034604f440c87ff184a23dc4668071114236c437940a99bea195a038c2770c3a1abc373406f8f660a5403789a900e202e40138085110a2d843c383b30f3209dc26880a902d6480c0d18313039a3acc35783558172009c5b0878707661e642688277010a30941738173114236c4465431396c21e1c1d9879909a202e413b8027010a20543d989a905ce1f4420a8073114105ae05c802716c21e1c1d9879909a209dc042807100de02a43ff8881105e1ecc07b842917460b9c01587d106aa0c3c450852724c902a63d98295156e22145d1878707661e541738305070204dc09e8d0f07120cfc3f6819b07e62362037c071110a2e8c5b0878707660b9c1828799062601bc09e8d0f04320e2430283f3050101ce05c8b6104ee1e1c1d9879909a20214013881910ce205442487ff1076221417381d30d9e092c054811d00e605ac5c7406f8172009c5b0878707661e642688277010a1ffc41d8c25062601c444282e7060a1fb40cd82190fa214a44508605171a0fcc9018bd5034602a42ad88cb023a01bc6d8431380e20a541c08103060a35d49584071852a1ecc0388ab7134a281400288250a9e2d843c383b30f32134405c8277004e02145d182e706963444465407181721ecc042878707660b9c038852b0626281c0e081cd153e2e8c7478347061e02dc4a38d110ff61b5441647fb950a073454f89a9004e070470887fb12de2a4a3fdcd951cd90c4e3d9852b00e21fec51087ed06be0c4a416cbe1156114ae03887fb17462d843c383b30f32086429587fd9a1e14a2295c7ed060a0cfc18986048a531e1c17380850172009c5b083b30f3213443e888a104ee2e8c18785271196209449289928433) (ReplayFast.packedGroup 6 0x1ac0248069262e1b3c4f4814d0d8e2782192c9c5139e26d2095d2a103d1021609589e5010a26f419189e1009601b4026806b009201a401c9317189e0582191c349009601b4026806b009201a46e69315039a19f4162416180da01ac034804d0092012c36393148257012c036804d00d601240348039262e05844f4814d02550586025806d009a01ac024806900724c5c090c06d00d601a40268049190a3f0a042c08513ca05844da8ba500724d2c4f081211212202c4e2834d25ae0e946184121809601b4026806b009201a498b873b0e7e3bf4363865f0241058601c808513ca012c036804d00d60124034931706ea3ad4095c9e10d8e32144ea4085810a0cfc0928320810b0214092c9c90a9615440b04085810a197c33e812199062752042c039010a27a419183a507ba27145cf92d6810b012c036804d00d6012403493170d9e1b244ea8dcd13c100e610a8121007202141b789e5139226cc2a58551139a26d41b6819b17350216090860f138a02144f2834f024a275409589e11b9a0704162823b8d0e2722095cd7304d9049609289e91c7a02544e2808513ca0d3c048867d024204ac03f408582422c844f08bf7010a1a144e4408580722c844f089c5024a27a4307823b25ae48b41d283ad07e6270467b82f3192900e609289e900da01ac034804d0092012c04289e100720c4e36c931484430254048834911fd00e601c81210c1e18b2042c039010a37344ea4085937a04944f481210aae07cc1108855010a238c4e042519a3633c2112c34908c508860e680950122089433f89c88073183c10a806d00d601a402680490096246c01c931504423a644f04221824a094201cc2151236070409289e9137a048430780950122024c01c89c5077a0d0446789e1062610cc4f28899112e215c43c87b304420c344e081f305ca195c828865918f2334c8b34039937a085448d80390242183c3154039824a27a4467860f042a0d5400c803915ca445419243558c1e1afc36187231d350c9600489c086270d24136c68304da25fa17cc9bd06920b163b9826d966a37ca092c12513aa183c090862b04da4bf417c8c4e84db0854090812513aa183c3158be1137a14cc48d85551a521afc36193530e1e1c9426a8005002e27042c785bb073243c48384125824209b44f28bf704da279495b81248477048430780950122226444d8857120a08ea092c12111f6271409289e10cf2186c3078215137a34bc42a8b7b10ae2e8c44d890312564b5c77e89c1074a1bb47c087a50caa1af42cc84d684db183c1368349195e26f2136c12513c219e4090860f012a02443b9891d120a2dec11dcefd13be08a2092c121042a05344f2867d024a1f8c4e2834f024202540488773025724745bd822903e6155a092c60f0e1e1afc35e87570eaa264415084d305be0f846f7412182420b144f2412184da08ec19f81210c1e08541a78353069227144da89bd07ba2fbc179831d1832275c092812b0c8e1afa162c26d04760b144de8b4f138a0d3467942c5847609fe1a38cf284db27a411d833f00960134034806b00da01240909315042a09b44f2834f06a60d244e289b5137a0bcc60c819b0c1e1b644f087ed243e405c4d98f6d002e2cb4092919084db012c026806900d601b40248121262a1a3c71e423b80960134034806b00da012409093150476279434789e104da4adc128426d842a08ec4f2868f13c2012c026806900d601b40248121262a197c3078d2f10ae240c36c89e916663bf437686bf25ca096e13f8cd08477096c48e8b7b0475098662989b484b7012c026806900d601b4024812108c64c52128c6d913d105ce307817284770254048865f045207cc09082151a5e183c5798ebb02e7125c32e854123f615120b0c9cd01b226d2090c1210d121a2c4f2865f18a226f41a489e5042a025404885410a8a17048048773207a24740f990028257183c32e9009067104963078649041e08449878ce1002d0486325848b13921a2c32f860f13ca04841a98349136a314c4de412193ca024404b8d91123a2dec4558df31b761282067cedd0589023e56090c3196100e60b991a50072185c0478537226a2e82047d3390072185c0b991a515ce01ca01cc12102e6469401c8a53000e2afc0678a3d0006245c0478125154603243b9833f06963fd450589731e8a3612092c1d925f1023e01c8a53019e28f40018917000e2afc047812b14160d2c0928772825705cc4b98121234a3fd47a28fa8824b03245688aa28193375433a8aba811f05cc4b9803914a6033c51e8003122e04848d292c10972023c55d812b20263cc41688125147a001c55f81e3050a2a8c564834b1c9a282a047c039258212e40b9897314a6033c51e8003122e04840038abf05ba032403081e3050a224c55180171baa429c04792630ee503260b991a500ce032429b80728193001c55f80d101924662067c12102e6469401c8161019e078496084b9024b019c0928b70819f05cc0b0897302420dac8d2812b2026450c25c8e4f064a455c067806682c304840b981d7234a3aec11d8d3102c108ee8d28ebb04760f647c6423b83ae27aa0b0d1331a82404a090c173234a00e45298007157e28940908abb0d0608f451e816104761af435f84b9097a09440d8908884a3393c128423b957618247524161800e2afc01c8a53144a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe46ce823b0dfe27743768095012200bc4f286710442025c4f48773123a2dec11481f3042a03941ab89bd1a5e08f430489c105f6101c69f86bf0d7a408c19e920b04ba12ec00b40e582c226d4034806b009601b4024804d0072367404a8091005e27943388221012e27a43b9891d16f608a40f9891f10660b140e0809304c2270411e89bd05e60cd419c80e5020202dc21a426185f622ba0b0c06900d6012c0368049009a00e46ce8095012200bc4f286710442025c4f48773123a2dec11481f31242202c0498161086227141b08c53005a26f411e89c082c301a4035804b00da012402680391b3a0254048802f13ca19c4110809713d21dcc48e8b7b045207cc490880b07e6314c81c8161137908ee034806b009601b4024804d0072367401789e50ce20214110809713d21e044a085ad1b3226d4017836f13c90886042806900d6012c0368049009a00e46ce802f13ca19c410a89e10dea3bf4481880527d1025e04b8be71379025e034806b009601b4024804d0072367401789e50ce208541828097123a2dec6f98d2f038200bc4f2836f136a00e407790631b4218c204bc02f13ca01a4035804b00da0124026803917ba3672042c02f13ca08844e2834f00d201ac025806d0092013401c8d9d0ce21dcc01789e5044227141a789ed010a278404b89e91242202c61d83a525ad088604b837683670d5c0d98ffc812f00bc4f2808513c227b4034806b009601b4024804d0072367433880970ee60cfc1a78353138a26d43eb81b398164dac0cd9016812f27b401789e5012e26f40d9834f06a60c920d9c097137a2484405891d16f602144f089ed00d201ac025806d0092013401c8d9d005e279433880950122024c11481f3034e271421883f31f49069e1798f12812f2484405891d16f602144f089ed00d201ac025806d0092013401c8d9d005e2794338809501220d2411e8229138207cc20e82fb067a04844e287d718724c82042c9ed00d201ac025806d0092013401c8d9d005e27943388095012e02144f481a7137a0d2436c8221047a1b2456989d503e627044ee891d0c12107417d89050e8e0cf437686bf0d7a2bd412e84ff1e49069e04289e913da0c140d389c50d924d744ee41a7805e279404289e900d201ac025806d0092013401c8d9d0ce202540488093069e2b4c162891d12422dec405822925ae10c436c81f5075a0754202888b108902164f691ef137a1e5404288fb1389021601789e5069e01a4035804b00da012402680391b3a19c404a8093012e3ebc48e8921058a241440581cd0e8e4b5c21886ef074e1bac202889111f100be819808513d205344f0802f138a00e4034806b009601b4024804d1b3a19b437a8efd12022cec4ad92bd138100be042802f13d102160d389bd010a2784034806b009601b4024804d007236743368095012206cc42b91e5174a27b44e287810dea3bf44808b3b04661ebc4da83f3069a4ba411441b3810a2784034806b009601b4024804d007236743368095012e240c3a386f52065069e042823300d201ac025806d0092013401c8d9d010a27844e486d913aa0c1410a89b5068e15344e691e5034e03744f686c9077a120c37a89dd1ad645c44e04161938a04861de92d6810b021442389c4810b02141a693fd136902660d78c52810b02144de8039042a048496b922d074a0eb41f989c105ea30c404c81af0426022c1548c78824302144de88990242197c5e5412190ae20c44de80950122024c6f98229038207cc179835d16460c8407280b702020982042c06900d6012c0368049009a00e46ce8215060a0d041de92d71132215c04293150cce34ba042c08513ba0ef41a092d71132215c034806b009601b4024804d007236746b881c11be619cc4e44085877a0d0496b889910ae01a4035804b00da012402680391b3a3f0c34a89c90ce637cc0e0920f0c5900e6036806b00d20134024804b00724c5c04282e504fe0d544de823b138a05844f281b3029a27a41de92d7024222640e08d1e836700e40b089e5010a1db4025806d009a01ac0248069262e278436389d50d1618ac0d989e90fba4b8a0d9c039009601b4026806b009201a4364931682c308ec4e28355137a09fc042876d009601b4026806b009201a401c9317042a0254048809703662784341816121be09b448e8921038224145bd880b0e8e08a496b86ed03e60e9c318865d1382119456541b3836637341aa89bd0476271413f808505ca070417c89e9077a2e9c96b42f9810a06cc344876d0c561f8497141b386aa26f40428215036508ee1aa89bd010a085417c89e50732278411d81b3864606cc0f6423b85f2279411d839913c20be44f2827f1b9a07041624399809601b4026806b009201a401c93170d920dde47d89e885f302143b6804b00da0134035804900d200e498b8c5d05f227821aac2f301090be61aa82f886eb26d41b7c55113910be636386c913aa27a4345936484ff021413f82f886ab1f7c36489e884ff02141aa827f13c90d561a482f985e626f2042c04b009a01a4035806d0092313c98a835513ca19f404281c105f20dbc4f48c4f06aa279404281c100960134034806b00da012498a867d058a0d3c4e2812517dd0dbe025804d00d201ac0368049189e4c5401c931886ab00e4025804d00d201ac0368049189e4c54025806d009a) (ReplayFast.packedGroup 6 0x1a444c293790366449c28585150066175429a8f051af6395a019c06d1352266c33d8035006600dc1928463123a2dec45582270c3e12820d6c02d133e1a240d986070c56120c6e681ad131e08ec4c58e690626019c0ec80d11fbd07660e081d903be26144c3832380da26a401a80330d0e0d241138b351b210c4e11d898b032602243f68f4525410bfe11d898b183a06ca11dc23b136200b410d899e847701b44d4823b130a0d3c1cc8651130a00b44cf8ad520ae0bfc07784971bea005c3038ff518a60cf44c393df08321a24004898885ff06cc03689a9006a00cc4cd84630cfa24745bd8e73044e261c0e09100847701b44d4898f04762b541bb423b805a267c17f823b13020d9484a423b80da08ec4d442ff80da26a44c780ef06ed0b161af903a854717049bc426d85ba1a449fb41b3932601b44d4854b131d01b64c7826d13020a8c016899f036601b45d5808c854715344c9426d805a0bfc4cf41b3862601b6016899f0c0e1a2c0d987e70fba19449cf8e5d134a26b49ef8df51fea195c19e900900d906ce01688ad133d01b636489a0805b06cc016806d0cbe1dda036c1b3005a00d401b806d0be217ec2f989a1133609b431f86ed064626c437a8bad134901b60d9802d006a00cc72c88ef10ba09b44cd82a3058a26140368e7320ce0d1c4c58d6d13010b160d98367036600b43bd42a38366261c0168ba884db23bc42e81b3005a00d401987770ef61a5434c833f134a26146248363131506ce0d98981058a26a20d9c9a904da26c41aa8fa5135206cc016826d13620d5407b842508464dac5f98016836700b413689b106aa3af40b089890b7e4a2c01682a3134217ec01a803706ea4dcc3e680170dda26b40c9864111d2000c4c38bdf03650dd62e891ea85471c44151435584da26c44d2866906aa0b144c083750022262a1bac35115a50d560168037123a23b46378b1513410c8e3e087c31e624daa162c26d136200b468a42a39e5a4e8c3e1427f86ca3012136c3990c6a00d44c7866f0a96264c2a98d9915aa265c32885ad0b7a2f3c3c58017008e09b456385351346261c2bb859f026626b45b28811076626845b3898884db03bc016801704da2fac7a0903905463ca2136cf45175e262c629826c847715444c7402d858a26a4016898704760c8c3f287d9135a26c43c086f506ea0d54476833f12761ebc3d683f30b5a09fc4c28b5b1fd6272c1b7c0f5218d09fe1a9827e864b0d4c72a4323864a08ea190c36b0d2e079416e8243259218b43059049261e011211dc98b005a261c16289a9006a00dc11d8321199508ee4c5802d130e0b144d48321005a261c4cd82f306460b144d4823b0ee624744768e590be21dba11dc02d130e0bcc16289a90cbe19c44c281e506b20df496490d51e22081411d4323858a00b44c3836f058a26a401b80351996266c191891d11da00b44c383d9130a19c472c85f1195d0f6617981e513de0e664c783778aa226021b7c98b13520c8619f8351069e26041be8984805b0b144d4802d13620c8433487d513490c8616289a9006a00dc190898b068a332c3b9899b122e24744768e590c7e17c42fd86ed13421dbc5d182fb1fea26241d38ad7159d0c8601687d9136100b616289a90642262c1b7833f0696260401689890fca26b400188e9064a0dd601a80370cd245fa1b7c32113160d54192c7ed13490c8616289a9006a00dc1a28355134a1f8419289a1173a23b448e832086ab0b144d48035006e19a437a8e4915a50c9601b8035058a26a41a28ccb133618244d68323122e000c35b898886470b144d483218ee619bc4c742c5858a0c4e4cd87e7134a1b643ee89ac85f31afc12f9290858b0be416292f30fd6261c4c2898b06820c4c9ff89a4862700d401980370dea19b431f8b0b18910b169798985006a00dc16289ad029a1f2c3ef935f134a26c44c589890dea19b463d895a858b0b1417cd1e513610b169798985006a00cc01b87810fce1fac4d2898b0dea19b431f88ef11da217449d8c490f5e0d341f9827f97d62602136c345130d01b603689a51336197c01a8033130a419c739834713161b644c08d5d135901b64cd865f006a00cc34d898520ce39cc1a3898b0fd2385a035c6cf095d01a64cc87931529013612f825701c2047c25b80668097022463c4049952205345494039a6d64102017c03913ca00bc4dc836704da00e44f2806900d6012c0368049009a00bc4dc87dd0fce27a44f08d09062509b601c877b13c908ee4a985428453144c00b42218b3a27620b0c7d525d632ec38e85ca824b1a4c29d4123873a04860918066810b3f7c06b8fe880730dd401c89c5010a00bc4dc80ef0aa627443288d990b5a16fc2de89ed002e1e2c97383f31dae48b2080c20512a6431a072c69716a9025e38c900c812b1e043f682dd122a2cec3d783f317be36d40c993b90f7e024e34b8c1a812303644f781e11fbd021619f802f137200e44e28351068a26d41be89bc807300bc4dc89c90aa23f72017c02f13ca00e41a989b5069e27141a489bd024a1fda01cc08500d201ac025806d0092013401c8d9d005e279433880950122024c110809713d21dcc48e892116f6202c11481f304761bb437f89dd01ca271496b843102420e941d683f3137a27041798c651a7e0cf4058861519110396042806900d6012c0368049009a)) (q (ReplayFast.packedGroup 6 0x4dc0a8918b16ce084c97a836913fa11b44968dd30a9a10d21f8c2fb05064cb41f8815116cd1a3e39e8a8b257a2a5494d84fd1f761fac4498775115a22bc221874b270634fc34782d5042609823a5c7eb0e961dfa457c5150fd6425c9dc8193190122b62058409086e4ee4455d0970a26145479e801689fb13f440f87e70eea285c39e8a8b113628bc0e68893257a2a544ae825114b20d041de8a6b11560fcc20d84192772005c289875b056e10b444c8d6308da27f2455c2fb0fce33dc1cd839d04ae097490488a904260cf40bc93b9170e005a454c68f270109461b18859080e094480c44fda57a13f244dc35d0e7a4af454a8a8b0db23ffc5484893a57a1cf49a7481f8eea285c39e8a8b0cce2c8454647db8df60f623bac7db0eea29ea3edc73d15161f6c3f387dd1f111f6e39e87770d3602323bac8a913fa458445489fd262213f654884fd0e7b1f6c39e87eb14b11cf639e91e5000d1cf63ba8a910d2a39d439e47758e7608cc39ed2f3142e207c54a87a91f321f6c4ae89fd069a1f9c54882c311262a3433686f50e7a4e9c3d787ad0eea2dec42b889b1206337c3a386e10dbe0c4c249477593fa4bcc50b87db0f52224c53580410fce2a4454686f5103e3e6439e87af07e6256c041834d0cda2a546178c49038207cc97a87750d922f84547473d8fb6207c9798a1713fa0d343f38a9111262a3437a866d05862a544ae8939127624fc42b88eb120a202c75587470dc2337c36f82ff064a212c455873d1c4a0fec1be850d14d522ae3ed87e71522186c0ea8c2f14d522a62a68a6a91271a2c30387db0fce4bcc40f8a950f5210a431681c10d6e4c4a40fc7dd0fb72ea45178893152a053467591e51ac61f6c39f800715d229643b88049142e22a440f80829153224c95e8a94912733ac8f28007175a2a445d486c9165e278c54748918d922a52447c77311131a0453548818a9629aa43fc399109e07ea43bc919090a4d02433c177033a34943f7485d89e20bfa429ca030d924f92424ca29100e28aa423c35d03ce3b8c18e484599ae3d1a419c82525e620c43058483195e0372418cff524163bba416d13f084d209641284831a2520966898b031f8120863049398903f0fe48bb8d6e85ef0bdc83f443d83ae10f240ec2f31b050dc61b890428493092427748198906444a40bc59f0f4919e640b867912bd205e50f8667154d193606c837103ca193240ac6ed2151204e03c886f058d20062a18fe712951ffe5068a2b0d0a28da3fecb6b0eb1189e06c835b0c4d1fee99a90888847108c87c47f9840249c23fac1e51c051fce3188ea10c651fc62a88ac714111fa606d86931fb2019a3f1c37d12d51f7e1f386308faf19c450947d198064de47ac80168f9b488451e47c38c2e1b0a3e0ca2f19ea2912379c73f0de51efe305860d261d1be6045835f1e8a2f5a379d38715611bbe83d917101011b36241917120a51ad612f92688d5f1b5c36a82fe8ceb10141cc4659896e1af232bcd0514fd01be1be82fe805f00bc0374655805e2b72329c02f0fa1191e0178eb2805b00b401786cc8c8300bc577461f805a00bc705405b805a00bc02d437b805e00b41bd4603805a00bc37c44f1805e00b42784601805a00bc44745f1805e00b440f45d1805e00b481643a9805e0ea2183c02d005e0c1a2e5c02f15ed166601789d28b0f00b401792f08aaf00bc016935a8aa700bc01690b688f700b4017847a81bf00b401780de8a6700b40178ea2827300b4017813883a300bc0e8452b805e3ada294c02f1b450b06016802f0581053e016802f029d149e01691d889ff00bc01688d482e300b4017817084f300bc016827889df00b40178d6084e700bc016827289cb00b46e544d7805a00bc70444c3805e00b45b144af805a369a250c02d1a79124e01684e488db00b40178876888f00bc0168d68886b00bc465400d805a0032212c02d0fe91056016802f1af9101601687f887bb00b43f943d9805a00bc56d4399805a00bc410437d805e00b440e4377805a00bc4004375805a00bc40b4079805a00bc03c4355805e1ffa192c02f103101660178058864700bc40a4313805e204a17fc02f18490bc60178d9285bf00b43f8423b941a28443d992d883b300b417841b38986366c50c41ad8eb632dc16f406d8a6a43dc24440699dd644d201bc0691d3900ce98780e7021500b64c78033047626c40d982ff135a00dc4c39273005a267c36c86c9133626843039350806f0bfc4d6878100da26a401b802d133e1a0439d81ad13360c8c3768313128216b42a18541092e194c32881d924150c4e03689a906920c4c4c241d9805a267c30381d9214218b44c4868d00110c8e0d6899b006e00b44cf873b03660c942da85c1002e0c8c23691c900123a544c44325805a267c2a084970ca20c8e0d6899b005a267c30380370e76005c2368009222a262211dc0370e7608ec4c5802d133e1f645ac85bf279a3f6c9d087c6835b01b44d482ff135a1a0411d898b005a267c0d6898506261dcc48b800311ae2622189c23b131601b44d4834b1aea2602019c033134906b60e68322806708ec4c581ad0fda06cc016899f0066064c2e085e90442150c2a08f9b0b4203b40bf849705b6115424480f11c9e30f429c4033806e00cc00b4037805a267c01ac5bd267500ce016899f131e06b411d898b1cd2) (q (ReplayFast.packedGroup 6 0x8b436682b90d9225a450e8341058619b437086df043e24dc49d893f16c2227c482880b23861d1c45a8e250b020ff41fd835506464c5c41d88410b5e13840c6893910f223ac75584af0aca3e9c08d421f933a2e549d387ad262e16b410f42b988da166c8f2800727fe002404183050a1a278c366873d077a1e046fc8a0512da287c55785b905721d3c3be88eb0e611df60c483fd18691d3e3c0892d1272374c34a873f8b021aba398c8790bf6287c4b68537016e29cc966830f1866310424685568d9b479400393ff045a0024041850d0e7a0ef43c085771f36374c04f880d04d224b4493893107f616b442b88eb1676202c34a86cd155e4b345a446cda00a0ef41a08bed05861b2421986df1b320bfc0c58a028b374ffc8f28007154e286c1bc808313c63e7a1bcc37925b514362c591d50d9a383c83d90be88db11b497980150a1a4ffc541450d802a4794182873b0d92440c4f18a8088db00543ca8ce31d2e00548f28a7d17a229ec286857f0b02001c53f8a57077a25643c08305142a46b42cd834110121b94534835505fe20bc34a893910f211b46554695933a2e541be450da3ca001c00a8a7f17a229ec52b83bd12b21e0418287951ba624b449388e111d62cec4ce8b950a1a186c67187e714d219940098a15235a0d045e284750aad143600a8a7d23ca001c53f93ff15061bd43648bf51502278c04140158a1a08cc34a801506e61cc4303860b0c1a0d744184731802a2e9428682330e621a5628686948e631434119801506ba39e4286933d25762f44024873116c23dc43a74731802a148c1ae850d06e630840e091e5000e215449b87310dea256c3a7469984ba48fa286ce2d0029094635f8f5f0eb508ee0c880eb021d07be00b85130b7a3db200ec01d01cd005629180150a1a46bc0f7823b009215ec28c86990fce004c2868251125a230443c8b41039a1cfc4fc8c9f15d24aea39fc8d90f2a148c8f287d30cfe15341bd8d6684a301242bd91e5000e31fc6e98e3901060e9412892ba83df14340f7423b84761a6628680150d2b1e549518e848a1b20946b1423b96422f4200ac73f0d321a5400a80490a462ba411985b90efa3e8c34a933d030e24c4405892f120a24b443c83bd0d321a5432f857b0f2a148c8f287d3000e210c17d8be5161a1b8411d8e2905860fec1fe86c90e8e10cc36f8a71140614340c59316847708ec4f84843a3ca001c04191e31ce227c23bec73f0d2a08cc0f7473f802a01242bd91e5000e2d7c58f877d25e60cfc39f8a0d145228dc1618f6b0c121adc04190fb22920fe4779473f963e47949798e75000e002404182fb17ca214c11dc54d1fc100562918bd10d1639d442192f3002a020c303832923ca001c58f862d22ba1cfc0048fd30382212411d48d98052009429848cb884622a624c92bf0a91076627781d88fbb4c7441847778e1e0b4a194cbd10c0e0ca234dc0a10276046a2acc91b073d145e08e883707b10ca600a8558829b05d40a68bdb06510d9e77284d90a2d0ca619492b714550ca69db92b7065227ca0a6c77702ea0d9c8f28083000e05349598c9886cf1a6c3bb8175029a22a404693b7235e020c8f28007074e0b9c18283f90fba1dec19f88cb06ce46b495a8a1491971f743bd833f276e0b9c46583671935232e3ee877b276e47940038ba3112e39c41b38b40915305d40a693e514e62f6c2a68a828eef4af40ba469b82ea23ec9db8a5513ee2f6c60941758eee05d41194369933a4d9c1ec417582ea3cfc3bb41758d3605d417d87771152358a0bac77706d21a6c4d980ef1b0a2b546cc833902ea3d4235ac2010d6922f645e818c915b2fec412c7e704651a6e34d8777a65e22b43f3801314461ddc55088cb15d22994716911d1476209455580dd08e643dc7178f0511ca2d3449586b714a1235625e8016919f139431048cb964222b245ec375108111f623e862080b3010c02c88bc915f2dcc00b48ad8eee023244dcd9915aa16b42458c610f592096412869b93ce1a6c11948259ac6209445482fb113522a68f287e721b5226e1b48d9915aa03bc9818d849067060c5d7482586d21ddc179809981b2440404c89428eef4ffc3bb8a8714ee08cc95547778eee1a2c1198b0310651dde58188250eee226c2eb85371c1e2cf244dc8250a862ffc90548258efa181c4124893a53a3bba40fc1af04251fae3058c8888cf182c233862a8eff21841ec477582a233c23b8cd591aa2294a0b5c0b702d51a3e1a4868e8e970c94437468f8cfa07345a344fd877a0c54656830d016e18843b184731ac90fc6024888115250be67338f98835b185c17c4049a3ca06b404180070eea285c39e8a8b0ee225741f88049152a2ba452c93cb09fa28bc0e682e70682174227ec3f11c5a2a421f8c3f10e7a2a2c36c8b3315290fc657483a507e206b400393cb14b2020c3ba8a170e7a2a2c3b88049276e0b0c4fe834d085a226443c892b256e28ba1f8c1ad07d22a5439e8a8b1c5a4a6a0d6c7750e7a2a2c95e8a95112613f434786d915221f9c1f8841b08324ee400b851325ba06b21f8c68f257a2a5439e8a8b11361dd436c8a910fce0bec27e8d3311260fc4454874b00ce095c6aa846f162e33c438a8e4a8e974af454a80070d1e29644498775142e1cf4545889b145e1b6454887e7103e13f41f888a90dc61b9453581cd12ba) (ReplayFast.packedGroup 6 0x210416e8095212d025e0248a930f020e14548804915260b742958097151a0c8439f48e580921e04549409586d6025246dc55113f9210e37183128f03285c3438a6a8a57197c1c28cef15210e161c28a45080e210a1c2c04915261cc445a8a9707e21e0454687b30ee6245459d873b0a5634dc3768f8b11b637b45f583850525236e307840f1e8a402c63588d5987e4afc9bb452b86ae0bcc0248a9307e225741f984011bda460c5ad8a17070a25fc53d8917122a2d8459d852b09be4c323c0c7310f2a22d47cc8a9700922a4c1f88b3f07e60bcc1ab8843148a0ffc1f8804915262b4c48a8b3b123a23b43c045c58fb22e0476085c50e56005a45ac73d0e611e061c0878107e201245498b3f0dea19a41f9840127160cd427f81f309d9210e5ad8d7919e22b7a420c517070b0d5c0248a93116a0e144fe43f180922a4c19f882507e229ec4218a591082285c1a989fd116b066c4d98b9a9083209417988b5152220941f88a7b1086210245ac82507e229ec4218a59067e0124549884913fa0d4c50b885385e64d042ce846d0fda27642f288530872272c43bcb6d043121ce18d853690a70b7475f84509093066c1108b9b1c9e2d4c4d9484380922a4c1a78351142e27f417980908a573bd41be852a812b1bb404a484194b21b64545887727b120be2f98bcd0be12096517804915260d2c4fe8349142e0d146ba8a58903348746cc47d385ba4f023c8c161152d145e1f88a7a875f012454983858aa229aa15ec39b07460f5c678429785f60ab41588b6707361dd419e428b8dda1cec17d85ad0a0e1eb49ed811d0e6e0ab45b3903702cb1dd41cd411d8a0e08243928f25067903ee21483810516245c0018a9501f60fcc9e58fcb152d03ee0248a930516245c5d18c2903820d1417383a7061e2484405891d11da221407d8381085e10b46b78a17052e0af43af87911dc2145c545860917c2373c32f868d151a29ac08e83af0709047609f81650142047441d883706ea180c59c4517827e0e9c173895d0a2e21cc1c281650142047441a85ca8a2f257442f85ca852f0e9c0248a93068a0a2c490880b085e0b9c48b8ba3061e04fc07d8d6f1c6e30a4442838721a2068c0b280a1213e2192145c0fb00922a4c1a2888e81f7012454987d3152e0e043b88429279608744ad83a7068a38745c8813901f610ba09cc3a705ce226444b8879110a0c3c1c390d1052e05b4050813b0a2d03ee0248a930fa62a5c1c0842927961dc410e8b9112b60e9c1a2816901f6225c21682910c3d03ee1d382e717462214187838721a203ec14b8138843b0e9c1738345127224dc49f8879100a22144058c29061e1dcc1c390d1085e38dc216821d027e0a2c0b280a1172d20363388a8c8fa718f454847cb951a19bc53547b380922224549477d94f6153c4fe474f90d60b1a17cc2f913311d062ff84048e7f198c545473da6ba4f62398c8fb15291b36180926a8cf3103c22a415580c605521cbc181273906ee3b787c90d7e0e5c35f86bd250e06ec03e848301661522336c819159d19862f98bbb053621fa293c57f0a4d166e1798af28adb2a1428c890c8a5f48648d045278f0a23249ab450d8e82180c0b3c42d02ce10ca17cc7951f3234e43ea871105f113862a78a7a8997132c2bd858512ba1aba265c9590e7e29ea1a0c3c122d10a7648b8295098628ba0b5c16b09c22aa20b5c215060a10a47da816b174636a20b5c2151f6a0a7454c81cd068215dc23184cb122e2aac46f816b14fe1f843d383a5195a14ba0b5c7a5074a32b418a816b0c41132e1a08463122e2e8c46f81cd0aee25941de86e5061a32b418a82e905d6188405b814708f611cc29e8a7e853b2a6410a8aa70cf20a742708aa9042a0d040e684cb0ee6245c5d1892110161b7448e8b7b0cc2143436c85268a1b10a428645279d5e2aaa270c429043d0a7655382c31532085433c81cd068215dc21484e1053a21ec5d1890516f6245c3a38ac91be21b6426886dd15522aac3ce87a51bba1f2c1d28aad22961bec1fe81431b390a762708aa71532085433c81cd068208542bb84290db2134436e8aab053a240c42b86610f4a0e94286c28d0a190a7616181cd068208542bb84290e8e134436e829d15521dcc48e8b7b0cc237c4621850d92ca452c18a8d9f027e07f44278322853b10a43ce87a51bba1f2c1d2829d155a452c18a86fb07fa3dea270caa715320d042148899100a2b24554821f843e0532237c7bf0c5911b61ab85150a263d146da422785ba491a0fac7ed1c6101b646a86c08027087c8f2800700261e541ea92f30012020c4f190d28027087c52e895108da4ffc3f3801314b6359c5088a552572010423791890fce1dec19f81cd0be6358c9ff91e5000e1e04182893500da012404187b305ce259c42a88e910ea089c6209227110621a40fa841517a911be3f3801314aa28446b380410ef60cfc9ff8a5b039a17cc39d91e5000e0c1416986e500da020c3d983ff08022154474822b1882149a15cc87904e501b617d8bbf045a1f9c6b186b700da16747cd8f0504ae14e472983a30742106c14193b908dd087e15c87e708da358c8f28007043e0c1406e90f71e0a35ec35b8541010616b43d992e08573087c046846c845b162c8ea896f0ada451a10fd2f308da4ffc1de91e5000e1e04182859b0012020c286873d13c6)))) (q (q (ReplayFast.packedGroup 6 0x7d608f88b51521048e04a811f03ea2a541038f971186048a14ec36105f62dfa091c049152602545178097023e2a441f886c9151e1b645458609040e0a7436f86e112ba27f416b8123074a3eec17c84e10a46121421a86310c56070432f887d1cf90be654583f100922a4c9e98b65090a3a4216bc9fd1516182404b809505ae4f4c7cd8257222e0e7c2808e9b0f050b5e0248a931f761674270412380922a4c04a8097023e2a441f886c9151e1b645458207053a27f4270811f152201245498095145e048c5d18917111d0a760248a9307e610fc59f87231519048e3048cf7053a0b5c2418d892226095c09142d78c6214ec0e080b71ca60c44172839c853b018c242853b1006394c057839c84db3d8400b420787e22a440248a9312ba291414e888e83eb1f943ce8049152607d40cd89fd0b3e13820fac7e5023e02540fa8ed1165d07d60248a9303ea167c1ef877c83eb1f942f441218566060c2838016823f29ac0248a93023e04840248a93151619ec04b86ed07e20be40fa8a970ee6250448e891511da2cec10387771519081e69b816f0cf617cc4898bcd09fd07d604b87170e222a340fa8a8e823f1fb404b86ed00922a4c04a8a2f023e197c343866f142e2a3416e871704da4de43ae8a97152a064c3a88a45000624dc69b855107e62e344fe411f80922a4c08f8121952a307c77d409385ba024a08fc121151e1fb404b86ed00922a4c04a8a2f07e20be40fa8a8d0e2e1a247348a970326047a0fac3f100922a4c3b985fb05f20fc404b86ed00922a4c04a8a2f122e247448a800311da2cec522908f0c72123c3c889410f3605bc14c84fe82431fb404b86ed00922a4c04a8a2f1dbe1c4438793b9152a2a5c7cc8a8d03260fc4337811f8ee6250448b85ad00063df45224097812a28bc0248a93012e04845488207152a0b5c20b81f5142e113c5478609023e2a34338840d122e000c5228cf717a61af448d804d073a444c56b8630889f0484548841703ea285c1038a9500922a4c08f8a8d0ce2103408f8a8d012e048454882d7082e07d450b8207152a0be43f68095145e10a40248a93122e247448a800311da2cec5228441152e1f1c6a6911b0bba46c2220c67120be17ec5e68e770ace05bc300411f812e048454882d7082e07d450b8207152a1fb404a8a2f00922a4c3448e690eaa1d5c28a82db14d6019c343823d148a047c2ac8dcc882f081c54a82d3012a28bc1038a95012e04845488a8b070a103448b8003148a24745bd82d707e21fb45e9841704ba095c2898515002e019c08f9018882f2f4c67b8a8b00921d543ad82b705ba285c35081cd0446183c0f986bd009a0e74889846b0cb90e160248a930cf629aa16bc207152a04845488095145e0b5c28a8fbb148a000c48b8385081b0fc4024877315250e160908a9114d6025c0248a930d0e285c14088da85af0e940908a91040e2a5417c83f10fda012454987550eb6197c2248b650aee17ba103c09702422a441c282d7070a04841038a90870b048454887ed07c2168c28a8b250eb50b5e28a87ed1ec6422c3a991c4840f1fb41c241218e620254517895d0f2a4f6439e8a971f320b5c48b829d16c22e8c52282070dc20482103c3f1078a37f436c8a7b151619b45f24121a7b21e541038097012a25747cb82d7122e245414e8b611676291469f86d91516182435e86bf04ba103420b8799074a01341ce911308ce12ec56b80170c62064c8e58237046a113a026c25d04ae013400b84b31f1e048220bc95d0dbe0bfc46883130f2a3e5c2bb841700ee16cc9b3441787b2137c7238016881b097412b8163002e12cc7c7812123e1081e47d8a9505ae081c2f086d915161b2454786090d7a13d426984c11c1e145a16bc3f10881081e47d8a9527b2081c546860f0e764aa435e4207840e2a5c0248a9311f62a5404a895d053a291448e89050a16025c36c86f50cd22a2c3a386c9056e2a3c30486bd0d7e134c12b8fbb1a0e019a103c049152623ec54a8097012a28bc3ec8d4d040e245c16b8e671489081e0248a9307e21cec569840d12fe2a341038a16812f0254412809687bf1f942d28cd10b460f7c9c64097812e105c54884398a263d1220bc09700922a4c2098a97082e2a547cc83f3012a257439d8b3f151a14ac48a829d1676291469b843f1f1613d462d40978826105c54b8097152210e4295ca91088301244478a9288732a5404a895d053a101c5224097812e425a20bc4171bc21f941f084390b4617ba20bc4171e8910fe2049390882f1f942889014881b01245498a9112fe2b4c3b98a17151a40ac9c4409780922a4c04a8a2f08820a9421b8097087e103420b8a45002e144c5488a6b0d021e7c54a8295116110fe47d8a9700922a4c04b873f152214ac15283f3152a3e6459f8a8d0c0e42a421f406f8dbe01ba39fc2a5012a28bc0248a9305ba144c3a98a17002e29ac7b1840b0d0e1cfa295c0970a1610dc152844100922a4c04a8a2f0a560b742898753142e005c0d98f6308161cfe54a823d148914ae54582b700922a4c54893890ee6247448287470db21bd47c58a95151a1e9c30786bf04f6334221fc04915262a4450b897f122a2cec69b89951f15025e04b82a524390e167b287a6812f10fc22085ec812b0e1454887ed012a3fc454b4095870a2a4439883f100922a4c23680970ee6) (ReplayFast.packedGroup 6 0x4c233814c8027053400987e727fe3a5c3bd833f045a0b4a009c01325e60232009c3630026023404a91e5000e45741198a0d07be087a119c0950106053400991e5000e02341bc82330b720534364822d14690d8e1b1808c802702340a683631452004c1efc68b0c0e4e7c8b9436385e64ea45e5422d845a02341198609240a025404191e5000e05340049149141a28ac5148fd3146e1ffc02082c307f210b444c889510ae2cec624895b03e61bb46538e00845b0254041814d0f0e47940038b21163e4ffc3f38e970026197c3bd822d1a26358c5d4800f21ee35ec4f98a33253228c48a48a0d129a28ac51485410dca0fe42d687b11e9e3a2c49f857f1016318c299435da22631a488a41df8d7a2b5c25b89a300cd025604a814c82eb185c36640dda5de466a04ac09506c6173c0ba409595d2004c06e93ff012a278c7b5409582ea4bcc17d835d179618941ef8f9b275a077c04a831c87bf0bec032884681bb05d4574801301ba28c4716808c86c7238c16940dd8c3605d435b836315d238b459087e71ac6037487b8f0486c702340bac42b081a05d400a83df05f6113c52b83630d6e2bcc20b444f885610340ba801505f610a4233844f1916338a227c429145a2bcc10f442b881a05d42158429089e119e00a87e716422ea40098a2c889f0054673442b881a05d400a8a8121ae005452b883d05a5105e731861510610f7e1ef840d8f2a05321f8c6b71cc6185478743df9d2e05d400a92f319b50f36012802706290ebe0418a4e8717001c55f43858d861afc2808c7886e30d1465c431b839a1a3c18681450b950c46179833913763bba17cc4cf0a510b5e10a867106fe48c4616426b87f212842158837062609ac1c541258b9a121409242bd8c1a181c3df80e706b6224a153cf1104610a8e1758404852f0a6430042958c2a1af2145c04d0d79096614a8c8682fb197c5e3412382a2006a08fd001002d047637a87630ece0ba417593a70b0e18e207dd0470a81025e05b8370812b3b8c2428631063614ea007c00f075e39ba024c7570bb61d62007c11f152a0fc40248a93012a29642df8a97012e16b44ae800f148a4f2c70e80fb075a3d3c49f8a2f09a2202c5f5842f04ea27f42a7818b0869003e08e921d012e0bec0078049152640dc19e8a1704222032007c11d0cbe003c0248a930a7e2b8c3e5411d823e2a541f88049152616fc54b8f97012a29642de921d012e16b43b98941023a245c1fe93cb16c2048c5178dd30aee05f4103825d04b22a3c169920b09ae383c265420785f631e40fac775074505f62df8a97023e2a541f88095012e48742d6811d27960bec2de800f067a07cc10882a9151a31e42a288111a664e945474123812e48742df8a97012a0124549811f152a0fc42d6811d27960bec2de8beb13fa048c19e8337055231e41e783191fbe1382091c5bf152e02540248a93023e3e5c54a83f10b5a250408e93cb0a7e048c64486152189048e54786ff151a3144169411f823e025452c8123145e03ec7858a4482472f9c08fc09514b216fc54b921d012e16b4548811f148a387407d8939145e201404a8a5900922a4c7f58beb142e48644bf411f952202540248a930b7e2a5c90e80970b5a0bec08f8207066a0cf419f82bd04ba2a3c7c59194823f0e0452c8049152607cc10882a9040a2a3467a87c10dea19a47d78d53128224743af8b84812f16b490e811f0b7e2a5c1038096823f16fc90e82af001e16b40248a93023e0e145458f830f95047e04b8a96823b01245498f971265025e04a8a5900922a4c1578419148a03ec70e8a2f1272314c40289fd06a21dca007c507054e025c0078a9726d61c7c3948a91151e224404a8a5923de3b4451780fb1489003e04b86ed0b5a025452c80491526003c50b834f023a047c54886830f5225047688770823f285c08e809514b20124549834f0f521bb42d688e512823c2c3b8411d812a29640248a93069e1bb42d68f9712821a0c3388a9105462a32007c09514b2012454986ed0b5a257408e8a4527164f2c49b893f16c2202c0078a9507e222745be827509a2220421a400f812a296408e8a4501f628bc3d48097023e003c5f390450e5d047e3768049152616b404a8a59023a4e2c49c88eb148a03ec5178a8b1bda0bcc1ac8a8d0cc648ca08ec04915261ea437685ad05f6048c54a8f9707e21eb44a08939100a047408f87cb04123c649bc411d82fa0474546417d87e201245498ad315221c5490e4123812e3b4208fc04915261cbc01e9388812f025452c804915261ee42eb80970ee23e6408f8345179228ba08fc7b9012e3e643f08a91152e4d143b887630a0e14ac48b891517462cec17d829705161cdc00b8a170c1e05f40c08d191716462c8e5833d074a28bc324830d0c5a073454540978f722a5c37685ad0f5a24e4402809700922a4c3f08a9507e21dcc90e871b0f95025e376804915261ee454b85ad012a296490e82b1040e250419f8351067603bc4fe409580922a4c04b86ed023e2a4409185ad03ea2a5c09080950fca2a547cb83f111122502153c2b325a9025604a811f00922a4c0fa8a97024616b404b86ed243a0a9c103845708aa0cfc4a08771079a3e6204ac11f00922a4c0fa8a97012e048c2d686ed012a28bc0cd85d913fa0d2c10389410ee21e8c7cc42078f662a42091c123152e)) (q (ReplayFast.packedGroup 6 0x20b2018c35b00611b163c5899c85c31f6417046bb8e524f9a23dc02908f5074601381d08d73487486346b5881e305a15ecebb05790c0618086b4853b3d1414e46a586da2122351c6112035194e013865283ff021c0ff46a186ae3d0a34ec35925291a2e13f93f886cb18348a0425f8c1e31aa097c60f025d04861b28120809b097c026466d8f9e32f2064c0c9071519563068f9c8c9f49b41984649a4de08b2322d279075d18ee90d83ae8c4b3bdc1ae4605a2aa0e2a2f0cfc906b9176e77383288b9f350c1c545cd958a09ea2e4c46520dd16e630283788b670cfc6a98a29069604844fb4575a6f21562090c0ef0241145e7d488330a2d04861048fcf06761db47fa8497203604842a4456d8aea003a2b5c0ef1b322b5490e820525ce145c15582b30eda3fd423586c4810328a4295803706a227cc9378d53067e28d42b5800f01de36642d685bf243a45547bb820525ce3cd49c5851707e6289c8a4893705ca2fd44428081258d15ae514835123e915663488bb50eda234a295ca3b06520d1453245058a0a3c8c39c82b30679145e077836506710b5e3b686130422184416b44f98cd218ea27ac78d0f610b5e905833c800f001c16b44e1800e387a26ec0070ad9134e00387f28997001c43344b7800e1952253c00721b911e600391b888cf001c2e44293800e0a4a227c00723b5112e00384788857001c7104421800e471a20bc00720e51036003910a87bf001c7fc43d1800e43821d0c0071d8d00ae003802a86ff001c1bf438f800e1fba1bcc00714410dce003897086c7001c531435d800e2ac2198c007156d0ca60038abc85fb001c53a428b800e2a1213dc007147108ce0038a068463001c351422d800e2aa210fc0070d3908660038a9e840f001c35241f5800e1a820ecc007158506f62af856302da3d6a0dcc0d3043243cc29c418384ea44420a8cfb521bd048e0038abd14a22a847618a228103156c1c4406d85f604146c3401980c2107417d801900da021c040833d1b5a0aa4108839b074630dc0a88132810301b4045841d00320764103406d85f6006420e8081024606f40364165800e420a091d2f702460592040c08126d60bec20e833d0412018457a82d302f72a841198aaa81030bec20e833d00c21dbc0dc82130c8a1844327808115ea3ec427c9077137e0bf2030c41d05f607d419e8183036e32741548061189e084a030c1f505f6107419e8183036e3274154826300ca018413d821f02f62bf210fc2fb083a0cf410f82311e96182c37780170e3a2bd427c875883070bec20e81f5067a08b40da82a9072a4bda0bdc20902f6060c6918016845b0bec20e83a303ea08b49b58542845b07d40a882fb083a0cf400c808b010e0844099917c843f084c38b918f0d122bd42818d491f6107d620e82fb0032087c0fa839a843f0bec00c841d20f6048c0ecc2ad0b7e2bd2091d2f704c60184678406da0d601b2070c0071b1901b61cd8123074500de01b8eff0032421a01bc0070ebe01b40078f99006e1e1455e81d90dda2c9c39487210e2210845558f950cd2087c55080e1003e0bec3f58a3b045a0cf419b81f304260d7c31d8a6511da4a32116c06d1f320ca40ec40e180da003c3c28f9903b200dc5938421043e2a8488980e123160e7419893af0f8a061464580b508963cca070c06d006e444c7cc81d9164e05e4070806d1f3207643938037001e1e145938421045a087c5508c771d3618c40d7833c845b185c30a80e106b9087e10f83630516001c036800f0f0a3e640ec872115562af43888f950cd2186c376848b04590d8e03682fb006d0cc6036803722263e640ec8b2720d6097c078432981ea2c9a145c06d1f32076401b8b2708420cfc0104233800e1bb455e8337067a0cfc930422d91ce32c210fc06d1f3207649d7854083b3076403685bf1f3107ae14586be83b301b47cc8af5006d075620e933303074dac3e4406d8032303c0368183217e097c30b86bf00da00646078183217e444c096812703aa185c921897300ce005c9828d40830701b40ea91a480db076400c8c0f222601b435d839d0742497412b8afb115e060c0bf8575248202d2036c019045a07ac607806d079e3b8c1e884b9035a087a116c1eb0032303c1e48fbb09722c4c10fd109218101b60f58019181e444c5b3821f045a02d4799838f083601b2116c019181e07ac905821f9626462c25e90ae83d70064607911303d612f435c83a319aa04842a141eb8aea0064607911302420e8c12e90b883b3006460784bf0ae6442430a911683ab0064607856b03b242fc30a86bd0032303c0ec90bf0c2a15ac09691a30032303c0ec90bf0c2a15ac093850503a907662b5801918ee303a0eac92309ba445c033417384ba1064690414d814e12ac25381d8812b001c3f78366800f2ba4003408d8c1e2bcc8b9849702e60cc42a24083946a24ac50e40158032003a009c003126d001e0a680150026001c0418a2d029a00543ca8e9706e6338a041c007029a00540098a571a4e087a003c14d002a004c04a808314ae28540468a2d23ca001c0f588971ce22a0c590821e811b004c0a68015142a02540418a57075a479400383f912b20c1453488ad13f60d34020808d15061b6416186e10d0a201c53e842d1132225c42b8b6118922df436486df03422a040ea83291096003c2c08324811b) (q (ReplayFast.packedGroup 6 0xd5c236916d246a0cbc40f424f8fda30420dac0c1068e1ca20c0c0bd0fda059445d83e08267144c3f687191eca1d543448164817b1fb405e816502661fb43d38cd10bb217547b282db0a0e05e67a28454826730541f040bd91f602f490e840f05aa20ac3f6829302f21754197813282f3383c8ba8534826717642078f9b25421a7c5818578817b1fb41ae8179045a18bc7a280bd0dda1bfc024838b05aa129205ec7ed0c5e3d141ae832902f208b42fd86d50dae00dc2d683730b82005c16a882b0eba1d5c119846d0baa177438f82fd04f604cc82c901708aa0e2c1d78379067e0e94001867311d224dc8478c33053e1edc2468401088e16d417880bd0a421ca20bcc7ed0c0e39a42b4819303022d6c6638179025618b20bcc2090ef104ce3f682fb080e04cc0bc873920320e6c09381b500ce0b6c12788ab002e141c280856e836b101c17d817907361ce43f68515036a005c2e385e482f3101c17d87ed1f7614540bc83a3025a16d4131856f065e12c400b40938fda024a099c1331f7614543f68263065e48742f2432f85aa0ac43ad42639f76098422289d8836f1a2473441799f7614543f68179036b0b54156875a82f30f24131921d036a17ac22282608267101c17d87ed20320e6c09982db05aa098c0db85b7067a11340bc8017243a2cc2099c4070fda11540cc81930036101c3f6845108aa064c0cc84fb0266425c28a8067049e0ad419785dd0a8504ce04582fb1e460ab419e839f026602c227dc7ed1156005c27d870c8e7304b42dd85708e6f163c5e447358a9a0bf2357c54d04651ab607087ed05a60d741b986ed09c21a2473487570eaa058c16d851509ae019c09b86ae871302842984247910e24e41c48387022e0454356824705fe1edc2d7837c8e672b548b18d988e5b4b24018472b981a121a390c2090e691c5e34b8c08896f0e941d392cb04f512b61bb84b7116612b235dc2fb0d6e41ec35d92590c22474c03e856c8d67181c35b44c7898e1acc1228fb707351c0e34f80d28e0331443ee46bba6c21c9a2dbc407073609848d98451036e16da336c66505f918462dd85c7002d170e1a3823284931e243db8f57126e147c442838904920e1a2acc6130c220332255c27b067e0e842ac837882f71e3c44f817b0956157a0bdc89f114225dc17684ee823f05ec01c811f23de41dc2df8e5a823f05ec08f80390cda41dc35d8d4b0b851aee9b5866d20ee3c84593466da6d61aec3368b050e651aee9b582f31cca1dbc30a920b0a85170e73286b882f7047c01c82f307862c0416985c302f61f547b445c38faa464a0bdd36b0846005c3e480f502f5138e7908016894b1f546a6449da06a1e8450f446b88461cac10688a887eb0d7419886c70431047e01c82f307ea047c5d9842287eb0fd43dd87bd11950fd601c82f3023f08345f887c91f0e047a0eac3ad1e9100e60b380390c220fd40ea8d4b025211ac25d8e57002d07560ea8a370e6e19b41fac1d5146e00e40b3872d0e421cac9b58a3507ea40c43e787c519aa3f5a1fac46508d631d47b74039807228dc0eac7d502ce1c5c9ea403987ea28c451580390e7641f439c816707ea28c40ea868d0f9e181c768879f199e2ff20eac3f514621cec0ea87cf0f3e2de45bb8b5709360a1426941d584f61ce45148a0d1aa625fc490880b02ce0fd451886070e76005451d8f6b0e4204a435f891b03aa130426a84d283ab1c842e18fed07e640a40ea91488073059c13d855113e616fc35d803887eb186c39d8f6f02ce3d4c39087cf1db1059e0b3937507e9059e1fa83c3146e059c7ba43f582ce28c47a68b011edd059e13d81670faa28ac68a91fe851b17ec1468702853f17ec3808b3884cf1a5c16c88b70eae099c0f18dbe84cf0ab41334167946e059c8188a350b7e396c5ac8b0306dd059e39e8a370b9a28cc1fa8a35002a1f3c7688a270f3e0e9413d8739145225345bc8b77145a15dc0b383511a2a27ca0b3c5190f262b4c14f8deb122e247449082ed05de227c48288ed10161294637816703f6213421284ab0922157c2b1816d10fd059e1618d1d099a059c271849d0fc50fd63e7879f15e22d5c14283f48e7b2c6c37686090d7a01f49f147399fc628dc47d873b14764d747b547378e7641f21b7d36b06dd1cc6182834b0c8a000c504472985ce4742266c4cd0e8d16ce1e182d2855f314c1578bea8b5728a42d98d53069629744fb8d8f0ad63664077881914be16b42df85b51e821e3c2fd8a6714aa0fcc37f866f12521eda2b9c58f0f390b2e9b69256823b19ac08e40cf819e0b2a0efc61503bd04f6333813c805f1e14017400185d200020dec769037907ae69f81ea857b182c15e45558aaa16aa00dc555003504ce2aa8132898b155426244c18aaa130209ac5550269003e2b9800e8adf15bc00745718ae2003a393d0bf001d164e2c9800e824f049c007412d825a003a25ac4b5001d16ee2dd800e8b6b16d400745918b22003a2c7c58f001d16362c6800e8b17162c00744bd897a003a2e3c5c7001d12c6258800e897f12fc00744b98972003a2ccc795006e308a09ec00b027900060008598837b1d8c0de43698f160da21b3ceed06cd016e3c4805a8d2b1e2c34a436b86d6214a181c06306051c763a183288e37441c194418f806e063a38ac037160d1c4634b8f4a8ddf1fc419446cd8566) (ReplayFast.packedGroup 6 0xce411c817f054a109a21bc2f3067e432c18f828526c510c60cd822086030c141c584f3062a312c9e181c106022892211c5f30dee2ce2160c18b05810fd65a5910487c30d5446643c9897a15ba1d1c58d02be393c16d80b908b10e7e75d8f1501a50cee14a8d3f0e4d0a5625f82948407184c10143378c0e3242199d36b275e324a196c6d906610ad674a80e8855b48749cf8d348543450c00b85bb0add08d625e932b0469099637e87da849f183c391824e84b31af47c084b900cd03a690e928e807703a401d8542849f12f435e423582be078e25e85c70add06d61e483cb1fd1061e25c856e803b271c00e4181860a0d242dc414d955e0964525408b80322942024c03706522aac55c852b1731007e02483f501c20ca400f828b0b3e05346d286511606383c35c91370116011a0a6cb790b3e1e9401a80930c0e45cc6288b031b821a7a049d0a9169600f2016c58f0add007e00f85230301007e02483f501c20ca4049802d036a053432181870e5e011c5e78231003e18c411b8235045e078c35b833b04ca03d415a8016830f125c7fa8186829b148c60384971fea05320a0d183028106d617e854d15aa08ca0c3c523029b32a41494141a61a0cda055d1d30d6d00b602480e10652024c1c586f30a460d7419886cb07ea0fcc2158f4516960ebc1b180ab05fa05341168e77127221e4475802d0cd630b456a84b703e608cc0a091bd04f505060f2835921a900b61c5822d1cee24fc40582fd06624c9c247837306f20b0c11883d10e5a08cc1a6843102820624016414d8c0e197495f8c3f1cae4dda055c48b01263d141b1842b075e0fcc1c5852306620bf4993822d0c0e42a424b83791fea0b0c342814d01ea03bc199832d2416005c1198db305560d3413d81bf074e0704055414d8a460fcc7a2842b075e024c198838b09160bf4993822d2152125c1b1814d030e192c0da8c530e5506d62918292830f181c2b48d990d5d053617e833106f21a14161848b264e08b424b8ff50c0e134c31581c10c960ce419f80ab074e09ec1ad8b09046502ae216889910ae21e462a8c7d0466314c13d409388463f2a024c35d012602ac12781b517060ca436b804902f2053414541799b3214dc3288e0f0a823e147de8046829b0d7404980ab049e06d45c183290dae01246cc817880932e0c1948037045a0d8c1ae83730b5a16fc90e85b5071613842b38939126e23ac5b0889f05e20a2c26e85190af6061c23c89770abe10640a693bd03520a84156908f0cbe0122178c5bd0a6e14d47078bcf160644da167c7270ae1055e6cc865102ae17a20dac1b502c9098e2e48c8e849f024c0da8165049e181c344865126f23a4c7ac80170a2639ac3ac424f836a37340b242498ca204ca123c01726f2395a0dacb83015702ac123859f0369091e0b280ab0116022458186b8836b0bf4045828b0a9a20641194181811605ee40c8292815715dc04981810bae1754055858b0b3e16747cd8165098a0ca42d6836306ba16fc90e85c107160b3c099875b0eba08b427082ad0562197c2fd8567127224dc4758b610c72374c245827b08e2151432a920a815706042ea85d70b5a15dc049836306ba0dcc14585b50b7e48742e0878f0a320e2c65b824f19a2168c13482cf0eb61d743769379055a0ac411685fb04920b9419e833501de02ac10c86d102f502ae34b81b506fe02ac123424f996e0e2c049835d02ca0ca4099822d09c2159c23c8937277a0ab4827417b9e160ebc1fc817b1ea909263c78871119215842af81130d563d5c1f983f9236e0eba123cd7f264506060c082418a8603bc14941b58caa0d941bf41338c0e04ca0c0c59f0b423e6c0b28d990a861504328920d017a04ce34487d0817b011c5e7869f0a72079c4014093817a024c14581810b3e3e6c0b282db026620ac0da81b78b4216743fd85430a8219444a581b71d0d06d6049828b03023e6c05e87ed0a262c1410b413381260a2c0c0859f02ca0bf42d0859d0ff609ec1ae83290daa3e6c16d82690b161e3c3f6837307e6104c2038f4507160ebc0998d2d0d5a000c1d982e7045a197c34b88e9048e17ec12483790c723aac82f88710b6214842c3418181260a2c3a2818103261fb4049828b017a05940db85410bca383c2898046830302f43f685e8812702f43f680930bd2066c0bcc7350465024e47d809282571fb43ae8d2d0bc605e2049c0930a4602f43f68165030204cc3448e691e8a064c8a2845306ae064c34487ed01ea2444663849b025618ca0c0c16501261fb47f183a303021d7490885e30cf1060629182dd073d057e2c6859100cd024e05e818118ce05940af80930a460e7a049cd9906be1a5c049804516de019a0c0c523017a1fb40c083e1036a181c3e88411032603d401e85eb16b6331c48885150256269a0dac3e1017a1fb47f1824f036a36641af82dd008a0904908424f881e10dc90841b587c21fb40da87550eae144c16a84431aae005a0dac52305e20c141bc8fe3071613841ae8789045a0f841d287ed279e093c16a82b11056306c131823321160ebc060834705fa0ca4173830f0ce6000c43a81b5126e220c253925a849f02f4127801687c306041d1c5230d2e0e7e4d98c5f052506d61bc82e71d1e21ec47988ed06ba08b42fd82fd036a146428e851b1fc60a7c82f838b09c212b2178c7ed04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c1ec837d06360c4c43f83bb1b3d01fe39287230282005c654837f01ea309a026c02307f2018c31d806300860b0401183f90dea01342a588e314dd013652188e314fd008e160804300c6008c026807f1272201414980ad0a9605b432f8bb1033a0ab474a92c482db1dcc1a781a8815b29a43408773069e08d203fc95b0f5e1e2c0568594809b182437686f50d7a1afc8728dcf04fa06c466887a5009a01fc082c54b14dd01fe6278337062e07a2026ca7f189e0cdc18b83912205008e0218023020a3ba40218023020a018c03f89151676256c3d787b50f1601342ca405980b21d1a082c063020a24e440282a0820b018c90987af0f6a1e2c026c5ad0b1e02ac2b883c9097212fc026812d0e4e3edc889839b2146005a011c2c100c6010c0b68ee90dea018c03f89151676008c36281050b6a049c0b48d9904860d4422c859b1401090e490880b1725049e3c6859480ff152c03f81a90525008e37e86fb0dea1bb42338063024e008c1a7854b048606a62b58a1280470e64427880f1592152c48e891514822dec3c6861f0a32340c0fe82930a9e15ac0118c491425049e031854b024e29ba0b6c6f514fa29fc1508917122a24844428b3b101606a4521816d06560d3c1a882ce82db38743c6816d21a2166c516432b8df6099436d8959075240a412982cf942a15ac4fd42a194fa01fc14982358ad628520d4c6ed0dea29fc093c60f024e1e2c3d885ad0481049e7c081270b76171c6498016824f163c016c02d097212fc7db8067059e049c92e40ad8c1208d42c780ad054212e47db41058d8a01ce2c781050155010e031862500c6010c03940ad8b1e1e92021c043035202b4195801e866b181c34690a9007a0acc390432b8656197c24e8bb10d02181c52a8a41196a24e443c862d038207946148a2a8657018c1958a55196a24e44028773066a0a4a195c0631db61bc42a582aba42624e4402877305260d3c15541a98086018c056801f03520a4c23387730656152c52a8335869e0d14509868b14550cae3b98a7d14ae01fc155c345142a1a2c51641a9a01e245459d8e0d0d8e4492056c0631d720cc2021c043003d02ae2da802c8087018c3128063008647a200dc7a519a2169400d40438556010c3598bb080870b043788789055602b403180ab0a9628ac52a83e70ee6465448b891d122a16b417d88f1120a23b459d8e0d274e1acc1f9816f14de0cac2fd8bcd211e1a5428c88a1098e06a443f88b900863472195c58f0f4a15bc2b88fb707260e54872812d096212d46278017059e18341b282df846218aa055c6f1145a0f9c3b99195123a16b447686b314fe02ac63742ab80c60b04676854b259d02b616080630e6e0b7c15591e90f1e0f4c37880ad14aa4b2c509834f12fe0b0c6229195123a24542d889051676133468e93a70fc502b62a583d300c6295c9658a15069e25fc48a8b3b1c1a0fcc5e48beb18ca334405691aa85bf0b0416f854b0ced0b7e0318cec8583018c75c42ab893a41145d842a385d20a8a154c5ad0157122c05541178f26045c8c04211892212a441141a58786007a006c1a505be003421282c311f2180c26686ea824b245c092420b85ce12bc27788631bee0c8a0eec3bb0b9506fe7d986e8824b2be43b9410589723ee2066c6150cb1032625c800f01270cec09693b880c7167c5bb87450b3e3694328853500c62b5482b80ef08ca005c7fa80cd041604141558093010a418c0ee81be8127018c2cf853515aa11947fa865120ae005c6d280cd041604146cc8517179e081c2ac90ba80c7369405b859f0a6a19440928e531f0a018c7078485087a3fd42f38be50b5a48742de80c90126011c89b801f08b206741088a3d0582299a108c4591dc2457a0cec65f18121272049c6070422024c1bf8339066a14fc1fa40c988324d1a031c1251b4a19447c28063033a167c29a80b7087a179c2d6921d01920d8c1c5833104f608cc1d7834305ce0e9c1fc830f10ea2e8c59d889717121ed2064c467024a03243c58459088a1dcc4a089150dda2cec19590e305522bcc3518ff488b316ac1a8926680c73694729859f0a6a194417d86b7087a11a478285e700c6487461e894b180210645b38b430c31032651e8a670c0a2a8c9e18a530192403a160d3c3058110de20d818487cf0d142d543e59d4e3c1436143039d5215ba064c0c925250b069498a52833b167c6d285b51ca615c2092c8171afe169c78188171afe169c0928305023e205c6bf8303033908fe55d83f91499067640b8d7f0b4e049423383e507a610dc11f83e70a6a194477084d9033a403c2f385ad0889094e216842f03120b02025c00f1b8615c200dc2532512012c00d444d8ec61da42b14445a17a329470e8de30f5910f626c84f6886f007c1f3c2f3108a3692092cd7f07a6121409287df0a750b8e43b8066854b0bcc0eb82a4848727e41a88a54826b018c179843d0a7611fc90592ed016a43f409a423f8b3e3c0c40b859f10e610dc0318065067e0f9c2978045102e2f9c17989571fd2011410f8243047e0814171443787ce0bcc19f8d7f103a0c7c18e80db00ce078429743038fc20c0a121c045043e090a1f3cb7906c610dc06c8233008a0d341bc92970b52493c3d28363086e0364119834d06f20cfc6bf83e7088a14d2152c201054a272a222c2f308fe21dc9768201054b) (ReplayFast.packedGroup 6 0x29dc5368955142600dc33e81cd044a245c46f8b6117461d843728dfd0dc633e417f847b119d04be3878691025e080c156425f8036152c7f242538b6a150a127c3e703ba060211ac01b244905ee1e5817a83bb1fb416e835f032a15d20d8c01b02c900de01b801b91f6006a0d0c67f05f906766dc8528825b04b451a41958326104422b417b887e115206ac36d032a0354088416d9dd620c20abcf4502810546157881f18a504b61a58a02824f071c576411d8c220292089c5770ae102961e48571025a005a041c07d0add01ce90085b880c7066c82c8818805300d440040279b2a1d04450401b80361f3c6fd4025805200940138f011299016674a824f0c22138a00dc06300361f8402c836307160a2c041817b17ce086413d8235045a17cc08983af024e0b9c1d3811d0a322dd43b58379169a01ca041c01f00b3018c8f4801b010605ec5f387e1014a153c0b6811300b2296c52e8a3f145216ac4fb85f30cc60b9c2b58a11039a047428c82cb0a5904762c785b502ae1e9a02cc01b010602942a5816d0a9e05ec5f3811d02a2067410a83e70ee601642b5866313fd047600d8083014a152c0b68113023a049c0bd8be70d4e1f8439d8917123a24544908ba3110a23b459d880b0d8a06c49fa8b9507b2218451583e703420fe407e41a197462cac46f81270a9e291c3cf86630be603341d281a1039a379c2ab419d833a09f207ec2e7074e03f461441b1a2b6292451982790f5e0a44929416d803608d404140a582f62f9c353806314ae28b41f38a7d02da29fc32b86630ee6245c48a89211746221459d880b014905b6031817b14fa2f9c5168a5702da4df47658a4282f71f840bd40a59e16049c52183f905ce0e9c6148e1d1abe09d48688387061e071c052855d027621920d0cba326122282041c1dd00c6485c00d87e1010615cc0d08f0b00c6094c0d885190a963ce431d895b126e29bc51586250bf6357a12dca490cde2902129c01b01060684785806314fe4c6c9098939100a2f9c51683e70ee619bc5344251869e2f720d0c6890fc20682041c01b00c6020c65082510226094c52b8a5f14b6297451f85190cc62f9c5148d5f11d230cc2a78d8f13ed094e08982510106018c0d882531e361464650854b0a9e096c13e891704be28d46af8a4a84fb1dcc1f38a2a84bf1bfc48e891511da2cec619895b09162b544fa425b954a28cc3248a491c4e1dca129ca7d14fe28b498d866307ce32949094251823a006a041c01b00c63c2c08e81b1242e3b84128851904a606cc86f8917122a221459d80831536291c518912512b60e9c1738d5f0d620e1a041cba30a323b3c04185f5250a07a2129c121052509467708959150229f45218a2d14d217d41fc83e70cf61dcc15589170e0a1c1c5d188851abe30a486881c70829090e82b8ca883d3152c515417b8f3a163c5f387e11e1618243cf879d03d2333c0bd8cd0846b1c3c30786bf03d31f843ce825b0f3d077603191e883632f9c00d41a18c0e4b8c647419d9efe28c20bdc28527661b0c8e084c082db183c38787e11d2a3e0466887a71f6e14549c1869104a104762c78b8282273c2c00d40ff85f63ea420c881881f716d4074c6b7241a150a071c36306860e84119856b06f10336507856b13e902c622c856b1aa5016602c8a00815b1e2c2d784e90abd025e0b7829680ff16d42a040598ad6286a026c37f0281010e2668058805b2b2448b8ba306fa0c6c43f81dd1b3d008e174887e8037018c021802306c60e2c198828b0036033411686f5005a4b141d7823112b624e443c804d04f60b9c1d38073914615ac119404d819a008c198838b045a1bd41b1802d075e256c49c88c10036018c02192c504621824145804d03ca14646e7847321ca1af436680730f4a15dc6688531012e0a4a039c60907c63e4c13f80ac805b010c4f1801b80c6008c198838b06c6010c10c801b07e60fe41d782fb1a2e33440168bc90f1601fc11686f511360a4a00dc0230432018c145844b08ce0cc41c582fd06c60dcc02180cd045a1bd400d827b0162163c2da8571022636f403983ae816317cc37a878b0a321ebc49c893f11c22304475887110162c6479d82eb0616073418385308037008c10c80cd045a17cc198838b0dea018c145846705fa0d8c1b980430036049c1d787af127224fc47088eb10162c6436d8f3b1216108c36e81c1034207cc246804d0a3221c41778c5321aa1014119833f06460eac129401b85ea0f4c39b8bc90036334412b93b5070a18540589060819b008c031804301c603341e8856b052503360218063052603a46bf80cd0b7a1c8c25985110a1103a6307879f0f4a175c07d876e819b033439280e8819b183c066917881c7010c0318293006a0ad203fc60f00c60bec055807f1d2a34fc0f5921d073a36647db83d701c6033407f40ab883210ac391849911aa097a011c063004647a2026c58f015612e4915402380c6485c031802307f2013490d40ad85e60d640f282a6809b010c4f1802307f20b040218063009a18ec23383fb07fa0fcc03180ad0526152c536816d123a0bec2b580ef17d62dec5098d53067a28ac16181cd1ba100b666885b5005902b603182a105f6245c48e89151a2e2e8c4768b3b19a22f2451683e7015a183c03f86bf04ba05ea056ca7d0dba29a44ac846714fe195c6208f3b023a)) (q (ReplayFast.packedGroup 6 0x40bc300805b09fd022e00d808b1565000610d800081172454942808a81530ec4354400180360004054901e80f700dc03d40a98152031a091c01b14ed03f600d803714ca294489080fc815300dc000873b04f2119c3b98c45122e24545b08b3b0272000c48386e10dbe02a40918961148e0bfc46b829714b5048e00086d9027102a6000873b040e02a40914139803629dc09c801b024247e20a0d21d0a8104ee00d90748273006c55080010e76081c3638ab30153183c01a93550c1e19449c980a88247006c8734057803641da029c01b006e29944ba8a5122420b9c1d3821d12b638745c8813924a6094c217829109e221ac163805300ae38dc711826a80030004063c01d014716d42c583028077006c38e4025828e10d2000c001004a006c550827f1539009600d8001004a2b0413f8aba804b00ec3b98467004a09fc000403b804a000413c8917122a20145b08003167600ec13f80370dca241c4b68a4d14c209cc36289ab0dc60fcc1fd8e9506260f6410482fb09be4c3419e403b804a09e40008917000600ec46b8a4c80771a44169870f1ee50096000801b004a19ec53b402580362ae43488a77004a16b401d91f8804b00dc3b9891516761a444a087b10dda0fcc32d8e930406194416b8ffa800309e400080251545028602981c9057e360418a843305d606347d080c6804b06cc00d8a9d15420b4c387860f1432258400e8773047a245c4028a4716c207ac35e802514b61664139857707e60bec7998ea70a79009600d8aa105a6183c54e870f143208f45238f811d2a2a747cd87ed006a4874136400184f2007401285cf00362b045128463122e2d8446f8ba3039a0004026c4fd14cd000601b801b1582289423189170d9e2ad43078abb0e1e1af42518b610dc61b944bc8907064a21bc48e8b7b039a148c2148ed514f200dc231891711be2d8437186e5120e0d5441d8323113e2e8c11e81cd08ea010415180010d1e0c3425787971c09009613c801d0a46050405081b3006e1b8c37286350ee6245c48a8921100a237c5b08ba3113e000c59d880b120e0094192831305fe21bc41f883501460ef413986c507e60fec1ec84df0b5e25042758123141e270c17d818d01ee0132091c037039a312c186869b0ed21592051c0370dca1b8c3b9891716c2241c19188a5064a21bc4288915167624745bd8ba311be07f450840a18036050413c801d0a4625d455c85db1446447453287730246245c48e89210702237c5d1889f16f6202c05080a300b5028601b8055099e134426486211e021d942fc85f71c0a158c41c80a10809028e00d8a651446176c13486d304ea072c0f88ab307e607cc0ba860f0e1e243c68583de80b7006c01b8773122a2cec36289211016245c44f8ba311be25d40cc805b07763ab4625830d0c42028c09d813f0ed20ba4226842f0ac2117c1fd85af0ce9016e00d80370d8a25d429482ff09ae4e6c02d4199803625d40a38198828306cc0a04149806e1b943b9891716c2241c371832510de0c8c4528851122a2cec48e8b7b1746237c0fe4141806e10a413c8635003a148c3b98917123a245446f8b6117462dec59d80250292241c16986e50dc6000c192832310a221bc45281fd0282287a0fec1cd051e0b2411181fd001600042fc8d4508f905063f6870f0c1e283c17d840703d63a5435e901923e222ac25984430281052600d8ec914ed051e0a38149062906661f0858882f706640bd4279803628c451d86d904f10a5e9d386c506f909e600d8a31147628dc13c867d141a09fe9be82d284f3006c51d8a3104fe1dcc48a8a3705a61b3c3878279052a32fa13cc037167628a451e86350d8a00d4328801705123a5413c83f9144d09fe51b81dd00c509f616a801680c726cc62f84da803b006c00e8063082d097e196821884a700dc8d3424f806e14640134063803600740318ce283f717fc68e81fa80ef4d7483b4043806e01dc76e804282cb00dc41740639dd2007411286d91d71007600d806304f6007419f8293025e038c0b2412f8fda066c80b8818803b006c01b8063043204bc116828b04f60ca41b982fd089e0a4c332801d06c605942b580ef04a60de42bd837a803b00dc145822d052617cc13d87ed04be093c1bc8227074a1fdc05b8d0102b60c3c00e887510d214642da924b0ad9097e17388c3075d093e01b85f3039a38bc4d788dd0a4a21a2061c037078a16140618e8c813700dc385809a80c7006c097806314fa2a1c32b824f14fe28b4149825f07ce35d40c0425f803600dc543866312b21dcc48b891d122a2d8400186cf11da2cec3728a4315022f3408985f1118603bc13e8a56822700dc48383c50b6a2d940498112849f16cc54441e9806e0f145b2814709e5018e03183c304bd018e0318ee8820b024c2b84063825e07a478d8225020a093c3b9829307ce06043f68062849f245c00182930a9618ec53c8f1b11be2cdc2f980ef01fe230c1298181049e295213ec6c504a508a63f682dd06be06547c893b9040a08a484b424f806e1dcc48b891d122a1b945b088ed16762f343628f090be104be097828b04f60864149801b006e0bf41948373024203bc1bc89b304a619fc62f857b06f60d8a112c01b230904be00d812f145a29f4543824f14d219ec3b989170d9e000c54088e3148504be00d829304be07a4127854b025e) (q (ReplayFast.packedGroup 6 0x431c528818f033e10547d6405b8006424a017c01b000a01dc011c63d0009003e00d8aab1e3a006c2d98aaa800b006c000801d000a0854011800f03b23de43b9891711be2cdc78e86d91576018c7a4801b1e3a07643b989170d9e000c87f89151676247447686d9155e00bc2c585b5023a15bc12e8409097e12e4029d113083d00be01b801b03b2000c87f8b610dca237c59b890702ca058c2d880dd18e21ae2007c01b00460014000801d00b600bc3318773122e237c5b08b37001e28f4533800319fe1664529857700a6024c39c85712772171c0b9801680a700dc3318773122e2d84371800314a60ef42f988df0dca2e8c483832309fa071c25788a106160c0432886b9277205ca007c0370cc61dcc48a8b3b122e1cec10a80530b16018c51480030d9e28fc52f8739012615c400785ad0b8e12fc3d8801722261a62031c0370cc61dcc48a8b3b123a23b404d86e30dca2484405806302d20ff402f874b0305018e01b86630be62f3404d816500f20f04437925116c9014e01b86630ee6245459d891d11da17cc5e6809b122e1b8c5b086e5010602745148a3f0d9e241c52f85f102c616c49dc92ef02e61ae2017c00100b6008c556802f122e014a017c001146629744b2801d0a462d8400186cf0dca374c5248aa50dc615dc01784350e72024c0648137277215c412c80670b8e1db45fc8d54805f00045198a5d0e76007478d803716c21b944b286e3120e0d5441d802f11fa0c8c1898ba3077a3ab43678003113e237c3b984fd122a248440281c71676202c2a984af04a60fec4508d9d05d60a8c2d780370ee6250448a80751676046c1b484a90ac9016e02d800514f215446ba8a0a80b7016c3318063000a008c000801d0ee6245c46f8b37009a00dc33185f30ee6245c5b086e5122a2cec48e88ed179a0b743f6808300da241c2f881630b624ee43d883f30152425c4558515245102a6140808fa3fa2902036c083144e01b426d4083806e198c3b98915167624744768083076e3f32041c0370dca198c2f98bcd0dc617c42238e8080b7018c00282dd0fda008c000801d1466016c48b8003010629242c5873901264ee42b8800f1eba171c25c8ecc8107008c0008a3300c6001400e8f1b006e000c524806d14022d8448386e51746259453780830dc6187417f8c7309c9020e0018a4912ca1b8c191803700da237c4b280831142049c257408392ca0a8c23a81c1045101b63f6806c80ff0bec35a814080db089c2188fba80c70b4c011405b8002014e78d8772809b162c2da808300fd00b616e835f1aea00947c8807d24e900962a0921d24aa4162011c01b006e000455585f30cc62b0451d8975000a085400e8773123a24544768b3b01362f34012804d14ca014c55c8d8b167e2ee44a0816f004600b2029c01b14ca1a9c3318773122a2cec48e88ed122e2e8c46f8a3b0e76016c031858b0b6a04140294063806e006c53285f30cc62f3404d8a3b12ea1b141cc84af11420bac330858714ed016e00d85f30cc625d417481c7118a0dc41868621028a0be2026c01b006e2aac3318773158224744768025009a2ae46c591f31215013600d8a77014600dc00d873b0d4e2aac2f986630ee6245459d891d11da2f3404d89171746237c02d862108ea133c03181630b62013406387b1046e08bc200826114a1018e00d897506ee0e6447c82a3037d016e0e0804d8ad608a2012c01b006e2b043b9891d11da430c8f9808e800b018c02d800500023ed400e8dd9122e237c5b08ba3004a28940e6804d0db22aec0fa8651018d009600280630002376448b8b610dca3ed446f8b37122a2cec48e88ed1746016c00e852300da3c7436c809b0dc6287c0e680a91e92374c04e802481530074000800500b6018c6ec891711be01b478e86d9143e07347178473122a2cec48e88ed0152162c29a40a9806e006c00e86d9143e237c0e68e2f08e6000c87f8b610dca3ed459b890702ca058c2d880dd03da1ae4166927680db00046ec891716c21b947da88df166e24844058915167624744768b7b00060074054813900da283c5088113077a094c0b2406d80361b8c04d873b16c21b940018ba311be073471784fd08e628fc08981650626058c43693b9059234fc11186b903e6106403685388273297450d816b1ba502a601b8dd9122e3ed446f8b37122a2cec48e88ed0fda02a42f98bcd027205260fa80c6827300dc5b086e502c6064c2e085f10bd2241c2c540c78fda4ee43aa87570a2609f2054c4290e763ed46ec891711be2cdc2918a1b0292028a031c00500023ed400e894d147a28cc3b9891d122a1b8c4768b3b0dca244c0318a290146027601b8773122a2cec34a82ff07823f3202dc2d3000b006c01b8001155617cc560911d144628ec4ba8fb5003a148c6ec8917123a245449088df17462dec4768b3b101638bc04d8bcd00b6027455c80051b163cdc59f8bb9128211740b78557005a180204ec03700361a9c5558a23223a38bc26785f3179a026c51d85230e7602a452880c714ca0274362858b01f316d4082409d86ee23e437483b9057e027474480a101f208aa063c01b1476288c555911d1c5e133c353873b0152294423988c30ca24ee469f86b90f062d9a054c01b12ea02a40ce405b803600dc55588df1c5e133c2f98ac1179a026c8618ab312821ebc36986c702de) (ReplayFast.packedGroup 6 0x97448e8915076e23b459d8fef0c81009e125800f0c361cec0478027129a28f40938a33144e28ac514866f07f21dcc65989151242017c2bf81ea804f009c55680fd14a629e4001866f1161009e047824b02f205a4082813700da067c09182e70cde1dcc48b8915110a2cec1038117172a3fbc70e855d0232009c1cc4179811e05e431d80030526245c49b8773237619bc0d48a551e72256a0d4c003122e1dcc3378671035105e6007809785e205e2047c00f0fda023c51592490a6a2f645e782f10a81023e007808f14f215442a58a0b012e2a22047c00f011e048c15982b98a960472159c123012e0a462a88124812f383c399408f8fda092c047863b00060a4c48b893703361dcc2f4865f0b5a031c0b28f390a964c6a047c7ed001e14dc29a8e0f17b202dc5e78485002e130416a8097011e0b9c00183b3126e13cc32f87570dda0acc0b289630b5a252c2a3424da7721b047df9136812f1fb4214819b010a025c67285ef116e09343a4865f0d8207343b9424b809a0924007424184a613fa112cb67002e16ec0c880eb086d05d63f6869705ba0654063414f8aee071a061c139000624dc44b83b305ce0dcc1b180c3029e0fe44ad8253085e05d438588bc8417017c65989151242160c0f5cb3b101609d473b864683c716d412041cf947e29241288a0e809b16d40268240839b245c48e8915000623b459d8a49141e0b5c52541c78b6a078c2b7807d097e152407a924d24150686112811c813719c43378a12812f1c5c672405b823a000c52140499cee159c04b8c2c801f001400783c30361003e024800f000a086402d80050415016e0d083788093001400782190cda08b2007c0050396016c00283730272086413d838b001e0d8c210873b00920ebc00e82fb01360de400f860f0e1e1af47c081eb1d4e3e6c29e80b70496312c1f982b881370014105805a80ff1d342f3405b800a0dcc09c821904f60e2c007836308421cec02483af07e2007a024c2e700060fe444b893709ea38940a385d104a613c414881cd039e1d3a01bc067239e005a016c07f080e00dc24a898c805707cc016400f800a007c002838b003a001413d821902720dcc36c83310fda003c024937d0c1e1c3c1bc802b075e3a540f58f81243a22ac80c8f9b089217a2015c1cd00062b640158855126e160427a814702ea014c2d88df107b1012600e80050272086436c8331001e1b8c37286a704f608b42f9809b00b609ec09c8373075e10341738ad9125a249c0e381731106147c024409b843208b409c86d906621b8c37283730b02014c04d805b075d026e2f9800311d224dc15a809b088e0f64185c5b109e9003e3f6858b0b6a003c2f485710c52150a105d37d003d00de17d8e350d6a4c32013c037004d012601b820a8037006c0244307806e241a181c01b0aa90c0600d873085f3006c29540818036020200cc01b00310bae00d8742812b006c04a42d7806e1102167c01b0ddd06b600d81ac859b006c26542cb806e340a067c037019d0b2601b8b3e858f00dc72842c18036316215ac03717990aae01b8808854f00dc9fa42a380364632150c01b1b150a6e00d8f26852f00dc9d3428f806e438a140c01b266d09fe00d83d484fb00dc6ca426d803611e2135c01b2761098601b84ec84bb00dc5b2425980364d32125c01b1e6508de00d91e6845f006c38d4229803641f2113c01b1e3d088e00d90fe843b00dc746420780361c52101c01b1ef107fe00d90d883fb006c671405f806e017a0f8c0371bf907b601b919a83b3006c86141cb8036105a0e4c01b1ab506fe01b8940836700dc125419f803644820cec01b2161066600d90da831f00dc7d6418d806e3c220c1c037094105fe01b897682eb00dc5c84173806e21c20b7c037114105ae01b84e682d3006c4ba4165806e1eb20a3c0370f5d051600d838e8283006c559413980360ca209bc01b14c9049e00d8a3a824b006c504411d80362a1a089c01b1571041600d8aaa81fb006c56040dd80360fba064c037071902a601b8386814b006c1f4407980360fb203bc01b154101d600d8a2280db006c52840538dca210a002c01b0002001454c8aa100da2a745698a31122e014c0018d3b148d014e00d8037000a2a845188001153201b454e8ad3122e000c5238b610dc22484405891516762e8c0ec8961003a148c55192ad0d921eb454d85ad00a6296c98393a70aee1b7c04e8075086a02942b884bf0682051c39390a50382185c0ff4053806e006c54c8a9d03b22a8c9568b3f15422b4c48a8b3b0f5a05bc2d686c915360fcc48b8003148e2d84370891d11da014c36f8907188a4c5414c859680a7162c03a80a5097e12e412e805280eb162c2b7406d8036001455082d3000a000454c8125000a000454c8af9003600145508a310006291c0368a5b16c21664268857717461a9c00e90ad0e762584089864704ee371c18a406d8036001455082d30002001454c8af900360014550800114621dcc48b8003148e016e32893b91a7e194435c80c702e607d2017c01b224239dc07e4023897a15b2007c09323e2164c06440058002001401c800f0cc6008c3b98917005e34ec02d402f803600dc00080050072003c3318023005e1dcc48b88df166e247447688850be600545328ab90b7e2d642a0848b23ce2ef414d8d770dee0fcc0bf8d3b1cb6)))) (q (q (ReplayFast.packedGroup 6 0x24744768b7b120a245c5d186690dea0b245ca81bf0b6218040fc829909f21d9c2fe8b2905fe222c021802513e1028603d80fb0009021e37086df03e20c4a03dc00500f6003c5198167147a1b2451a8609000e173470081bf0ee6253451384c305920ffc20084ff09be461c25f917280f7003c21480a1014a245c48e891516c22e8c001890516f623b459d86e1165629245078087060e1b7c189888d0852001c05780438cd21bd416481bf0b62100c03d81f700863a7c24f863e810f029400280070b6a021a052c97f15a6286a043c015122e000c52981cd0c121dbc0438ff48143028400780a5016329240018917118e1dca052c00715a61b7c48b8b6100060c1c05280af94a64d74364814c814b2b4c48b8ba316561b84189886d122a2cec48e88ed120a000c3348215000a186c21480070d921bd416480cf029a06fc1f98747019a2634249845b03f20092050c5b51b320284500855114dd02862da8015000a003c0038ad3122e000c52986c9059205341f98609131a021e25f856f0ada16445a8913f0d7901869ae8060801f001c0408007146e021c461800e810f001c6ba8080810b001c75c408192fa281203fc29b19fa18241994025864a0c8c42580248057278c00c402583a631cc202400f954e293450f86710479001e0038025001e00ac003800f004a00de6a9812108b1003e012800703ba16e4007801da402170c13d400f800e00940ee87ed067e003c0cd801d202e10c44d981110476035c9bc8036805712ac387801e804b001c015827b004a038c00f402584f6001c19f812f04660d1c1bc802502ea007a012c22d0432001c19f812f04f608cc1a3837905fa199409c801f000e0cfc097802d0c8a000c47480248057001c02d802b000e0cfc09784da8057001c19f805b0fda04bc03982dd032a00ac023869704de1ae2015c00700b60cfc097834b024a27fc01586cf025900ae003833f00b604bc039802d060223a41a58a0113fe198c012c7ed05ba06549dc8025091600ac5dd405b81620f9c040404784024fb2013cb611c72009a003c63d000d009e02d8a2c801f1fb40cd8361202e003c044841101d60654229810b05b6056c14e80dc801f1a249bc9384800f003c0038027008e01fc14940218836008203fc5c1010e1a24303819101da0ab4660862d136606bc0848f83138e057403f85e8808f003c3448d2b0c0e4de400b910f2686003c34482630eb1009e3448607273e009c2e0854301e23bc46e64027989e1a24695850f26f24e7c30380af01663f7c29b85430baa1ff2003c00f004e001c00f860923be487432891df2772005c69f86bd00fa12ec808402f91860a4a003c651005e092c0078007155a03f451e8a67077a29e4337825d0aee15ec04b8a88800f009c0038a33145619bc9248773123a23b4519800f01723ddc51a8aeb037d001e017824b001e0284003810514ba29bc50d83bd0d0e09742bb857b012e29fa003c0a1005e009c125800f0136011c86f812300ea247448a88ed16760ae417d8085017207640a0814707e6001a023c0470526026c3b9891716c202942cc80bd8aee025a05cd3b9017234fc7ef8fe903be0342023c0f7010a011c2bd9215077a09742a587d6817318249dc8f80810b021417d8ad51b3203bc04b8be50a0a48742ea85d71ecd0286017802701fe0a4c050800e814b3b4c4fb40a1812e16742d081a90e21011e52b8959142a0ef4338825104ba245c48a89210afe2e8c59d880b054e1b14050809c805f009c125802f0816011c14985c103261fb40768f6d0bd2061428a81530605011e2e081930fda08842f490b526fd00be013800f014a048c15c8123036a00bc7cd82db008e0a42052c027014a0a4c3f6819b03de0b548d88db7074a306c4ec865f0aee0972052c7ed001e06d40178f9b05b6011c05285d90bc6425c58281b6814b101c22a40478fda066c9e091b108aa005c90e843a805f06d43f68bd91c1e14dc00b843f008e0b54083817b1801009e328824b004e04e41b9827b071608b41d782e700060ecc44b8937005e02941b180c307f23874362895b0516037c2e89025085a09c405b81c1027e0adc27882ff1fbe0a1c2bf824515fd00be00780b905260aec34b802e81731fb4007824b0172007c7cd87ed0c124ee410b8513227a005a05cc5370a6a383c5ec8485008e1304126801e805f031c00f40278496003c01380b901fa00bc09340a99b7201d2017c105024619bc0368773122e24545d1888516763fbc5ca80a9026e00bc362877e81530414091866f0ee6245c054854b00b502a63f68105024619bc3b98915167601b42d08f9b01520e940958697136601d4817814709ea317c37685ad042e150428980bc82570b6c09540a9820a048c3378773122a2cec48b888505ce13cc05b853902f2188c34b8075205e051c05486ed1c8a076205cc0270aee02e44a68a3d1466289c515866f1966023c5148a350fda4ee42a58a2d1f36154410b89f30baa366205cc0270aee02e45568a5314f20ecc337825c8173009c2bb800f0172452412e865f04b62b640e0862d0353483483040b98aee02e417383b3043a097405b865f02f21fdc14941798fda3e6c29c82db0eba34b42ea904c81731fb42148577001e2924520863b0cde3e6c3b9825d05b60e940bc93b90172425c21c845482f3099c0e6408f8ee6) (q (ReplayFast.packedGroup 6 0x293452986df0dc21b24139911f15e610d417281e8803b00040038a61003a1a0452a401d80020f9c3b98917000628fc00488e3000e0004869400d8afe160417f84ef0185002600680070272002407085bf0a822d6407a8e5b164e1ae400b86171a1900360048027000e044c0828669003a059c7d78015005e047428c802d0b7e00341d283a700da107417d8af5073a4564593400d80120004003802702260414334801d02ce3ebc00a802f023a146401685bf123a23b41f38005001a01b420e82fb15ea01fc021400d8002001c004802702260414334801d02ce3ebc00a802f023a146401686a7123a241448b8885174605a41f380050c360b9c0c78c29022e09f42a7830f024a02ec2b580a9001900b648e88ed020a00240b38007053608dc11786370115009e0048167003a0ef4017800107ce0054016802714fe15ec463825c804f00b40048167003a0ef4017800107ce00543348faf0dbe097448b891d124215ec01388ed10162564370841d00320bec2df800f0f92010e5938e7f01ea07cc42d402f801200040b383e7000a00ac00e8007005e0414089806d0cd23ebc1d382e709e6247405b88ed0b7e150429c848b09063f1c11b402f801200040b383e7000a00ac01680b1005a00240b3800107ce001401580070d9216fc5ac8651029a483459381ba805b0024000816707ce00140158007149a000c48b801a803b0024003800102ce04dc1f38a6114ba2b4c48b8003147e018400c400980120e2c0038331045a1bd40e5800106c6007449b895b075e278c00f401d84f604e4003800300f60eba00dcbb10ee500260048aad000218140038abb14ce28f407e8faf122e4334001806114a5003e96f850d02860c4a004c0070002003c00481050542047400d800105f2001c08982c9033e0bec09b81271f5e247447685ad07e619a42a7812501de0cf45f485468013000402d800f0012001c000894d0b9a28cc5148a371c0228b43b986e105920fec48b891d122a2d8448288ed16761b7c0c68171064605ac15a8261109e07ea004c00f000200b405780a5122e247448a8921100a2d844828b3b10161b84004896514ba29fc50d8273077a094c36f808705861a0c0b8826502d61d1a004c91716c21b84490880b122a2cec48e88ed120a2e8c37a8669059200241de8599079a134400e8171031a05ac15a8d1d009900260038001122e2d843708915167624744768b7b120a00244a88a1114ae00bc0f8808700860282057c02d001e02bc56991ba815f00b40078917000602bc52480ff27e102be48b8b610dc224844058915167624744768ba3042a1bd433482c902ca16b46cc802f077a16641e684d1003a05c40c682b5009b194c656402f800241e2016c085001f001c000800f05f2041408982a1000a2b4c1648669003624740cf85ad11da278c2a0848b046d003e000805b000e003c1018a3714661b2451a800114520b241fc89e3144d00761de8253052e1bd4334809d003a10d41618340803b027421a81e90ece0ba427c82b510fd003e00083e7000a001c0a28651001e00745d881550ee63fa448b806516c213dc016400f8ca200041f38005000e05145d881550ee63fa448b891500ca2d8459d84f7001e00b60bb81590aee16b42cc8de9037d00760028d9915aa140c0779063179e0302007c0070002366456a85ad0a060a3c17d8516800300740078001005e01bc16280c6803b001c0008139015e0004007804d003a0de4016804d01720a4a026c007000235d402640c7803a0de2060c00705bd003e060800e8187217c0d940c1800e000409c80afa6ba0382007c001001e00bc00380ae801f00bc007800700020b141e8402f800204e4003825e801f030c017800101860a2c1c58007066208b437a827b02720f441d78003126e05940a38d7506be16b41f9823325da030400785770af6038425f856e8187000400381cb027201ec05cc001000e072c1c58331045a1bd413d813907a20ebc001893702ca051c6ba835f0b5a0fcc2a092ed092a120c400853881670f44057c13900f7278c070404d91860f42007c2e707660872000c0010b8a003a000c04d024e000419f807b03010006007804d000201bc175407388020c2a026c007001e013419f807b030201cc037820280f7003c1628d75041200d43288f45002e4bb44e582d1092e3e442a08fab0df2177c228404d801e000403784db00f6003c000806f009a0b140038035093a19443b98017122e0a245b080030dc20c1c0578551000e29e44aa8a41004a278c2d88de5037d02be4a28a0b13ea00944f185b1272e06fa03dc00f000201bc14980298b6a001c2c580290a6d01be16282ba809b003c00082c5000e4ac44618080804b3114037400f801e0bac4618007001e35d41708198801f003c0128a3303020d2c6ba8a00801f013400786c9146a009403d82bb00e501ee2b584da809b0094026802d03010136012804d030235d41a5801114150136026802506960d2400786f50d9219a4057800311d224dc0b28fef172a16b42d88541091601ea057c0cd149502862da8d9880f718fc31c81ab10fd0096007807b004a1b2451a806193c60012021c88d0085009603d8005000e00944f18226804b01ec461800500c20e0430d800f08522b4c48b8b610dc200b405083070dbe00944f180072199009656989151676) (ReplayFast.packedGroup 6 0x5a413a81e30a3201cc34a82cb02de0f6441488f505de1094374847700aa1344062401d800201dc08286630ee6245459d80fd003a0a84832814703e60fcc91a401d80020d5c0978234802700040028013003a2a645518a5b148e25848928a7d00563ed4345897a80570b241058772803b004c002801d155a2a245298a670cc632cc16986d90aee15ec0e38aba803b004c002801d12ca292452e915b14fe3c6c1d6877319662454490805f0b062cec40586e51c3a256c129885d0859007600980050be6198c3b98917123a245449088df11da2cec4058b3712260ad400e808305a600ac13f828f03aa0902015c083014200ac33181c70aee32cc90a402b8be6198c3b9891d11da245459d82b50dca248440586e30db2295c4fd83ad07f2018c1298532803b004c3318773123a23b448a8b3b1226245c46f86e5166e1b8c0028a43147e0274050909a802700040028f1b00262a645518a4712c229f43b9891d122a23b459d8fef00562a7495684c3059205941f98401003a48d2015c00106ae04bc4bd401d89fe07cc1304013800a004c53f8f1d00020d5c09793ee802700041ab800500262a2436c8abb025e465a003c00108da1fb41ab8195000e0b4a009c6630ee6245c46f8b37000a1b64009802b0106028400e864e805700042f983570446290c0978c2103822c6452040138cc61dcc48b88df166e00140098083003a00a60fe80258a9609aa00ec0010fda0d5c16983a3038d004e0008915167617cc48e88ed0cc60ad41ab8429044601243f6846d05ba292c0ca8007a7721d6a002c0070026001417540178fda00049398651002e3d1420785bd17b2431c67d859d03b6422200bc00108da0d5c93992351b6a019467d832f2439004e003800500e200240038fb50ee6245c46f8b371242202c48a8b3b0026005c00e83ad004a32ca00bcfb5122e237c59b8915167624744768a49148e28fc37189130dca0272009c0090ca2001c7da8773122e237c59b80130986005c54c8aa70d9e0524552401780023ed43b98915167601cc48b88df166e130c002891d16f6020c7f78b9514322a744ff837d0fda11b4435801707e63d1469b85bd0dda4a9c2f64017800210a491a81f31d62010453640138852245459d891d11da088c5248a0f05ae052452540098b16002429b40078026041407e800100ee198c3b9891d11da17cc48a8b3b056a01b47f78921101649cc013821522a60e940038137033e01e412982c9085a09a4409400780020bcc939802706d61ad400b90890226001c09d4027800207840eb8f9b05c500764a88a5d0106296a009c0130146005c78d8003042a1dcc48b891511be2d844428b37003a2ab455185f30dca299c1d68b7d0aee16042bf853508e618840e882ed0596068c2ad80c8802f00041ac865105e61ad49a0921d002e167409a85410a2212548f0839e803b248440589151676245c5b084c3003a0eb45be802587f210b421785810afe09d41898182803b000400e808314b60dac54e401d800229741b58aa68027000410a82231492253c5298a470e76018c1b58a3e801316d432881310ae1001e2c98611030d001600081512201000e18280018002000c1c5821b0011000e00187a9000e0004059800104f604e400490a9007a00b437683f3075e004c0a34003800e072c000c009000200dc0018007146e00143408a2a800b001c0018a37007228f40008a290ee6245459d8297122e2d84093894d003a28b40c680050d8a38e41df8024800b1dcc48a8b3b1242202c0018005141a00a40048059004d00a60018039147a001c51b80011452049c3e6916f22921eac814401d800e1dcc0018027001200e413c8a3d146e049c4a6801d13c6130c5134027800e000c114401d8012028401440058012000c01c82790ee6245459d8003007228f40048001215200b4376916e8007000c00083e7000a001c08981230d021dcc48a8b3b123a2414004801d043603f200ec009000e044c00081370f52051400e89e3005a050403a82a3188e0b0c3a385ad0a1636643288158803b000409b8009000e01b40ff881512b5000e013801d077a00041f380050012001c001802f00b60134015800107ce00741de8027000600bc02d86810d06002410d804280b7002412e857b04362a22017c02b0006009c00083e7000a002400387a9005e1a0c3408043009b1274016d0a913b6334c01e402b810a000e00083e7000a0024003802d009a000c48b8773093a1a0401e846b14f1000e00380030d92016c01589e32199016e0048a5314960834235904a809b00b4004800704362aea016c00107ce00140048027000e00b4017849d0d0242a44ed803d0dda0fcc6698d3700262902017c01d077a00041f3877304ba245c48a89210b022e8c59d880b0dc20f341298297004900b60048007005a12740908080805b001c4b680010f5205141f38009003a0ef43b9825d122e20142bb800304e629341f9853705f6090c1b38534804f0054004800107ce00143038027005a00bc34186810d6e010e534804d00862892026c0090242409a021c00722d500be0138084805b009c004800107ce00143038773122e000c35b80a11cc1009e00a800107ce00140048007004e127481d803d066a0c9c5794027801200041f380050d66148c00a801d077a001c3b9825d122e20145d18003079a))) (q (ReplayFast.packedGroup 6 0x1c024402d80b2295a003c02905260004002801d00520cfc00381e5253a4b2c34f80db008a034c3fc8078800f001400e8029000e09fc1a8828080531a2c000401d800200a46288001006e001419f8029003a36cc01688310c1600ba019c00103360954964860901aa1204019401d805201bc014802d000e0074000403f8db228141a98a1e805300a401bc001000a0cfc1798d47006e00b4002803f000e0144742835308c100fe000802d000a0cfc4d980d9021900d62a58e7a805b00040168035201900a60038028805b0004016803f03ca0bcc002833f0d161ad4788921d0a8500b6000803f2596393c1ed8007005900fe003804d050200fc2a781fc807f0004003804d05e64d042ce821f008a1a7443b402d80024a74349848500b5001e000802d05e6001c002833f007e14bc00acd85055e0c2466680ef16d2005201fc0011bda3fdc027830919a900b60038005067e0004179812f002e077403080890e3212642de8133187e00fc016406180020bcc0ab405180ea0d4c0924007800e001402880110a5d01661a78a1480230044000405180a20004345829280a3001c002833f004f000417980910ca249cc013831d00f20b647c882010201012600080050a5e00461578beb199a3662003c0070022048a01dca1906a627fa003c00100a21fb4002846d002e01240fa82c1000e1d5416a871300750146000832105ba001a01dc001261a1a82008c0010a96154408e86a5024900160288005002200ec02c80010246152c08e82cf1d4e04a40e440598c7a00ee01d80518072001201dc005002200ec089808d0275013e000835904123fdc09086a3008a0a94905403b800a0924008812305720004008806d007604dc07e8077024619ec3b98915167638742d680050a82125c17b81b8807700440d0801100021a9401d40419d721b243124011800a004401ccc510001004600882d2805b00041ab82f306722d6c2a484111be900362c0857f05fe00b4006401b80021c3c30780350ca2091c24b9131037100560008beb18a6083c5d7930f21f900460468004801f41140004005801e00141754009822a15f41d58e82800b0024002800f02460ae400085bf01b22d645638f030a823f7c232859d1d76039c2448091046222da007c0110526002400d8bb1000a00540088773122e2d84007857b248900ae000868b003b08c4396400f800200142df800900222ec43b9892110162474482800f0d162852007c01b003a1a0c36f801114ae29fc4ac8a43075a0b0c65986e1001e10cc2bb93eb1a39007600d80110012001400a8aa7150619c42bd801c80370014008801b00020d5c2e981a680230024002801100362ec43b9891716c200ac0008b5924e63fa403284f7007233142bb8397059900e66ed80008057000400d864d001200445d88773122e2d8478180610aee331200dc01b000900460088004803b29346598a608037000c08f40098c7a001600481a100120014000862705d5004e34b8072801300e400280090026006c5568a5314ce2aec86686690c1232cc2bb857b15120184000862703ca4a7404a86308037004c004801d12ca292455384c3003500760158013801200e40028013155a294c533801d151215ec659865f0ce201cc512401d80020eb44bc873b0c360394512867104a232cc48e89210afe16045bd88ed1016189c5058a79008201ec00e864706260a3414f83d8803b0afc13b822a802700040048039000a004c5248a5d003a29fc2bd8cb30cbe153c039872d140100760008a5d01ca016405e8cb28027002401c8005003a013c028807100261dcc128865f00e6467450a857b17e901ce00081e5253a11bc14940718002001401c8009003a013c0288a4300e2079494e869708de426a028ca3f12a2297c12c91b5011d013e000801d00120014072807f009e004c04d877280270fe448b89151242004c5b08b3b10162df45ca8e7700e63fbc13a84d1262d013e0048039129e292c0e78a0f123a19c447686d70daa417c04e401d80021cec0048039000a186c353860917c6013c0288071003a1dcc128865f142a18b42a7815113e100761fc83ad122e24840098b61101638e45be8959003901c60048039129e290c0e78a0f0af6146448b8915100a19c412e88bf16760efc1e08b950d8a0a9c04e83750a4e133c41d83890235014651f895114ae284412c85190ce209743b983b5076e245c48a88050c8e2cec2938b9500e63fbc08c8383049e0e62027c001000a1a9c39d80090c3605f43b9891516762e5403f86c5054e0ddc47c808100e2013c02886e681030004520862723f901fe0008039000a2954313936e805700e4002861b00fe02041648a4d12da29845d8802a8103447c364823f14c101fe031800480f70fdc63140098012078a038c3f90055018e304802e80c3000493982311041017e895800080b700049cc863103ca08c202cc09b14de1a1c50d403980720156149804d9aea0aea024c00106420bcc1ab812f01e60c42021c001057a00ba01cc0010072001201ec001007349cc01bcfe900ca1fea017ccaf000100b617783dc80570b243b98cb3122a24840098b3b101639dc00ec27509a2191a009c3f900bd00160098005023a03f4036801d026e067c0018077020a198c3b98915167639dc16485f3123a23b415a8fef1242202c48b88bf023a) (q (ReplayFast.packedGroup 6 0x41248005002e00040d8821b0012000c1494009800a008403680ab0029000e0008039000a000400d801e800300140d28005003e018c00280090702005c1b1822d04320e2c0008233001a00441bc80190516003c00385f30cce14642bd801d0dc60d3415586e50046004c18982ff06460f6441a83eb0d2a16c449c893702e6227c0bf81bd014e000c005806a8047003c00386e50be60ff40b883d9073224b44988313114e23ac0b983c1031602fc0a5854d014e04f4001401d972a1c2449c893711d6227c0568638803300240028043003d0046002800100120a4c00f805f0021004e00383c1004900467cd80650a6a019c26a8c77005d00060028009002e08b410c838b00520de43338005007608b4010807901de01b4018800113664874087854707e6334c0238197091606b4875835c801b0024002801880130014003800f002208cc10c838b045a005c1b1800906f21b941d7801307f20eb4006828b0dc600742bd8e3904da3d3c49887090b62202c299401d800a001c116801706c60ebc009800906f20044119834d04320e2c15583f9075a071c2bb826d003a3d3a006c005000e003c1b18233069a08641c582ab0d4e0ebc1fc83ad014600341368f4f058e1c242d8818b00a500360078007069a0aac37283f9075a17cc2bb85810afe14d417f832308e61a5449c8937127a24fc4708885101638bc03d81c50a6612bc108800c8023005c008401d858e1c240c484fe801300140118029003a08b410c801704660024009838b008a009c0e3857702be09b401682d90dda1c243858239052a13fc10292ed02c6109a013c005000e08b410c8017003a00a4119800906c60ebc009838b029e3d3a004c007001e0014145838b06c60ebc1d6857b1c7209b47a789310e121c2c2d8800900a5007600b801c804b062c163401d8046009a00bc01700a9006600e801e8027001400f400f800a0dca003c139000b001401c8048800b00ac002803317610016002800700e20062003c0570092001c01b80250026003c01e852e8027009401b8049000e00d40098071007d004e0248007002614ba01fc5e121a61b241a88a04806b0cfc003805b000a00ec01a804f007e01640b64025806e0124020833f0092001c002852f004a0184028806f17850106002833f007600d401f806f0d6d00de0248039006d00f60028035000e013402c807300b601a442c4037809200f401b90cd0ee600dc024803d122a2cec0f685ad009203a4002403780ea148c01b804900c647a42918049000a01043b9891716c222fc2bd851911b248540c6854f000e280402e8a02808300ec35b907b0c16483439380b5009601f402086ba8097020424d804a80eb01c43b9891d11da0124002803314fe2a2498d908d037e0aa431c4033806e00cc024405d922a2cec48e88ed054e1902019c007000a019404b8fe90b3a00cc02e8eed00fd01c6024803d93c6001201bc049000e00f4149401d803a00dc01d809302060072024c04900af001c175404980920b4a029c05307b101260158005008700ec7328bbf00ed00be03a806704ae0f92015c293000f010c02481a1000e00bc3598004800f001c015802f8092001c0174049800e001401d804900e214dc29c859d00ba275c1f28056800f001c0b080048003054400040818fea000203fc7e9000101f6380800080f30abc00040778372000203ac877000101ce0e1800080e30244000403180620002037c693000101b65f5800080cb49cc0004061a53a000202fd23d00010176877800080b736cc00040599af20002028c05d0001000e001881a809f209c000404d86ae0002024c0d90001011e18e800080830c64000403f863e000201dc2f5000100de1e78000806b0f1c000403383ce0002016c1e1000100960f2800080470d64000402186b60002003c043000d00760af80f8800f001c0d08001005203644d9800106b60432003c029003a00948f489b3000e0084000835b0476314c07782af00590086000802506b6001417a80311b0a03bc157815100420fcc90e831d0a8e0e9403e8b0f013e2c4c8dd86ff0c49001e0008007004a0d6c00282f50046314c07782af004200b61078df526ed0096000835b000a0bd406c9101103a250c4eb82851f3614f475387c305a5008e7da857b04b215fc4ac8a1514fa00b453f86e50556027200ec00505a6024c11285c70045001e0008005000e048c84282b8800f000400283c705ea007486780071366066c1b69085021e010400080ed078e0bd486789b306da4bec0199369046100760008005210a009400e811c805f3ae401a8cdc804b00040028007210a336c00ec025000f001c4d98001000a0f1c0cd87ed00be46c407681ee800f0004002836d078e1f4a002c001000a0cfc00e80070a5e0bcc017803703ca4a74965815b00f20a0c0238be50bc200ec01f86c924d900fe000929d2596056c775819d090e1fd201dc703000100de0018036805f001c00e8005026e0d440924007805e001c0658000805f00740028029005e00b42a59217069e284a017c00100520014179833f013100760008007005e104c0d3801d0fb23f8c2e282312592084c1589370803b0014017801d0076001c02885b3007d00de08f8006805f000400382f3000a0cfc20989cb136e0dbc5e0401d8002273c003401580020bcc00a4007803a) (ReplayFast.packedGroup 0 0x2001c00280e10002001403181ca8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464131 : (runProg 6 (evenMask 217) (s2464131,get4 s2464131 0) p2464131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h91 h100 h105 h107 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464131 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z926 91),Z4026,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1550,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z308 71),Z3585,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2664⟩,⟨⟨Z548,Z3826,Z548,Z548⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2818⟩,⟨⟨(R u71 Z730 71),Z3943,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2339,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z4045,Z972,Z972⟩,Z1576,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3625,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1822,(R Z2697 u100 100)⟩,⟨⟨Z610,Z3864,Z610,Z610⟩,(R Z1319 u122 122),(R u57 Z2083 57),Z2843⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R u112 Z2368 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3472,Z161,Z161⟩,⟨Z1002,(R Z4078 u100 100),Z1002,Z1002⟩,Z1622,(R Z2620 u59 59)⟩,⟨⟨Z437,Z3710,Z437,Z437⟩,⟨Z1178,Z4167,Z1178,Z1178⟩,(R Z1900 u69 69),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u54 Z2863 54)⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,Z1497,(R u112 (R u107 Z2415 107) 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4098,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2648⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,Z1212,(R u7 Z1962 7),(R u54 Z2768 54)⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,(R u91 Z1407 91),Z2299,(R u57 Z2924 57)⟩,⟨⟨Z882,Z4007,Z882,Z882⟩,Z1523,(R u112 Z2475 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z933 91),Z4030,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1562,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,(R Z1742 u100 100),Z2674⟩,⟨⟨(R Z575 u108 108),Z3832,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1274,Z2005,Z2823⟩,⟨⟨Z745,Z3951,Z745,Z745⟩,Z1451,(R Z2355 u48 48),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z4050,Z976,Z976⟩,Z1587,Z2583⟩,⟨⟨(R u1 Z386 1),Z3652,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1863,(R u54 Z2701 54)⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,(R u91 Z1351 91),Z2126,Z2847⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,Z2374,Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4084,Z1022,Z1022⟩,Z1627,Z2627⟩,⟨⟨Z448,Z3737,Z448,Z448⟩,Z1187,(R u54 (R u6 Z1915 6) 54),(R u54 Z2755 54)⟩,⟨⟨(R u6 Z653 6),Z3905,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2891⟩,⟨⟨Z856,(R Z3991 u100 100),Z856,Z856⟩,Z1509,(R u107 Z2420 107),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3539,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,(R Z4102 u100 100),Z1057,Z1057⟩,(R u65 Z1676 65),Z2652⟩,⟨⟨(R u107 Z504 107),Z3786,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1225 57),(R u7 Z1971 7),(R u54 Z2777 54)⟩,⟨⟨(R u7 Z695 7),Z3929,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1411 91),Z2306,(R u57 Z2928 57)⟩,⟨⟨Z892,Z4011,Z892,Z892⟩,Z1529,(R u112 (R Z2484 u108 108) 112),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z942 91),Z4035,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1566 91),(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3612,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4136,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,Z2680⟩,⟨⟨(R Z579 u108 108),Z3841,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1293 u58 58),(R u112 Z2039 112),Z2834⟩,⟨⟨(R u112 Z772 112),(R Z3956 u100 100),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1459,(R u112 Z2359 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3434,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4056,Z986,Z986⟩,(R Z1612 u64 64),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2713⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1362 91),(R Z2142 u58 58),Z2854⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2398,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3505,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1034,Z4088,Z1034,Z1034⟩,Z1635,Z2636⟩,⟨⟨Z454,Z3750,Z454,Z454⟩,Z1194,(R u54 (R u6 Z1925 6) 54),(R u54 Z2759 54)⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u44 Z2243 44),Z2895⟩,⟨⟨Z866,Z3997,Z866,Z866⟩,Z1513,(R u107 Z2425 107),Z3295⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3557,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),(R Z4108 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1687 u105 105),Z2656⟩,⟨⟨(R u107 Z513 107),Z3803,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1237 u27 27),(R u7 Z1978 7),Z2808⟩,⟨⟨(R u71 Z714 71),Z3933,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R (R Z2325 u105 105) u125 125),Z3052⟩,⟨⟨Z897,Z4015,Z897,Z897⟩,Z1533,Z2488,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z4041,Z953,Z953⟩,(R u91 Z1571 91),Z2537⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3616,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1789 107),Z2688⟩,⟨⟨Z599,Z3860,Z599,Z599⟩,Z1307,(R u57 Z2070 57),Z2838⟩,⟨⟨(R u112 Z781 112),Z3962,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1471,Z2363,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4060,Z998,Z998⟩,Z1616,(R Z2615 u59 59)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨Z1168,Z4163,Z1168,Z1168⟩,Z1886,Z2742⟩,⟨⟨(R u6 Z635 6),Z3883,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2858⟩,⟨⟨(R u65 Z834 65),Z3981,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1492,(R u112 Z2411 112),Z3245⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4093,Z1041,Z1041⟩,Z1639,(R Z2644 u123 123)⟩,⟨⟨Z463,Z3765,Z463,Z463⟩,Z1202,(R u70 Z1944 70),(R u54 Z2764 54)⟩,⟨⟨(R u70 Z674 70),Z3917,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1403 91),Z2280,(R Z2908 u118 118)⟩,⟨⟨Z875,Z4003,Z875,Z875⟩,Z1518,(R u112 Z2465 112),(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4112 u100 100),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1707,Z2660⟩,⟨⟨Z538,Z3817,Z538,Z538⟩,(R u121 Z1252 121),(R u71 Z1993 71),Z2813⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,Z2334,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z911,(R Z4020 u100 100),Z911,Z911⟩,Z1538,(R u57 Z2497 57),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z4027,Z928,Z928⟩,(R Z1555 u27 27),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2665⟩,⟨⟨Z554,Z3828,Z554,Z554⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2819⟩,⟨⟨(R u71 Z732 71),Z3944,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,Z2346,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z4046,Z973,Z973⟩,(R u91 Z1578 91),Z2570⟩,⟨⟨(R u1 Z376 1),Z3629,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R Z2698 u100 100)⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R Z1320 u122 122),Z2117,Z2844⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R u112 Z2369 112),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨Z163,Z3473,Z163,Z163⟩,⟨Z1003,Z4079,Z1003,Z1003⟩,Z1624,Z2623⟩,⟨⟨Z440,Z3730,Z440,Z440⟩,Z1181,(R Z1901 u69 69),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u54 Z2871 54)⟩,⟨⟨Z847,Z3988,Z847,Z847⟩,Z1499,(R u112 Z2416 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4099,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2649⟩,⟨⟨Z473,Z3780,Z473,Z473⟩,Z1213,(R u7 Z1965 7),(R u54 Z2770 54)⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,(R u91 Z1408 91),Z2301,(R u57 Z2925 57)⟩,⟨⟨Z884,Z4008,Z884,Z884⟩,Z1525,(R u112 Z2476 112),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z935 91),Z4031,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1563,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2675⟩,⟨⟨(R Z576 u108 108),Z3833,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1277,Z2011,Z2824⟩,⟨⟨Z751,Z3953,Z751,Z751⟩,Z1452,(R u112 Z2356 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,(R Z4051 u100 100),Z977,Z977⟩,Z1601,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u54 Z2703 54)⟩,⟨⟨Z619,Z3875,Z619,Z619⟩,(R u91 Z1353 91),(R u44 Z2130 44),Z2849⟩,⟨⟨(R u1 Z808 1),Z3974,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,Z2380,Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3495,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1629,Z2630⟩,⟨⟨Z450,Z3742,Z450,Z450⟩,Z1189,(R u6 Z1920 6),(R u54 Z2756 54)⟩,⟨⟨Z656,Z3906,Z656,Z656⟩,Z1391,(R u44 Z2237 44),Z2892⟩,⟨⟨Z858,(R Z3992 u100 100),Z858,Z858⟩,Z1510,(R u107 Z2421 107),Z3291⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),(R Z4104 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2653⟩,⟨⟨(R u91 Z506 91),Z3787,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1226 57),(R u7 Z1974 7),(R u54 Z2778 54)⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,Z2311,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z894,Z4012,Z894,Z894⟩,Z1530,(R u112 Z2485 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,(R Z4036 u100 100),Z947,Z947⟩,(R u91 Z1567 91),(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4137,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1768 u43 43),Z2682⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R Z1294 u58 58),(R u112 Z2045 112),Z2835⟩,⟨⟨(R u112 Z775 112),Z3957,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1460,Z2360,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3437,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4057,Z987,Z987⟩,(R Z1613 u64 64),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u65 Z408 65),Z3670,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4160,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2726⟩,⟨⟨(R Z628 u69 69),Z3880,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1365 91),Z2161,Z2855⟩,⟨⟨(R u65 Z826 65),Z3978,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,(R (R Z2404 u43 43) u48 48),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3508,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,Z1636,Z2639⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,Z1196,(R u70 Z1935 70),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R (R u44 Z2249 44) u48 48),Z2904⟩,⟨⟨Z868,Z3998,Z868,Z868⟩,Z1514,(R u107 Z2427 107),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3559,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4109 u100 100),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1693,Z2657⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3806,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u121 (R u91 Z1246 91) 121),Z1979,Z2810⟩,⟨⟨(R u71 Z717 71),Z3934,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R (R Z2327 u105 105) u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z898,Z4016,Z898,Z898⟩,Z1534,(R u57 Z2490 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4042,Z962,Z962⟩,(R u91 Z1572 91),Z2541⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3617,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u100 100),Z2691⟩,⟨⟨(R Z601 u5 5),Z3861,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u57 Z2072 57),Z2839⟩,⟨⟨(R u112 Z784 112),Z3965,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1476 u125 125),Z2365,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4061,Z999,Z999⟩,Z1619,(R Z2616 u59 59)⟩,⟨⟨Z431,Z3690,Z431,Z431⟩,⟨Z1170,Z4164,Z1170,Z1170⟩,Z1890,Z2745⟩,⟨⟨(R u6 Z638 6),Z3884,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2168 u105 105) u122 122),Z2859⟩,⟨⟨(R u65 Z835 65),Z3982,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1493,(R u112 Z2412 112),Z3246⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3514,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z4095,Z1043,Z1043⟩,Z1640,(R Z2645 u123 123)⟩,⟨⟨Z466,Z3771,Z466,Z466⟩,Z1204,(R u70 Z1946 70),(R u54 Z2765 54)⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1404 91),Z2283,(R Z2909 u118 118)⟩,⟨⟨Z876,Z4004,Z876,Z876⟩,Z1519,(R u112 Z2469 112),Z3301⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2661⟩,⟨⟨(R u44 Z540 44),Z3823,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1994 71),Z2814⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,Z2335,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z919 u27 27),Z4021,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1543,(R u57 Z2499 57),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3333,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z929 91),Z4028,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1560 u27 27),Z2511⟩,⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2666⟩,⟨⟨Z556,Z3829,Z556,Z556⟩,Z1269,(R u71 Z2003 71),Z2820⟩,⟨⟨Z735,Z3945,Z735,Z735⟩,Z1449,Z2348,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z4047,Z974,Z974⟩,(R u91 Z1579 91),Z2571⟩,⟨⟨(R u1 Z377 1),Z3635,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,(R Z2699 u100 100)⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,(R Z1321 u122 122),(R u44 Z2121 44),Z2845⟩,⟨⟨(R u1 Z802 1),Z3971,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R u112 Z2371 112),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3488,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1625,Z2624⟩,⟨⟨Z442,Z3733,Z442,Z442⟩,Z1184,(R Z1902 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u54 Z2875 54)⟩,⟨⟨Z849,Z3989,Z849,Z849⟩,Z1500,(R u112 Z2418 112),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),Z4100,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2650⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,Z1216,(R u7 Z1967 7),(R u54 Z2771 54)⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1409 91),Z2302,(R u57 Z2926 57)⟩,⟨⟨Z886,Z4009,Z886,Z886⟩,Z1526,(R u112 (R Z2482 u108 108) 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z4032,Z937,Z937⟩,Z1564,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3608,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2677⟩,⟨⟨(R Z577 u108 108),Z3835,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1291 u58 58),Z2017,Z2829⟩,⟨⟨(R Z761 u48 48),Z3954,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1453,(R u112 Z2357 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z4052,Z979,Z979⟩,(R Z1609 u64 64),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u54 Z2704 54)⟩,⟨⟨Z622,Z3876,Z622,Z622⟩,(R u91 Z1354 91),(R u44 Z2132 44),Z2850⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,Z2382,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3500,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1031,Z4086,Z1031,Z1031⟩,Z1630,Z2632⟩,⟨⟨Z451,Z3746,Z451,Z451⟩,Z1191,(R u54 (R u6 Z1921 6) 54),(R u54 Z2757 54)⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u44 Z2238 44),Z2893⟩,⟨⟨Z860,Z3993,Z860,Z860⟩,Z1511,Z2422,Z3292⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),(R Z4106 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),Z2654⟩,⟨⟨(R u107 Z507 107),Z3789,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2806⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,Z2317,(R u121 Z2943 121)⟩,⟨⟨Z895,Z4013,Z895,Z895⟩,Z1531,(R u112 (R Z2486 u108 108) 112),(R u112 Z3310 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4037,Z951,Z951⟩,Z1569,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3614,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1783 107),Z2684⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,(R Z1295 u58 58),(R u112 Z2051 112),Z2836⟩,⟨⟨Z777,Z3958,Z777,Z777⟩,Z1462,Z2361,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4058,Z990,Z990⟩,Z1614,Z2594⟩,⟨⟨(R Z417 u105 105),Z3680,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1158,Z4161,Z1158,Z1158⟩,Z1883,Z2738⟩,⟨⟨(R Z630 u69 69),Z3881,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1370 91) u123 123),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2856⟩,⟨⟨(R u65 Z830 65),Z3979,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u112 (R u107 Z2409 107) 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3509,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,(R Z4090 u100 100),Z1037,Z1037⟩,Z1637,(R Z2641 u123 123)⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,Z1198,(R u70 Z1938 70),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z670 70),(R Z3915 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1400 u27 27),Z2276,(R Z2906 u118 118)⟩,⟨⟨Z870,Z4001,Z870,Z870⟩,Z1516,(R u112 Z2463 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3563,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),(R Z4110 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2658⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3810,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u121 Z1249 121),(R u71 Z1988 71),Z2811⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R (R Z2328 u105 105) u125 125),Z3096⟩,⟨⟨Z902,Z4018,Z902,Z902⟩,Z1536,(R u57 Z2493 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z4043,Z964,Z964⟩,(R u91 Z1573 91),(R u54 Z2548 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3619,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1804 44),(R Z2694 u100 100)⟩,⟨⟨(R Z602 u5 5),Z3862,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),(R u57 Z2074 57),Z2840⟩,⟨⟨Z786,Z3966,Z786,Z786⟩,(R Z1477 u125 125),(R u112 Z2366 112),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3458,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4062,Z1000,Z1000⟩,Z1620,(R Z2618 u59 59)⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,⟨Z1172,Z4165,Z1172,Z1172⟩,Z1892,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3885,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2169 u108 108) u122 122),(R u54 Z2860 54)⟩,⟨⟨(R u65 Z837 65),Z3983,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1494,(R u112 (R u107 Z2413 107) 112),Z3247⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3515,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z4096,Z1045,Z1045⟩,(R u1 Z1644 1),(R Z2646 u123 123)⟩,⟨⟨Z468,Z3775,Z468,Z468⟩,Z1207,(R u70 Z1949 70),(R u54 Z2766 54)⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1405 91),Z2289,(R Z2911 u118 118)⟩,⟨⟨Z878,Z4005,Z878,Z878⟩,Z1520,(R u112 Z2470 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3570,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2662⟩,⟨⟨(R u44 Z542 44),Z3824,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1997 71),Z2815⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,Z2336,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z924 u27 27),Z4023,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1544,(R u57 Z2502 57),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z4029,Z931,Z931⟩,(R u91 Z1561 91),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1105 u118 118),Z4121,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1741 u100 100),Z2667⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,Z1271,(R u71 Z2004 71),Z2821⟩,⟨⟨Z739,Z3947,Z739,Z739⟩,Z1450,(R Z2351 u48 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z4049,Z975,Z975⟩,Z1584,Z2577⟩,⟨⟨(R u1 Z385 1),Z3645,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2700⟩,⟨⟨Z616,Z3873,Z616,Z616⟩,(R u91 Z1349 91),Z2124,Z2846⟩,⟨⟨(R u1 Z804 1),Z3972,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,Z2372,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3489,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1019,Z4083,Z1019,Z1019⟩,Z1626,Z2626⟩,⟨⟨Z443,Z3735,Z443,Z443⟩,Z1186,Z1905,(R u54 Z2754 54)⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z854,Z3990,Z854,Z854⟩,Z1508,(R u107 Z2419 107),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4101,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2651⟩,⟨⟨(R u91 Z503 91),Z3784,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1223 57),(R u7 Z1968 7),(R u54 Z2776 54)⟩,⟨⟨(R u7 Z694 7),Z3928,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1410 91),Z2304,(R u57 Z2927 57)⟩,⟨⟨Z889,Z4010,Z889,Z889⟩,Z1528,(R u112 (R Z2483 u108 108) 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z939 91),Z4034,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1565 91),(R u121 Z2525 121)⟩,⟨⟨Z315,Z3610,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2678⟩,⟨⟨(R Z578 u108 108),Z3837,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1292 u58 58),(R Z2033 u48 48),Z2833⟩,⟨⟨Z771,(R Z3955 u100 100),Z771,Z771⟩,Z1456,(R u112 Z2358 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z4054,Z981,Z981⟩,(R Z1610 u64 64),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3661,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4158,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u54 Z2707 54)⟩,⟨⟨Z625,Z3877,Z625,Z625⟩,(R u91 Z1356 91),Z2135,Z2853⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2396,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3501,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1032,Z4087,Z1032,Z1032⟩,Z1634,Z2633⟩,⟨⟨Z453,Z3749,Z453,Z453⟩,Z1193,(R u54 (R u6 Z1924 6) 54),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u44 Z2239 44),Z2894⟩,⟨⟨Z863,Z3994,Z863,Z863⟩,Z1512,Z2424,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3550,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4107 u100 100),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1685 65),Z2655⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3792,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2807⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,(R (R Z2323 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z896,Z4014,Z896,Z896⟩,Z1532,(R u112 (R Z2487 u108 108) 112),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1570,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3615,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1786 107),Z2686⟩,⟨⟨Z596,Z3859,Z596,Z596⟩,Z1300,(R Z2060 u100 100),Z2837⟩,⟨⟨(R u112 Z778 112),Z3961,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1465,Z2362,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4059,Z992,Z992⟩,Z1615,Z2610⟩,⟨⟨Z421,Z3684,Z421,Z421⟩,⟨Z1163,Z4162,Z1163,Z1163⟩,Z1884,Z2739⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,(R (R u91 Z1371 91) u123 123),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2857⟩,⟨⟨(R u65 Z832 65),Z3980,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R u112 Z2410 112),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3510,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4091,Z1039,Z1039⟩,Z1638,(R Z2642 u123 123)⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,Z1200,(R u70 Z1940 70),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z673 70),(R Z3916 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1402 91),Z2277,(R Z2907 u118 118)⟩,⟨⟨Z873,Z4002,Z873,Z873⟩,Z1517,(R u112 Z2464 112),Z3299⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3564,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4111 u100 100),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1701,Z2659⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,(R u121 Z1251 121),(R u71 Z1991 71),Z2812⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,Z2329,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z905,Z4019,Z905,Z905⟩,Z1537,(R u57 Z2496 57),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z4044,Z966,Z966⟩,Z1575,(R u54 Z2560 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3620,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4150,Z1132,Z1132⟩,Z1806,(R Z2696 u100 100)⟩,⟨⟨Z609,Z3863,Z609,Z609⟩,(R Z1318 u122 122),(R u57 Z2081 57),Z2841⟩,⟨⟨Z792,Z3967,Z792,Z792⟩,(R Z1478 u125 125),(R u112 Z2367 112),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4077,Z1001,Z1001⟩,Z1621,(R Z2619 u59 59)⟩,⟨⟨Z434,Z3708,Z434,Z434⟩,⟨Z1174,Z4166,Z1174,Z1174⟩,Z1895,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u107 Z2214 107),(R u54 Z2862 54)⟩,⟨⟨Z840,Z3984,Z840,Z840⟩,Z1496,(R u112 (R u107 Z2414 107) 112),Z3257⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3517,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z4097,Z1048,Z1048⟩,(R u1 Z1647 1),Z2647⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,Z1210,Z1958,(R u54 Z2767 54)⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1406 91),Z2297,(R u57 Z2923 57)⟩,⟨⟨Z880,Z4006,Z880,Z880⟩,Z1522,(R u112 Z2471 112),Z3303⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3582,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2663⟩,⟨⟨(R u44 Z543 44),Z3825,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1999 71),Z2817⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,Z2337,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z925,Z4025,Z925,Z925⟩,Z1549,(R u57 Z2503 57),Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464131 ok2464131)
