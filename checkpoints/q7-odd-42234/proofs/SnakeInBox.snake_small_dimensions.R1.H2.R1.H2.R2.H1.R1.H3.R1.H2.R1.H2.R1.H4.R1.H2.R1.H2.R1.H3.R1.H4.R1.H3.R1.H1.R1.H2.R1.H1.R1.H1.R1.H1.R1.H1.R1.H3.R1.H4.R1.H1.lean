import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 111225898279995991998988336) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3342703) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 5973385241)) (node (node (lf 1695889) (lf 69826975096895) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 10200743943) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806492700915523780640) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3244315) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 128108608643239)) (node (node (lf 4093878293) (lf 3424579) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 131956025983066) (lf 846777897163456660) (lf 846777897163456660)) (lf 7583965261) (lf 139104396091627))) (node (node (node (lf 172037) (lf 958547) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 3187075) (lf 774711505958748292) (lf 774711505958748292)) (lf 103916399665309) (lf 122610379350227)) (node (node (lf 1712273) (lf 1056881) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 15435874311) (lf 102815948431523) (lf 102815948431523)) (lf 14161633475) (lf 8657821777)) (node (node (lf 7896026205551422750854) (lf 3375401) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080961229026328720) (lf 139649252048936) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1679437) (lf 7047274537)) (node (node (lf 2214846491) (lf 3440973) (lf 2214846491) (lf 2214846491)) (node (lf 100617327796375) (lf 2064632) (lf 100617327796375) (lf 100617327796375)) (lf 14698602707) (lf 62129856929839))) (node (node (node (lf 2751668233) (lf 15168323762) (lf 2751668233) (lf 2751668233)) (node (lf 88859811120685952352403462) (lf 10200743941) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523341879) (lf 6241869909)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 12080021521) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3260721) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (lf 14832738501) (lf 1925227)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (lf 31339638497305) (lf 102762974726248130400518164) (lf 140203907735787))) (node (node (node (lf 1286277) (lf 8523833451) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 15435874309) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 8523604059)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 16107044881) (lf 3288719403) (lf 3288719403)) (lf 1035945575865442438) (lf 13134604257418583752740)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568025198314593337380) (lf 14630469716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14027448519) (lf 131407411765419)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (lf 1531963) (lf 122609976631447) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204357) (lf 132507192107217) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3457393) (lf 29140078338083) (lf 29140078338083)) (lf 846779546229620890) (lf 16644776150)) (node (node (lf 1433759) (lf 115457138711704186634616894) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 12080021511) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 3522845) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 131407143526599)) (node (node (lf 10805813403) (lf 3375433) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (lf 131955422757008) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 974931) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 121510733439131)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 16107044871) (lf 129204361715875) (lf 129204361715875)) (lf 5704818755) (lf 12987084340327049003088)) (node (node (lf 48930482233365) (lf 3506473) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187619) (lf 117659824472116) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 925801)) (node (node (lf 4228112407) (lf 3375445) (lf 4228112407) (lf 4228112407)) (lf 828762948696850582) (lf 14698569875) (lf 69826572574799))) (node (node (node (lf 756683911430455428) (lf 8523800679) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 12080021509) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 51133398294557)) (node (node (lf 14161240211) (lf 3195149) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 12482723857) (lf 11879686315) (lf 11879686315)) (lf 6912860231) (lf 15772475619)) (node (node (lf 7969822190145161560200) (lf 3375413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 16912924726) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 109412288176133265261609034)) (node (node (lf 2214846489) (lf 3318163) (lf 2214846489) (lf 2214846489)) (lf 136901614297269) (lf 103367511432038939215151174) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 8255266875) (lf 1679517) (lf 1679517)) (node (lf 57727649128457) (lf 16107044869) (lf 57727649128457) (lf 57727649128457)) (lf 1144019321196232862) (lf 6376054815)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 2064401) (lf 3154468903) (lf 3154468903)) (lf 5973270537) (lf 13134604257418583506980)) (node (node (lf 120409073901723) (lf 3506491) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593222676) (lf 2031700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 3422904355) (lf 3424615) (lf 3422904355) (lf 3422904355)) (lf 94905178124558541550665754) (lf 999917878962176150) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335431) (lf 1085498367919587504) (lf 1335431) (lf 1335431)) (node (lf 3020234789) (lf 3359091) (lf 3020234789) (lf 3020234789)) (lf 4094124077) (lf 52233044189267)) (node (node (lf 1187857) (lf 140203773386943) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 12482723847) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 1144036915530023070)) (node (node (lf 118208171548823) (lf 3457315) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703087) (lf 11274977320) (lf 7583703087) (lf 7583703087)) (lf 120410282221763) (lf 1071984270166999238)) (node (node (lf 10805813397) (lf 3490121) (lf 10805813397) (lf 10805813397)) (node (lf 93696104703966975552176150) (lf 139653412798566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5704933443) (lf 1135039063399415980))) (node (node (node (lf 188423) (lf 1007667) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3506559) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022027194524) (lf 122610245001371)) (node (node (lf 5570224147) (lf 3326211) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 2064391) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5704818755) (lf 12987084340326780502048)) (node (node (lf 84628054252200188107194376) (lf 3244331) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 136905372803303)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (lf 3825655861) (lf 51132995624981) (lf 61030076833839))) (node (node (node (lf 368645) (lf 7986798647) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 12482723845) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3326221) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 14362001425) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579221) (lf 119859250413626) (lf 31339638579221) (lf 31339638579221)) (lf 7449747535) (lf 131407546245347)) (node (node (lf 2214830105) (lf 3473761) (lf 2214830105) (lf 2214830105)) (lf 101716973658265) (lf 103367511432038939215052822) (lf 140203773485287))) (node (node (node (lf 385041) (lf 16980476092) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 2064389) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228259873) (lf 69825364451415)) (node (node (lf 1237015) (lf 3375385) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 92369177608216) (lf 7449600047) (lf 7449600047)) (lf 7047094281) (lf 108203214782563847118798918)) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 126458199326806) (lf 103916265447589) (lf 103916265447589)) (lf 16040845519) (lf 7584194667)) (node (node (lf 11476967587) (lf 3359083) (lf 11476967587) (lf 11476967587)) (lf 105016045559979) (lf 1777753) (lf 62129856946225)))) (node (node (node (node (lf 1597603) (lf 1085497268139327664) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (lf 4094074925) (lf 104576584825608357357961290)) (node (node (lf 663569) (lf 140203706269886) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 14362001415) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235326147) (lf 8657821789)) (node (node (lf 118209782210711) (lf 3227941) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 128654135607336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 14832345237) (lf 3244363) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091751) (lf 139653681234026) (lf 105015777091751) (lf 105015777091751)) (lf 5839151123) (lf 1957999))) (node (node (node (lf 1237127) (lf 111830139851395718072385586) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 1106053) (lf 56628540137507) (lf 56628540137507)) (lf 4228341791) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 5704884293) (lf 876643)) (node (node (lf 119309428007063) (lf 3522861) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282405043) (lf 102266795671606) (lf 12282405043) (lf 12282405043)) (lf 14832738507) (lf 136355549880550)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (lf 3825655833) (lf 102762089264516544363790356) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 16712007864) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322021408760414342) (lf 14362001413) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866551) (lf 138553297830044)) (node (node (lf 46731190542357) (lf 3260687) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 15435874321) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 7315726373)) (node (node (lf 10404224882845128286226) (lf 3424567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 16644522042) (lf 33538930286629) (lf 33538930286629)) (lf 7449731143) (lf 130307900334251)) (node (node (lf 88521156264080) (lf 3375461) (lf 88521156264080) (lf 88521156264080)) (lf 833265998702641304) (lf 122610110881991) (lf 140203773485231))) (node (node (node (lf 647215) (lf 70927023792239) (lf 647215) (lf 647215)) (node (lf 101716705222823) (lf 139271) (lf 101716705222823) (lf 101716705222823)) (lf 11806492702015303909424) (lf 69825364418639)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 10201235480) (lf 12819243183) (lf 12819243183)) (lf 12101532535098593296392) (lf 108203214782563847118569510)) (node (node (lf 4093878299) (lf 3473729) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571364) (lf 16913186902) (lf 846777897163571364) (lf 846777897163571364)) (lf 7583965263) (lf 7315742765)) (node (node (lf 12013854883) (lf 3539307) (lf 12013854883) (lf 12013854883)) (lf 103916399583387) (lf 729175) (lf 62129454063665))))) (node (node (node (node (node (lf 286739) (lf 111225898279995991730552880) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3375473) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 5973385241)) (node (node (lf 1302663) (lf 69826438225983) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 10201653272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 140202699612367)) (node (node (lf 84022336846697872777953286) (lf 3277083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 58829174300739) (lf 131407277777095)) (node (node (lf 6241361941) (lf 3490115) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 16644784218) (lf 1499191) (lf 1499191)) (lf 925777) (lf 132507057873101))) (node (node (node (lf 303109) (lf 958515) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 3219847) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100906021045) (lf 122610379350219)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (lf 15235375299) (lf 6376005665)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (lf 5436448843) (lf 7584161895)) (node (node (lf 6375612447) (lf 3440975) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 17047683198) (lf 105015642742935) (lf 105015642742935)) (lf 14430134467) (lf 69826572574823))) (node (node (node (lf 79790579942186610048679940) (lf 958549) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 10201636888) (lf 100616656707747) (lf 100616656707747)) (lf 8523341871) (lf 6241869901)) (node (node (lf 12013723795) (lf 3211529) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 12080783412) (lf 7315234853) (lf 7315234853)) (lf 5839052867) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388643) (lf 128655075131446) (lf 12282388643) (lf 12282388643)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (lf 3825541145) (lf 1761367) (lf 132507192090831))) (node (node (node (lf 1417349) (lf 8523833435) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 15436128358) (lf 22542605918217) (lf 22542605918217)) (lf 860289795624386718) (lf 6376087583)) (node (node (lf 86321931657363) (lf 3227925) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 5436399685) (lf 13134568226422138634276)) (node (node (lf 120409073885339) (lf 3391803) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337364) (lf 15435874388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14966989007) (lf 129207851638955)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (lf 34638710399019) (lf 118211661586583) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335429) (lf 132507192107185) (lf 1335429) (lf 1335429)) (node (lf 3020202019) (lf 3482023) (lf 3020202019) (lf 3020202019)) (lf 855786745484361882) (lf 14564376728)) (node (node (lf 1695903) (lf 115457138711704186097745982) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 12080701492) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 1144036915530088654)) (node (node (lf 100615582834835) (lf 3408159) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 131407143526567)) (node (node (lf 10537361557) (lf 3408201) (lf 10537361557) (lf 10537361557)) (node (lf 93694038668630720082395158) (lf 131956831289446) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1728595) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 974899) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3408255) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 121510733373595)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 16107233392) (lf 129205167055019) (lf 129205167055019)) (lf 565315) (lf 12986931216839938277408)) (node (node (lf 84628054252200188107210772) (lf 3522857) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557187603) (lf 119858847760436) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 7584161833)) (node (node (lf 6375596055) (lf 3391829) (lf 6375596055) (lf 6375596055)) (lf 855785096552431766) (lf 981902380672499858) (lf 69826572574767))) (node (node (node (lf 237585) (lf 8523800663) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 12080685108) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 6241820749)) (node (node (lf 7748434236364146507923) (lf 3244301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 12483436602) (lf 11611234469) (lf 11611234469)) (lf 6912925767) (lf 15504007363)) (node (node (lf 1269787) (lf 3391797) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 139650191573046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436465227) (lf 109412288176133265261609002)) (node (node (lf 2214846489) (lf 3375457) (lf 2214846489) (lf 2214846489)) (lf 101717107875993) (lf 103366625961301253300994070) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 8255135803) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 16107217008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1144019320927797406) (lf 8523604047)) (node (node (lf 702645114753925252) (lf 3227927) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468971) (lf 2064529) (lf 7449468971) (lf 7449468971)) (lf 7047012361) (lf 1892455)) (node (node (lf 120409073868947) (lf 3522875) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447603) (lf 2064468) (lf 103916265447603) (lf 103916265447603)) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (lf 94905178124558541550600218) (lf 972895731106496662) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 3557105701) (lf 3391859) (lf 3557105701) (lf 3557105701)) (lf 4094124061) (lf 52233044189259)) (node (node (lf 139273) (lf 17114710238) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 12483354682) (lf 58827026554915) (lf 58827026554915)) (lf 6644392003) (lf 1144036915261587614)) (node (node (lf 118209782161559) (lf 3522851) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288703017) (lf 117659019165736) (lf 3288703017) (lf 3288703017)) (lf 129206375243971) (lf 1071984270166999206)) (node (node (lf 12684894365) (lf 3539273) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730989123407757334) (lf 131957099724906) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5704933395) (lf 1080994218401956012))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3539327) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 120410684874907)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 2064519) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5704884293) (lf 12987084339227268874272)) (node (node (lf 119307280507029) (lf 3260715) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 16644472884) (lf 3959840803) (lf 3959840803)) (lf 100344827939109294114947140) (lf 132506789404841)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (lf 31339772813353) (lf 46734814781461) (lf 69826438324303))) (node (node (node (lf 368669) (lf 7986667575) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 12483338298) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 138553297944780)) (node (node (lf 46731190509587) (lf 3162383) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 14362484822) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768159698950) (lf 1053968771877191842)) (node (node (lf 50029859659795) (lf 3522869) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538661834789) (lf 126456320278586) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 131407546245323)) (node (node (lf 270365) (lf 3490145) (lf 270365) (lf 270365)) (lf 136901614280873) (lf 122610110882003) (lf 131407411994831))) (node (node (node (lf 647185) (lf 16980345020) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 2064517) (lf 97318121824421) (lf 97318121824421)) (lf 3825606689) (lf 52232909938719)) (node (node (lf 30238247673875) (lf 3408153) (lf 30238247673875) (lf 30238247673875)) (node (lf 91277957943850287122169894) (lf 98966247473176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12101532535098593296452) (lf 108203214782563847118798886)) (node (node (lf 1286173) (lf 3375425) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 128657222615126) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 12013838499) (lf 3391851) (lf 12013838499) (lf 12013838499)) (lf 105016045559963) (lf 5973401685) (lf 62129856913457)))) (node (node (node (node (lf 873787397950718084) (lf 974965) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (lf 4094074909) (lf 104576584825608357357961242)) (node (node (lf 1187977) (lf 8658083953) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 14362402902) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 6376103969)) (node (node (lf 6715326495144419672198) (lf 3211559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 129207314768067) (lf 1908841)) (node (node (lf 14832607389) (lf 3260747) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091735) (lf 16644964464) (lf 105015777091735) (lf 105015777091735)) (lf 6107586627) (lf 62129856929895))) (node (node (node (lf 1368199) (lf 1859795) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 1187845) (lf 56628540203047) (lf 56628540203047)) (lf 8523341883) (lf 990912328639266970)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 10201735192) (lf 3288703013) (lf 3288703013)) (lf 13222035588) (lf 811075)) (node (node (lf 119307280490633) (lf 3359023) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 12214501430) (lf 12550840499) (lf 12550840499)) (lf 15906480331) (lf 131957033582760)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (lf 31339772715033) (lf 102762974726248130400632852) (lf 110620845065368920025317422))) (node (node (node (lf 1286289) (lf 16711876792) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 14362386518) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866543) (lf 1826911)) (node (node (lf 46732801155093) (lf 3293455) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 15436226662) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 7046996005)) (node (node (lf 10404368998033204142098) (lf 3473719) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 16912957498) (lf 31339638464533) (lf 31339638464533)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 1116994424628740264) (lf 122610110881943) (lf 140203773452495))) (node (node (node (lf 9961593105864873607174) (lf 70927023726687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 1187847) (lf 128104447402121) (lf 128104447402121)) (lf 11806492702015303909408) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3522841) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 117657945423896) (lf 16040468655) (lf 16040468655)) (lf 12101532535098593280008) (lf 108203214782563297027211302)) (node (node (lf 2214830101) (lf 3506497) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571348) (lf 139652339056726) (lf 846777897163571348) (lf 846777897163571348)) (lf 7583965263) (lf 7584194637)) (node (node (lf 15235080355) (lf 3342701) (lf 15235080355) (lf 15235080355)) (lf 105015911276715) (lf 5973401625) (lf 111225898279995991999184976))))) (node (node (node (node (node (lf 548899) (lf 111225898279994892218925104) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3408241) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 729113)) (node (node (lf 1433735) (lf 115457138711704186634747998) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 11274616839) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 84023517438318590189256710) (lf 3391773) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 16644243480) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 6241624093) (lf 3227975) (lf 6241624093) (lf 6241624093)) (node (lf 31339772698647) (lf 16913219674) (lf 31339772698647) (lf 31339772698647)) (lf 114912791199888) (lf 132507057873069))) (node (node (node (lf 565253) (lf 1007735) (lf 565253) (lf 565253)) (node (lf 810742502000967812) (lf 3416479) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021037) (lf 122610379350171)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 15704342535) (lf 129205167038635) (lf 129205167038635)) (lf 8338874188302428700867) (lf 8657805393)) (node (node (lf 18143619768341) (lf 3424553) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 62129454243881)) (node (node (lf 2080595991) (lf 3490127) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552530086) (lf 17047715966) (lf 855785096552530086) (lf 855785096552530086)) (lf 14430134419) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 958517) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 11274616837) (lf 127004935774371) (lf 127004935774371)) (lf 8523341855) (lf 6241869853)) (node (node (lf 14161207443) (lf 3227913) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 12214255633) (lf 7315365933) (lf 7315365933)) (lf 6912794691) (lf 7181459523)) (node (node (lf 7969822186296669536392) (lf 3227955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974313) (lf 52232641372183) (lf 132507192090799))) (node (node (node (lf 1679493) (lf 8523833403) (lf 1679493) (lf 1679493)) (node (lf 57727112241189) (lf 15704342533) (lf 57727112241189) (lf 57727112241189)) (lf 1144019321196298414) (lf 6376054863)) (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 2031633) (lf 4228259887) (lf 4228259887)) (lf 5973270597) (lf 13134604255219157598244)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568007182266614972436) (lf 15704342612) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 3422871587) (lf 3359079) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 122609976533143) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597573) (lf 132507057856721) (lf 1597573) (lf 1597573)) (node (lf 3557072931) (lf 3506545) (lf 3557072931) (lf 3557072931)) (lf 1548349) (lf 16644776088)) (node (node (lf 1695919) (lf 115457138711701987074490430) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 12214255623) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 1004422578034032798)) (node (node (lf 118207768879251) (lf 3522847) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719401) (lf 100066832859176) (lf 3288719401) (lf 3288719401)) (lf 12175328519692063703115) (lf 127008828350631)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 93696104730989123407855654) (lf 16644882534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5839167571) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 1007715) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3441023) (lf 56627600613411) (lf 56627600613411)) (lf 851282596235411612) (lf 122610245066955)) (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 2031623) (lf 129205167022243) (lf 129205167022243)) (lf 46734412128323) (lf 12987084340327049003040)) (node (node (lf 84628054252196339615170568) (lf 3162411) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 860201)) (node (node (lf 6375858207) (lf 3424597) (lf 6375858207) (lf 6375858207)) (lf 855784546461073558) (lf 48933972369429) (lf 69826438324327))) (node (node (node (lf 368657) (lf 8523800631) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 12214255621) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 6241820701)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 688145) (lf 12684992683) (lf 12684992683)) (lf 47834057990211) (lf 15504007331)) (node (node (lf 32437673631771) (lf 3424565) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 12482936890) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 109412288167125515646877738)) (node (node (lf 270367) (lf 3408225) (lf 270367) (lf 270367)) (lf 136901614297257) (lf 103367511432038939215151126) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 139104127525053) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 2031621) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228358193) (lf 8523603999)) (node (node (lf 810733704834072708) (lf 3277079) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243495) (lf 17046683665) (lf 4228243495) (lf 4228243495)) (lf 5436383241) (lf 56631493189671)) (node (node (lf 837756402579759250) (lf 3195197) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995733) (lf 17046683732) (lf 103915996995733) (lf 103915996995733)) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 87650737709102135901454371) (lf 3506535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 94905178124557991190806554) (lf 999917878962077846) (lf 70926084202605)))) (node (node (node (node (lf 1335443) (lf 1085498367919390896) (lf 1335443) (lf 1335443)) (node (lf 3557138469) (lf 3424627) (lf 3557138469) (lf 3557138469)) (lf 33539064504365) (lf 52233044189211)) (node (node (lf 270353) (lf 17114710206) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 688135) (lf 58827831894059) (lf 58827831894059)) (lf 97322144410151951708749891) (lf 6376104025)) (node (node (lf 100615985488019) (lf 3178789) (lf 100615985488019) (lf 100615985488019)) (node (lf 7583703085) (lf 119858042454056) (lf 7583703085) (lf 7583703085)) (lf 129207314784459) (lf 1044962122311188646)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 93696104730988573316399126) (lf 16644915306) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6107619411) (lf 1135037413930401964))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 1105925) (lf 30239724199971) (lf 30239724199971)) (lf 4228341815) (lf 999920078253867210)) (node (node (lf 5570256915) (lf 3416479) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 630853) (lf 1859683)) (node (node (lf 119307817394327) (lf 3309867) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840787) (lf 16912908340) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (lf 31339772813337) (lf 51132995510293) (lf 69826438324271))) (node (node (node (lf 630813) (lf 136904835801273) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 688133) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 121510666272924)) (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 14630469649) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 7315677221)) (node (node (lf 50031738740763) (lf 3359031) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 128655343566906) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 131407546245291)) (node (node (lf 270361) (lf 3514795) (lf 270361) (lf 270361)) (lf 136901614280857) (lf 119311441748167) (lf 131407411994799))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 17046683653) (lf 101716168335525) (lf 101716168335525)) (lf 8657444897) (lf 69825364451407)) (node (node (lf 47830433718291) (lf 3424537) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 100065759117336) (lf 11879702699) (lf 11879702699)) (lf 12101460473105837752328) (lf 108202919607636519910162470)) (node (node (lf 2214830107) (lf 3408193) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 62129722712109)) (node (node (lf 15235063971) (lf 3441003) (lf 15235063971) (lf 15235063971)) (lf 103916399648939) (lf 5973401685) (lf 62129856716849)))) (node (node (node (node (lf 1089541) (lf 1007733) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3252619) (lf 99517413499043) (lf 99517413499043)) (lf 11658617006051033448476) (lf 104576584825608357357895706)) (node (node (lf 1319057) (lf 8658083953) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 14161600707) (lf 8657821785)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 16644374568) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 7584161895)) (node (node (lf 8117414157133615939732) (lf 3342667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107859607) (lf 16913399920) (lf 101717107859607) (lf 101717107859607)) (lf 6107586579) (lf 69826572574827))) (node (node (node (lf 1630343) (lf 1859763) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1089553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228309039) (lf 999919527894007962)) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 11274616849) (lf 4094042157) (lf 4094042157)) (lf 112163408068740) (lf 811043)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 117659958689846) (lf 12148170915) (lf 12148170915)) (lf 14832771277) (lf 136355080093864)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (lf 3825639465) (lf 102762974708232082422267924) (lf 110621361574202983892762670))) (node (node (node (lf 1417361) (lf 136904768684216) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 14630469637) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866527) (lf 6376087639)) (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 15704342545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583311200390) (lf 7315431461)) (node (node (lf 10404369013426501148690) (lf 3506487) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33538661720085) (lf 139650460008506) (lf 33538661720085) (lf 33538661720085)) (lf 100949364644900102929465414) (lf 131407411962059)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 1116994424628641944) (lf 119311441649815) (lf 140203773452463))) (node (node (node (lf 1302673) (lf 69827243663455) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 1105937) (lf 128105521160357) (lf 128105521160357)) (lf 11806492702015303843872) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3162395) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 119856968712216) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 131407277777123)) (node (node (lf 4093911069) (lf 3522881) (lf 4093911069) (lf 4093911069)) (node (lf 828761849185206420) (lf 126458467762266) (lf 828761849185206420) (lf 828761849185206420)) (lf 663629) (lf 7584194605)) (node (node (lf 12013887651) (lf 3285391) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 5973401625) (lf 111225898279995991999184944))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192107241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751766563) (lf 3441009) (lf 2751766563) (lf 2751766563)) (lf 855787295844155546) (lf 136903762043033)) (node (node (lf 1695879) (lf 115457138711704186634747966) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 11275395112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 140202699579599)) (node (node (lf 84023517546408279781031942) (lf 3440925) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 16912678936) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 85837127663781805736280084) (lf 3342663) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 30239992635415) (lf 139652607492186) (lf 30239992635415) (lf 30239992635415)) (lf 131955422773392) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 974947) (lf 1122437) (lf 1122437)) (node (lf 810742502202318980) (lf 3359103) (lf 810742502202318980) (lf 810742502202318980)) (lf 139100906021021) (lf 121510733439179)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 15704580202) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 6241787937)) (node (node (lf 13745439023113) (lf 3457321) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 12080283700) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 7047274537)) (node (node (lf 6375596059) (lf 3342675) (lf 6375596059) (lf 6375596059)) (lf 855785096552530070) (lf 14698569923) (lf 62129856897071))) (node (node (node (lf 684626317392527492) (lf 7852433461) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059377319) (lf 11275378728) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 51133398294605)) (node (node (lf 12013756563) (lf 3178765) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 12215001142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839118407) (lf 7181459491)) (node (node (lf 7969822190145161576584) (lf 3277107) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 16644489270) (lf 12550824099) (lf 12550824099)) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (lf 101717107974297) (lf 65427317907479) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 8255266907) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 15704563818) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196298398) (lf 8523604055)) (node (node (lf 99516339626131) (lf 3326229) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 2031761) (lf 7449485359) (lf 7449485359)) (lf 4765294601) (lf 13134604257418180853796)) (node (node (lf 120407194820755) (lf 3473723) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025196665124454420) (lf 16107044948) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 6644097059) (lf 3408231) (lf 6644097059) (lf 6644097059)) (lf 94905178124558541550665770) (lf 999917878962176198) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204359) (lf 1085498367919587536) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3539313) (lf 29140078370853) (lf 29140078370853)) (lf 4094124085) (lf 1794139)) (node (node (lf 927837191354318982) (lf 115457101795695841518534718) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 12214919222) (lf 32438747504683) (lf 32438747504683)) (lf 5570617411) (lf 1144036915530088606)) (node (node (lf 100615985504407) (lf 3424547) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 93696104730989123407855638) (lf 16913317990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6107603027) (lf 1135039063399416012))) (node (node (node (lf 73735) (lf 1007699) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3473791) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429847708) (lf 122610245066907)) (node (node (lf 3422740499) (lf 3293443) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 2031751) (lf 837765199746654370) (lf 837765199746654370)) (lf 5167947843) (lf 12987084340327048937504)) (node (node (lf 84628054252200188107210760) (lf 3195179) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 6241755205) (lf 7584161833)) (node (node (lf 86441664369572614550798358) (lf 3473749) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1515577) (lf 51132995625029) (lf 61030076833871))) (node (node (node (lf 630801) (lf 7986798679) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 12214902838) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 1187924) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 32437539397651) (lf 3473717) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339638579237) (lf 117660227125306) (lf 31339638579237) (lf 31339638579237)) (lf 6376005711) (lf 109412288176132714901618730)) (node (node (lf 2214830105) (lf 3440993) (lf 2214830105) (lf 2214830105)) (lf 136901614297241) (lf 103367511405016791359471638) (lf 140203907735727))) (node (node (node (lf 253969) (lf 16980476124) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582280) (lf 2031749) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8657559613) (lf 52232909938767)) (node (node (lf 810733705035423876) (lf 3293463) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449468967) (lf 17046839422) (lf 7449468967) (lf 7449468967)) (lf 5973352457) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 99517816152213) (lf 119861129461846) (lf 99517816152213) (lf 99517816152213)) (lf 16040714439) (lf 1941613)) (node (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (lf 105016045559987) (lf 999917328870719638) (lf 62129856946257)))) (node (node (node (node (lf 1597587) (lf 1085498367650955440) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3473779) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 52232909840411)) (node (node (lf 401425) (lf 17114579134) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 1106004) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 6376104017)) (node (node (lf 118209782145171) (lf 3195173) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703081) (lf 126455112319016) (lf 7583703081) (lf 7583703081)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (node (lf 101717107957927) (lf 16913350762) (lf 101717107957927) (lf 101717107957927)) (lf 5839151171) (lf 1135039063399170220))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 1089543) (lf 56628003266595) (lf 56628003266595)) (lf 4228341807) (lf 999920078253867162)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 696389) (lf 843875)) (node (node (lf 119307280507017) (lf 3457325) (lf 119307280507017) (lf 119307280507017)) (node (lf 92484965266054652776169490) (lf 139650057355316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (lf 3825655849) (lf 102762974726248130400632900) (lf 69826438291535))) (node (node (node (lf 630829) (lf 16712007896) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 1089620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 138553297944732)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 14630920282) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 7315726405)) (node (node (lf 50031738707987) (lf 3408183) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 131953878499386) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 130307900334283)) (node (node (lf 88521290514576) (lf 3539297) (lf 88521290514576) (lf 88521290514576)) (lf 136901614182553) (lf 119311441748119) (lf 140203773485263))) (node (node (node (lf 647199) (lf 2089087) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 17046741118) (lf 128104447402149) (lf 128104447402149)) (lf 11806195463340117327904) (lf 69825364451359)) (node (node (lf 30238650343447) (lf 3473689) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 12101532535097922191368) (lf 108203214755541699262988326)) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 16644751446) (lf 103915996881045) (lf 103915996881045)) (lf 663631) (lf 7315742797)) (node (node (lf 11476983971) (lf 3457387) (lf 11476983971) (lf 11476983971)) (lf 103916399648923) (lf 48934106603545) (lf 62129722499121)))) (node (node (node (node (lf 73733) (lf 958563) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 104576584825607806998102042)) (node (node (lf 1450129) (lf 1056895) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 15235342531) (lf 6376071201)) (node (node (lf 7896026205551489900678) (lf 3309863) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 797232803100295312) (lf 16912810024) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053955576194228418) (lf 860263)) (node (node (lf 1302559) (lf 3391821) (lf 1302559) (lf 1302559)) (node (lf 105015642841239) (lf 139654083887216) (lf 105015642841239) (lf 105015642841239)) (lf 102157552558725185994768402) (lf 62129856929871))) (node (node (node (lf 1122313) (lf 1728691) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1187973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309023) (lf 1810525)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 11275477032) (lf 7315267629) (lf 7315267629)) (lf 13691822212) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 119858981978166) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 136355549880488)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (lf 3825639449) (lf 102762974726246480931749908) (lf 132507192090855))) (node (node (node (lf 1679505) (lf 136904768684216) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 6376087631)) (node (node (lf 83417800140907063963435012) (lf 3522835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 15704662122) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 13134604257418583752772)) (node (node (lf 102815008792731) (lf 3522871) (lf 102815008792731) (lf 102815008792731)) (node (lf 93089501971846011145191444) (lf 14362001492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027448523) (lf 131407411962027)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 1116994424494424216) (lf 122609976631495) (lf 9372026984762366017742))) (node (node (node (lf 1433745) (lf 69826975227999) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 1187975) (lf 128104447385737) (lf 128104447385737)) (lf 11806492702015035408416) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 43435877294147) (lf 128108608643271)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 846776247694688404) (lf 128657491050586) (lf 846776247694688404) (lf 846776247694688404)) (lf 7583965261) (lf 13429734148749316948012)) (node (node (lf 15235113123) (lf 3309935) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 729173) (lf 111225344864161882050265136))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x293268ecc51148217c468dc3d510b532be657826c9a330f5442e4d1798a229041ea8a591a2b181c42d4ca7862e09c263fcc3913b1314e38d873118aa2982628cc5114d925b6511896c91bb10ac21488dc8aa3132c378454f8a9e154246ec78b00d922ce03d88b311b9249e493898f194d314662980fb149a18140788c5118fd344e2c186b09a23340c4424ce393ca28a44c44c7f8c0a03c462980fb149a07540128021003e04c447988f7116a22e44d58927131e329c5248ce3081a29c4439863f0b722952629ca590c0a03c463f8a55075e009400f83b9078629345228c5310b2298438d873714d2160c4218c55198e13ea687c3af10b5337666e85b89a1b26ac684ca251399318e4248025003e160c39187a318c613ea63fca590c0a03c40128021003e2954684843303aa34340988c7f14e9343621980250046008400f81d5088204c452688f3194622d4524894b1356211c1b28ccf906e16f265cc98b12460094011801f0e3632e46674d0994aa0094010801f03aa3434098889f11e623dc53a88b5117226ac4c785b90c821a9452e84f50b4219fc6844c7f91e622d44d585b90c8231fc52e4d0d804a008400f81d5026223cc47a88b5116e26ac4bb85b908f618fc206887314e11c3638688409a1721243db88849a1313042f74d078cb61ac2682c16b081524ae45e892a924b287c4924d0398b62762680c5f110ad33ee335888c98ab00940118c5499871e2c6614c51875e009400f83bf078629245228c4104962164530871b109e33ec2658c5113d933fe3d18cfd8d6e1bc267dc71b0452092c53084cb19f31adc37b46e999522952371c6e3103e1ba2631cc63110d33de1258712994f0094011801f18820f2411488590e36329a67ac34108b21012679c66719e3212c4444cef998a248a676c56f102d33ae3438ce98fb6224a673c88519cb316c4e54ce38046008400f813106be338666688f298fb225463e889699bf0c0c0474cdd935a336e35988b7139d33665f18a2699af1c9c3724cd5908e30c2669cccd12e933461148c408aa315444424ccf84da291427d873719953336512894a9973009400f871b197213ec665c58314d1332662d8886998f262c662ca2513b5330e3c6806c99832f1c49048f993aa23e265fcc3913951bee3d686fa997b255465dca2912e523f651088fc99731cc439b8a610466291265bc1c308d532d6444855b110d32ce23d85c18c7e103443945b98b7220842e04cb18cc2235603d815b11aa23fe51188fe995f1c6c011801f046609c453083170e6229a2656c51b0c7532ae2118404995300940108ca4994f09b427b8a450996092c5304ca58b1a16f2651c33907920e9a650c8b9124d327e41c89491452284264ec67d0a3218f264dc7c71129326626c85ee992f210c52a4c9598b62522629c3cd18a5324e1e4885a983330645134c5384961cd41d48c5309b22ec2623c0250042311a648c7351919323e5e38948991b0f4c42c4c8b916a279a644c65b0bd1321e34085ee990b1e643894c83879a2162640c51b0c79254e45e895298ff19fc44b4c7d8d121f3c0474c7b86720f141d44c79917626c263bc3d310b531d626085ea98e71b94638c5bd18df277c50589ae98db0d94635c9b118d327544a84c679316319651289aa98c7316c4c44c6187a6217262fc3650dca31765fb894e98b728a45134c59907a0de262bc67f0bdd315635b86e498a728d400e891d868a0d0c00d4369943a24721afc35f10460da24b0c8bf12c1314627b8c4f91762642626c4d10b92156c3784c4b8b92223c624c9b9143e28b24c2ca1d130919be42785950cde13442e44c478b1e16f2622c7c7102d310e2c78a5498830ce41e483a8987f1cc442b4c3d920624ce4fe893298770c941d9823306ca1bdc4a48c399452279261bc843186b12dc3724c338d6e1b82618c8670b1e20e260ac539182904961928a27145a22fc45b894912e625641b1847b024a0e3a617c2e1053130962b78c24985b1f742b7808e98570ab43b64c298d721dc43a54c27848a1cd438a49f1945227c2612c307011d308e366801a98431ae43a74c1f8a7618ea60ec3b10e3a20b441283170466084c3798c1b84d6279460cca291241305e1d683a5079e047260ac53b10dd304e41f83f70c6d304614e8406981f117422d808e981b0b3c4384c0b8d9a2102604c7cd1125301e08080ff17fd30161c686f31807256c600ca0b13d52ffe11c823b17772eec0034bfd819a16ea5fdc45d0d1222625fcc16b0c6d2fde45c89de97eb03ec1c74bf384660e325f8c4b70dbd2fbe5f189b497db17c42f38baa97d71a14341808e97d31b244204be7916a26ac2dd4be58b6e2f8e45f89a89793001c10a8bc897c316a42d3801a97bf193c0364bdd884e2f0a5edc3470692006a5ecc7670eda0b6c29d806c97af2f0c43848c991aa22a602c88a911912f563cd86f297a7229406a88a39146001a5e8c6cf0a361daa5e7c6cf0da2006a5e6c0dd1797001c5e4c059114628844634bc7945225525e2c9e50de12f0e3c4878700d92ec641e8bb0978321342258886977f213c3784bbd8a2e12925ddc07b114e288c46a4bb991aa01ea5dbc5a30b4a006a5dac2450e292ece08985ea9763092c38a4baf84360df25d6cb8d0e3a2e6a5d5cb690be62dda5d4c16d001201b25d3c0290176062c0b6807d00d9) (ReplayFast.packedGroup 6 0x2b4c1338abb02662b3c421858d096e1cb42de89a9135e22fc45c8a1113be365c36f8ac70ede1dc46208ae30452205442c87990e0a36e2133cabf1596352c0668dcd15a6080c2f883c31b9e36dc07880fb06f22b1c20683a7086607541e1813104ce11da6e6c5f10c0e2aec0ea8041078604c26a5c203013a026c1be838106460ce42068ac7076e10d41c7838d01e2098409f847703aa2aea132cd7315ce22dc45a898b12ea255c47982030be22b7c1d788551b9a2b0c1e983c907aa2afc5638abb1a962b2c21a832d071a08a4132826104c608cc56d8d8109ee0754260847702621c5420680cd107a0dfa6e7c5f1008204b26a5cadf116e22d44ab8ae71ae63734561833b07aa2aec1e98abf10aa0ebc4c588f3040617c404f8d8103aa1cb402084fb0262160c0668ae306fe108c6a54dcd90aa0ebc10186b90be2027c04d884504262afc1e683d7050a2b1c55d8229064a0e441c680fb086611045698aef1b022b3c44b80db0cfe2b5c2c78cd50b7a2f8e5f18a109b931dc43ce8dc49b7f0cb41c74d9f813e026c140828b04521c6c39b873515c62f5456d4d739b7e2b9c45b88b5140a080c56f86b91b3e2b8c3b88dc91ae6370c55f4dcb87920ce41bc4d739052206c2f8809f01360a2c1e983d715862aec6c08d73159d37263b88dc3157e1cd456d879b1b8f22846e2c5830ff5370e18b8da19142160c4024d9f9b7e2b9c45b88b5131623cc10185f11b362b4c3038d8115762b3c0ea8d9f0e6e215455f82130422081c02083c3158613ec6d081309b3f2b9c6cd8ad30c0e2aec0ea8acf1b0236fc45b88b5131623cc10185f11b3e2b1c6e08abf04260844103804107862b0c27d8131079236862be8da09b83027c04d83cd0515367e428884d1b3d36fe5738203013e026c38d872915c61cb438f8abf15b60a2c62283cd15de21345634dbd89961bda6ddc7ad0de536e63798ada9b6f0c8c19c8ac701f636d621a838e916f22dc5734db38ede21d26d8c2330ded36be3268dad8b22164c5e54da194fe28fc0668da106fa120c6d2c33d067e006a6cac6b90eee12e436f48b7916e2afc1098ac3040e084450989db1356080c56f86b90be236046d28d9515a6181c55d8acf0e5a210c36f876f0eee2bac437863f0b7216dc2c88da09b2b17c456f8d95159d36ae39888589b5325546d3ca2911e1365635c88430b1a36542de80cd06f9369656f86b910aa35bc6c7872d0dbd35be050809f0ede1dc46b74da388462baa6cac3391b2a214c5634da194f628ec04880d101b22f2a6cfcadb188a2bba6cec1fb04ad366e425884f15de2b6c6ccc7311889365e434832d10713656191833b107221a45654d8590de2baa45bc20315be1ae404f809b1b0a2b6c5738735050a0a2c114824b075e0f4c5638ac3064a22dc57187711b0221144ed87290dbd22de56f80a1013e311440b8aef0f3221844268441071a256445b8a2d113e221a6c9c1cf01ae04aa453ca23114d36460e988c9919201ea6c6c0fb0721361656f86b91b0a2b8c3b88d8d1b1f210c5674d8d8e3a276c6c14d89864a0e3a6c2c2031b123612293c74f0e96149c2844d8b839a10fc23f4d89813e026c4228ae715861cdc1e9828a9b0b028404f871f1b0a1dbc40c873715cd361e1918325064e2b1c5658459075a176c44b4ca581b632926c2c9db15be1ae46c1c6df1b0312dc5674d7f881e11ea6bec0cf17fd3116050809f1889231e46380589af7084c61b4d758cb619846ba4d798b1a35de06d85ba9aeb18d456b4d7381b6229663886de914722944514d71899617226b7c81915c535b606d83629ad712dc64ec6df18de16da4ffc5a119391eee03d87bb11b627244ff4d69908212846a9862710dd359e14882970c3618646b2c15102ae141c2808bca9ac7209c40d82131aba358662e86e09abf227421d888a9abb20ac40d80db04260f041b249959442265225ec4970a6e12f26adc6b70d722e343df8b949ab3030c08d4d5784960a226aac7cb049e1c4a6a9cc150a3934ee26d8d3a9aa3006426c87110e2a1f2c12a4d458e5235126a7c71d16e1353601c803d0bde2a6a6a5c05d00be02843ca88189a932b8c44d8aee9a8f0f0402081309a8b1cb458d4d438e3e1cb458b4d418b4218f431a85ef018219440b64bdf8ca22f7a69fc8631a4934f612183a8931f282c4c74d3b8f921c4269cc2290e3134de12883a89a6b130438c4d338f8e1c4a698c44b19e534be173847e9a571ad41148712995f0f5442c4c978d921c42374ca6d0dd2325c6574d0f84520ea2657c94b18a22904687871b004a007c2f8860714aa29646578ca8999722fc4da85c892970ebc42c49278c0e2172374ca6d124e29244228c511482249c5248d2b14b2252c012801f10b21c6c42d85f10dd232be4d589af116a22e44c589df199613ea4a5c02300420f3c1eb8a4d148a0c941b2894b12a222d445d8923136232bc42b86e98be21ba2696c7c1112534ae6288a410c0e216c6288a410c0e249c524802300420f3c1eb8a4d148a0c941b2894b116a248c42b8caf8046007c38d8cae9a53199c6924ccb98a6332a693ca2913b1349642684411111249e64b89269a47199c6798d21989217224dcca1f1371347e2f8885a9a3b2fbc2e44d17945226d265cccd91109249e68b8c5114820f540788d1d10b2295465489ab135e22d445c8cb9124e)) (q (ReplayFast.packedGroup 6 0x1cdc55f85ff096e210c35b86ad0dca07541098abb1586394e3038d1a9ca31e04050809f1031392e5778e4f15be39347254e4f8142027c426884915ce2b1c56d873110ae216440c8df50c0e0f243b78abf15762b0c3968d629c9b227c5774e4b95de218445a88850f321eb456d88b715cd3926050809f102d22de050809f0e62205a45aca27145622fc45a89d915ce1d04050809f010201fc42186b9116e1c6c39887e9096e391440a48b78d721d046b78857116e36043734e4780be016c32a862315de2b3c32d863f1c8d37c64308df09c8f226c2ff8e391396273445f88b5144e26ac4ed88431c8e2b7c430879d110a20a46fc4e479c8e12dc39485b7105220cc44286df0f321e8c3b787650d922b6a723c82f1bf139163b786de9c8730e44d44e418c0238fe0ea86ac9c7b036c1b24e3b84661bca71cc5ff1c6f160c3544e358fd61cea719c23310721bcc645cc8b142538c644e84411a4a38be1c68e2d945a256650f89589c5728b4714ca1f13d1389e421821306c2317461b48b9946231e42db44ef908612dc37189db13be22d445c8923140a26bc138880509de16da711c6c90ec9384e02f805b0cb1030e040807d0d2601f4040868d0c46030c32d8e1315ce2b3c31f809d013601f453f805b147e332c7118015067a0d0c07681211c4b04fc3054e2390b22b4c2f9863f1086352c71287d11c45389641e807f00ba22543b683fb055d332e41e8acf15a617cc03f8a7f10aa182c65783cf07ae2b0c563884710a6389412a858d1aba12dc56d85b70e2a26a42608cca9c4b20f45698acf010229fc00c81f909ba1c54711cd5d15b5384e56788431c2538864de8e1593aa2572709ce1500fa020434686250186196c31f8e129c3f04f409c80ca9c3b005400b86d29c3726dc5128a129c2721045698acf00fa29fc5738e1317d222ec6dc8ddf0196352c42c81391576047c06d83c91585352e38d8d4a9c272b6c5678ad30be63576427858d099612dc2e48bef0b6d308e38d871d0e4221645718abf1c020f5c1e98ddf1576036c56148bb94fe28fc3658c2281872b9c42d80c315a62b3c32d863f013a026c1d78e131586357455d8141079e0f5c0668ac7157e0c94567884715a6084c1b28951117626c42fa8dd89a3b34746ec4d5d9c262b0c42383af0b1a17dc06d8dd9135226ac4d888bf116a22ec4da892312a2382c56383cd157e215c70d8d5d0b91386e38d84cb15b61cc457180410426329a705c8531c15384e2c68c931c260f545638abb01f617dc2e689b5117e26a470cc8431bf1383e18b826e81872b9c567863f0cb6383c561884701e23854569858d00fa29fc0618abb023e04742fb80db068a37644d488bf136a1734425884f15de2b6c42b884110b61bf41cd889481872b0c04e809b00b628fc061810b079e03b40a440c381e22b3c569858d013a026c03e8a7f158e04844298325002a02e406080c302920ebc1eb8abf1c2e257445d89bd0bea173270bc07f00ba0e441c782330866110421a8adb15de2b2c44a840b0fa20ac2707c09d013601f453f8e0f15ce324c08f83d50291383e03e8a7f0172383c0904e1580be016c31086549c27214c5738e1187922b1a707cc9315cd3836064816e9c1703ec2e64e0980fa29fc062811c9c0f016c51f80bf01d938164d4885301f622fc4da85cc9be737cc1b14d69810201fc02e8895112621c44378e0507e20abc0fe81ff1ad21d92702c08100be1da43b3862309461472701c07f00fa108c64984629c03028404f87c10f0220526fdcadf0d7209946a58d6f0dc2276445f89e51bc6028404f8d9b188a205c56d87990aa137ae18b87fc9bc72b7c35c82651a962bbc42588610cce34445718d6f0dc2276445f8a270142027c40b87991bc5352e1328adf0d7237ec57788611096199c6888ae31bd61b8463f8d4a9bff18fc4374dfb95d6099456f86b91bf630dc5674dfb8be2276445f8dfb0e622b6c6f4858d159d37f62c685b69bf7017402f879310de2b3c31f89df117226bc2f8858d1bf312dc2db4df783ea21026fac09f01360f346ab4df39a2e25226f8c79d110937be2d4816c9bbf099456f85f11bbe2b3a694c89f1a51344635c87710f3a226c68886e09bdb340c3704deb95be028404f808100fe1dbc6b787310fd220526f4c4cb1b362b7c35c89b513ca17243788de78cb637963cc88929bc7227c4424de1879a0ea26efc6b91bbd36e61328adf0d7217c40668db915762b3c4218ae70c0e2b4c6efc58d096e16f44d788b913be1b9c61b871b1add377620688749b7336e45754ddb8cce2bba6ecc58d0b75352e38d87311a962b6a6ebc2510e31375612887149b9b017c02d86549b732b7c35c82651b72373406685f110e618fc56788431b021b9c6e9cc6f0b7137460ea8d129b9f147c31e4dcd9b721dbc4388aea9b732b9c09180cd04ca2b7c35c85f10102017c02d8a3f1b022b3c07780eb10860db400a8017017e02ec28f8db90dce277c45c89af0b7a16e42c7863f0c762b5a6dccadf0142027c3b7877115c620643988db78da621024beca3308f622f645e897c9b47147c31d4d9f8fd2205a6b9c79310dd352e26582678f5a1bc2132cadf0d72080c45b88b511e6255c4ba89e715ce35cc1328d9f157e084c56182670676368c1bc42678d72080c6cf8abf04262b0c2f880a1013e2b2c6a580cd1b9a) (ReplayFast.packedGroup 6 0x170c53f808109ba12dc38885b70f7e1f444d58d0912a9277651f8a7f1b4926b650f89ac931b1cc420083a1018618fc56785f90b1a210c25b85b7135628944e68ed512ab2b8c5778d490cce38e2200c3a10c7e2b7c200871b0e622b8c35c8771159e17e42c688431ad510062008856923b0d0442044ef944e28a44e58eb488030e842e180c30c7e10045758acf108621642778dfb0e5a3af430544018742100456748bb943e277245ac3d50c1513be42c83af15c6163456f805d00be210c1328ddf0ee21e4c43888b51586036c55d83d711422afc6a2831709dd22d603f807d0792108c1e98463157e225c3958de28803210c6a543a19b9a030c03e8a3f14fe2b4c2d08ae715d6349c30384010bde22d44208d5907423b6445d8adb0e2a1cc476b48bb9b9a2bac5678ad315ce349c3038abb0b4222d44208a7f018610042f7807d1ab20ce456180db108e28fc76c8adf0c7e1afc13285f11b021c7c6e986e4916b2b4c0618ae71b9a168420085ef1a4e181c55d85f115d62b3c03e805b147e29fc040805f0c7e1ad441e88b515b62554775891d023603ac25188ba92ab030c6e68ad30b422b9c20085ef116a2b6c41e86b501e2349c3038abb0be22b3c51f8a7f0c7e2f3c3688117018202e4563863d1086360438f8ee310a21d743ab8955186e080c4c68ac3064a036c1da838f1d1e16e24c6cad301862b9c6e685a1080217bc0788d270c0e2aec57580a1013e0dfc1be840d08460ebc42a83d31032224c5658abf1a92075423d832d197a385a4aac9d913be28a45058955135e16dc41b83b9071d24762d085ef116a2b6c41e86b50c0e2aec2f88acf00fa016c51f8a7f0102017c775851f023603ac45dcd411086360438f82650dca277c50589af0b72036c56183c908460dea45ac08100be22ec3648eea88032b4c69385f115d62b3c53f80810982100435a849f09be39243648ae315be160c4218d810e521dc42798cc70dbd10062608aeb1b9a2b4c2d080c300fe28fc53f808110822474563898d0c7a3b7c1fe840117b63b8426c8adb116a1db45e887810fcd22d6577884d159e2b7c43087ad19b6393445a8441110d336e57787ad0d7e2b8c6a487230de227945148a031b9126360618ad315d62b9c2608d270c0e2aec2f88a7f0102017c31f849b0a3e137c7248ae30b063b546a48d810e5213cc66d898c9a4f2b9c6e68ad30b42030c03f807d147e29fc2f485e71b4e225c42d839b08c6349c42083fd1de22f6a693cae71b4e373456980c30b42020453f88930bce215c3818d269b4f373456985a101862b9c2f384c10bd203c45678a3f14fe2bbc7568e6b022e2aec300891d10821ad45e78adf11762b6c42d8857192621243d683af0e362b0c37880db13ca07546d3812a91eb287c47a491d9db63bc448e4ead9d5a2bba776ceed145d3bc624d863c9d5b2b1c0618dcd15a616845738aeb159e17a42f384c1109a1104078885b10ae0ebc38d8ead1c921bfc57188410b0617fc25b832309e60e3c70ace1513213ab638d83af158e213426080f100fa29fc56d8ef102360f541eb8ac3157e0c94119838f12b6282c4f586f91d7e3ab2778ca7f0102005c26f47638ec618f272ac6b70e423952777ca1f1319257e4bf895e9c9337342d080c300fe017451f8a7f0102017c26c8e4910822f6c76f863d0a3e1e043df876703fa0aba724c6ff0e123922776cc010de13bae00b80c11b9d3ba643088869dcf1d8c2054ee58f461e7456d86c915bd3b8e771844115dd3b8e2198ee18186225a76fc07d00b63b76063816c923b28fc53f891c9db701f402d8341068a05b276cc5a10bde045c1a083431a82146c00d4ed780fe020442083a1073e1c6444b87e49dab1f444494ed38f321d9a768c0c108093b3e3e388929d9b17243788ecb980226ea764c4df002e006424f8ec786962102762c0a1013e1e643d688150f022b7a761c42308c53b0675389789d7f028404f8799102a22dc3c08adb0f5a2b7a75ec3d7157d3aee5178eb9941628246e24eb78e3a212467f8e2b11113ad62fc8e369d6738ac4424eb1848a1c4a757c233008209b2756c7a315c53aae26c85e69d53200c753ca0b14113a962658ea38b0613ca750c33b10813a7e19f88409d3b26c4634cc6906c53a6e21d88869d331dc47454e978f46132c74acd2111093a4e07d83b91c161104710838e9d23005400c85aa9d1f2f1c4d44e5b9cb611e2746c40d10e13a2e35c86e09d130e3c603838c91af235c03d4e878e3e1bc2742c79910293a0e67286ac9d0338b41c74cdb83aa336a4e9c9d513a539fe00b816b1b9d39f641f851b17a2100431e4e7b83aa382c3568e799a2e272a73bc831071939d63fd8e73944e39c65148a029cdf1f9c3b24e6d86761012735c09d0136044c734c3cf028d399e39a8abe9ccb1e6c731c6bf0de131d60788c749cc31cec42b4e5f864a0d8272ec14b0c35396e206876f10e1396621988949c9710cc72587fc9caf25544f2838d0de610cc725c7991129391e70e88409c2721141098c329a4f127c26f48bf9a4e2552061c05f00b6030c45f867f0ca922fe70980c3159e196c02f805b15de19542d086251c8e2b8c725889f117d395610986e4917f027c0508781102a1efc56d87991c9e394431f8e55117e289c4468433087611045658ac7068221043af840a9cab1c6c4e589d915ce))) (q (q (ReplayFast.packedGroup 6 0x277e01d8cde936331a41d087810f8221c444a8e8f07e2303c3b480131aa525566ef884518d20e844aa876f10de21c431f840d17d63abc63f8e4d15462a7c5538a971d9a12dc2c7873710b2215c1e685f1151e16dc42889b119aa275450c495598d20e844ef8eaf1c9a358c01c803b08b22552757c7cf1afb116c44a4d63908a31fc7718e4c93bf211463483a11dd62fac6b185f10c0e21cc43887370c7e151442c8585075e0f3475789de98d31a1c60449df9d7a3b8c6ef834d011e067c3448897112606fc3cc8e170b1635f44ef84b70e3e16dc5a98aff1362036c2078c689afb3af45a68b61159a2a5452a8b6316762be4207886b10a235f441c49df9bbe12dc36f89df141626bc2db85b90b1e036c57e4ee39bbe2a8c54f8aa7152e2a3c38f8d9c9d5f0c6c3e788169ac73bac3038beb10e21e043b788730c7e0e846b187c71d9e1cc444a85d910b21c4438b86cd00760c0c1cc82549ac721146ef8d431dc63bc444b8c0918fe358c6a184611d5d3b8e3e78ee311293bc634486871a86377c63f8d63811e2a7c5438aa7152e2a0c6b18d869dd72fac43887810ede21cc31f83a1187e215c38d8737100e224c44a867f0d0e1a244228ee3011e2a8c54f8a87154e2a5c10986bf0bfe163c70c4ee3908a117c75e8eaf9bbe380c75782130dc2277c50589af081e3b865a68b511d9317fc2c78df897d73a3c3e787cd0f820e842e18beb1d9219fc2d0864f112e353404781bb037e18f42f78edb8936147a764cbeb03363b2403586549d9b1c7c7668a869d932fac0cd834d0859386625b8c2297d70e8474787cd0f9e31fc43782db0f16201c6a4885910ae0ebc3038e1917d53ab623088969c3319fc2d088970c6e06ec0c68ba898ff0c8c19383251d592fae5f585f10f8e103425b8e1916fa2bfc2c7864101b63a742db4809901231fa747c40d0742224c44a86870d123b2442c88570be2181c74783cd08c60be476cc811102e1e2c2c24e8f875e0d341ec838308be3a3c0478327150e2a5c54188471daf01040ea80db026233841b14ec98742225444986870d1219fc206871b0e621cdc4068ec90706117c747808f064e2a8c54386b71d9b0ef47138a969d93103423182f9102a1dbc3c088451d5e3af6193832516713abe6ef8e03077a3aba701ce0316193abe6e68e2716c5380e6ef8b17162a2c645888d9d90a2361e25b8c310dbe2fdc50b480d901a31fe2c2853d10dd0e862e1805b00ba027c05083a11c0221bc439840d18fe2b2c6c38893112a22dc40b8737085a170c1d0887300fe01f453f8e0308c621542ed85d306720ea46ce88409b0f1dbc56f86b90f8e201c56d885910ae0ebc3038d8104ca2b3c55d88430e3e1b9c4ed89df144a282c491894f19962b0c1e983c9157e3abc5634c7f8b860e84439840d10de1dbc7008adf0d72108c56188451b0e201c42c8857075e181c6c08265159e2aec37380db18fe278c4a983629b0f2114050809f112a22dc40b845915b61c6c39b8ac7157e0c941d88dcc98ff0c94193882b106a0c8c42387990f8e1f343e78ead074221bc6c38adb0ede08a425b871f18fe1bca756ce8f1c9a00e401d8be5151d39360478c0f1c993a3e5498b39011e39462308e4d8d12225a70cc86f100e21641d7880b0ede1f1c3e08ddf108e103438f84b71c4e1b7c4ec89df1452282c4a7836306c2036c1018a8314862bc402383cd050a2bd411488511cad2fae6a48beb1c3137361098dcd1c253926557808e9c3706fc2f74e198f8e1f046ef840d069a1f3c3e6879916be2da45b28a9714ae2b3454a8a5516c6023c437819f0d121dbc4038cc3112e216442b842708c206fc1d78607169a2cec57c832710a235f46cb858b1c2f3b242f74dd3802e00647634d7d8e3e214450b8a11141628a44ef89eb12921b7c37886f306c612ac2648d7c97d71f1c3e08ddf1a921f3c3e6879916d22d9454b8a57159a2a5452a8b63011e213c437819f0ede201c3c58cc310ae05cc213818d0be22d34193886917d62d842ca8dd297d72fac6f4c6370c72128428f4ddf8d6e1ae45c44ddb90a6365c70d8e0a99df33bc1364dd39072285c5098a0b144a27dc4db87490e9619bc2808291052a2322469ca2111a5373662e83609b93125c28f4da78de231fe63f86de9b4b00a40cb8cc29a9720e470d85c89a933504422884311b935064218b6a91bb21bc4398b2714ae2372693c7c715c534260618ae699b701ec08188d913fa23b2665c32706c1308e2db8c6f0dc92f9622c83ac97c3213c766498d98060e32200c71d096e13cc63385b6818718fc1d08acf0b1a17cc06189e7144a26ac70c40c397c22b8c061840115b626341d0884f0d6e1c742a84be195d62b3c2008adb0742210c5f28e0117c2305e6118dfa97cb2b3c42183a10be6100456d863f15de199c6ae4be1959e210c1d0858d0be6100456d863f10ae1c6c25b8be51bd12f6e1928bf4979f0c5c4024bc58e3a1b7a4c6c7990f46224c577495586820eb2277ca291789100620080c31daa10046e686c915d6255441f8a3f14fe2f843138629144e2b2c2d483a1131a170c03e863f15de212c3338e5115c6352443284ef1a622224563843304a2305a513c2ad0ed621b420449559b9a263420086c90742170c061863f1082255428d863d1dbe0ff4770885710b2376c6654955959e210c2f9858d0d92) (ReplayFast.packedGroup 6 0xa40774321813e0c82113c02b044d075e04e81d684b300ec12c425d8076097212bc03b04ad12fe01684be844b00ac112422180560882111c02b044537260148ee28a6f14dc6e444bd805a12f2796c21b043e0ac2795c835065e085c37042c985920c82794c65d1d693c9e1a08d969e4b07541df847a9e47066c32c8f2180d610c278fc5190ed53c7626d87189e3739cc4434f198ae2158c40b4f179022159440c4f158a321b243e987649e2716842f34f1199ca1ac24fbca0b13ed3c3e3ad863a929b287c4a649f3944a27ca786c18f08093c2e0de84049e131e0c3c2806c9e0f0a9420148d391a601ea782c2cf0561398e2658e629e070bc4177838c9e03114c77fc66d1111233e02c89c9119d3bf63388efb8b2a172277cc8330dbd28265048a0b13a13bde192885301f60ed41c88e210ba1393672685e69deb230c453c8a7000d3bce17282e307193bc641b8e0a9dd71dc45b24ee38176062c0764edb83e2089276cc1f903ee100a768c79909821c42766ce730ff93a3e35388049cef18fc3564e7581f62be2738c85104721b0c3794e578f5a2212726c65b1109391e1a48ed09c3319fc44c4e178b422102706c7fb13cb39c44f24e038b2a2d826eac40b080606345ec479180f6234c460478f8f1e01ac3c840c98192391a6cec6b710921e8c3794d9784960e924f4ca1f13d21bca6b5c72b1bd5358e196844b07d135366a6884d10a62dea6a6cb3d10962d2a6a4cb9110962dc266ac251075932ee03480670f25119e31a82db031a3054036446588ce022423249b587720754705847b197626d264ec67b1111322e73a8bc098ff1b346ea4c7d81f617f42e74c319dda221a607c6f913d727a44f58a1f141628b44ad8e77110d2fae0ea812a97c70d0442084030812115c7064bb788ae3092509c6650d6215342e449db80d201ac21649b1838611a24d5c5f31bf925561be8379032e03aa404c53f0b0911d635b8d6a87430e845f58955136211d401c803b0106021451c8a8b188220344048ec310e621c43b787810f1a330c0cc8a9714720044110884306fe0c8c771480997d611d45518039007625545458c41151e203454382330e4e214444a87990f822a9c35f86f313d6282c4ad8809100e21c42118a93131b0edc19688dd886a0e32404c8950f322fac23a8aa3007200ec4aa8a8b18822a3c428880d150e1c9c3e08aa70d7e08cc37989e7144a276c1d08c691012021466a8a970ede26aa406c737191911d663483a118fa31a41d0898d0f9e0be476c8737131a0be43e783a118d23b6440688150f021dbc38d89b112aa2fac6ef847514c62cb45be8cc3085621cc31f8b63108612dc271c58f09c511d61d08c6917d625544c687cf05f2117c76c880d102a1e046ef876f0e3611d440d882910a22c8c5278cc3085621cc31f8b3b096e138e2ff8c9c88eb0e846348beb12aa26c44c687cf05f2117c76c880d102a1e046ef876f0e3611d45918a4f16862cfc661842b10e618fc59d88430b1e17fc6c38323191511d61d08c6917d625544d88c0f131a1f3c17c8ed9101a20543c0871b09c6294c5928b0f198611d42158323106e21cc31f8b4d0bfe322a271c3a118d22fac4d8898d0f9e0be422f8ed9101a2054196847509c51396509883889c71e043b78c7e88eb0edc1198beb131a0be43e783a1112631a476c880d102a1e046ef876f0e36196c22f8089086625541c68e5712b628a450589d9139624844f586f71356237452b876f1986066c260871b10e618fc0cc8b2708ea1b8c101838106fe21541ea883f1ab217aa23ac4e509c6139c35586a908ea09ba4d5c84317e1264635f8c04931b31a41d0808f037e1a245f5898d0b46137c2f685f10b1634b42308c0f136225546ef89910e6e21641e98b2d165e2c945918b2b164e12dc4288641108616dc5f18d96932331a41d0808f0d1234b45f58ddf037e26342d184df0bda181c2f888930f32118460784331a8626445a68b6316762be458883c3065a21441198c0493230e845f58955136231a40478689112634b44d589911a86096c6ef883f0b1620ec40488431a92201c438819b0caa01940358bb7056630c41004d499a8621641ec8c8b19ab21c440c8429063d322e4218ddf10da1e2c32a819906fe30c61018e189357350c6ef886f10e623746a4876f100e21641ec842b1986298c5338a53149e297c1968d9c932318fc437887311ba201c42c83d90856330c3208a5e931b1a244498799037e34b423083a118d2303c21989b117d6385c2f485ef0be2181c26084df093e21041918cd510e20dac42c871b0e6e21bc31f8ddf1a9a26345868b1516322c4442888430de2322c618498d935626344218990931b2cec1e1898c932312dc020899109ed26ae57a83b7131926464c58991144a27544d589ed0b6e20a43784d4d96c62df457f8b170b1e210c25b80410b6e337e63384f699ab1e643b7880710b20ebc1e98ddf1a8631fc66f898d16c6335457f4cdf96762bd466ac843096e010436f8cc709ed2636428898c98ff350c58888431c052636119898d0de126c663483a10b8619fc2d08897112634b46a687cf011e06ec0df86370c7a17bc3278eda92ab2fac63483a10b860d344aa867f0b42225c4498d4d181e1f3c0478461037e385a4aacbeb136225525f5cc6907421f1c7678c3f0e62225434485d90e2e)) (q (ReplayFast.packedGroup 6 0x84c2c78f7f0d761af46fc89a9136625ac4a9861b0c32332c0a881570a463da27bfc58f064e20e44a98a7c9efb19042c78f78930f001c4c34f7b9ece2dea7bccc651bf13dde7ae8b871ece2c527bac76f1bfd3dce1938c65199a13941b28ccb0d761af406e80d5082a228c4638f718c9612e42db4f6f8a1622ac4cc4f6d965619745944f6b96c219745af4f69882a2f2a7b3c43b14fa32544444f6591fe2ee27b1c5950b9929f62078a7c9ec321944318b509ebf21947984f5d9eba19843338b6e9ebb2dec32e8b869eb70cb41c64f319e723cc214fc29f0ed13d66343868900253d5e1568dd49eab16042bd88c89ea72d5421a83e89ea306f40b74f4f86020c141004f4d849e1c627a5c2ad1e121d9a7a4cf090ec93d1e04685691e8b1db451c82ae9e8715b42b484a49e8300f401c85ea823f070408f4f3f8ac6138279ec1d50d5d36ee35f88491b753cee7988f391e0221245a04f398876222279bc79b0e913cd60de816c9e673cac5cc4f319a4a2ce2797c9c11e571ae436f4f01909a112c4444ee38b06010427c4e6b81121a4a6e6c02b00520df26c3c6d10d1f0cf4420468b8d1e022c3454d5d810e020c3494d518382047267fc82f106217347108390956f07040904ab38d961c42557c33d108207d41bc4aab86f60e0419e82208093026c02441ed865a1ae41158207052e0e440f6895a954f2a8c58683b915e12a8e1e183b715e92a7e004800b06952a6e57e80fb167d2a5e08b83a695270d2c01c803b07552a3e034816c951700ac0148380950f00f401d871895072bcc1e78b2294ff0df41bd82d7044129f619383bd04260d82539c435076e11e252fc51b094928e63b282cf0ed928a64288a28946b07541e1848094530cb421a83b704660e34513ccbd08f128961088c3294470c947714a219086361a50fc7211b9911d64218474943b0d1c5134a1b8d96354250cc5f51ab9285e38e8cfe942b030c43746fb90921bea00dca6b0035282e52d8a0a93fb295c4fe49d5949e27524e4ca731391271e53789c6938729dc4e149c194ce27024deca4b1379269e52189a6934b298c4d249a3948e268a4d0ca531341267e52f899e811f28fc047499b947e266a4cbca3d132d00de013803692e300744b84a11805639aa164c2f5059101260138048808b009c0224047804e011a021c093005e010a047ca39011d004e009808e80230044047400f801e023a00dcaab0035282e54d801a93fb2a5c00d49d5951e006a4e4cab30035271e557801a93872adc00d49c1954e006a4deca8b0035269e541801a934b2a8c00d49a3950e006a4d0ca930035267e54f801a933729fc00d499794fa006a042c0850035020e041801a807b00f400d403b8076006a01bc037003525c651a801a810f021c00d40398072006a02cc97100b1001e4b8800691cf25c4473407b939201ea457c9c9115d23be4e488ee919b27f446648b193fa22c2456c9fd1159260e4fe899a928327f44a04909943a2422455ca1d1155246650e891891d7287447548e3943a238a462ca1d118926065118996925f288c49749179446245a496ca21125924de50f8936892b287c24a4905943e2412272ca2509c914ce5128532830f28940c3497f944a270a4b1ca2512c5244e514891285e728a4179496b94522702163c97f058d237e4bf88de835f25fc0d748d992fe236205bc97f016d251e4bf896a91f725fc47d455d93aa1572485c9d5121525164ea89c6927727544de49079416241a0f6ca0b03d920e650d88389273286441c4937942a20e2489ca111071244650b88388b3f269c2cf455d934a1572487c9a30ab914ce4cf8532921b2684299449593021252485c98309290cde4a383369213251419b42f392760bca163c939058d241e49b82c683db24440f64905921e07b246fc91303d906be48681ae91b7242c0d74187920a061a46cc909030d23464838186816f237c05b407b91b601ea466c8d900f5016646880589197232c02c48b1919a0162003c8b1000d22be4578006915b22b400348ab9156001a615c6d118553a264288e889dc7208c7954d6790d2359a607c851181d100642184009b0f1ae46c34d1190c2344261dc851187504961da81249d27214c7494e278e5a389a718c84d1c6137364228dcc9847210c6114da78d6e369a23ac71f08e935460098d5098c7226c6314c4d909e3132603c031180d2ffe0198bfe8193031c0644e7f8b5239fa6aec8431ab93b6e4268f0098fb214c63e4cff909233fa6c9c3bf1b25357e4328d5e9a63219469846fb8d7e1bea6cec71d1b392ede01e8bb699ab0d0c66a4cab867632aa709c7211c2535563668d549b2b210c6ca4c2d807a30b2082c03102090c6604b831881c300840704bc190ca2f0210bc023042d041e0188106820700c4081423f806608fa11ec03304790906019824089a700d42694c278d9a309a021c01f0085037e01080de9cd70b2c76d42c9813e0b22404c0a1101137d63038e6a9ab31cd46fa458780723562270c0a10b0d137601e84dc89bf00f427044bb807a137a016c02d0975012601b80488b1302842c4458581421612075c02901d503b601480ec863f027c18f4045806e01120ecc09d03b1011e01b8046985f0adc6174c25807a309208dc0390235047601c811c823f00e408f425b8076096a12ac03b04a9048601c812081df) (q (ReplayFast.packedGroup 6 0x17c43038b130b1a24dc2e485cd03d615642488f72928328cc45e8a2d129a103c21d8a85148a2af43078ccb0a66085403c4359910a28b44dc8a2b12c60d6422789411ecb0ebc193840f077e0fa457881a510b617c43038b131a3f16342e6494186b2113c4428a33117a14ce20784ff839a11ea1acc885145e3a9c5158963148e2afc1938359056a10545ef886f0a660a4427f8b190f023512299c43b07cd13fe3b782b705221ff458c878116350d6644283590e36252c5428a45157a183c03cca2d129a40cc51988bd1456258c193843b081e3d9423c83e907ce332c1b18079014e077c0ad8901120622ac4a088b109620c6432584ff0ef616042994359910a28c44e9902f06b2193468f4fa38b1a24da68fc3af03a6347c3564359a05e22143078359075e28c44e98a2b12c628b44a68a45157a0c9c21d840f07d20d9c053815b10b6240c2f88fef11610d6681783af110a28ac4b18a2d137226b45228abd064e0d6c1ac843b077e0ec41f48af110b617c43038b130b1a37642e69025015a3e8a817c885145a25345238abf206640bc665840d10e621c43288bc319862c646888b1aa0670c9c20b903181ba0d8a817ca2b12c628b44a688bb150a291455e83270c1e10ec2078f6506c60fa41f3807901aa077c0ad8903126622c46ca829a9ecb28cc45e8a2b12c628b44a683270876103c1f483e706c611e4053815b05c23d927b7cf6f10ca2db27b7cf6f16d140b6009800f007540ae02084faa0531dec2c087fa9f57084c3714f6f87ca2dac5b68b111ece199c5af8fab1edd235617588d49f570ebc1e0885b0c0e2be27b7cacf14ae3d9c32d866716be16842338bdf0ca2193c80f8977140e28b47b7876f1786330c5b28b671f031e746b54f6f90e21034169843b08f23c94443831715f21e645b38607102a3eac2f3446790e621bc23386368b5f3a2c5b243e59f1616bc59b8b270bfe2c9c59586410b1e19847b7902911120f947c050298c82409e2c78f929edf19845448a491e7219042c78a2d145628c44d6893712fe274c2db86bb0d7a1ae430d86190d5212e40ab854b1edd408e3df87109ed3251c51945af9ed23e2c2d78b8717462db4320858f16420c9c10990231612181c42b885b075e0f3c5a5843514fa103c4a48ccd122625d435b8479202b2e4418b8731173d16be7b48f8b0b5e4052812c64d0c9622a2810c3650d2b20cc2d986e48b5f3e2c81090270cc22d845c1866115aa2a7452e866b0cda0c9c10985af0d2a408c57e860710b60ebc1e78b3f1d3610ec53e840f12922f1c4b08913071e3c0c1f486bb0d7a3dce5dc80ad114d1a562d782130cc22b5454e8a5d0d2a1a6c8128afd0c0e216c1d78f73087625d46bf502584262b5454e8a5d0782036c7b988f31a8d16be330865b064e162c2d7902515fa181c42d85e9075e0f3c0788b3f08760e3c6478a7ca04b084c30083c101b6409262fc4b70b7116be41982130d2a1a6c2d885af20522bf4303885710b61c6c1d78c5ea053084c1e0836512a223e46a350279f163ce2812c4b706ca31ac2dc4747926e25fc3a386189eff3dfc4e75023878231b606d8c6d1aed4086516901f929a29f280ec5910b26228a7f7c64b1fdd406e51688bb20331cb461b50179c722c0a79ec5831e79405658e8b15162219042c790149aef18046bb50158cc22a1452283270b8610ec2078889145a28ac5198959126e258c4bf88bd07d20f9c30c8f2502ae05540f5849315e2229c30388e910b604141d783cf071e2c32809cf5b04662cb461f8b31062e29cc808c40d10e2403e3b78da0a01b1674455500b8b062cc2804c77f00b227ea803c48509a5401656c8aa11191400e51a8a7316120f3c5a550018b062f3a7ffc1130bd13ff63628ffb8b3613927fcc231045a2eea7fbc5750d513fd62ba88189fe715d440a4ff18c863fbe2be86a89fdb2c747dc8b9a9fd70c5c23c4fe982260e9a7f3c31714693f961198dba9fc716742cd815517753f862c18b929fbf008401183649fbb34342db4fdb93a61aa27eccb9b0f3a2e527ebc86f1fab21c460a8fce9fa725944e28d6707cd3f463d18ce71c713f3e0cd86549f9b17247e5ce791d693f2662488849f8f19042dd4fc599e63c947e1c8bd14653f062bb88c89f7f0cb41db838c9f7b1afc7ddc4cb17c13ee618b83bd08f13ede225838e9f6b1afc3d68fb389ca3ec651588849f5f15bc26e4fad8eea22a27d5c5610b090c3e18788029f53113c22688c881c3038445688e4920f084420883130522241a747c63f10e621bc206876f0f022cc439583171d1e11f27d3c3cf10b53e960ab8bca9f4723a40814fa18b0613e27cfc43516953e7604c80950d613e6e48989a91bf12b5e56b8013001e00444cf4f99862e28a27cbc6b70d722d8c3e88b649f2b0c9c2724f939efe28b27c8c58d145a26b43208df89f1f22ac4804f8d96da212c5af49078ef2241a7bcc3cf10b13da67c58f5d1ed22cdc5938b2b165219042c78f789f1721944358b869ed33d747b48b6d1ece2c427c4c8eb11ad3dde114826e9ed33d747bb858f1ed22c8458986411ef317cc7bc8a2b1e713dee305885a9ed33d747b485f31ef53e1e7808f8589ca28aa7b4cf5d1ed23dea7c1cf750dc53df63b7886e9ed3163c3208f7d136e27342e485cd0d521ba41de8f689f03186c4e28f7f935a37e27b4c099006a) (ReplayFast.packedGroup 6 0x2cd44328b0b07c22ccc21d8941075e0f0c1db8af316463de4827885b165217c4333858d19e628b45178a33096e26b44dc8ea7117a16dc2e4863f1d1e132c439886f165a276c16d87310f252506432872d128222245168a2f146228cc4ac8ea713a622f46888b290bfe402c57981d519661ab2688c5f30b1a1cb44328941111228b445d8a2f1d4e28cc45e8a3113a628ac4f989b9124a26b45608a89149217242608e5b0f323444103821120062cc418b87ab0f3a11e423f8b2f082607347478f550d51400e5618a4b200621c4437863f17be1aa41698ff2a00722ec5608a8915862924525876f0f02330c59781730d72365436f8937118e12c48204d118f32400c59883171a221e8c1358b2f165a08a4832c6c90e31396e4dc858d0b9226b445d8ac11512292472d8b312006081c108906510e221bc206863f08f611e435489ab039a074c186854d09722322832c8bb15822a245618a4914961dbc3c08cc3165e05cc35c8d950e92231c36f8937090e410619a88a29cb70c5c72d8d6aa0074104437876f0f02400a809c6b9165d402e827860720262c8a4a0c8651586292c32d866716521684233863f0ca22f7c4a08af303aa4194300897320163322832cac3149611fc23d8317081a2cc46618870a0171e648328871081a0b4c23d897b13a61acc2ba88152015419e59887a3165941963c4878d1d032cbc3ce8b3092832b0c52585a108ce2f7c328864f07c2413c3038941164617a43cc832d178203c4740506381b204c2830cf170b09417e25b84f6895b231c25688a6a0bb26045dc505b8d7a1aec45350039d162cba7b7c6671a3d01e619383e51ede01e458f8ba520062c1c1e0843b1f0541662c88593114d415e4a888f918f2253c4c78bf701b6180402084b7205e351c35384faa097234c5dc88d71156231c81284aca02b07dc1575003963e0ef44328b1f064e2e8421d8a7d1292333462d8cf311122de432d85a10c0e17a46448113169132264ab8a2b071e22240788c8880f33dbc1f2807910ca2c844168ed7877a103c0bac3271c4d01e603c8b21077a0c9c76b817516123e0e2078f7282eb3b5c5908ba315da2ad453a860f20062dec7c18b4b14fa17cc2078327129225446668bc712c231e44ba838f071a0fa4299847b08f203fc11581750626412c0ad4f83a0062dec2f98f82a007103c1938607209e215c42d8b4b14fa25246668bc712ea0e348018233202941562c68b7a9daf2e8c76b85f30c022dec584904f1f3d3b5e5908ba315da2ad453a83271dae2dec2c690551612036c2078437087207541b1894912a2333468b8c7913a625d46ec8a13146a193432588d30626231a82acb21174610d45a58f83879e21641098f82a0a73a746ec4f838e36103c665894f12a22fdc63c84b71f0640ba828c91313b21b8276bc327081e10d45a5904f1dae2c22827c6071f4d41360ad83e8a097240448188ab1162192c256441586860d144e1407980f22c741de8414a093094426d902ca08f12dc2de50458126025c13850438d722e52820c63f205f12dc39685b7106630da7f6c2e705de09aa245c48b09c924ce4698bb9118e409425c85b8895b164425685b6882b01e458e89330cce19ac336865b0c1e1054193843b081e221c7b9902f0ede29f450f8b0516ee41045a38949199a2e342d0811312c225d42f783e91fda136426d814b0f021e2c6e7502f864e10ec207860f00f22c7420a88870f3224cc333866b0cda196c8218ccb129233344b0897507d20f9c23d8479029605d4175809506160c5c1898b9b14da2ab45bb881511a61684463863d0a4240ba821c07904262c72820c327155a2b948208949178e25841c78f89015a0fa2820c32720660d8c06a8aad15ca3e2482089569f130e3c7818f89020941064b183e911aa0f9a817c55f0b0924ce30784151e71153e2a786a8882b28b44a6841520660c9c7ef8a33117a28ac4b1843b081e14cc23c83e907ce332c1b1830d03be03540ad8aad1202240c455893306b20a6a03cc079077a40ba81dc8bb207d40de4e68e38a06b2b1c55d8df515a540be03c902f04260c9c1f0903b2082196c3338883208640d44b28977206e21cc2068ccb07d225440a58c790c6e162c23d869f0d3637e281bc76f0f320c9c1f0864f0ca2103c7928479143e0c5c8228a6b206e2f7a822ccc314b6290c5318607187d410e1f0903b0f320c9c438886f081a276c3288ccb085a252466682d3059a25844ba83e90296410c3cc90379e4a11e418b9036a087204440a87310b0a157c31e87690b16377c489504180f2084c81a8a2d1e7140fe25b86e2a07b12dc4d5503b80b60174061842d10e530f60ad8c3d053540de0318b0312822dd2817d02f206e3a6a81cc6b916e540de5169035929a103c665502f842601e2362c6071485105620a820f19950d662c886c5126d01e61ac8667162601e41d7885b0c0e0efc5784079957e291c1ac865b0cce2c4c2d0846717be1944327832707c201e43cc8883081e25045788f7381b63c947b2ccd306c525062d086070bd2179c088810d02da18f42b3849b0a3e3d045e186d105461d9a03ccabf148e0d6432d8667162616842338bdf056a19b45428a45157a183c21d8079110d0d665428a45157a0c9c1ac843b081e22245168a2b146626e44b188bd07d20f9c79282eb15e225041d78f6510b6))))) (q (q (q (ReplayFast.packedGroup 6 0x26e44e98d1f01e204fc0e3916d0d5a19044cf4f91a2ca29dc52d8a570be6396c527858d0cce0c8c7498a4300c20034005800907623e444cf916d22de21bc439876f081a45828b7c83f156e04840dc8636a2db20fc0eb81b1036e18da7c9c5f30b1a3e4c6944f918be6218c7c88d289cb7296c8b28a770cce212c52b85f3064628dc0148027001a002c00e800906720d044de8a53108e219444f840f087601e4679908d079a28b45158a31148626e44b189d31a3e0f9c1f480f11cb604fc32081c70d593ef67de8a66a2d71f4c7a2516580c60184439916506720d04216516590e61034437876f14b6295c2f9858d00c200340058009149e214c8b5836b06760fbc4de889707622adc0db9161134e03ec0ea8e0b22ca26fa8b0c847064600a4013800d0016002409f83d71346084c39684b706c23174371436b80c200340058009153e0dac8ab9161134d45ae439883f001a002c004865b0cba224c44b899f07de0c1c31b91698376118a8b2c3b906460034005800911f6257c095838f01b610d4525833b1341458654f8a53149e0c8c006800b00122a2c42d840d0be210d41dc91610cb6459c8b28a0aa2cf0034005800910a603ec1c7895d1276347c4fe516583aa196c006800b001219fc1d0899f14ae006c32088a11e7a458e869847aa2c3293c54f8a8b14a610d42068859064620fc006800b0012224c44b830708c6022c0df915f141617bc38184baa2bf0754449879907721c6c006800b0012214c07d838f12b62564600897708f622845358ecf1a5a26947318a66a2bb06d444b515790b600a4013800922ae181c55b813f036f06dc0eb515b87aa454c21584230c7e193c061806d0012009c0148dcd14ae294c19c885b149e17c4303884314b612dc2c688530b6e26a462d915514ee455c55b868522b3075c09f51579126225c1838463037e06d409f5155913e199c7af5153951621cc0618bdea2a3228475a4d71909e35c25dfc79b177d3a2e10a8e8aa29f213c2e78ecb9d961bda8a6cce309f131f611980fb109e132c393804118fa26ec4df8ca111f6257c137812f08e20e4a8a5c4cf09a22eea8a4c429085601b28a3c38f228b257c41c5143886610128a0c58d0bee438a89fc18f081144f620282cd081544ee61c86f2a2730ba40f18298a26f39b420482ff1e0944d639586b90f3a1b7c899cd6b226333145024e99908a1ae487b8e98a25f22ec4a686e1225b20d41b0512b913a357c7398d6aa25311642015127908612dc2c79125a1ee1b7a891c6bd065224da5e4c20d1791408e3649022a2431af419484e4a23f0f241d241ad806a22a40d6511d86c631ac2dd511b8d0e1f6c44c51198372046a88bc6cb0d9a27020d6c557035a2ee288ac38f05da0e42889c24b079a0a1a888c0cf06560d8a5eac6bf17a93d1641e8f44a21f00440098038a21b1efc389510b8132024c27d45af8ede1e042d751098b1e186a883c1df05720a6a74ac7a9098e3a52835c021003e1ba47ef906b148144162de910398f224e26b6c3bf1ad9440635c8936999333244b950ff85b610b287ec72b1d3143ee35c8e269d33084c74c50f998d616f287bcbf7122143d60178033042609b2879c099012e200a878c865089a1eac44350ef84264112876c4b309e543ae35f84e4a0070c9c20b900297a72f4c46350e989721dec7d550e78d721dc436f50e58966191c2db50e381b616f2870c5f90996437e37888330b91401e3029006a12f0d0c84b50dd8786075423f50db84663d6a86cc77d0ff9435e361822d0de5421621d9084a1ab132c27948c5918a232a869c8bd13ad434686184f2a19f1aa40d186b2a19b163c2db50c589864312865c1d303061ab2864c0a50209431e5a28b0317023a3c5ba506fa0de2d82776c7b709923bb468550c58b2e17227aac0991ea9430e68b8988a11b0efc8464e5b9372253420783270be616342e490691a3e24dc24881a503d6229c45588e91202040c1d88e5aa1830f3c49350bf8452367285ec58d0b9142e602090b8a17728c44e98e389cd3044c3038e68a17340ac27c84a909a542de21d8fb9881e3ee285ac6b7126d427684e8634a167193406e8dd8a16316a41a28840a147191485150af887642b62078f24a15715b434850a98bf2160c75a817f0d6115fe2bf87730ff5429e1a190a58da22102851c1510c3534d61148d34a143010427b509f837a032a84ec1bd0c75426e358852b0d5942661298718a12f09341d2509592c625d2803c04109f2401c27d4fa1806a00bc7d050938d7a1aec2988bca91ab0c9c1b183e907ce03540d388d4a12319045c1508fa04a2ee2846c3271f05422e30685e8a1130a343b3430f8f560c3a843c577098e13e27dbc32d1f6d14d629a8584a10b075423d50839586003c0098011137929e6285899d00b229e40035081834a02b40ad44f58aee131c27a4cd78d6e335a83fc011134541f600889c6a0f7258c1f4507993a61ab283bc0a50b32173283ac7ad171941ce2bb86b0a0e315dc5dc4c518042007c628812ca0df2cec57c8e8f16bd41b60898144a0d7254447c812c840b08145e550698b3202b42e6500b9206056a801c0dd06cd3a3e2d086071ffd396e193903306c603540ad4d118b2603542dd4cb3980224424a0c6b71c4d153e33c8d211a1512b6335854e87cb234c2568bb880f30f9403c8b37164e) (ReplayFast.packedGroup 6 0x42e45238f2f0e6a1c6c4d286b70f46210c8cbc4b70b062f046458a2d0efa22ec71489370dca39c48cad01d122a085a85cc6c514960ce4527918f15160cec0308063085e0dac53b884d14a6219444e8435081a2a7c52b85c3064628f451b83b7062e11e4514897712ea25cc4ac8eef12c6316c1c783e9178232d476d90f1015a3e2446b8601130a1cb42c190b8a31f1b145258339149e0cec5298a57001a002c00483d507a6269c4d18435231e17c439684b7232a006c45083170b0643748158c4f12f5465654f918f14ae20f442a84b71086003400580090d8a292c1e989a307aa269c020872d0be20ce4527833b14a610d41d7806300ca3a145318d3b0b0a465426084f71312316c8cb88170e260bdc18f51978f321f1c53b889f1781465641e91938e221c543e58254a31f1b145258339149e0cec5298435001a002c00483d313460f544d383af14ae215c38d8601231e29ac39889a52323010425b88431d0b1adc11988511eb6255c4ad8cc51942263c60086df04de13ec379876f061615d4742518f801a002400586c514960f544d38a570c02075442b871b0672293c19d8a53086a0f4c4d183af11420c5c23f89771dde160c25b902aa31b3bbc27d518b80c200a40138149028a04440eb51898d761af445150578426415c1b24f2f80c6009c015828705160bdc19046c58012002c00689c9153e295c42383230d8a215c42c85f10c0e0ebc4d384b701b646248c58a47079a293c0ea8f2f0e5229ac1d08a770882227c7b9840d10e618fc2dc8cdd136613c447d81309e5f2a7c3628857001a00240058607134e216452b85f1075e036c4e484b72312462c52381d5069a0f341a58a4f108e0c8c797801b0b0622848c68cdd0f3218fc439840d07de3dcc44a844114ed3cbe3628859153e295c42b85f1075e0034004800b0c0e269c06d89c9096e46248c58a47079a293c4238323074229dc220889f1ee61034438876f0f023cba8c6c8470646160c4508cdd0c7e21bc439876f081a1fec1b18953141d462e191913b84261cb425b8847186e0d9441990f8a023003400580090e621cdc4d28e5513451b1654f8a57096e1c6c004800b001a272442383230d8a404453583a112821cc439b8a77081a103c4d289a3109221c44d086b704261e041a08cd714ce293c4ec87ad046644ea362ca9f075e0efc362885aa0232a7c52b84b70e360024005800d1392211c19190110e6a269435b9187134e036c30191890dbe1dbc43788710c7e103474e85b8a313211c19189e113c631e44a983630b8216e28c3c607230b0f5c42d501194ae1c6c004800b001a272442383231346084c18b918513c633144a98a0520220d828c2c213096e211c1918fab186e1dbc419886f10e218fc206836112a231e42ff85b6a0db00a4013906ca3071aec35e8bcaa3032fdc7d54a73862e29ca8bfc4cb177f1afc5df4df3908e16342fb80db1be6382a8bdc5f71d254596109872b062e44bc4bb84789f27214c5fa4e5b829205140d981d6953f3e4c52d8a9f14ee0024005800d1392459472d863f22f6295a8bec58d1ae239e471c517ba2b6216274cc00d0016002438d87310e6a006c74c89a29f27296c54f8a770012002c00689c91f26396a8bcc5f303aa35e48bbcd0d0d593e4e52b85f30b1a01940308655075e459431f8323001a002c0048f93134e210c8bb9179137a0d2c63683cd0426268a8bcc32306723a4c5275177801a002c004833b068226f45f78a4ea2b7210c2f9858d001a002c0048a19096e298c2db873118ca006c4e6889b1d693e4e52b85f30b1a18fc031800d001600241e7915b149e26f44238f93105a0034005800907ae268c8bac72d175312dc1098c22953f296c004800b001a27248b28e5b0c7e01840328ba9153e295c32a86830d0a023c22d88950fba28644d251718fa2225254fce5b0012002c00689c9175201840329171112a15c454f87dd22ea023a54fc009001600344e48e5b175201840328a9f22eb1a1432a4a9f94b60034004800b134a213c72d89c9175245c444a857114a64594191808f0d1a1f645338a5710d21afc2c685f3153e0ce44de884722e7132c6a54a9f94a60c8c031800d001600245278a9f06d6456c8a989a7075e10d48b3517194b6396c004800b001a27245d491650646018c21981c322e2023c346845f149e2a7c1b58a5722b6454c2f989a7075e459a8b8c06100ca1a0c32a516f89ba1c625d4c06300ca224c44b830722de2ea43e887db0f8e023c230836b0f2621c25d4d16f00c201945d48654a2df225c449830700c6019422e83ef011e21c43e687d70f25459641f800d0016002432d86670cba29dc4cf8893112e45941838ba908ba0ff48b8808e9753224c44b8307107e28fc031806100ca45bc230808f175245c62b5863ca2df225c449830722de20fc231836b011606ec43887e30ea618f28b2c83f001a019432d866714ee224c44b87d10fb61f748b2516f907e003403288931a5a225c3e787cd22cb147c04781bb0c79396e006800b0012396c4e44941801a002c00487310e6e26944a089a2a2c312e42588bca9f230c5c4d14bef8be616347058bef1aed396e72d916514ee295c52d800d001600248b089bd108e3e428b0ca570be6293c2c6866706463a4c521889f109601840148027001a002c004833b07aa294c7af8a2d1462)) (q (ReplayFast.packedGroup 6 0x81261dc2f3148628fc52d8a6f081e293c21a83e110a60c941d88061001a002c0048f5b0452455c42a83d7134608cc5318e27234e1ad43894a3f85e6290c006800b001247dc51f82f3148604440138029028206d403081b71876225c53b501f949e0ec41b5800d0016002423d8d7f081a477261dc2f3148628fc0888a57001200340058061004e00a40a081b70bd216844cf86410b16071c423819f149e0c941d88a37003a213444f844110c619846928a2d145628cc4a68959126e25fc45e9031071e0e340f38619221235fc24980ad1f1e056251fc00d001600244fe8a4f147e29dc220884d00c2075c1798a43064a0ec41b58029004e00340058009187620b44318861133e27042d091e50c0e21048c581410d920f5c07889a513460e3c390821312ae3d466628c369d331ccc3894c3b85e63a64004800b001a293c51f8a770882227c426806103ae0bcc5218325076200a4013814101e20e3c4ab8959145a2224443865b0cc2267c2d089c7198a0bcc521918b108e29dc527884d064a0dac006800b00120f5c42085e713461ad426084e51ea2270436489a504261c8434a8c3a9ea31eb48f88a629d33290c006800b001247da51fc2f314860024006800b23ee0dac1798a4300c2075c51f91d110821a1c0478009001a002c33f899f0cb6293c1928a3d146e00a4013801d2316050407885e514ae211c8cf86411d3220944288a6f14c60f5c8cc8be91346299c6be8a53086a103c80f8fd29d330024006800b147e19fc4cf919f108e1ad4343808f00c23d44527832506d6451c4d0845b23d2102c53386d306020bf443387171d32271a8a3c325076210d44359146a3eb0aac20551d18052009c2e985e102813e464508a6b074229ba51fca3f1142224c3628a6a947f0bcc52191d100c228fc0328f91081a29bc3038893112e21cc6128f130ca9475646280429f23293c8e891f500c2075c8ea82f31486293c19283b10052009c006800b00123e441c780f1028247de30389c69f230034005800912b225dc23c89c7001a002c00486070742462c00d83d71f2147d64288a632332224a8f9c8a911d146663ed9198a3e30dac53788570dfe21028f7c3d7138d47b653783d7148d47ae183846aa3d30aac22d840aa3cf0ac420451e5801a002c00489c6a3c7214c19283b1087e04041c74205947a28dc00e820f0409082620c820906c140c6423841b2061478633c84c70b9135fe1d884351afd477e3ce8ee8a3bb10144d05093947a28dc00e8dfd0dc6424c37251db8cb6224a0d9c029004e00240a28149036604828ecc73510b90bce006800b00120bcc4e351d7896222aa8e9c431080935e643386bf12710bce006800b001227240918a4f064a0ec451f8061001a002c03280091af2282c52b884723aa0bcc53b83a1003622847b9908d081a268443986550b4219fc449889708ba309408d85ee85e70024006800b1af2282c8ea8a570c02036c42381d5149e0c941d8836b147a018400e8065109a227c8e98f7301ee03cc2068419083621cc438863f0caa1dbc2d088410d6a475c535878114ce12dc62f886119ba26a44d785770afa244c5fb88c705e61b9a8ebc89f149e21342c186b3108e293c19283b1147a28dc00e89cf1396275c4d6894d12b2316c45e8365071a33ec23f81dd06220f928eaca4f06d60184006800b001210cc21a8441134229dc44a88970cfe1a1c3448f51011e0c0420551d3801200340058a570c02036c42381d5149e0c941d8836b00c2019409588f311e233345e38363071e103420784330882268453b840510e6225c31286549af30034005800913fa293c07d85fb10a6075419283b1147a007442380db0b1a04ac47988f118ca33345e38d171af20d8c1c791151a3e173c325864d083206b28e8c00d001600244e451cf8e6e0f6274ec0db0bee3a746bc51cd9efa1b7a62fc60318bd472e396905781b6211c82b51c9825a36a41c851c7978e272a8e2c2550e31470e3d988d288a72134229838f03562222779c84d08a603dc1c744518cc2218c444861b0866052c20242f3978e213451e8a37003a407446981dd03be11447798f0305e525be458896ea383130c5dd51bf8d6e352a602c6bf180946f61c791bb991e0d8a8dcc95f0721459e2fd9166a36f1c5c53151b59ae226928d9c1010b9946c62c58840a33f003400580090b1e16348cf4c0590a208cc602836b075e0ecc6e68a4a86d70034005800906d6271a8d7c79b235b1afc7194533887214ca8d5c865089e3bfa67dc7a919f505f623f817d08f114ae294852b1bf905fe8d4847b02fe05ec6ec51a9830a06046ec51a7801a002c00486b90d6e27043e88a62a34b083482c51a3841a22aa8d0c3f5055d467e505867f133d46761888f030ff93a5633c8e94a33719748a851998fba023a8c8c8a903562ee28c7c2ef058623228aec2ab0ecd42e6220838c9d37219474d4f2f838606f42034a9f836e45740eb4a8b81e2071c09f46c58f9e1f34047436b953e1b14525833b0672294c527836b151610cc2258a77112a225c3e787cd0d12023a545c36b231e1b145258339149e0cec5298a9f14ae0034005800910b2216c406871b0e6217c430389a3134a269c1dd919086d71b145258339149e463c545833b00c2018c217836b14ee21345298865001a002c004801b113a295c1918a37003a) (ReplayFast.packedGroup 6 0xf4c4d183d5134e21445318317114228d452b820510ae1c6c51f4129811e292c527800d001600240948c0f865a2a7e4d089c906d600a4015855988460dfa094c08f1496293c1b58029001a002c004802b025210d44d0837f08462722094c00d001600244e4800d0012002c1b580290056023c525820502520df453783d5134e0dfc2068a4f113e228453b8a6b0742215c52d915f0cb6459a12cc5f71c1508160478a4b06d60ebc6e64129811e292c1b58029001a002c004802b04b2255c4ad8959198a3194600897714de0df41bf83d307aa10344d189a708f611e41868317062607240e78a6b040a1cb461f89a5153e1adc4fe8a3d146e007437b86f30ab22ee445484b919ae1b7c103853120b216dc09485be953f210c52b4259801a002c00489c704b2293c1c6808f14960dac014800d00160024015837d07a60f544d189a70466298c3968a57147f0104301897b13a625dc77788f5001a002c00481d5026230fc00d858320560bce2da86b284b3293c1c68a6f040b023c5258a4f06d600a4006800b001200ac1be837f07a610344d1847904660c5c53181b3987e29aa047ca4f011e29dc44f844104b208140d98a33117a455a0d9c25905e6290c0138029149e0c9451f8a5b10a60ec40478a77088208141c780f10282071c8f181b30cce227c51e8a37001a002c00e80091a52223440e882f1e06455c4bb897b129a26e44e98a570be629bc50986ad07ae2ee44d1820f2049081612c8205147e296c0478a770cce293c220889f10a60bcc52180610052009c4ae8959127625dc52b85f31a3e03c454f814084b328fc52d808f14ee199c5278441113e214c1798a43064a0ec451e8a370052009c00e85f104b2295c423858d181e255c4ae895918ca333449d89d312ee28b40bf8d1f23c23fbc8cf888d01e20404454813f1772071c6974c0f949e0c9451f8a5b05e6290c12c808f14ee0814220889f10a60ec40308029004e0e3c078813f038e075c0d88c0f146622f480f4c0f80c2096401482f31486009c5278325147e296c42983b1011e29dc220838f01e204fc0eb81b1038e03fc1c691e314ae163442385f1040a199c44f836b147a28dc006800b003a0024698888d13423c0c202901f081a25dc4a689b906c247842e481dd23812a7e0e3914703ad0966006800b0012271c12c85f1147e296c0478a770cce293c220889f10a60bcc521832507620034005800907ae215452b89a3108e16343968a9f071e0e3407f823314c612dc1098c0f0f3222345168a33117626b44a688bd02fe083c8494c0f8e2e1c4c26086b50d92352c4308a66953f25744ac893b145a35c42e4888d14c613043cc871684b317c451f8a5b011e29dc3338a4f0882227c42982f314860c941d8800d00160024114838d12ba256449d8a2d1a52223441788610f3229bc2e489c107ae21542608c9704b108161798a430052009c006800b00122a7c04481bf036a04fc10291ef04a9081654f81b505e6290c0138029037e04fc0448063001a002c004820523de0c7a102ca9f036a0bcc5218027005206fc0a085f1027e067c0458a3f14b6293c429808f14ee1104333889f064a0ec451e8a37001a002c00e800923ca0f5c52b89a3040a211c2c68799111a28b4518894d12b226e44e9820f20620e348f08fef045e232254fca3f011e0bcc52180610052009c00481d7024211ac8f58141027e023417c8303040b28fc1798a43001a019426e858523da293c0478a770882227c51f8a5b07620d34006800b0012097c39683db10aa1c5c40b89a50036132c11987a3181d023e51f8a5b05e6290c0148027001a002c00482051342479454f8c3b12b62574753893b14ae469c2c685f308b611740478121028204fc1eb88551346095439691d31126196c2b68d71236d474e006800b00121e64362801b1142474618b91b58b06200a8d3d1b5069a0024006800b040a26841b5806300c2225444b91a7037a474a8dacc3b12ba24ec004800d00162a7c51f8a5b05e6290c0148027024205042f88a57112a225c2c691990cb646d261dc009001a002c10289a123ca2a7c51f8a5b05e6290c5278325076200a40138c3b028204fc2f883d713461cb48e889c910a601840328fbd10e610cc22d845d0caa0e3404786830466224c3ed8a62a3a30d34004800d001608144d091e5153e00a41798a43004e30ec09f814107ae268c3968a570be2293c51f8a5b23c6214c19283b1147a28dc0318061003a10342188fbd0866116c22e838f071a023c07f822f0a922ee482d8e269f7b295c2c6800d0016002444a88970f3215c432d91a72332023c4d287d91f79469e1b5806300c2002c03280890d0a06f432a840b10de1d541584c3b801228fc61d4a9f80c22a7a8abca4f147e296c42982f314860c941d880610052009c1c780f122ae0502107c419041e0d828cfc41906c2462e15d8478a2af071c0eb81b5228f06c480f4205801a002c004820513f930ee0908ab7037e225a102c00d001600244e4800d001600241798a43147e08140d9884714de0f5c4d1834d00c601841f0842d081e293c21a8325076221c442b876f1282006c4509164840b28fc52d85f3108e0d34031806107c210b420782f31486293c19283b1001a002c0048a6f1876255c6328ccd2062332c1b180d51392455c1eb8873134618fc6fe84b30952))) (q (q (ReplayFast.packedGroup 6 0x10ac439915310b606540cc8691027e17bc3054a6b8cf611144464a578cce1aa2521c4b909622f2251ec6b705e6023c51e8a428aaf173c2ab85cc811f30cc512808e94873fe45dc826b057e22a251ec2311fda1bca179c211011f081c5e5402b8b1a16f4109800d09620d941af8835065646a437088ab058a232a00ec009007600e41918325064e27545f289a0801b08341948364801703ec0954009801a002c00489fd001a002c00489c7096e28f42c6884300560074047800d0016002417989bd14ae290c7bc871b14ee29ac808873113b227844d28d17189e132c6b886a109e529de450801c94af002c004800d05e626f425b8a3d0b1a210c01580db0b7a295c4d183c10269295e4d78bf7135230e404784b7108628f400e800d0016002480f83cd134a216435b84cb109e1c7c39b86df0de21fb400d4a4b81b604d251ec00d001600244e48009001a002c505801d113e3e4453b402b801a002c00489c70056290c2f88fa7011d00ae3018a56803b00340058009138e00742f8885b14960074047800d001600241e78603134d0076047800d0016002400e802b147a290a2e0c6c90faa4572015c08f003a003400580090b820024006800b005627f2537c1b9023900ae06d802b001a002c0048a6f1346373409ac8450e5a12dc63881349b9b084c422883706ca253c5fb913a94df00340058009011e00741e689c694c7106410a835e94b71a042f44a5381e20eb2525c00d001600244fe41af82aa10e40d74a478e42132c25b90a0947b0f3c4e34941897617ba013c041004d18862078327143d170652583c9138d0dae08c83ac805316540144135842644ec41a8c3680cb12ac35d86e4803b00340058009003a271a031c0f11a1d01861148286805319c42e64027898a13da00ec00b00120034047802b0052009c00e8a770b82290c5378e5b026a296c09f810f1392295c2c6800b001200346e689bd06d6018c030806510b21c6c51e8a53085a0c9c207887110e625043b787930c7e195423a8a6317d246643108892947b023c22c8fbc8b83007453b800b001200346e689bd011e295c1b581230b820e9c42d88970bb6182a2e0c843011e10cc22c908d14a500760058009001a37344de808f14ae0dac4e4885b10b21c6c00e89a7147a0e9c1d4843304520024006800b03aa036c25b85c11a8e291c80f8737134a006c2c18d9d19ba27bc31f88bd10e6103479245c181b623cc47a8c6512ee317c2e08f24947b075406d884300560dac006800b001203c409588f311e233146328d171ede282c2eb8841096e317c35a8a378c7e473200ec009001600344e488590e36216c6e689bd14ae210c51e8a370052009c00e8a6f026a296c09f8667096e03c48ad8f6f0c7e192c32689b7137626e46628ea7139e4044437801b0ede160c6d087fb0d620c5418887a9228f07344644e5b80c200a40138e5aa127116444a506d90c619c44444dff8b2a19742e64135811e0dac030813503ae06d41d3402b801a002c004802b13f929be836808e80570ebc006800b001237344de802b077e269a015d14714ee37fc4db8a6f0056455a836c60720d900ae0058009001a0ebc6e689bd011e01840148027077a291c849802aa2af0ebc047836b074e03c40898f6f14b5451e0058009001a0ebc5378dcd137a0ef41df8a471486407c4d29147011e0184014802708c200ac1d191588057018c013802b05020a1c39b8a66a28f1c7c35b808f06d60e9c1d280f1022608a452d858d0996453a889c6b9186d424e1d1813f036a075a6ffc00b001200341d78dcd137a37fc1de89a29bff29bc1d78dff10b141e632d88969edf212c7b74dcd86d637326ffc00d0012002c80f89a50d6e31946628843075e0dac38d84b7186e272436f876f1b9a26f41ad8dff0b71407e0478027005634be39a9112996316342e74c3b8c6a303e2b88764980b1f5c3418898953f1c3c2f74a6785f20c82527c8bd136528fe42480788d8b0c0c12b4453860a095a179c08f06d600a401583c906f909a6316851c840b0bb41718478811f00340058009011e271a094c3310b261392047c08f1496293c006800b001204a421a8a9e836741e44bd4129801a002c00481b30036023c525836b005200ac1be83d5134e0f4c4d1837f081a04a42f8820514ae1cb40ea88a10082160c23d897712f623d477789d302620bcc27d41b3836629dc0478a4b06d600a4015837f0012002c00689c90846294c4328a4f065a1104426837d07aa269c1e989a3081a04a42f88205147a28dc52b889f03aa0104842897712ea25cc47a895912c6316c09781311eb6114c1f48cb5111203cc06c822f196106ce1b58a4f00c600340058009036610cc21a89a1112a3abc44b86c50f820ac40de840a83670034004800b04d206cc5054269801a00240058a3f134a293c428808f14960dac014802b06fa0f4c4d18233040a0f544d380fb0726303c4ac897712ba23e41bf840d025217c40ea8477025e09a48b3865b1a5a224c53387991809303e00680090016023c5258c0f149d28fe527820506d600a4015808f14960df451f8a5b001a002400583d5134e30ec1bf89c908463b3c529865b065a459a61dc433193528fe0068009001606ce1d089c88253293c094885114de298c0d9808f14960dac014802b149e04a4537837f081a0034005800906fa) (ReplayFast.packedGroup 6 0x20402f886f10e61e4c3ab875108461b443678a771dca2bbc449889508c60f24346863b018202ec7124ee59ae62b0c061887308462b2c6838ad3248a2b6c4278d9b1dca3a6c5168e290996285a923ca2d137238a487052458fd6030c02e805f2489341e3f580c300ba017c6838adb248b1b246c0c7931b09341e7268583159e210c3038abb0be2366c35a8d8113c2274c91a8ebf0f321e8c577889303aa341a91ac0c32469360656788431b02030c35a86df246b1dbc6c24d739ae648d4921ca1515d548d642286b50ede360a6b9c05f0186393456789e1189e1fac2f8805d096e48d455d860715a6160c2798aeb09962b6c3648d72a46b393456784b713c6254c4f08c4f18f2276461c8845069a17c403f807d0102036c2de88370b1a163c5698ad70b0613cc8158aeb09822afc92186c9246a09941b352438fd6030c02e805f1ae62b6c726883b00fe017436886cf133608948cc822904ba367408b8c5715dd49060ea8e82a41b210c394920c9aeb20ec6ba523f82d618ea726cacf010201fc03e8d9b10ae216c7268ae301862bac437876f247e2bbc772805d00be1e4c36492412106211438d86b51d7f160c25b87fb22621b7a726cacf108612dc575923f15de30fc56d884910ae1c6c0618d9b10761ad44378ebf0ede1e046d386df15be130426589d910c22b4c62d8e4ca47f215c38d80c30d6a48fc5718c3f15b62b3c42184b70bfe2bac43783a10ede201c56986df112616344ec865b1a2e35c291fd23f15d549063f583d30e7548fe3f5885b018601fc03e805d00be21cc43787930ea2225491f83c91d8548fe061887310b621bc02e87eb00be1e4c3a8889508661dbc20683af1b3601fc03e808121062e9c4228ac722ca0c9455f83d715763dcc5674d9b9b362bac57380c310de1e044508ae29b372bac57380c310de017402f879315d62b9c061886f113e2bbc6cd880710ae48f65678c179b322b6c1d08ad31086305a6cdcaeb15ce227c5778d9915b60e845698d9b018621bc3b786b50142027c44988170cb61c6c26585f9159e210c2c684b70b921b7c91dccc5136d48e602e880d044a466291bc4e512ae2fd291acd09081a456a919c5951f0a41b2918c0c5024148be68b8c5b23c21ea4916c82f11090cde4568336a45708a438a52298292051c05c8120a44f18fc75a4d618e5a084c6b08a7ca44b1cdc641522388460cec20152218ee21d226d8c82d104a36c2362c3a90d8a0e9a90fc8491dd1487600b80eaa4370ab43b5521786fa0de40cb9216a433107c210806ca42f0b6c0364a019166280290ac34706922752909c73518c1437e61c8d1721bd4846884920f928a28c2906c77117e1482e2d4868102ce18da904c545033601b2806c59b2019481e0c4816ea40b1094438520390e621bc2138cc2a4032f0c2158872a3ff207c40e87730a021d22896c8bb129a44b437251fd8e6647ee1248712a3f32b1c008800f002627528fbcb5b11ba2d228f8c02500461b8a8f7c6d5225934e62258bc1071a1e6469c51ed8be6211c06e91c11a1a37624c1c50b1306240a8f2c0c51aa1477655d80110026003c4d351bf864a214c42291bea3a70c941d8838ca39b16043258a56a383074c32686aca36f20fc1d283a9037e0472896c81f225946a63cd8b2ea34318b4429838d071e08cc07d8afea1b72c2c5968b2316622c946e3c317114228a2316cb71169e214486d426984ee08a439a8adb0e6e2b8c42a871b0186017402f87970f2621cc6e380c30e6e017402f87930f2e21cc13b873515b61adc42a871b00fe020444988950c5a2e9c12e801903f21b440fb876d04d221025d3c05d00b61164216462d8ede17c403f807d00ba020402f84231d86090c19c82af06fa03345d3862d10761d5c31d8ad7159e210c2c784b7114918b63b68841094202fc31685d30b55371e3b786b70f321d448d08ac32352371c37951a990a2213c5638ad3209e0ce442091a786fa02fc4aa51a18d6e017402d834d085a371c37a86f3099621445698ac708b20d0444b85d31081371e7148a071b8d466604f809b22cf0a1442a8280a2930c54464400980124522887c009221d2f5e0048bd688cf0024233504980124122816c00920593d2e0048f4a9eaf00247ab4085801202126aec0091ab93d260048f48810700240414039801200e2549c0091525021e00480868077002401d4f4180123d0201ec00900792a1e0048a869bab00246ea4f0980123c224aac00912a9330e0048cc297bf00245ef406d801201b25ecc00917b12f0e0048bc297bb00245ee515f8f321d228adc87315d545660cd818f080d3e4641e8f90a2af065c439515390c619c4442513b859a4682895c2d30641407e0c6816ca0230b2c1574e5b8012396a7f6c6b918453ef60c7816e94ef29dc4e34f918fa21c6272dc7990f462a1c4d24a778012266c5e1842b0f02006c3c4876f007600e404280871882275453b887317be06644fe899f1aa63734191833b1e8a26843e8886b134a214435b871d224d37361bd837f07a6088253bc00913362f0c215878914ee3734638cc7106f5373621583d304420dfc638c19910e52f264bc8ea71b4129de004876f0f02006c3c4899b1786270c2158085010e0cec53b89a107a6268c4398bdf133e354c3308f450f3244aa53bc00900721e244cd8bc3010600f401b8087107e)) (q (ReplayFast.packedGroup 6 0x7549334feb95ae198444240a1913e028456d8feb15a6199c923888c9fd72b9c0508adb0d6e031c1c1889f0b8640d40ea8feb145a28c45198e2913a622f4379822924ce49a4935c70b123949a644f887700fe01f45658469215e2b0c88fc339223d499e03f807d0102168456b8acf0cc2180432086ac9edf1c2c03f807d010221947b74feb913e1c2c03f807d0102221c74d8f6f90c62b2c1fa8ad68143031c0508abf1ab22b9a050c0a115d52f8e385884100ba016c1bc822103de0ab41d48be301e216845678ad31e3717cc7b747f983de0882050c89f018e097c3fc8ae710ee499451988bd1a121c2c03f807d0102210478d8acb10e610342119083108a02841de8feb15c53c6e063807d00fe21dc1f08469113e097c78d8d8f0b161fe45168a33117a26e41c180a119462b8c078831721ba40d433385f90b993c6e03f807d01023c6a932c07f00fa02041a0833915963c6e8418edf908a01e23fcc89f0e1601fc03e8081110e223474d88630cce2b2c56b8ad307eb0d0470b40c7913e2b1c3fc8abf018e27ac56d83f515cd3b163be88c693d70edc42684410d6e1c8411989eb0de50fd63fc8abf0e5a363c1fa496d945a26e468f43f5818e2b1c4268441113e02841fa8ae28143028404f88b70e6230fc3df881904ca2b7c3b786b91bda3ba21fac0c70ff22afc44f831707ea25e475391b487eb1fe455f8317018e2bac6848ac7076e2134220889f14f602440be847f08f2073420688750ede1ff478d8a07140620b441888651176256462d86e1217233ec1088213045e10744b68bb8818f2bac3fc8abf0f322b9c7628adb116e2b8c3958aeb113e2b1c3fc8abf076e031c5738a33117a28bc75387991a12110445b8ae3062e1e546d040c79a122b1c03f807d113e1c2c0408d3f15ae0fd441686b91a52349456f8ad30cb6168431a86370a36031c42043f5a4be2b6c03e807f01022b1c69f8ad715d61e64684887708d61c2c57388b715c61e7456f83f51dbe2194565922306760ab493343f595d6342456387f9157e213403f887700fa227c38580812106211403c8213159649943b38875055a0fd4933c99b1081499655f88b715c61cac18b876f0dc2498e6629261940a368276fc07d00fe020469f8ad7113e34a46928ad30cb63b7a92fcaeb1d8b1e8c7628ae2a49f1e7478dcf1b1ad53b7e2d08ede8ff3028404f87f915c6493c3cc8ae70e6e205a4cdc5a90b4e266a92ec09f01360a2c0f782889a7f227c3308d3ea4af126c25d524f95ce1fe45718ac7109a110444f80c3249e3ba456f8aeb24a31e04437524f8ff22b8c39b8ac7109a1104516924f101a2b0a927c845159e25644a6809f01360ec419291d304520a14144820307ae38f455d47f995ce495c3fc8abb07ae181c68d92508ff3495c5678ac70882227c53d809100fe01f451d80810c0207541dc87f90cb619ac336866115ae493c4bb89cf08f611fc15e8311177240942c186b2a49f16843008123018601f477785830e5212dc27984c10bde046c06086368ff30ee40ea860104be110444f8091147649745168a31146622ec4ac89d3117a4704358847b08fe16042bd82bd0fee493c3fc88cb1de62464511525d909a110444f870b00fe01f40408d25111a219443187990f462b2c56b8adb0b421cd438988410e2209141a484d91335495e5678ac715a6199c2c685f324ae2aec7498e0b106249664dc8a2d1a51495e5678ad30be61634333884304be2b1c4268441113e024451d81230b061ca425b92591352272c501898924ae16dc35884fb1b0a010c3be925ba04a230a92cc6670e16316c68b888d1ae217243cc8adb09821cd438852578b0617cc333889f14f602444d489cb140625cc4c4817f0d62473427d84f3039a010c26388c1249e234c3d58802a4ab1cd412e828085df0bbc5dc41a9911206a42e65253a33e2322928c09d0136016c0a48147017203b2927ca7b012228ec8a4c3112291493611491d2a49711ac924c1f708154916620846aa487169c420523981f219ec2e64bf98b522fe28ccc72f194f01041e18ca69dbf1c2c31b884106763b7a063c0c71dbe0d1c4cd4ef7840630ca5fac44117e93b9628d86349c9f0abc3b64e4d862e392e72584789bc70c5c2404d9f8be21c2c03f807d01021cd46ac91990e222b1c761822909823bdc8414d9b88d2328a385c70b15cd36162398da09aeb0df405c89549ae7190456b4d07893e12ea622c2bf08f11e563b787f110ea103423c475182d61022385cacf10861c2c6838ae31c9a1ad43a882651bf630dc56989d918b627c49218adf188a2b6c6838ae30186366c35a805d00be1dbc3ca83a115de212443087ad110a1d2427e8d748ea3341c57180a1013e1d446cf88148ea3341c57187510186201c6c24d6f8b1a3eea3a8c8430e16341c5718e4d0142027c6b78ad31bf61d44050809f1bc535be6838ae30142027c6b78d731bc7204c6cfc78115d535ce6838ae30142027c3a8c751103135be6228d0715c6028404f807f01022bac1d08d9e988b1c2c6838ae31c9a030c6cd86b50102017c36486cb0e622b7c1328c45116e147c6b78aef0f322b3c43088431bc61b8456989d918b635d472788848e171c2c38f8ada8e17341c5718e4d0d9a22dc385872d24722afa683c72915d6341c6b98ac30fd63934061883b013a026c03f807d00ba) (q (ReplayFast.packedGroup 6 0x2afc7538bce813f48d4573405b95ce030c02d8ac706da027c3b7887515d5027e02d8ae704ca2aec68d805b067a01fc6ac8ac706de027c12a8abf019a099455d8ae7159e277419d8d8f00562bbc2f886071b722b4c2c6872d096e16f44d78bf70dbe1adc56d87d11f22126c7a24ac784ca2aec573805b07aa0cfc6ac809d013601f409f81490c0e04821f7c3b304263eac62e8cca80b72bac57380c300562bbc439840d10de1dbc040807f00fa420c6ac8ac70646017402d805f076210b41a383ef044a027c55f8a1f15b636648b88792813f2b9c1328abb013e026c03f83d724aa0a2a6accae70186017402d8339068210b48ad4d0983e208824b7c42310e910764b7841c998303341c04c57855a1d9a5f1c5a118ad2b2e6328cc517c52b0e12183a4942b10d46df499b8086035477a42659b1e2bac5738cc100562bbc6848a1513c6254c4cd8adb00fe01f4040886f10e61dbc2068ac311422b8c7008acb21063564563832506c2287c1328abf0e6e215a6acc08100fe01f4841840d142a278c4a99225157e084c6ac4acb80562bbc66088a115c60e845698e011a1221bc4398ac3142a27645e3899b15b6048c211880d15962afc3908dfb19262b1c21a832d234133060158aef1a1228544f188bd15ce21bc439840d1586075423d8433112a35a4660842315c62b2c40384351c2221626b4c02b15de285457389e31a1221bc4398ac3081a254c03f807d0102420c6ac82131ad22afa6accd5906bd35a650a89e312a600ac57782031a4e0f34563832506c6356606d8ace85cb11ec24082e50631305e49f8318942b2b3c6ac8ae315d6266c56d86b715ce00ac5778e011086285460b876f10ae1c6c5f84d5995d6266c56d871d1a122b9c4378cc10ede266c56d86b700fe01f40409083108a360a693c09f0136216442d82690501330645081d500562bbc684886f10e62b0c206876f13362b6c38e87eb00fe01f42118acb19822b1c7618435112a11ec3cc8eb912f133060158aef1336048c38583390792324c420885919823104134873a9587048c38583af10b2216c1df83c307722b0c55f8ac704d2310419c88411983175c7044be39df216da53dc3250721266e5758ae7133629ec5f18ae319822afc39a8d0900562bbc385805d00be21cc42b885910de1e4c3e8917111261c4c388865b0bb209d46cf8ad2998322840ea85830c0a024451d83c300820c5c56f826f1252328449288f9189e25e45038131205613e451a90dd100a200c0c084b5058a0bc40d64be380562bbc6cc8ae694f700ac577872915ce3664571499b80562bbc385822913361c6c3948d270e25266e114870b13361c4c53d873115cd29ee53d8ae694031af40ee86e08f7b28043de4a7b95c629ec503899b1a122f8c6ac88a1198135660158aef0ede35a45754cc184521c2c389873520022afa5f1c05d00be360253dc58304521c2c4cd871909821c4c3028eef09f201047338ae6933700ac5778d0900ba017c3e387d11b0122de32688c684830e44660826c818f38ac446402b818e00ac5738a7b157e2b3c0158feb018e0e0c5738241206a0f0c4cd802b20ae1e643858041096e22dc81584f70b06130457187310e2122de063838315ce090481a81d520ae21dc03f807d1326263c47d89d1026204bc92380db01e249ac6cd8ac284830904573802b14f6031a120cae704822aec33380c70056415c3cc889f157e2b7c57188b71fd52b7e39680410786075418b85830d62273c4e889251dde3a9c138902b0dba368253dcd591fd509065758877113e031c015879915ce212c6c7907315b635649329057079e22dc571879d15be2b3c2c68abf062e1eac395866707061c2c03f807d1082090453d85cd01e2328c234842317c529ee44f802b0f322b9c063905720e62b6c45b8ae30b0635645678abf062e1eac3d4872b0cce29ec0488a3b137626e475389cf1b421ac48e091cd0efa451a120cacf096e163453d809d013601fc03e8a3b0102420c70383bd042604fc09a80f101aa347c4db89bb198a3284372826b0d7a416c48d8240a0e7497c01550578bf20e0c30290349fd7497c56d4f6f857e0b1424045318a6214b43594df5857a0c626e0c66b20e500ae57380c7005637d4063802b0e36017456d87210e3a2afc57183cd1b82497440682249beb35643968abe93372b9c38f872d15b6356455f402b818e0e0c43b807f00fa0204015881b105621244258ae715b62b4c81a8d591bea2afc1e186051fd63dbc234899b15860f24567926b248e16842d289cf15ae255445d89ad0c82080c8174feb913e01fc03e808106820ce45659083087642345674f6f818e0e0c81a86051ab22afc02083c303aa227c02e8f6f01e204bc47a8977139e491c9358acb24d242bc842839d04a22b0c206822106f13dbe03f807d0102328c841899ba0ae2b3a015c02b15cd028635b86f28057227c050843b1596031c1a0843307061c2c53d809100fe01f451d8081159e210c420899b145a28c445d89ad129a26e44e992470cce17cc78d80f119460e9c84183af079e0f3455d8abf22f2036c325802a93370d04385884100fe01f4040899b15a63dbc2d08fea93370d0443b870b00fe01f402e80810cce2214575886310c22b5c56f899b055a102c91186330ed630ac3c087e71ab20944933c2270401491e44f8ad3206a) (ReplayFast.packedGroup 6 0x1c6c2f8928d896e308a6dac86b105e20b440e83d507a62bf458a8435062e180439590dd12ee25d445d89ad12b22b2c37085bb096212e41d7886b153a2b54418882505e602946da528b86720dec1e48b82a5132d5c4358b80a50f00ac327865100122f5a900c02b240221ba638c02b084631c45eb522d980228bc4f6893b0f46212c2fc889b0cce48b46b8528584661c9c37b509f907a20ec0e0909ea507159c24d851c81a71cd438940b79152229c069814f016d4a0608b83aca4ff005c08e527d8fba22628d4c1b9235149ee3368bb8a4f3070c0dd8636a4ef058c20452758f5a2cba939c46108be420a511c8c71196234c48c8a23233949c689c892d118d49be0df80caa4db1dbc2ba880ea4d7157c29a526988960cb41ca52658b1a163c594867f1655497e3b78474a4bb2b2c4e65257839a3d5266fc04119bd49561228286a44312dc910524784a61c4a91ec4e51456223a3ddc7ad13d5155662d896b1112221430c82f10aaa1eea91cc51b09b948d6565898aa46312dc26592218e3e369a90fc58d0bea11d290dcb25065a2c8a906c5390a3d47f62f9865d0d5147861d88db4a397084c58751bb87620ef458651b9837e118a8d8c63d0c6a063c0b651af80ce19628d4c0c102d9468601588972172224a8bfc729096e17fc751510f8056003c887515b8d6e456a8bcc6b71789459659891a91659456e37891558e421c7458d4bcd8b2208345e6514b897a18f431a818f0a821962744c4b11d1132ce6598e64a28f18040ea91771aed44ee12383a497d7036c1df8bea8863065c2185135879a102c0fb8256a25f16342f98d4b10721344267895f1d11448622f9120a2531a1c891c7d7112544863ec8894a23317cc2c6871d099612dc2c190d11ae1445e18387e2a1fb0ec42f9832501f6036c0ea8f931b5204aa874d1bb1f25438601580110026003c4e450df85f20a2285cc1bf184942be1098c6ca1470c145d3c02b174d423601586891eb2004400791f9007600e41d64d39865a34e275fc8431d7d421e3929086a10b2114842502f84be40ba7b3c8451ecd31f61e091ca8bfb17f463e50358ee240d27dac34d205d3a2e4248fb497eb0ee45fa4df3864a37ca5edc3b517b52a5e3bc8e8a8fc3211487e42679092099a3efc345152d195e3ef808d0fc1194e32980690cad34e64268d388f2b1fb43ca4ebf8e523afa843c851235d42161de91649ecf21947b349b58bf626d21f7c84507dd0bce01182f29487008c5215073909e438263ec3b718f941b64239178a0af00d48a55035913a44d2819c84b22a931b64238c6ca05f21dc03c502d908640ba7dac8611f693fe60198ff8a02b213c86f4acb90862b2a5fac84b17e9291e2fb8a469d3b211c74e5011908a44ba5f7c84717dd37ce1da8df2a00b227c8425001908e423267fc85319fd3ff653090049ebf0f847af4fef8d7248827f5c84b247138f64238e3c9e73219479c4f91909a42e25edc85317b518861de862099f7226c67d4f4d90964782107c3bd041d3d1e42291229e031cac8744e8b908a3a2a77cc84522411a5642186949deb227c8574d77908e35da75cc86b2145399e2ff8fee9cbf17e484344f58bf213d2512c721144939364338ffc9c2315c47a342678d7e099a50ec6d114393826391917e9c0f1ae49064e018f5a487a6fdc7cb23f936fe425906c8053212c014400d908a0032688c8471a2136e642390329b3f1b347a64d9b90ca3c0253ec84514f9358e4328d629b331b4490d4d918fa241926c7c3412251360e17e90149b03159c92b4d6983fa44ea6acc1f12021349e06091189a331b2488b4d0b805600440078013134929be0608a6e990b00ac007801300222a1a5dacb1d04962e324efc02b13bd2e9e008902c95df2dac5d28f1b16f12bae8d885bc95cf23ec4d94ae388963d6a56dc6610d59018e47a8925025e018c1364ad38762397a567c8490cce132c27990df13112b1e1a38840957f07346c84abb99ca295a51dc5d510ad27763038d18918b01041e182708e17137438a436f90aa05021b6c34108b20e92134c5d104cb312467940c38672044c1e383a8813f1e9c847409d867225546ba80150d89026e30381488123036c1da8362810319ac685407f89ba2ed203ec44123a5017e0fc825480bb08a4642405ba37227ba015caeb00562bbc573826515760174700805b247a346a02dcae700562bbc02e83a115a6366456d8e0100b61c2c4208d8f04ca2aec04e809b00fa017c1348abf0e4237ec7d392310281017e02d870b1c0e210202ec05b0e16210457180911c0e020403f807d15c602448418ae700562bbc0618873081a027c6c78269157e084c395805d075e44bc4bb8a071142393202ecae3012209a402e802b15de2b9c061886f00be1e4c02d870b108221cc1328abb013a026c03e885b10b204fc30380c50e7604845d3917084d300ac5778ae7018621bc02d870b108221cc1328abb013a026c03e83d710b6216409f860704d203140908ba70749024602d8ae70e1621042c5809f1b1e099455d809114760f546578d1b159e1c6c2f888a1096e160c1b6837d040640fc4f08cc518f2313c50285b709f62f3c6d0864b0c9a010c18a88c486db2b9c1328abb00562bbc68d8583159e12dc06188a10be232bc38d83d500b61c2c420858b10de21cc04f8d8f019a0ddc2de8d27135e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a988c339078a365a987c4d909b6003c01e530d8026003c0088a0aa6170ce41e292e8a6134b0464286ff107617ba983c253209217ba982c0a5020d4c0e31f8db2a6030664075432185120a1c1688320a5ff0ce41e2913aa5fb1b343658038a5f7255407592f980ce08822b0c56109b94bde129845f07494bd63ed87dd221d3d6602486090289339e7ac85a30bdd1abe67386ae83e707e40f98284a5e70cfc19e89c2a5e316344258d4aa5df1da43b281ff055d470e3da91c2a1db14ac87652eb9d5e22543e6910e90db21b497552ed884625bc975c37b01d2330a974c24b07514b9e31b863502c6145403652e58e7632ba971c47919a60d82783c4251e0d4b86434886716a13f7632084b71fba47f2159c2cd05654b7e45092de9d671eb47598dbaa5bf0c5c86e52dd84360de296dc87310de1e2c00452d9a00a3f0c69f52d794fa211496ac6b7193d3ebe3898faf0e290aa61548010a5a720fc10e842906fd4b463ee8894a59f10240dd816ea59b21d4965c427084a01b2964c5011191462e41d8c2b0ece2f7416d853b0f2d31161628c4485830b048c552c7876e0cbc1158f909d4712dc75152098f861f14007402b8056482290bc02b242d480e0159202801300ac0044bd780562f5a233c02b08cd412601590489e9700ac7a54f5780563d5a7a4c02b1e9100460158010801f00ac00740138056004a7acc02b1eb12ede0158bb69bab00ac6ea4f0980563c226d2c02b1b49330e0158cc297bf00ac5ef4c2d805630b2022c02b0089011e0158046984b00ac612406d805601b25ecc02b17b12f0e0158bc297bb00ac5ee52c58812100c0dd8fbca58716442c98bfea58300ac5d3800f0026004401e8716a57f1e043b452bd8b2a19746b852bb9196053446b52b9877a0d8295bc3cb1fd144461df9110a56b00ac004887105b20dfa83ec02b002641f2724c02b0d061a1472452b3912a428c1d652b188822e7a618c81f103620743d18723186148660159218a55f066c21752ad85b60b641c052ab80562f0c3b352a98056169c0368bdf0a2218d2953c02b084e10941f9806d17be145431c507f8056004c83f50b980560ea438a90b90e254a962b592a38b4218f45f186352543063c8d4529f8172046a785c1c31e1533be6778cd6a53b13242bb84f888db0ecc11988510e421adc42282130dca27644f18bc71256254c1c6826b08da0d8294dc83d0e2a2acc94cc30504a94a5e86885cea5270d1400a8c41079202e453f52918bf235c2945c849111a38ac05040c790921e8c0638d9c9e8b2274749c441111938165278c718b52169c4e44a77906220bc3338e92949f2e9413ac863170904ee0159201250e293c4368bc30f12063c0cc813b067631c4736840906fe0ebc3ac875505fe0ab410182211b9a0f141e8827504fa29dc5c18863174529de21987810ede117453b8e050e262eb2702c82d103a44a470286e094ef00ac007801314ed38164ec8bc710622d1c5bb8f93160904ee015813b24024a1c7b08b5d149e1e049448bc3033221b42a2876f105a209440e8e0500321b4419e8d8706fe3a4410181f1043644a4587851d0e561db437087990fb21f444ec928f16a630e494884610de608cc59c4e05805604ec9008a4f17864a1c7b08b5d1e8a1f6444a83030f124a2c2a28b4d252e0664436876f0c7e20bc5ac8dcd107a1db49418d911c093d16015813b2402293c5e192871ec22d740cc878910da4a4c44a889303864a3c2b48f451b9a2d62949c13b2402293c5a692871ec22d7494b876f0c7e20bc3e88e0588ea2d4a527c02b02764804943863f105e207443884290012108c29c8f61169a2d74527929725264a5441e86cf112e22544d0865b0ae21f64007909f03821a24066837301ca0e9c5a785bb15ee381459c52958ed61d9418082aea52700ac527813b10e2108c90092871ec22d7400485390da21dac3b283010fae4a3c948c8971b0e1a247484a4f805604ec438842324024a1c7b08b5d08522d3400485390a42066c206863f086636d49488799060e1f5c3e8889125122d4c450928f08c206fc0dd8b39149e00540ed86d1067a361c3b58e911ab21c749499295252f17c43008b591a362bda94ac71d15222944564882f103a16dc2dd84b1019a0df41d7929515ee0f545ac52959142075406c80d108f622ac4bc88cb1d4e436618a90d8a52720b441289a918721bcc378823309822d6458785ed07a6181c4aa4a4f886620bc40e928b0ed620ec41e86cf1342032c06680e515ee18041dc81d50b76293c23d528f805600440078013134104ee900928710d604ec5c14db58eca4a3c3b4413b8056480494383e11f1621ac6da8429033621b4004853925262d8431f9291251204ec44b9171112a196c2b88b7d0fb22b5c3448b6f22fb17cc8be413b805610341f08a67252a1dac3b283011ad2360c94587d70fa2356400a801116fa118459f8f99162a0f4c140837d10b604ec4aa5295805610341f0883b107a1b4436786c9133e2df49458769060e1f5c0078461037e06ec59f825d01963e641bb837301ca2c540238280a52300ac9485293805622845c092918f823d243b48895251f1b44945c2ff055d36d6900928707c221c43c09289114200ac4359201250e2f5c5b083e110e21e04944819902e61dbc31f882f105a4a2c59f8b831b6a0e0442c885b0406) (ReplayFast.packedGroup 6 0x51a622b845521c1088e19d8222a3cf11541a091e6a1cf2da4421941d172a439c5cd5467854a1daaa32c84106920d1c7a04223868e088a9a6d10f269a14643b4546396f22cd45a48bdb160d518633f8f12a82f0ceca0b545fa74a0a943b3876b0a321f9aa2ec1bf221d516e00c94211c22070c00954598c461d942b887e6a8af4ea45d25455806e0a02a29ccbd25bd514631188910ec9513e1bc8381067e03aaa10c5a7284151364208d87067e020aa10c0170a365082a25c89f11422e7aa24cf3d15f14fce5ae8b6d27e62cdaa23cb6d166e451c5845445838619f44ef8013060e1c62a21cb6b0b1a2de2a20cb4d16da3ed45934c3196ce2d7c5b68b63099630c2a1dcb6528762db2a1fc37f06f20f1c075543d96d22d645ca8b77171a2ccc2c68dfd0d7e0c9c881543b9c022d8aa1cc19903360dfaa1bc3c527d150d65a780fb15ed50ce5cb8b79171e38245ce5431860e224aa17c3c706f150b64508b9aa85722845b34f1f854600443688f1ea8530234234531b860e4c6a6e3cb5b16922e3c5ce8dc7163d509e0a083d8a84b1ad438c8ddea8470d0c1a28086a843506431e44bd897a15062a084bea83f0024763541d93c231e45b48dfd16ed506e1969124a833063c0dd816ca82f48641bf53e38b424f8aa0ac1bb010616a431b5413860e0a7c6da54119c563802a07c00f0ad248fe2d4923ea81b2e5c5a48b8f1fca2c7aa05c5ef0bce181c6935409a6e62d745cc8b6d166e2e445bd83270d7e4d42a03d3b5174550162c48572a8071f94642540196b22e8c8178b1c9d033a0459b53ff96a61e8c5ab53fd967a18b458953fb96b22ccc19383e8a7f3132c2c686bf0f362f829fbd001160d35d619c8d75075131466288a40a7eb0c9c20783e8a7e7211c03c53f1974a21245c753ef811a118a9f6c7ad111d4fae29b8497010d4fa619c837ca397472c5924cc7998e40aa93ad27516594f9e716888e9b4f132c6d353e5908a2cd29f1c67d0026003c7a053e1879a216a9efc9e1189e2ddc86a8b8ca7bb2e5c3d68b8ea7b70f441bd51c58b1a2f82547c735238912f654784bd005a169c24c863b07fa21029ecc23317a94f5e1d88b46951f12f49cf8a8f097a18ec2d3802ca7ab1a0c31a93d38b4e16a404353d1831a46a29e7d3cf10ca21845aa53cf96ba21a45cc53cba7962e8a9e6cb8d10922e8a9ccc0bb27314f2e4258b76a79322845ce53c796b621a45cb53c58b4e16a404253c3905621245b18b17165a31f457f4a8f805a12fc00b8a8ea78301a4035842ea77f2e9444e8b9ca7434e845a5885117214ef62ec84dca777211437253b980c628b29dbc9d9198a316c5028889109a2d0c5a28f8116194ed64268b46a7670a9c10053b188b611740085035a06a2e729d7cb970ee22e729d6ce2b1fc94eae5b28b3b16ce2d8c588879d13d54ea64328b5aa74f2224443937d0f464dfa9d2c30705fe1d9a9d1d38917494e86424884d16814e7e0e181bb0c714e76230845f00214e6e5ad8edf9dbe2cd29ccc18b02d936f69b88b7b1b7a2e420a3cb1716a63ee45964145828a051c0c880eca72f1afc379539596a62cb48568afea7274dd45bb539196ae2cc48008b02a71f2d9c2c68b74a71b2d9435f8b62a7172d3c2c68b4ca6eb213c5c65371a6e24dd45bd538990c22e5a9c3cddf270e41d683a8b94a70f221c51688bb0dc94b761e992dca70b0f4c1bc5383971e2c7c5a48b3508db0c942365381974a199c5bc537f8cce2dc29becb9f0cce2dd29bdcfc325bd4de65cf8b8b1d662e4a9bbc4cb17154dd64248d48a6e72db42f98b7aa6e3213c6a4536f8cce2dda9b6cd030dbd4dae4378ba0a6d30de41bf83d101d54d969b293678be617ec57c536596be180457d5363917a278a9b0d36110a621445b85361967a213c5a0535f968e214c5bb4e5b884e01b24d2ce5b0f461e7468c89a4a6bb2ffc1c6507d801e41f29adc5450ec93d2603685151e914d6619d87670f063c2493bd21924ed4d5e0dc80c1024149a64269268a6ab1dc49a9c6b922494d46265858d09e6313c49c4ee584260ef413644498b4e3b92223c44708922ee20e5c1cb0d5a06ac09750638022418a659c6bf19652f3661b8d110b722f342db534f88521e34438455986761562452c84311494d363e187c5221d4d2e6fe85b70b1e2dba92ac21b24a94d263e88898a687210419e833f0079482e41e837c8d1f168426d84d923f2482c9a1868f13a94d1e0e981d523a9495e92b847e9f4b05447d253458606095299ec68926794d0e36686cb13a94d06414881b1bf14cfe63285b6a67b1a1c5d351338fc21dc4899533b837a0d042058f0b059a0ac2984c6890d0e4ce41299309107a0d0c9938718a613094c1d693090bca367a99cc345001e094c94053378c8235da99ac7cf11294cce22f846100254cc612383aaa6570f2c995532f8686090c1b5532da0022bfa995c4612653043c1d54e998f8e3a62993c4d900794c9608c92f4a6130dac1d6928125ea4bf498f803886d711841b54bb789b62edc22a845726114c8e8518714a643274c358531f89b21c6298ec11725f94c6e17c8814a0c7003c00989c284e30b041898270839f073c8315319822e16942f753178b4a168c4e153158faa1f4c88753138f921f2c8874ce7902e203c16a831e92332464465470f8d120464230808919aa1c3c67385ef0b4a)) (q (ReplayFast.packedGroup 6 0x28b41f38887051a3b4a0d1c1ab0345566e47f90808347068c0975599a386231a3add2e70c7220fc3ad8408ab2f2e745c78b490f463d12acac889110a4ac43d19504aa5354a45d155938a3e48faa07d40f17f152ee19294bb161555d6aba93d4ab231a0c604558f89962de228bc3fd0a2e18f2ac6cbdf10dd562e22b8455002156261198fe5064a300c7c8475186921d42ac3c51b094a1d942b794faab0b169c31b863502c61444036558382d62fe4202863d033614e432c5581907e102a90ac341242945763e2915caaff36042f749418026443c4a0557d8a321f0c3b2557b8bea3eeaabcc455001d55de3d68be0aaeb145c04355738a2e004a8d7c06b235d55c6736840905fe0ac226ac5a10c7a05ac150829d007a1354ab5556f971a099c5ca54d1a9a240aaab6cec1179d55ae2d3801302d218f2ab4d1b5173d559e45d89cea87f0024a1f556588763e7aab1cb1316e22dcc59e8233272d558641f86292279557e04287e2aabb2e344288b46a8674154a19555ba4320ceca705559962208cc59d552da82e0cec165952caaaf1adc2a853eb8c7a126489e834927d5554e9d09552aaab2d9c598884729ad554e5c88b2117322d2c5ae93d918062632aa8cb1116ca44cc5934ea996ea2d7c5898e390b060c5c75489d0a9ab4fcca6a954f908a210c593554d86020bf438c554b8d061a149688012aa9307345dc4c11884a304224bc541092d12f64218b6889330d1c150840a892f00b400b85a7092e12641fb84bd0c69551ea718b5b171e2de45a48b6b0996199c19692f0a03f552459a43f790ea18ec84e884107ee407a9b5d3bf2a89338e33e8681002514de2b887e4897b14dc9e4802d092e169c84e8537093230ec9b584bd094e1c6caa386830cfe004caa5873519c5552e968873aaa932dac58f8c7d160d551e01684970a6e126461d9544aa674ebca995545a75e2e94a99cb9d172e54cc5b5554396ce2dd45a28df3160555069b8951aaa7754ec7958b2eaa773cac7d58b189e6b2c645b98b2f16ca2c042c685f5149514de437802d097a14dcaa0953c8a6f00b424b8499187654ec9b587370e62169c00c80171a8212fc034806b27823b7479a82210a6e5384a9f55418d061a1444a87cf002554fe5ad93f100f154ee437953aaa7b227c5d2553b805a4dac2d387310e6e12642538841123a0cec9c155398d722e5a6c6cb3b1b1a2be2a6cd4d9110954de44f8ba2a38b132c2fa91c4aa6b1dc4a99c6b90f3a3afaa98cb2704262c42a97cb2f16ca2fac580552da432100aa95c8892a4637c4958552988822d1aa93c58d1ae154962b185711029548e6928b429877169c84e8c3b294e004aa90cb8917322dcc5c9946b245a1542773c83d0c623b9aa8fc3f90ed5540e1a39502aa3b1634745551ba8d62212a8cc4411685545e0b4840aaa2b0d244204ecd9be21e7476655138ada15c438c55118d9a2b1a9d9c3470d9a4ecc1278010aa1f0d1ca84550d864a2d143f08b0caa172c8459b846d169550ce5c88b2116f62d2c2fe8b0899c7538c7528ce3286551c6a388b1eaa13021404380832805541e5ce879d17494ac69588b44aa0b11045a054b9a9722cf2a81c2ad081554060fb87188f772dc45898b730f762cf2a7fcb6316222d943dd8b3aa9fb1e745a253b3a7660042a7dc765294e1f9aa7ccb0f16a611b459c54d580f25354a6b8b0f164a1e7489954cda99a0472735c08d1cd553de04190e0a9eb2e94a79cb8f173a2c7c5a487a313d553c612983a4a9df2c2c71d8b22a9db2d0c5c48f99163139bea538c3b1cdd53ae58b8a7d165953a619c83c927d221040fa8a7ea9cf10d45a054e58b1a17cc61154e38bf217fc5af54e186fe0de41ea80ea9dbb20fc31d909d1db9537e5d18bab16ee523c6798c491ae153763d18e9a931b08cc4c64ea5971e2de47528b9ca8ef043c887540da81a38aca3b54d991125364a3954db974e443c1d554d98f5a533aa6bcb571f6a2cc2a6acb551f6a2cbaa69c0c1007153466278a0c9f3f3e7c5ae4c878b42321aa67c43b16a553360e081b90c71415682a8b6c9877146461d4c0f8a32303aa65c339078a0de229bc6370c761a0c29b54c98a662ee2a63cb711c162bfaa62cb731c162c02843d08715e1530e41f83ad174e093401d42bf90060afc3fd54c195f23f9c58854bf9bc62c5aa5ecb131bc62dd27efcfdf1491435659e858321a952ee2659284a97335c45a050d5a1aa2d02126c83f049a0eb2a5bcb6325222d7aa5ac83f1e9e4f1248cc919042d52ce21a8b44a96310d459d54af865a2d1aa56cc851b3e2a1aa55c23b01fe415aa54c0b900710f761ee8a7ea94f1d94180876aa94b528c3d18b451b362d5aa51cb531b362d02a50c7d9053d32965bc8b6b166a3294583549f84320802a4ec0890fcd526e0b38082a9331f741248718a92f087c1bc5495a7ae2ccaa49c43b1ebe21947b483eaa923110459c548fa6de2e8aa46cf6907cd522e36882a30ed552262f58841022e1b4401c54818c6a520431d548796f235c45c7521b9d7a486aa42cb7328e633caa41c44b167552060de9398a8ff133c2e4547d9c56223aa3dc67d0d0217ac3ef910f212e3d02a3ccb5b08962d22a3bcb5b171e2e5c5a487ad178151d621d8b5aa8e710ec5aa547184262cd2a37c68521c151b6007816ca8d751ac3d1879d171151ae5c587ad1725) (ReplayFast.packedGroup 6 0x55f6784957cac1f26345a3560d88c2117cac8907c925b21a4496560b865a1392b04c3412c11573eae78ad8ac13116497592b2ac0f005c28f560596a62d3c9c58d70ac071e643e78d0b2aae4c32a36cb632aae2d7a6e7d46d0026373ab00c893100e21baaffc5a10cfe57bcac888970f9e57e44a055fdab2257f2a30c45f112946862f88bab28c2168433f91a10bd157f644988970f9e57ee23090e0abf319fcafbc1bf037655fc31e55f588b63d5c04255f38b0a205261dc6cf0a3630eaaf8cc3716d51d8e41d816b0ec61d42af7c67f1125297e2d38a5eabdb11749d880132bd7003c4fe55e9821a00e2171cc011d4e1e9c05082e30ff9579e3bd88c7001a0d9480e86dd0b79433e3d387ef219e2ee2af2c0d51485015602a873892fb25f470055e3906e40c2aeec6b72bb957865e186512bbf2f7443955dd9866290c36f55db8b1a3ec2aecc8371c79575e1528750ab9b193c96588709def1dc4430951b1d663b345168229061622ec77b82809f6321947ca8fb0ab9338ac50b558d82d6021a7cac8651f2955be16b82d3050106ae432843b081e0c9c0d54f0f82c63c3c93b544f843e513a9c3d38710e9537619d842312de4e1e9ed80e917854dbe2d083391ffe030c7f4867d0d02277a943d287240149c670b83c51e26387424f86d303ea25528d2c21f00d9413681888c8a08306440c9837aa0432bdca6e8b0280ab01545d14535902a14d43b44e578f0657226f7c22103ea07c4ae34daf868e10225e6c2190dc927ee3728c5d15a50156a9b805492d30bfc202492d864e244a48ac4fd0c71239631a8def0c7122ce2c68b3a8eff3c243e2829e8e7b3314666902109c9135600a80ea85373874a8a405580aa2e544308b8d0f5a1cf45728aad14da377c5d0825f279a1c6c30784bd16d212dc14d84d50cb605ec7598eed145a28ac45d89ad1c5227cc6ca8c371e5655bc0ee876f0ef213142ff877f11662d623bfcae5155a29b41f0896f166636b432688c7125a26540ef44d58e361cf402a8b69096e12f45ca8861171a2b945568a6d1bbe097c9e684d516b217fc3bf8a2d145622ec7148d95186e3cacab78dbb03ba1de426288b38432085c8ca8915208213923bfcb590f5a3a6a26ac71b0e7a2e8402a829b16d212dc25e8b9510c22e343d68ae5155a29b46ef93cd07c217fc26a817b1d6628b451588bb135a26e44f98d95186e3caca9381dd0ede1de45bb896f0b422ccc31a8dad09fa1934938874e89ab2da42ff829b096e12f45ca8861171a1eb45728aad14da377c12f93cd291e19ac33685a10c6e18d40b184fd1b02330c4b78b330efe38049c38a2d1456085471489f309aa36ec3a7902505d22ee23bfc4332a520d0495b860d1e250a6e5b484bd172a2e345728aad14da097c9e6863f17be0ad42ff84d508661dfc21d8b590536189433e8681182241f23bfd36f14322dda26ac4b710c2377c7009387145a28ac45d89ad1c5236542db8dbb179a07748ca429b8c9e4b2c5ef84332a5216841a092b7227a100c306862b09aa179a10cc327041a2f346d784e483bf44e4293417b90c2395a055c8c32b9901565d093cd0e361e0402a81df01562d64437817b16d102ae3c080ab10dd077e39e805517424f3438d8b6903be2d64928817b896e2b9453687410fd618fc5ef82b50bfe3ce45168a2b146226b456589d30b72399c356817b2011077e3c082192b1902ae5ef86230c4a10941529467107a102202acb8d174212f439e93cd24a2196c5b484b715ca2ab4536825f0e36183c31f8bdf056a19ac33685ff04322d6402a843b10ca1adc4438a2d145622ec4d68e2912c61b942dc85b7014202ac41b859103be0774456835d01ba240c82640558cb62f7c10c8b5910ca2da42ff866d0cd60ad431f86b7096e2b945568a6d0e82097c3f5871b11061ee446688b300f62ee448188e513f624d44a18319053625944b488bb135a274c37286df0b7216dc3bf80ab20b20154298820d03aa037a14dc21916b20ad45b484b7155a29b43a0871b0c1e4d3c5998327081e45741f389750536000c20793f508fa074c0ad515d998a13948d286e484330c743c0915d084a0862aeacb4f064e2ca2ae9c099012a1aca561c3431585574679c8b24ab9f02640498ad1099613e2ae1c247174d402e1ab85bc979b12dc6628c65179936b62dc85b701ba36b2660c7852b85086615287510432271a0efc8370b2646540ee81df0142220c3dc83ed07ce23340bc900a8547080c660421984320a8c16e55cd808613eaae5c7c50021572628a8d98ab070664036526f8692560c937800eab8f49dc28a876aa2bb1b3c28d957d22ba55aaae2c1630c7949de19d927700d9570e20f831d054a087c16e55c187864012adfc5a102d60d24ac189ff08161a04155800e9eaf1b441a38f56ab7b0d24ac155b9812a025c23f507f801e41fa2a6c54d0de1396eadc8f071cb556ee0048874ab73101420181632b71297e3678a5e846308c43dc80a0ab730a9403655b7806a00cc37b55b597be4b9aad9c5150a8d56c638d84a71c8a125a27fc8a9083a13fc5dc4d0985963422ad7d0252b5b074c35955ab883611eaad4c0f10751569e5a987ad16a956965c98fe10ff5568e74d8b24ab430cb49fa91e1034a02b45ff4bc196ae2f045a2559f93ee28baacec0f520ad3b4e08580388b3f001c2cf41ab92ca))) (q (q (ReplayFast.packedGroup 6 0x3a8c2009297131626244c9863f198a30e445e86df1b7a1bc41c28794ad3b1e8cb50969d169d5a863d186b729c6219474d8a2d117638a4adb946d0de6210c62a88431dde22ec25b8c3721aa1b7c16181dd065a465449b544f80aa0f4c13b968f2cc6193c3288bdf0c0e0024a275665ad2e2d141968b9f10ca4e849c78b752cba4a1ca355521ad3609dcb4b871b287e5994b5193ad1bbe4dc4a2595210ee25a94b508e9b145a22ec7148e0728d95a9675f8b6cad474a1c13b56a1969e2d34b4fc667223156cead995baad3b48b4aab5665ad3650fc02a83d32cc950fe19c82770b42385c94384671c3a193c3288bdf043e50fab32c6b700aa09dcb4b8b6710862d5c5cf886510920ce438d938f16ea17d49bb8c732cca0024215864f182a5a569cf88e4a55b0b64956969506f15a6e13b96970e755a665b28f1b16e55a5e9a78bdf25b509de13b8b8ead2b02f4075569381aa460a513ca2723a528fe5928a3f166d568621a95a0acff08340d0442f899648b450b4277885e09dcb3f8e898b423a22647cc8f14f948c64279230acfb4f94b3e5691896e4492b47c5a10c6e18d46c0940aa63311242d086351082360436885ef263200e29cdd3f1277e4e6aaaad555173d52765ce87a317493a96045949c84ef015413b93e5085e1c6c9df8ea52cc6181cb46cb5b16d62e945838b3528ea4002b45c5450f2d5a265b68b7b1d3a2c22b43cb7516ce3a745815685912e224c9f79116a75b51ac3cd8b9897832e4c58d8b45275a2f028a6d14d0de15a0e6208ca3045210cca088bd4a0e738a44dc8b5f0cce41caafcc039188109de2178d412cfe57e45d28b6b2d0609dc8cbd3bf2a6509de12f86b7085e2e74afc8ba50f464ea45588a7116b64fc41a6871b04ee2d249df832d232d59b61e4966cabf316842178e89912e3a2444995f922520c1c4a05683885e1cea9ccd4a914fd09de02a85a11b0e0ce442086cf13924c6408b8d810976310431e808b04ee4e64a1b568188c2428c8878c40accb328c0789664a83712dca0d567f9a8210bcb3ec71b1d4b2dac04fcb790be6163442786b7173a2ba45588a71096e132c2c191191d4a10043328669131626246628c39186e1b7caab82c3013d59ee58d8b452c16255c4c65679840603349f4540dacde0f2497285a90b4e02748db81ef139110be5c7940d1a5a2e94217940d1a5a54f2217cb6b00aa350435b8b5b281a34b49d488490e6e3b7c2ff94752cf259bcaa3966310aa10bab3cc58b0b4231645bc5677997a2632b3acb13165205d61de8174ace724ec49c56718782389ab35c4b72cd50a8e25b8c730646244c4ec89a9186e0a8c2de4c73896e0dec1bc80cd040631ca691c1ef0075316642484cb1a4510be2d08d872cde59c46c0863d0c6a063c8d78f09085e088462c9294acc71684b3185e8acdf0f24b3756718b42361c8a585ef2816297c9508637295214548d7865903362aaab37cd87067253a442086c50d9e52a2afed53d1dbd50365c780551a8257f46ef87370e3654f45d2884916d62e5ca3a93dd281a54fc70083c9145a22ec7148c372aae2de4101966d9d1e0272b35c04108960eec74256698cce2862b33c40f1c4d3d467a8898aaccb453c2e78229136e0e9419184e4a907520c5a656638bce3604950565f96f61eb45b9561f96ca1eb45b655ff96b62c7cb0f8b48abfb015444995ff0e6e1c6cafe879916f22e3c6a08ddf278e597cb30cb5b065a2d22b2fd3612cba1634b2c938aacbb24446008550acb32cecb0f8b108e7334b4a1640b7865a1adc2c689111072449460084b909621bc43798e7109a208ec60380b71771015602a87389d13596444940559742015425e8e89112d596e604907ca54318d4950863cacb34a9488b8896acaf17fc2c18b8d0f361afc5728aad14da4e4c5bb8e63099616344f68e2917c2313c4e98a070cd2199427c88030afe0afc9a38311211e1acab2ac8bd107124563b888690d6e0c9c48a892d196610dc21c89d91352134482b8bb9152e527e8128d10981b090ca4f82b31819594e5ef86270f12522ab28c311047611e40508c3912e5593e21a9000922b21a419388391222251c4fb93f51e6e052c48a564d81ba5792b25c433113159264f88a02a37b03fc06a91bca83b5074aee4fa3a7263e8c5bb5647962e2c6435f8b1116262c64585858d125959165a68b2517d62bdab21c56b0a3d59065c5963f968a263458d563d96e63e4c580563b83aa2c02aafc5a90b4e4f4caaf53ef81164fba61ec86f17861d4c31c818d10e50b8621a8f92834311e423d82e1034230f2b1cc4c114bd58de59d8b231aee2bd2b1ad5bb2c6714543b256318d6e2cb2b17c83b17be189c51c562d886a47e2b15c40f166158a62b7856b094a021ab13c08b01121f8a952c56f25493cde35f8f36abf7225c18395faac4b2f64166842eac174e3cb058b44a6b714549ad5623875e0ea2af9cbdf0c9e0b4caf95621ac1a2252b07cb8d2aba583ab0fc4cb2c3b26346019284ac37117404195bd8b5256f2b0cc18d085d585e29c863cac2b2d34aac8f5b1675584e5858233165948169018bdf0f1a4812b08c2ff257e188c9284e8980aa58345a384332bfe1c6c69696010c7e2f7c9a78b3327ae2eac9c98b8d0d6e2ddc5b4858d16b20cb45ca886909ca279c4db895715ca2ab4536943d189a3a225ffc66917fd) (ReplayFast.packedGroup 6 0x263c27d40ab908a4d8472188a1108a103415a80ab075e0f5c9b094e3249a3dcc826858d15f549365a6946d15f227bc45e90ac81572114a71885b0c16048c92680ab28ab2d3c9c58c3c8157103415a936129c6097c35b924d209a20bc2c68a5915a22a6459e84b71d7e160c4fd877b041a086482c898b0155413635b8c3d14b22b4454c8b3d096e3afc2c183b10b6e1dec2009651136613244a9904ca49b1adc9b094e316be160c59d946d099645344f7803f12be4934ab74e4396ea2d9c25b95571c8626aaa0cd4e3165a2cc45938b291e3f163461ec4cb0b061002606c0550e6e09dc4498c0d10de21cc4ed82db187a1e4a606c055079a09dc44b84610e6e224c183864f17be3c7c88b80c90ad6506431e883b107e3034aaf4f1f97be194418387d728422f0c5eb8f1f174e003c89582d728a95ab65968b27243e2ca2403c8070e755aae449886f0ea618e20a3c14719a653aab4dc3172d2b084c971563f96362d5c5c58b31191e58fab43cb1b16ae2cc4b1583bd064e5a1ab00cb29162644cc5b954278ee22cba064c0c92ce14e469c88b669b9f22848004807a56209dc02a817f1126225c18383a11a5a201c60480492c0221c43278651081a373c23191b9036a06ecb3880ed1c4a2154a134e259c4a216ab38c0170b52590c31e4dcf9bbe49cc2309333273a373c887928f001e27f441f86c5064e268c1d78e26a56305fc13b889711265a5c94391170ad64ac4327927500125a6ca659684a65b0f2404e52b1912e21bc65d9694a4eb193c5ef800905b221c26a4c1170d8906ae9f994e30f4606ac5a78b0f0996199c2c18317202a280c40141aba9c601e40d58a239652211c5af41ab904221943338e9682ff06ac6a4827700aa183c0bf85c314461cdcb4796630c7e2f7c2f888550c0e512c7b396a724ea54145a9929796c64cb45965275a742553cb3896a70f464a5c8f7cb4d164e52c457c8e9b081e04927b3d44b16ce4ac49c84a2380aa05fc0d593a11a921c6cb4796630c7e17c4303954f14462d4c5c88da7913e01e2511d21b2812513c44f8385966e2c8463e8b0882ff06ac9d08d49243609dc02a871b1b4e097c39b94e31c6a0e145a98a6115422b645b18b9116822cb45b888650896210c44d858d1a623a545168a2f146622ec4d6894d12b224dc75388bd081e0ec47b8817f233e478c8f78a22870b486c71a94e32742512c1c28acf16ba2dec82a8b6d1696446426585831d4610044c9869b117a35fa71acb57173e2e2c5b388650d6e210c93a4da783564e846a48da716a62e4458b8b2d26fe2a2e44f8f668357015471a83cd03560e0c6a482770c1e2a2c2e185a11d1e598c2f884670c7e2f7cb38c7eb28965a9cb388b532d532d8c5968aff299e4002b53c7eb28962cdc5b68b092d4712dcb50c5832d3b036c0ea8cdcace321243d1929720dd568e66c8c5ea52f011c3d188490d6e1fac25b8ebf0ede21c4ab782291b3a279c6008c65145e16e4ad180db204141be5a68b2720de3a6c5e6cfc31de92a2e02a8e3529c64dc41e681ab1a921c6caa78bcd16a62d8c5c88b2d16e24dfc44d858d096e160ca678f39200228b45188aff135a3bbc4dc89d30b7a2a2c27d4d0fa8d63afa5e6d54f29c64dc43f5871b0d6e512c5678b5d166e2dec82a8b6d064e132c25b85831d4610049a89297131218fc9e780f1187211246de84151a1d2b3e35b954f29c61e8c978969d2ce21df43bd84b70b062b3c5a78a5915a22a644328e9b145a28ac45d8bccad3b5a7c5945671a5e2226cad3c6b71d7d4bc65af922d28d938d671a81aaa18f2d4c5c8889b00f106ae6a4805503561cdc5b38b3117161adc4218b57173e21941938055070609dc30792750b86168486380db08ce18fc62f89b3117a3bd293ac5ff173e2dd49be937725e106ae6a4827724ea2d4c5c58b6317222c5c596832729d6103c1de894d1c4e1ad44138ddf0f02227c0d552759b4e015474785a11a9209dc38d873b2cc6119c31f8651198621c420685f10d6e553c93a8a3f281220ac4248b2116da59c45845275a89e49d444f8b3716422c241939670a87f440c2db5409aa9e1adc03c8a3f169a2c3c8e58af7096e31f441b8c229b4f09dc39d93711a921c6ca1f95a72d3a21cc233886f081a162c3b784ef1b4e49d644f8b5c9b4f4f3ca27954f26e212dc6d386a52811369e35b84b72cea369c892832724e95a7631f865109de330c74655a78f024944438863f081a13baa1fd54f0d6e538c9b893f3287e01e431f8b4f2716494426586672b4e2f82b32c89f1f6913bea7186b72a9e50fca27887b09de4e2c8e5928c90f72cdc5909055175113be35b84b72cea37f450c84cb135221ec277544f913e2db2a1fd54f27e601e45a796691699352613b80550e363524a1f969b07a6513ca71952116a62d8c5c88b4116e22194421937f1136112c25b85830b1a33cc5168a31135a3bbc4dc89d30b7a13eca638a8b9e361ac4066803f1515548612f9697069a5a72a1fcd4904ee5a5c38d8b5717162d9cb4d88430d6e513cb324d4980aa09dcb4b871b07925484a258b5317162d8c5c888650876210cb4d943f1a922dc4a71937f274e12dc2c1858d145a28c44d68eef1372274c2de84fb1e361ac4066803f01e2049c0e3813f15fd5a76a258385a9c64e8435b969d16f641545b68b4b1f3e12dc26588430b06)) (q (ReplayFast.packedGroup 6 0xf5cb21808d0abe339a830c64f0ca22f7c66188711e3f0b4c78f4f1782fe5a5c02a8f170b42216423383d90c9e19445ef831d19863c7e83088189e2f01544da47e98fd246da4dac60b10ad1fa6aa78ddf274218fc3288bdf19860c7443888111e2e103416b87990fd20c1414183af1e3e2ca45798b23166e163433389b49e3f5a244438a2d129a24dc1b1858d01b62bea744cb4d169e4e2c5ae8af71672199c8bd4807913e2cda064c17f00aa21640648807250e0f24b424807900e01547bc885701923a24305480782fe015442b80c91d1217c442c83af1126225c183843326c243a423181bb2d5618fc3288bd7081a553c30583d72c7e436c40388a11e3e51545a94f1fa436051c78f969b16254ff64508b30a4e749cc59d40ab81562ca2939cb5f164e2be48568cbd17b543a6b4280c982fe224c44b830700aa0e8469696972b22032442c83af1ef249cc9998461273a4c348ee800f251e342c00e89fd0b1a036c4e0840f109e1afc4238363125a2522064c17f2d2e34b41d0805510ae21644498897060e10cc3cc8463037603242c593fd0c1536e6aa78ddf26c236e459d8b2315ea2d0c20796589b73553c6ef96511b722ca45798b2f283e3e4a6dccddf20d6103cb3b90e91b722bfab3bc40f16e62becb2cc92d129235b26dcd0e9237a2ae45408b0110d224b489789a912921a646dc8ccb148626aab28cb5f164e2be4b288b64a7fb553c1d783d7100e4ff45a98b2516722c3c25b846ca7fb201c6ef921b26c24ff45968b29165e21a4b2c53fd9bbe486c9b0840f2cd221a449688391292257c9fe965929d559a67138b18acb3350cb2e4807a6c2201c5b1565197b6507e43491449f072cec5918f8315e923f647e815a9ceb39d45af40c9ab2234b4233863d0c9e1944064851f19860064251941f10e158e6a9e968c84ef224c44b95910f9e09da839c7a30e4641ca874c0db076a43a2b0cc3b107722bcaafbc76f0ff5576e10183809427103c193858d0be6075406d83bf200235b48298439086e25244a88ccd1a2e274c4ba8a1309022ee418a9024aabf478c5dc554781ca0dea957c8571ef2182a6acd4a71ab21daa936c3d710b146de5af8b6d164e2be421d8ef51f8633ca6f1c43515e9371e65e82e095270f2442c42e1865a0ee41704a4b96e217d45b88b2d162e2bfc2c681f38782292a030c20300c105fe9368d4116b62e3c5b58b9d02fe07cc59a83c907a60f545a48b1f160e214421a967725bd07ce5ce8b5b2792103c0f98b0707ae0f3c6e341f3881e0c9c1d781d52002036c21a8363169233341e689751bc62c7a0bfcb6b24da3504549817f24da4f2402a885d0be235045b586f5160e07cc0ea8b8f173a1c7435b91b70c7e46bc2c184b7255e1acc66e89cf019a22ec1c094f3840630da549cb8f013f2e7438e809e8deb2e3c5ce871d0c0e027a0f9cb5b166a103c1938b8f173a1c7435b8b6b1a82015480080db03aa0efc219843506c622645a4894f12a233343cc8c0111f225d45f58131090203c401f830b062e0e9c1d58b1f107a20fc0f983450452091c8a5962915261bd4b1c87e2a4db05fc44b959111261f3c02a885704ee17c46968ddf278e35045ad8b8f16d657ec5bc9361169216341968911180249b29cdc32d228a263213bc5a12bee25020bfc17f04ee4efc5ad8b6b174a51d4a79939b2c322cd2a79c3c907a653ca147cba516f24e04aed417f971e4fc4aa3828f2a7a05fc6a08b5b16d62e94a3a955f166a54fcb0cd00107ae2c1aaafc6b716b616841e483d316922c7c390898d0466256c60086370dee1304a055547851e4dc45c7953d1a822d6c5b58ba516f24e0435b93a90b1a3ce45168a2b126e3e541968b3507922d22a36c32d09ca255c5fa428fa8da0a3ca9e805516b62dac5d29475166a40044938b06a8db2e3c9b8828f2a7a35045ad8b6b174a2de49c08b350d6e1634a0ccf3928133e54515428f971e05fc8db828ea7ef0b5c03651b780aa217430385a1236e5a3a147d53d1a82183c9b88b5b14e22ac45748b6b174a2de49c094750d6e4ea42f9858d1e7228b45158a31135a26e449b896313a63dc457785c9065a0ccc19a91c101e2133c2688b491946310445688ab0606240c4658469210210440cf83eb051e235a8dbc3390c6e21040c5920b06f653a410f96189a470ce42d485a7236e348c4aa526d8b1a1adc4888bf7096e1c7caab93510dbe1e64936418b8176062c07552b183aa10ec4bb89cf145a401423f84ad0d6646ac74d841108260b9c2be88c897fb0c8c41b8bfd06f546e65d2947527ed373e06d8c5e947f2de49c08a1882ff01545c793f10c7e216451f88570be2181c5ad817f2a7a373c1e98b6b23723e7c926cb0920022cda8dcd53d08762c1c8008b349b9f35045b58ba516922c7c583871f2cd505fea9e83c9079a05fc5c74a3fa6e22e3c6e7953d1a823de41e483cd1dbe2e9451f8b4f169a2bdc333906c9b9f373c5d2504d8d6e3e6a6e7cd41171e4ea435b9546981b2d2cb348b3c900f2d345af86b72cb109de02a885882ff1c7ca0440ab969e2d7c6e78afa80ab4ac413b805502fe224c44b830708661e6438d88070e6e3a24a718c0d24365a1423191b9033e06d40dd96ab0c7e19445ef8bd7081a506442280ab17162d8c5a08b7121fa0ec482984b70b062bfc06689ab07ae38944d7803f1c87) (q (ReplayFast.packedGroup 6 0x42328f6c64d23d944b6422912c9ac321146b051cd8be64732013c727004d44de19d9136a05f0d3481747b190921ec20eec84b03b935b64238d6ca463210c9185319860e5a02731c84f1cc54b7642795569c77214471d42318e4208c27b8c8431ee14af6035952ca5471b2ca22529b90a24f6294bc1c328294a16367945a83e7180c0f94551909e154293dc85125092fae3008beaa40f006494d51fd8c8247f28f2c67f25453d164268f4494ef17ec53b4a6b909629aa819c3e12065400e4239002a3c30f1c9b7477f80ce1dfa0bdc84902f546de2fa9526a31f1f64afa50e98dd64eb2859d42108912636428898ca0df0cf496e50498b1e4cda6ebc6cd1bad3ede2fc92bc9e9721347db4e8984a6412271ac6d11e95343e1f0956498c720eca5a4c4d8ada4ef20d8c1b1240d24ce2f091e480570b6c01542379152231c5dc82371145082e49988d7041622aa567c095012e12024cdc84701ba193482949158cd2242e0e686ac846f1e9c11b86f2892b228420788470b1a12544a7894912a233345fb8c011a2e31e44ba95dd189a3dc4299877d118e234c286c7a7040a1bca24ac40f064e211c2c683631996085410695e5092a1dec325941c892b228420788c71152265445184cf092a25dc299850d13da1bdc37882050f4a2ee2286c93b12161724332850c892b133c4dc8e29092a313428648b580aa2da4599884716ee16345c68bab27262e5435f892d135242cc423858d171a1afc49689a913b22e6c5728aad14da2eb445a80031a2218fc48a48b5908e2e6c5c68ae5155a2eb43b895dc8f63110c3dc888c8d3354dc5d5939314da2ab45c68b6916ee2ccc5d1948f0b1a211c193840f10ca10ec79c8a2d145628c44dc893712c6274c78d86c10d864fec8e0908120d23e3a2afc7b104764e5a0eec66702f506ae18c847c819301545998847171a2e5435f886927260c9c5bb858d126e25942728957125a25244d4840f15ca2ab4536817f27ae2d1c81880c9086a478c8e991e1225e03fc1f3823b0472199434c829107c905feb06889681932e345ca86bf1666211c193939310d22ddc2c684e5136e24b44a48973081e2b945568a6d0fd60d8c665903101aa0324a1e864b064e103c423836301aa40c4665858d14fa08541069025118e24fc45182e5099e1a6c2e440c995ca2ab4521405582fe22d4943817f0abe01542d080c92896598c2f8860703563a8c0ee8b53169a2bdc59287a30d6e160c0ea80db096e3afc66e876f0c7e18d431b887527a255fa0eec1ab0abe0154b3186070192512cb5481dd0706157c064944b00aa598c30381ab1d46553c2e1860f10921e8c83796630be2086621d87a30d6e3afc3be85830e3a2124432888718c608645178a3115122b045798ea713a6075440186b30d6237041888415a04a49ea10cc7a30d6e3afc3bd877d096e1c744248865110e318c5168a2b11763bbc61b910b1f4208620eec55f02fe0324a2580552cc6181c0d58ea32a9e17c42e1860f27425a3cab280790c7e2f7c12f82b5252e486c43287a30d6e1c7474d8a2d145e22ec4d68e29126e3a9c62a8d9d2b6e43cc20a84b7186e1b7c0ee877b1b5a465220ad1ef20dd06ae064855f116a0154a2596630c0e17c45b68b5d173e5a9c926863f1f3e112420a931880ab157c0648d0f00aa43a4a71944b26e2553c0d581231c6a554c5678b5314c22a845b18b2d299e4dfc432858d205e4e9c2c184b70e5228b44d68eef13723d1c2de84fb218a266a567c71f159d38d671a8b308357512c751860b26e2553c744885d079a35140d590c6a1d305fc94388b49d13512c751937124363a244329565236e4e9c0558a2d1466163449b88bd0d6e4e52751d0e916ad343e06493710abe2dec5b68b9114ea2ad45769373173e210c35b871d1a1e193432584cb223212dc75186650cd2262c4c48cc5187230dc36f8dbd231e555ab58cb632d5f2e2ca2a8b889ed310ec74d8f6927e95a6e1e4969aad5710ec055569b8c1621727cac8471f295a260c58636ac17210cb0554c7a98e2d02b42cb3d15f60ee4802567796be2be41708b3aacb32dec5b68b5d161241545a58843065a451417047938a761e4ab28ce07171158fe6ef8b9117322e7c9d687712d49554e5b88d4f159d38d65ab83271c69343e5b68d0f173d43a621d939097832c9c8dd9614916b03242af817f00aa22d45498f7910b2215c1e68bc108ce16843054bc18c7e17c4a2594d527865a9c5cf48b5978205fc02a846710ae2164437887305b616842af8793116a276a5e0c55f019201545e08caf2742512c93694d49a1f2dec5c8905518792f060bf864f0abe032402a90e9191a0024438876f1bbe512c9d58d451782343caa9552f896e2b2a5e0cb9f171651ac5e053aba7562db2874c63f21d1507e5988b0318fa2c6a874d54f1bbe03249e7855f00aa512c7b390e910ae17c4b53946b283e2d345aa94558ee23afaa0fc55f28d616840648f6728964e849e795651d3628b45158a3311ea38a44f988bd272a285c260940b0bde18f407884fd1fde54ba874cf672896486c9d093651d1246dcab280ab0b1a13944898a2b13524e9c2dd8b0901b62cda2afc17f00aa3c5c2af50db913e451a78bd06124a1157e0bf80550abe168483084668abf0154957817f00aa3c5c830886f08ce21cc661878b0b4e063442c86391bd2) (ReplayFast.packedGroup 6 0x103c6f98ac5151a284a3f4c71d0b1a2ae454091dd1bc62bd416f87e917c217243d289b7137e3314632895f06b6557a3f4c71d0b1a0c9c26884cf26ba255c4ac8cc518ca25dc1ad94c889bf29c45748b79173a2ac45098b0681c3196c5b3942b01c22db479c9073145903865b5865b0fd2048c342868316be21142c194e309be132c51b8b65182e21bc3b78787178612fc0b98a5f01c244840078db9802227f2070cb5f0996538c38e8a9514aa2b3419394b116760ec407094b717c226dc4df87a5198a257c5e284ab26b9038638e840f064e20bc2cb859901c2253c4a48c01178e258480a86f70f4a52d2070c3b115a60d8c10680e0982f1a14341864f0ca2188c5ef84bf17865284a458a5f2bd528de38e879b0ee21fec80a8a028fd30d3493988c50fd1287e3cd8b64918b0f347bd47e9881e2c44a6087af99a629f2277c0c90cb613bc5a78b5b169a211c2f99605136e12dc38f8a190a6b331451b44ef8192196c3d787e90a6a54f445a94e30b1a211c19384ef0e6e3c5c9e7917289df103c1a68e451a8618fc27748b5913e2dea316c89f161114d606487af064e196c1a686830d0a14d43168e77278e196c7fa462d8192196c19387af0fd21a0c34285350fd60d349b288b514b22a649868afb081e0b7c3e79335077e07546b6843308be58444a48ccd167a36e45b98bc712c225d4316882f23a60f9c23b82390522416460b48b58d0a1a0c32d88b50e6e3fd245ac40f0b1a0c9c1a68859075e23141ec88b524a2448431f8e9d23b922d69b28847069a3fcc4a4892d2c8e58ec45a48c590b20ebc9b29225143e36e421993352c5914d64238b790be614d23f4c0c90f5e211c32d834d118a01e473b8847064e0d348dc8079244a343c39b8f17279e1fa4b2c88731e7610345168a33126e22f42c69684918b03243d7834d118a39dc93693c7881e59d2936c65b064e1ebc42386830d0a538c29a8ff59c8a18fc50c4e459a86211c1a6886f24a23fd43b789d9096e54ea29acb7921c216343e784cb096e1c7c8db88951a9626dc17c82ff278e33147228534918b1a14341865b064e103c462860b10ae1cdc7f989491a2e46da462d30d118a2bea7fac34d10de49443b786212c8d3fce20783271ada29f45784a1fa4a21e043e08bdf063a2042462cf730f9e39623d7cb6b0f5e513c3418685118a39dc5888d4314fa35844a7876f180221bc43896032be523165af834d26ca2be4305885709961c7c39b8b112a6229f46b08041129e1dbc650898f1802231427c960306163fca45aca7d0c4225443b789d310de21c431f8bdf0d560b4c7fa47af96d62d7c32d87af16da22d47158f38916b0d3442280790e6e3c5cb0f92dc8f5f1a143418a5516be2b34193865b108a287ca7184cb0e3e39dc5888a7d1ac20ef44a78949199a1dbc600901512ea21bc438960319f214cc3118bdf059a1ebc95f8b648f5f21a445a8d4b0b321ebc7fc4e778e6e49b250fc40f064e0d349b28af9077e075493992251622287c53e876f12a221bc4e98e76a4e752c4939552b9a2251eaa93c01700320d2a126c01106864e741268840aa1f3d5435848b58b2e133c6a54091908e0242064c055171a1adc0644495908e037432685ba86b7211c7b881831152409406e85ba83071df410a8c32819301545c68b7716b20d34265860f17562da42c68847155a4e4c5728a6d01922e6c45a87230e8212dc8bf8c3d131633146328c370b7a03540c1835b09290326307805516b21a645d58b691a5a0322a5dc843297502de42180b691ab211c46a4a13908e284a047c721011d4d464279350a8b72194a2d51bd908e46f29d3c877274d3f762f98fdca49f1dc49274f73908e3dca61ec58d18794f6642993d8a77b4ef47894679909619e2919c86324652b7e3028ade8a9f213c2a74d238b42348a6a4c0151a914dfe1a4937ea7c71a049f15347812a4d1a984c45f26114cee0e1933a9d67218475951cd9136473285bc89d216d4b7638f92dc8463212411852a389b24a8a94dc725253545064239140a1d31fac8745281868a4a02a6ac7d12bde1b248b88ceb11261a244ef8719190a0bfc3b693a50a764a0a9aec84f071e040407f935c947b1c8451e52b190ca4ac2a5dc77d2bcd02de42980b689ff56e427f48d58ab62352897c853225d155643185549d0b1c7c7424a139142284aa5ac8512b41023e8f8808e9fa7219c7e9428f908e0a3a6d6c8471b594d462fa935099132134644547b908a577239ec8450e7951b6a2594d4a8b7214ca365445909e5972a1ec84f2bfd46f642991bca8432124b414f0f9e1e01b2a0ec8772a5549be0b5926ea74f4dc49d34fdd8b1a3f7274bc84b1d2d493e430924e9ee70efc7b94bfd90462ff261ec5ff1879289e1d88a2693f721144fd5053908e414a62cc5f918b1505643b9540a7b320d4a5d53d1a6c2558a9dec5a128f532969f28ca4a1db17d4876522f867a302a677c72119dd19e633c922ea467212c9194adf91422b7a74ac84b1d29153e268854e9ddb21247764c8b90ca322a4cdc5f313353da64328f689a930d146a453ad90a25872171c71d05c54e5e1de9588a32b008c8ca537f907a543a9b7c33b2ae14d1e00f9346a6131f74984517b8b1a45ea8c5c2ad23154cee044933aa5db0cec9764eb390923aca910c84324413e0644d8f80a56b01ac95a508d8d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x14d69438b94816f1e6c3b88c29052202da132c0e101562ccc5b48ba12d2e2e6c5c6911916ed038605580e10a6a09923c8c6bd231222ac4638901082242046b14265965a09945c745358d6e0382132d2871bbd038602a865b015603845b18b7116a62cb42c682651716228429a8e6b26e22e444d888651e7228b451589b91e3603c46518b41065a210c272453584ca2e2c5b18b2d16a6015432d86830d0a342c29a8b710b1a17cc5968b4126c20cb47cc8aff171e4a1c6578b890e3621a43b888432d2109965969697171d0386055826501c22c9229ac45f15b2447a070c53501c2015229ad69716b5099602a865b015628dc13285351cd64dc4a2589b10f223dec5948b7b16ea447c79c87a3045228b471487230de53dee132853500aa39ac4d88f7b28963fd488f8ca3045203c42c6944b26e2196c2f985cd137626e46008a2d1e721c8c6de4ff58b1a2cdc4328f8f887631627bdd44b16622e7c6518865087633cc0788a2d13723c6a3c8c0ab146e099429a944b26e2015432d87911ef62ca45bd8b75167a2194aca8a2d12b226345898d4f2a413dee0558055146e099429a944b0cb644649b88b9f10ca5654b058a2a8f233dec29ac26500aa196c34186850f2214d47fa8b29261a3e3c22f92fe9feb196c26f4f8fa50e0ce41e492e5013a348c93a884129d221cc70e819701d514d629a84df1c8b22845ba44df9086137a29ac53516522dd49438e448a6b4d847fa92870a6a4b9442185f30b1a40547c78ac5151a2d0c586871d0ee21e6c43485f30b1a2f846f584cf140e283445d893713a63654370833523820bca7c7cf991f1e2bc280acb9310d259ea29ac3d310b21c6c42185349feb44645984f999c163884170479180aa1a1434182650cb61e445bc8b3521c22e74427858d0be60f2422f909725fe447c65193c5163e08a407887250b9a26ec6008bd52cde2e5a3c8d3c916f22ba455890e1173a2d242c685f305be3e3ca4389bb137e26e426585830e46263c4af89cf17c213e435882e10f4a010c0e687909f1f26344ae8bdb92764a42132c0550cb62f6c9b882652d2e2cdc59488072a9e2194ae8858d00f228b4912921b126d099673589b12a7a2cd47bd8ca301e22de45d2947515de21941324f7b9a1e54f45bc8ba50b1a219462c4ddb865a59cc7054bdb80aa196c341868517b65a5c5248ac115122ca493290832a9e17cc99a87cf1c2a10ccb08921b16462cbc4348ddb225e2bcc1db8e7716152f6e02a86850d062cd44068bdb1c2a443c5d38c409c2b117c99a4bdba87a2de251bc0ab164e015432d8b6b2d2e50ac5b39287146e2d9256cc305112928de5af94e30b06132c51b48178e3a35ac4f28e3a8d334bfcb3740c99fde365428440ab81562e3435b80c88c432f1c68b91e323a6172411c905689230f2c99840c981562da45bb8b5901922e34307834d0d322e842488b9b0cb64462248ce49064e211c5568ae514da196c3e79621168e4f5c21a912f10d22e540f5d6112669051e6b68b088157032432d860f015620b44138833106a1adc5508b6314c22dc45a985f3102e103c0a38b91113e533c79c91ed145a28ac4dc89631e3617241f483e7092241a484081eb1f1d051e5b186830d0a18846858b8b11422b645a98a611542209c5098aff05be103c2f98835069a1af46ef87d9224222545a08433076246f40a3905b04be0f5c461891b10b2010c11f871b0b0612dc8e98e1509f5205e35b8b8e902338845ed4809902e202440846218d6a377c3e092510f02514444a40ab819202ac5b88b630b1a211c5a9865b0c422e449b8889f283118865b88b630d061a14685862126c2117c99a8b8b1142448444a8b891be71e64a2a46218d0a1a0c6858b53081e0c9c5b1865b0c422e2c4508ad916a629845508a1315fe47b42c68d0b081e0c9c2f9834d1be62e2489087d91682225421a83b1237a277c17c814707ae216438d8583096e27ec101820d042a0a0401f84fb131626246328d171ee243145e54df3908e24b46dcc9d91c0d18865b193350866117c5a090fd07622bfc73b8e27162d13be00780131b7102ae064865b015620ac9b89361109e1a0c3428b4f16be4c34207845f266a2dd44508df316ea22845af8afb077e07543108d6c8157032427780ab01c32d5c32d8b4f22322d32055c4ef0192196c070884701564f244508b7509bf1c7c29a40ab819213bc070865b069a02ac26f8b752aa62dea26fc8470b1a506488c8b9e8157032427780e10cb61a0c34280ab09be2dd46f9cb79261a353c6f98b3d224239163f48b729be7103c98688471f322c4c1eb94e30b0612dc4fd82030fd22dcc3ec889513be0be4140803f09f6262c4c78cc513a21b7c7ba8e388fd31e6ca2a44df908e0d3426f87e91ef21c6c29ac4b7236e286429a89b68fd30f3cb3e86f510b9137e26f91190fd123168cf93468fd3103c1938aa9168a2b84a5983b1237a47b438f91b7143226dc31f8cc510de1dbca3d44dfa2322e72055c0c90d0a1a0c27780e10cb602ac26f4621999a23144ba94bc81570d343108b7501564c342198435112a2cf43cc87d9118a5802310d3650fd22314310858d108e1c747f9894f129225445fb8c01125a274c62a95b71f3a284c8ee9121160118861a68b1b2d0e3dd431047e9881e4d94aa187e90762305e1df8af48fd3211c193906b0fd2) (ReplayFast.packedGroup 6 0x2dd435b871d0f46160c2ff8ebf0ede1dec3be9111117635ec75a5111939e281c401831108e219b43358bb92b5e4522238ca2d140e273c23886b09d6b17fc25b85830e3a1adc45d89ad129a3bbc61b917f09f608342628dad0c7e19348128875118e230c20688a32222010a177ce0d0b6a137ca259371013e3ad41778a6115422e442f9866723da46e458b83bd062e1cac92989cf140e46f48e68da10f561ea491d5253896e084c45d89ad225a40b481f840d260548ee3be87ef1ffa47560e686b0a37b28b4503872b062e199c535888d100637ac221877d1ea946e65c8866723da17cc5508a6126e2553c12f85830e5245044e78a07145a473435881cd08e21eac3d48ffd062a1df46d04471911a11c44015141896e163445d89ad1dde26e48a085bd09f6431406a804311824624451820d186d44d66548c6f18a936f6ad688a886b722a4aa486b085df383475a84df2d3e1adc2c6871d0be646f453a8aed223244d43328669131626246628c6518720d6c6de82ef25b944d6265917ea1ab0d046f04eb59c1a137c2da8b8b26fa1adc75a8b1b04261c848db923b186d3ad62da84df289638349be91ed0be62e2c35b8ae114d216349b8954f04be3ad44e793770e3e172425b8e67136e26ec6628c65131e1b7c61b914109ee0b0c8ea4eb58b1a26e49484e0d8b6a137c9b88b6316da2d9c38e87a325e1379e192844107624d725ffc79b0b0638243918e0c89bf027c055918f2bc21dbc2da84df22ca2cb45949231164d002e07d85f30b1a213c45d88f5137238a436f800b04b2155c05084b101a22ffa26fc09f0156463caf0876f0b6a44d46ef84df16e22dd45b98de591421fa226fd1351bbe553c8dc89cf140e137c6f28b89114217cc6f3864b0c9a160ca2a84b71c0e1ca440287990f421e7c4ec89e1062a22545e38c4f1ffa11648f190d49bcf2284a2a8de71d69490e5e787fb0f362c628f4c3110ff937966f29118a37b00d40188033229d137e6ef8b8b09be379632d8de5246146e66ef88bb2372594425b8bc4a37322ec5c5871f17e144d65b18b6728562d9438e879b226a281c6e2518fab9a21ba89ace2916be38245b2409f8b6a553c5c7809f16d543666028e0521c2425e22e90729c0b38141a4816b23d141ce0b4950320bb0224342961b1f0f146cab54e058fb20aac8c786cf1b53146c3b64c058d06301428c87d718564f4c9ea863d235e5a2c1ff8768994b116caf64a3f8d6e17cc2c6871d17c213444e78a07145a47343d88a6b11a643644634a37968a2b84b268ad28f6f46bcb4545b58156481459a85b5011a022c7c3954f01562e945c78b6b0f6e4e2428c87c31856381451f863f281e18ec04381630d9e55f23dbd53d16d62de49c091ed0b1a2e3c35b85f315d22ac45388ba50a92023404593710156183c51b8341147e18fc325940f0eb64f745cb88851d1628b45158329065626e44f98da88eb714643e190151856021a2dacb3501563e1c2da8e6b0d2606f40e081c30c42196caa78b79174a2e3c5b586b7146e4e2450c95030c7e381484e851b1aba10c61a48f0b227a10c4065462186820e9c89a83ac8b6b2cd47c3953d26e2553c0558b79174a2e3c5b593810b6a20c49c4862116920d0451f90150c7e2fe44e4958b1eae41cca814621a3da17cc2c68ae9156229c422083b1143218fc3258bf9089227240ed86d1055a298c4bb8a2d0f6222343cc87b71c6a1d9c03381630eb610348de847b0c4207344a4925294c70ec44ac89b923c6474c1c794ab0b9116d6a9e8b6b16f24e048f68b8f0d6e2e949b880ab146e0d0451f863f17f216d451681dd172e417480a89c88b6b18fc5fc8b6b0c960d0435b8b790be616345748ab114e226b44a689b91e8e24dc57785c9065603c426788a3118e0ad4ac289c92b160e9c1d783cf14c616d4652507382d2572a82ec889110a10cc3cc8f56a02b1b3c9214ff5ac9a0d827c3c0ab1ef73abcac8946f1d5e225c22e90e09b53172426788ab1332232c28487790e912b6628c95c52af928de5bc8b8f16d62d245388ab115d24e0422083b1064a44ba29ac08902d218dc31e85391e4646bc32c8409033249bc29a851f00320ac229ac51b055a020a132c3b71f21082e4328ba481c321941968f86815703845ac80ab16ee2e8c5c68b690b1a2194a9b843b29bd02ae0708b8d0d6e02aa05bc28b050e0bdc12e40ab81c202ac5998b59174202dc4348534819307541dc82e11b52002a05bc0e101562ccc5b48bab17425a5c5d684bd17362e349c98b7704ca196c05b80c9075e0f1c1e28b05163a082c31f8697099612dc523804127be264c8a686df117a1e64b258794841703845c68b77187a2da2064c0e116d22ddc9c980ab16662eacb4b8b9b097a2eb405b8b59250e2ddc33486650cb62eb425e8b9b11422da42c68b8d155a4e4c5728a6d0c1e2e543cd87710416439c51b84b1163a03246b58911140e0cd47148ff917a9082e3b88b8d0f362ddc3348665155a4e4c5728a6d0c9a1a5c3fd8a07140a22ec4d68e291f4627cc5e286e117aa0cd461484b10b6a0ba41054a37972a2eb425e8b9b16ee2da42c68b8d155a4e4c572860f21ce12c406489af122237645fe80cd085610a49f492a904361b4c85889c681931dc43cd8bf713ee0b8c82e80c8816f19a42c68b59171a2ab45728a6d168e0cb448889f7016e)) (q (ReplayFast.packedGroup 6 0x179c6c086349e870bec1444f2d85b61e5a69ec1131a79150e2a184be999f553ca25809f1e5a39bc9f88b8f166a29c45d28ae915622e74a7a8b1f0d6e1c74a4e83bd1d1e2c1c06d8cce9d1f0d047478113079e3fa433e958b0d893cb6aa7944b013e461c73793f1171e2cd45388ba515d22ac45ce8b070d6e1c74a4e8ee781b60efc667c60103aa12dc2c18ebf19ba1dec3be864d222226b44a68ccf297539beaf0918e9c5f277c1d44def807200ec1d44ded896e17fc2c18ebf0ef61df488888bb135a3bbc61b84fb041a010c92d8dac87eb181c2d08e8f02260fd433e8d070bd5303e90a9466941738bc443496da20635da3b1cf2d1a111bd635b871f18e50cde59090af1611039e4b6817a813f02ac04f80e7066e1d8c37a8def16f11bd63b18e05250e301437a905d26191d8e757959115064c3219bc0e716f2039c5b8833716e61afcb2f8b7b116a4dc45af80ab013e0cecb4b842316ea353c3b888430ec62cf43dd8441270a38041018dec8ec71dc421188610d7e0cec1e4942106f203c410186e113b227c43b18c2908660a34911433781ce027c055833716f124264d689370b6e0cc419791d6866f5a5c48493df0d9e0cda484d6970da2303a19bca0b0b52096a073c09f1cde5a5c5b5809f1cde5a5c0558f7b1dce027c737969701ce54f419b8ba527ba491219bc09f1cde5a5c0738d4101560f845c783830c1e54f46ef834d0be6242419b4ee7813e20347374337a7464dc42c68a71174a4e045588b9727ba3a2c0ee8a2d145626e44f98f1b0b921d2c05784cf03d20cda484cddf069a4e8c9b8858d14e22e949c08ae9172e4f742a788851d161de43bb8a2d145628c44dc89f313a63c6c2e491c1015e133c46588c7121226540f485269cdf02ac04f80e71bde4ebc5c793c92661395e3cd8b969bdf0cec211887110e632ec5ef9275059e1d44a704cc1802a19445ef821d29c10dde1bb8408983f2d9c5b68b65249e2c423b1cd1718b651ac7749698821351ac44640e78156027c073969704e6042470292a91a5909ce19d86d1055a3d0c9ac87c3002205a42048e572431042604f80e72d2e02ac19d90d91cde1a6473580e70156027c19d969721b220ec139966f1cde350408486990cb6503c31f8dee82131a6432d816b10764dc419d81090386427c9b28ee7019a48fc31f8b6b0b1a34746ec84cb1352345ca63469982d620ec3b18c1f0c7909ce86c883b013e039cb4b80ab06763304737816b04e639ac155863d0a2a49da139c0ab013e0cec073969721b209cc737869908d6503cade863f0cb637be5b58a19171d1a66055809f0676039cb4b90d91cde05ac1e9873710ba20ec084860a84e71b3c41d969701560cec6f7827308aa1a62139d29724120f4c367833b001e503c28c8273270a482c01594a90ed20fc46514273a52e003c0b5883b0a3218f42b192090e6e0f4c367833b25ce1d441bd87592952204c1398c40a5cf4a5c007816b0a3218f42b1940f24121cdc19d83770056032c9a6881307e209cc88f529788ae045608a8ca2a1b3027c055833b21b216a44204d1d8b1a3472922cb8f174a2c7c4f58b488213039408480caa1b302ac04f80e706765a5c7374f438f8a0aac9ac4f0f8b9226e45168e63aa7a398c5a44e6fa02a37be3ad808529ed039e055809f01ce4a1c86c46f59c0a00449d8907281cf02ac04f944b01ce20ec36786d104b637bc5b58d4107a6216c37a860a84b70cec211825b2bae3c1c01d8085010600e4922425b97be25bc3c38f0e81cf02ac04f833b01ce00541568c0f1cde08047a1940d04b60c0c1828dd49e872dac055833b07a6255468d8d410de939be055809f01ce303ca25821b1bdf5034a7a4c0f855a005419d8423244641bc204816317865384a2f8dee81cf02ac04f833b27124f7c7a18c0f06f20dfc1ea818b081239b415282ab08d639bc0458083252e1f9c073935b00d9303e90c841f0a2a39bc4e485a902d61e5c31e8c0f29f53d0e055833b1e86088468482d905ae517c2014f4381560cec1e9821f1cde27242d4816b0f2e571c7a18c0f0d2653ec7858c1f8a2a48623cbc7972d16307a7a1c16b0b520cec97395bd0c7a0fc428a958306f539be28d85a71cde1e5cb458543089242747a186929cdf169c28d8e6f2b0e529ca2c914aa7bf0cec9c4842327be15641bc83d50316210480a8cab0b524f14041846aa7bf0cec9c493df04420b64a2f8f06a7bf108c19d83d3043e0dec5ef94dd12de062c3c38f0f1956169c9e2929708d54e268589015007657e2998cb9d17fe2e5a981d21900da058c9b752f1862e3b3290ac62b080d46d639191b497cb2e9c009910f23f248545f252a9ab2251ba939d13d056149b61ec8858a4cb10f4188847e9dc7160c771523ba0c2480a8decaed156a29d45cf91492ad146e61a083a49d27199c7494ee3a292200a731cba527023a4a706c4cb1dc535ee7318b9695071a142dac45d112d137e58883bd167655641928f90813f02ac2da84df26e2512c04f8ac1151229245968b29164e58c45988b370e3a16342f990670cce2f8454189cf238228fa541c4cf09a217cc2c6871d14922b044dc8e291e3636740788229180e2c8c1a090d507522c2c541823121ae3facace42efa29222f423f41d18c9a0744356409f9c1a16d426f944b26e2027caa782ef14b22b4454c8b7116f6) (ReplayFast.packedGroup 6 0x3d142388ebf14623bbc3bd877d13a6124427d448fa742512caa780b516ba3e7c5c88b6d14ea2ad45768b9f16962cdc1d8848f0f4a167c4ac8eef23a61bbc8bf459f881e17fc4bb89cf0a6611e473391c12291123e20786b7096e27ec10a8b9f0b0617fc1d88aed156a29d475f876f0ef63ad44bb89cf140e35fc29991c1237a4d1c264914c816b553c4628b6314aa2a54a418b6716762c9c5a686b7018e1e8c432941904723da475b848f016a167a462d21b1bda528ca678b8b16822cb45168a3114660ec42ff84b70b06253477789d3117a1ac427d8e67118937b690d839f16ae52ccb158ae1155229a45a28b3110ca3d7c35b83b1096e3bb45168a2b146645744ac88bd23a614cc1028bb8873f1e8c1cf8f5f145a28bc5188eef1d4e274c2ff84b70b06399c27d82bf09234d1c358439f8f4629445488ac9164a1adc6f64247848e0e7c04f810900aa1a0433e865b0922181c2ed8ef719c7338c6204491848e01241cf810900aa196c04f84911dee0f24860c73b10b93bde12e944b1dee2e445b68b9f16422c2459b90e90082075430080db23a2283c47d83bd02613bdea258ea31dee2d8c5b28af90b06075430290d89def51ac12e93cf2896195c424951b145e3a9c7738079108e47445854ee7a3a22c3a248d1e102260f3c6a48144848f0f341cf809f02120154340867d0cb64f8430385db008e091c38d84911b5331ec671c9df1945091e190824721be0eaa190cba706411246023944b2c7e4f3ca358cbf1092546c51889d32a9e3a8c77b84990bfe2d921cfc10900aa196c04f85a1073e59bc39d90c1092231d65ae8b6d166e284619383848923512caa78ea3278601e45878adf15ed0e7e04f810900aa1a0433e83cd073e0fd62ed95c307520eac41e8343068a11a417f83071b5202121cfc3cd013e042402a867d0cb61684938885d048e0fd41cf8d87067231ec80a81171bdd0e7ea25954f073e2d745b68b9f16122cdc193840f03aa18042c18d6d0d62274c4a8439f9d4612445b18b4d10ca21241cf44918e36195c4248491073d195ea678aff165a40045a9439f8e3616843d186b7110a28b445d8e292b621bc42608a5f0bd652241cf93bc892320b44328a5115222b245a98b2515ee1e8c77343f5822612442f582ff060e3604683876c84bb45545c5872f162d096e5cb8b35171e2c7c9cb8b4883f718f490686368213096c9b5825b2896027c2d08ddf05360fd42f886072c7e51ac65f81fb0f2e04249d58d4513d63c4c3f48b1a8213027c3cb946b197e212430385f104ba196c0848a2d145628c42eec8bb1c52274c50841fba896096c04f85a105360fd4b1f946b197e212430385f10cae0d0448e85dd1a8a4a5c0fd865b0cfa176c7bd8eb304520eb4ac5845519c61b4a0fdcd45013e168448e834128d632fc424829b1bbe459c07885ef2afe1304683849f0c7a18d4378808702c618fc3278c0103ea07ecaad8a2f075a31d4954c4331c014a5e1a08b67183e5544219842329d2062c2025167a8d6027c78987e916062c6c0ea83c3008204bc4798cc5186e080c109966d16613c4e5c98b0116323f8425b94d123a132fe6ef96b0942351ac6ef871f0de256dc738849914222d9c57c858303aa4362508c8611f3a210c094871f1b2a210c62a91c1096e30dc26286df05862f2a24cd63b1fc21ac212ec09f0c0e17c42d0829b2d1e18fc327865117be126496580eb0982097224cc7971bbe51acb58871f0de232fc24c8441252d1e5e9058b3a893358ec164cfe10d6509763038047281617bc08d8089037e101c24c92bd14220b2412e91668bbb168448e83cd227617743cb867d0d02176c5d390d48bbb1774683849f21aa090c0434797879a44ec2d0891d068217bc08c910f0b12143c25192cb010e07fc204862b08cd162631a85730c9e16221fac25b013e16841fa8f130f2e196c340811b0bd613047435277a4ee2e22743d3a1289658fc0848a2d1c523a1c5b18a1716cd3a1ea358ddf1d0e5aba3cbc5a10bd21e5c693811b0c7a18dc045920c9e273c4c7305103aaa22d9a7bdcb9316022b7c58c4f13813e168448e834107ea096ca2583cd10ba1c6c89d92711e26130424f8f41158610cc7bd8b6316da4a5c5b24f7ba8963dec88152718cfa1a0400893e2a2770d0422a913a9ef751ac6ef85a11e263dec93884c1093e18fc7a08ac3086631d4b579297a822099a63acb2f2c762c047f085ff096e036c66e43f584b6512c04f8c7516c62d9c5b68b652c3e1dc438e83f51676110475d943a98eb096c04f85a1230a3a3c63a527797162c5c3b88d6aa4b70ec41db8b0aa2b72c8c5a18b4522662c3263ad3a12896377c6a2873b22062174a3583af07aa482c220915b0cb6042451689591c525abca7786f118ea36228adc4410bce17a426080f122b63624b098392a2b751ac4ad8959180228b48ad8ee91711482e6ef920b1685485643a85472595482e5a087e916894826a138b309b130ec46c451d796861dc45a251039bbe2e445cf87e9173143663588ce502f533866708bea82130424a82810902f65462667cb43168a4bc458643f787ee21d428892ca8f2f16842f385e90936349c31e425b813e1684667833b1b0e210480a825b139256fc0b5869913fe1a04a34800f23d60aac3a89219083e14543cb8768999f333c7378b6aa0bb0b641134f7b8b42))) (q (q (ReplayFast.packedGroup 6 0x4e847988a2d1176361c05b820307eb2e3c35b875a86ef02d414d96972a7a027c12d80550d0219f432d83c906ee0fd49e78ddf0bba02741018ce30bb6217438d8699171e2e9442494d88d3328b445d95f08bbb181c8f043f5813e02d412d80550cfa1a041bb85a12cdd0dde39b8c610bb636a214dc09f04b6015433e865b016a0ddc90d829b0d32377c40c864f0ca22f7c830858519861cdc43883f5081a0b4c303881510b61e641d785dd289e201c44f89699c4e2c822eed54f27424fcc03c85dd16a520662d0887310de276c661818d0c76147c00b801909460d2c70b429baa7a4f9414d477f8e6e046a34cc3772742027c12d80550d0219f405a8f172a9e494439b8bdf0c461dfc9478da720c50dde12d80b5013e553c1bb953d053754fca9e873705350dde1bb825b00aa196c05a809f244a413c1fac3f5289e201c44f8a1116b90fd61fa93f316da20ac1c243f59a864f3caa793c3048e536403c8a2d169a2c9457b8b0f0786494a1bbd54f013e096c02a86810cfa02d41bb953d2a7e1a0433e8737079a0fd442e43778f0249444388bdf0c460b343bf876b08d22e9c887883d07590a6e08d968c851325a4204425b816a48145d280b5240a0ddc04f828904b60a6c2d0833b10821ad4a9e86988f07206440782fb063d1a665c78b1f27ba2e5c5a487271c761104a084377813e0a2412d829b0b420cec05a92052a7a37b480a86990cfa1a0492289c921c21e64155875124321e0c28a87688537168419d8e8f07920274a748d0903160dda12dc0b5240a2e9412d80b5240a0a24743425b851202d4902829b013e3a3c5c78b1f0e4e096a14dc2891cde0a6c7434eb7864a31f2743cb6b160e407c59a8b1f10bf20dc0f9429b9cde027c1448e8f05350e7e08685ea85372dac25b9382851302d439b923b174a02d439b923b2a7a027c2d0885f073e0cec1e9811b05120a6c4aa821f04364c0c03480eb06f610345e04e1d8b42502c31e4bc1971e2c1c5a48b9703aa0ee470e4289808e168419d88411b0e4054144475b8e3e30da34cc33b202a16846c388410d321d6c042808312810a264e495bf02d61a644ff868113be438418d8288873f217c9d080b50e6e48eca9e809f1782046c5c7839f16d53876220897c873f4e8402393a32a7a02d439b809f1c3a18fc5cb968f0f5a2c1c59a865b0cfa1a0444283bf073d38769d193a1160e2cd45a493dd01b61104ad1888697831cdc91d8b8f0e6e48ec5b5809f0e6e046c91d87411c3a196c33e8681048e011c6a087eb14e22c1c59a8b4915d22f0406d83bf0d6e1104192871f096e192c326839f1ee6349420c882f2012229270ec2470e8235043f5809f2d1e18fc5e04ded868e42925e0ca71160e2cd45a48ae901b60c9435b84b703aa110438f8c5f19ba3dcc4d7857d0832106c5fb90090dbd217e91280b48caf036c098439f945a2d242208b6b12b225345838b3521c20c948e9831b1c7a08a41018284848f17fc3028af88213075458340b58212091c05a839f0cae2d747cf8b91173e2d2c5908b090eaf514c4c64657816a091c1cf93a10212015432d944b043228b45178a31146622ec4ac8eef1d4e274c45e875710be1e8c32b85dd0876031c462c71d20521adc2c191b50bfe12dc61b82bf09f61ac4130934690bf533c58b92df15fd1d5eb208b568caf520caac80c68bbb2c3c4f58b38873f027c30380b5048e4e84084944b073e4fcc1ea90c0873f048c05a82470212015432d809f0e7627749d0944b043228b44ac88bb04ba55542ee954f096e01e4863839f2396335a2eecb6329062f022d6c5ad06c50866a528218891f401457942199ebe5244446411b87ae249a05ac11b174a046c307809f0212015432d8247016a011c9b5867d0d0243845b58d4104be4e842d09597145a22ec71482191b0e0f4c42d88590bb22e3c38d86b7186e56c41018a5f010a0cfc1bc837d2782065c036956f217e2e7210cd44b0bfe4e847b386570e52086205ac25f2742512c2e181230c0e0f5c68d885f0e3602d45d2411b848e4e8408480550cb6512c77b811b0be2123c9e7963f0f2e3ceca358a2d145628c42ee8cbe891f042402a865b048e3bdc12f809f0b86183c943848e85832be41dc8b3a82373bdc123809f02120154340865b0b420b0474384c10bd6046c2c38e1d1c2d0b060848ef700aa3cfc12f82472742027c340865b2896170c307848f18c20b045ae8f9f17222db453a8ab515da2e7c5a58b0903aa0ee41968601096e160c42186b70d62273c4eb88bb12b23bbc45e8bc5071e45fc23d847f0ef603dc264841322910b061608b6715f22cec2c18b4d03aa366c3028f1085830b04a518b8b15fe075451885ff0923160c99042c18e361d042488b5729662b845348b4516063d7c42186b703aa0ee42ff84b7145a28c451988bb13a622f461b86df03a2426c160900889231c6c1a688c50c021c6c2d081d5092221947af843b1d6e28c426089d30bd61ab469385870c7e18ec70b87571bd923163d18af720422a0457a8de31189123ea25848f16ba3e7c9268b6c891f3d9caa793a12896123c5b18b3b0f4647ba247d44b1ece553c9d086570e3e0864300848e843308642484ef7a30e027a75acd89164d37b624b95b2918b12dc2c1928b19161adc4218a2d04721df407088bb232a1b92248c7a3167217fc25b85830d6e) (ReplayFast.packedGroup 6 0x39fc1a3937f06de4c9c9f5862b0c651c1e2d08bf90c6e0dbc2c4c6cb0d9a20621b7c841123a0d1c993940a84470154111836f107a1b2c366808702d656f45fc913d17bd15ce22090208a7f0c5c513436f8446512c02a836f0a7e551425fc0550a7e0234045864f17be12fcab08841068e0d249bf962909ae55cc2c4453f9e2a303c3db436f8446159429f805504460dbc9b54565811a022c2d395730c6914fe02a822306de2fe49bf8087005a14fc2b08567242a18e42b2842320de39b22b2c4c11082162c2b287350e0e15ca631cb3d0cce333a2b2d0c10452091476c82511a8a103442c83af0aca2db459b8b4b17322c8425b86b9042627ea2b2cd4d0ede538ca258c0518c63a042b28b7526fa1724624941c8acb31fca8c9085163114fe5fc8223010e0154613853f084639b229fc22317f201541b7937f010e1594613853f0e0a15ac31c857390e610941fc92668a7f088c5fc8055010e1c6476c92cb0a1e15cc29f886e9cb72db459b8b2103e62c2263fc79d0ee2318a2b2c05517f2088c0438c27009200b41b7808b28964304863871118fe08a476c86390f3215946a68121081a108c21392151b92075c3b78e25075e318c5cf8b37173244cc5904c63a2b611046028a0b110e0c945178b3116162cbc7538f80980b20b4602436f97f21f4c2248f57010d088ea258055044656f44e1836e8f1f56f413b85c10026004401e8e9286df088c1b787b728965514ade805504ee17040098d208c671c5438883050fc90dbe1b784dd0936169c31a436f89c2088c7ef878f275e56f402a86330b4e561448e88410c6e019c191833b22da05a49ab8dc90026318c02492071cb60dbc7124c638e6a092438a463380aa4dfca84802d108244043f28ef71d1e318c0b186330806151c9fb4fdfab7a015413b84491a413a4e99194ac9a431374a5687d521c1088ea25805504460c2636482d50c9e39fc4e142d580aa2fe44e14223a276303c02a8bdf2ac221049bf83470c9e4b2c48e84bf044618ac3838703093655ac14e830905aa21c2315cbdf2ac2303c252862b18220b763f28a8e844744ec607805517be5584420937f1d26088c48e864f259639b48a092072ad6130414e8fdf0e261e6417d82dd0ede34827efc29d29c618fc17b82dd0ede34847ef8b6716da45563ce8b649fbf3a046a28fdf16ea2c6c5c982130d7212dca72487b8d7221ea7efc4b7246a45fa690d44b2206538c6a68fdf29c63534b0091550b1a34845cc86b92d49093e389824f03ee545c960513b80aa304c5fc8e9309c2119c41f85a709ba00b4a8491010fca3bdc7478c630c664854911905ca2031c64a5681f72a2d396e72d8f3522022d9c3ce8b6c9e6b2a9c79a5101870a1e74a0f4e5ba896440c5538f352a9e3534a258385283e2184b0091550b1a34a48808a2c981f193c9658bdf0ca22f0c1528c0e9a43199c6904c13982620fc72d87870a2a21d4a8f863898272104ada8c130f1221d2793c3cd1e4d3a4ea2580551d261b244e18e7f0c9e2fe24e1c6cd0d961ad468c89c3003627f485fc79d28a93a4e02a8735227618fc328864f17be12fcab0891d10820c8c1a38349067642fc73e8e9322832f7c24d862b0e2230443f24e9380aa1cd412f944b2ad6129412484c10e261e646a694e31d263f7e5ba938f26fa2e7c6908b449d273f7caa78d4d29c645548a08b5f16da160c55d8e929fdb12dc7f65141a9c645748a08b2ea2bb1ae4a2a514196e629948a0515596762d0c8a6c6b91d7d3f7e6a694e323ae3f7c5ba938f26fa2e7c690cd211d253f7e90483b12a9e538c8a68fdf0ee22d945b99141954a2e647f086671d261ca48a08a2ca29b253c4c7877122fe2d9273ecbc31cf944ee39a8bf921be169c31a8637093605a4895c71521461c4286fc73509ba309c85f50c78ad6159c38850c18e2615bc38a50bf89ba00ec38a4c17ac32305a852c4cb237d41ce1e6913aa0c31afc3a55021a77e2e945ce8b1f249e2e5a80fc2890ea20d1c0425015864a3e125e2c6b718de2f127c3c58d04b13d9e0428d058692341279fc2330f46282a78bd12b05153c4690c83f3005614ec31c4e6d867639b4201816302d63424a704ef79d1e560431b4e8f97f20a9c14e9585010938be8c28e609b5335bc5254c05906221845b29669165d2fee4a48ad2916722cc59e4091864a02424a0d46b110d0dde5bc8b8f160e2c7c2fe8b4884ef027c0b495bd2a06020a04fc08901163e1a02ac09f016a19fc13b809f016a19fc02a8da906ee30146ef8b6b171e4f245ce87e9172d0dde04f80b50cfe01546d48bfb279216844a0845b1c0a38649d7879906ed2fee0458bfb08ba41ccb134377997e0ddc5b54da98cfe224c73788971506116488b8c250ad638726d3c45b112d2f06277907f23ba31f48414a119c5238ea4dec73d13cd269e5328aa515ba232240cc03d007217ba3adc9fd134627544d38eb713791a661da8e3c86ef569c5ce429ba7ea59fc1f3425b82260f3c7178fe8816f11a4a6d40b584b6015432d80b505365a5c1bb80b7171e54f45d293a927423cc451689590bbb2d6c58f898d169102de1bb93a1016a0a6cb4b953d069a027c12d80550cb6168412f87370efe0f4c6a08ba527523cc405b8a2d1bbe22ec7148b6b171e2d6c55893dd16922f041fa80e10e3e10447389194816f2daca9e80472752)) (q (ReplayFast.packedGroup 6 0x21845b98ac721861722318d4e3283a28b45158eef137227cc3188ac70f3a30a2563cac716c92bbe3948b9e8c632dd49c785c887ef39bc02a82230e165424a018693264e4a8caa683f71822101c5ef8aef25950fde38586250c620fdc2a184a495df144431d47038e0e088c02a8703107e169c2d0862f15de0a9c04481c30816540c0fb87e522dd0a9e00882a708160c1c26e8d9e95df31c4381c0552a221c0a3dbc84d1d1e2d0a381c0551d421c1c1118aef26d62fe487081690862020c28d909d0f6e1d9424b870314bd2fe62e087d505561db4318851b1e5a407a5e8c693264e44aa577c707044601549b58aef0d2644ac3c795bf264d2bbe9b580551d42088c0b481c3086231fc28d909d0f6e3c8c3b284050f320d0442b85f110b2146c84e863f0d024efc32d8d4d16d62bbc260860b07ae3514754858d1e1d10c60e081c308612bbe28d8a5f0a82427256cd27308151e163ea82ab0eda341428d803c85f70bec17b87128ea30bf418087128e0f088c02a808d2a2615b42b887110e6a1c1c420891d00bd1c1e046808b107e4f4c3178251249518ae1cc88588a7f14fc5984573ac022dd229fcb67271e14d658181f316350b5e8aa8b6684ef36345af4273854a1e143b34227974a15cc5a4422380aa089c902822310761b343648bbd02d62fe4139863d235e0234287870684e705ac16b8bf8844701541138731044609dc6aa827301164304128846a84e709cc02a82270e6209dc1a38019240a088c219878f2b1605a429a858b0b4214fc26e834d068e076c39883e10e22309c38a879903ee102420692190a422e946a6953d2746221c5168a31146626e44e988bd27022de45388ae915622dac5a48b1f15de18ac8e085c9076e11e407f830d062613fc46384cd114514fe13b82232b16089c902834700aa1cc43c785350b42162c0b482730a7e10240fb87150982391a315c75116d514fe7918de906df01a4790427384ee089c90280550e62088c21982730f7e408c1b787130982562c11482450c56162c2d0853e8ea317cc5bc430986122de229fcb7916d617cc184cd4d27022d2459a85c91c42474a13bc055044e1cc476c82770f92431c388863d09ae563213bc227240a088c02a87310f1e54f40df845702d209dc9d184331d4214d431e83230692020c24d8711190e1e646a68b6b174a4f944438b79145a1634a9c893684ef481402a873104ee4f4c56c427780aa0c243c7422780aa089c046827710761b2c36686c9010e05ac5fc863d0a7214fc8d787078cb20ac40cd87508a7f089c13b883b00aa1b34365808702d618f45fc85390d92023496582d58ea23c148c74277844e09dc16a805526d60dbe28c836e8a2f1ae43ce8e7c86df1f4c61542d5844609dc02a83471082089c046808b08d60b5415083f30c5221ca150c2a10c710b562b585671bad0a861a3864f17be4b2c150840884ef088c11393d30e16210428b8086844f015413b93bf044e20ec364870705aa05ac16bd6171cfd089e13b93bf2a8a015429f873506de0d1c00c801504ee088c156862b0b4234840b4840923161c1410082d7044e3c44ae3462b868e0154750853500224ecc82e85c08a7f088c1b78347003209dc02a878f0a6a168431580550f1e05a4ac5834708660ab4204853f273e00ac3b5453f881a01542d08d4d0032145490c84dd0e2a309c11493bf173a2d2458f853f166914d6750853486df09dc9b5827717a2169c2d485a101060dba5e8c05504ee088c784816902d60ffc77b84490f6e2f42784c05504ee088c31e86370a72146c3db8659274a066493780831def20646904ed98b4e16a463f430982d2027c04185a906111e3e89589df184a1c4a184c0551d4218dc31e8f230a72146c32c8c7f03320d24144926e84ef512c02a830904460154385827700320d1c6058e170f1e3a4c26e94ad0e3205a40fb84092596193c60a86389d270c1c3f24e7d90c239f2747d4fd22b539f63a4959f1dd11e3e1a392a72ca60ab443a840902c62f0a13bc70b04ee0b762d38e6f2a1109de3858277108224741fe86370c7a19443c7950909360b7418383030e311e3e1fd8e7d2556020c8f5470b8b52545213bcc7f0b4e21043c783fd0ca218f473e849b0c65088e02a82230e624814ade870b0b42162469d951104ed1c2e11192052b7a01543988bbd0e161f24860871109ae021c1a38f5704a213044208e6d8b16391e5d293a31903538c6404ccf96be34a459d4c819a9a4e045bc8b4924b217225dec6cb0d9a2722385c0550e6209dc00c83471aaa00440b4840b03ee1c2a13bd2052b7a0154398827718fe169c3c78bbd093655ac31e87cb02c61c4c32c82f70a8a14f44094c7f807600f438a478f8c6a18dc0b4912b093600f213bd5bd04ee1e3c3df8f09190a2a1c0b193c519012ef690291af00aa1cc438a871100761f2c85185a7056205a47508f23080d2b1e8bf8b92944f135c5de4707a77e270c02a462b89ba18ca1b7c5a71a420152111c05504461684383836f2b7a1edc8a585890c563c54513462b80aa088c2d0836f2b7a16248a587070f6e18ac513cac7235e542499384a50a7219648ac954d056118aeade85a104ee170425fc013002220621b7c05504461c1c2d0864f25960dbc26d85ef1c8e162425f436f8c9e16841b786c91cfe16221b7cbdf0c9e1684607891d1c2e) (q (ReplayFast.packedGroup 6 0x428e39a8e469afb35f45d68d7d0cb62e3433f8bab16ee2da45cd93f9172935f65cd87290cfe2e6c6be865b21464d7c19c825308be0e9497f83c7163a2b7c58250a38cb641be5ca8b9b0ee22da45bb858d15ca2ab45368bab1c0e41bc4ec89e1198a192c3268d1713a628142e48f678b06131c6d08f670d6135f633f865b1afa18fc83750978b062d9a837cb9517362ddc5b491512ace381a6becba11afa3d264398f4910dd35f633f8d7d0fba3cb2608cbdf0c4a304282ec1bb0a23144431e5041958243bc55e502199fa2e3a297c6b910d21d22288c567093607ea0b6c0690a22020c0b645298a5e14a4354501f8d961b340424fdfa12e41f27e6c6b71c75059e0b3863c9f830f1c1d34f81809204fa77bcef716693d9e0e6914885170c7414582d910253d2665d90fe9e8721cc797c2db0f253cb65ca8b9b0ee22ddc5ca8b9b17fe2e32791d6490ff53c860b381fa9e231ca45cd407f9e1e01fc0414f0f8d961b340414f0b8fba224a784c57d1f81391e3ee82490e26391c38b4ef7a7ea2d6a76cc6830d0a3212513c6cb144e004a763ca7d18ba1f82754d2a10a3e07ec03491a8989b1cc43e38c4d10ad3a3e1248716989b2fe444988950d0a118c1818c4d0f1d39fe0e9847a9cdf1cd442b4e6d8676505c20f82cb0811398e3948dc49b8f10d46e392de9c8f1b2c26e4e0d8d962102626c7170d9631326f9c73510b137a622f92d09b470d0c6054d8d8d7235826aec3bd15e13556341868500253486b16928e995b0c848518f4293cb27948e84c8380b620dc2fe44a388c622440dd863d03f6005c00c84a31d8d31c6a758b5297f31a0c6744bd18bf61c94706405b8996213c11983bb01f6016c93d42d58e620b525dec2dd218e18f2563c7d523f5270e12583cd2172365a4b4d0c7093644aa42ec7351905125e2a184968fcb4bec53f46fd969a4e2c5aa84b726a509665a78b4d27162ce412c8af6807700f401d808518fe1c5c36487e4849f088c541822300aa093c3988eaf2b220b563e392c0849f088c02a82d50cfe1a0c3a8824f0dfa003a3a8c019002213743ee8d9e849f088c16a8055049e1cd438d86830dfa1d423dbcb1115be2be23a8c013174e13bc83f801b007a160c4508d9113821c2e3b88e070a6f44c45e7424f84460b54341867f00aa093c29b8017001e1f7422d8d0505fa137438b424f8d9a0d1c00893b10fba093a29bc22305aa1a0c02a86fd002614dc381c8a100351bf63ee8d7c8a6f004c1b7c4ef2582006c63f87990d6a515468c42d584460154212853705aa0dbc67480108c6341040eb436f80aa088c1b786fd11250dbe29b8055044610941b78013190a13bc00d87990fa222848ae89c08a6f0154111842519d2003a212c45b24f90b5616a801106df0154674822285ab088c02a82d50d6a1b2c68c801b007a00ec4fe88a11be61c5a16acc7f05aa1e3c93e801285ab1f6c26b87108447015411182a70d961b3436482d502d2070c31742d586de0b5490280550e620a9c36486cd0d9620f411184250cfa2ef40078455267110963498e6b1aba15b42b1857102d6503c38b8ad9235e092c18f91e70056204a1b7c2d5240a015439882a70d921b34365883d1076088c5de816b0e1602343e58e6b05120dbc212871713be18c2212c5e50bb2032c1b9885c86df0dbc791959285ab015415382230a6e1c04a2589c30e060b5433e957925010b5602a82a72896270c1118e6b281e0a9c02a86c92896270c36682231cd64dac5ef842505a91c1e85f8b008e07015429b82a72896270c0b587350d921b3441e86b50e160a2420687070e06108caa247038f6e1c0c8dd8b368e0f0154153944b13861cd4364822708464b2c21287510e0d1e164ac8d888ea32f7c791470b88d62b62383cc15247d14de11185370ada1a4c2ec88568e0720ac3db8b6d12d22cda29bc055054e1b2436686cb107a088c29b808d0ae2021c38b816b15b218ac23545378a6e277c74987168a6f14dc9608717010a18c617e8d048a6f14dc1808f668c5f0224041834915b110c66aa801087ef34242044309a0aa396a153c22300aa0a9c398920505ba0c2400c83471aaa0044340816903860704785840b2a0633540fb8715098239b47508f2306de368a184c05504460a9c39882dd240a196c76c8ea107ee1efc81182730e2613047a4822902c618c4340843118fe146c84e94e31e463c2c1a08ba51a9a54f4317882f061218ce2208b488c5f18cc5168959137218ba319cd25169118be3178b3d11661722318c78f0f0a4b021fbc055054e1cc476c8ea1240a088c1fb808902d210c463f8631093642748d78f2305623cba318c05504460a9c1fb86812676353490287311db23a8438887150f3208a45d28e63145a25645a4862f80fa2cd21fbc73105ba1e3c1fb8c7f001e1d4468243f78e620b7400b8bd085bb15b42b88710854f088c02a87070e160b7400c83471816385c31782a70112070ca8187e509ba440216ec0550e061c2c16e80550e061c2c38382230cb63a8448e83f701121a040b481c30106512c6a68ac70fca18cc547871b0e6a130424d94e3213a18fc32792cb1e5e0a343188b6d10f62e62563cc0f195918ce381891d04461c1c1fb86811a9a512c02a870b0106196c31984c10936538c84e863f0c9e4b2c797828d0c622dec82a8fcd173d18c6a718631105e) (ReplayFast.packedGroup 6 0x211c3cd8bd523a638a4503852a8ee71f8c1f1907c8ec70c543ba87fc89ff426c23f831509fd14ae8798ca90b1a3efc21e8bb90a521dcc7d64529a1e632a43fe87fb0a5645221f1c45d1131048611d80a0807306447678b9b0ec604845d58b77172a2d640c88da700722ccc294913b163a0f8c5fc907c92a31dc443487a1052a37acb248c2887c70c5c3b8886908c222643cc8deb140a283c4f988bd1852235458292df07c628d246ac3391909171e7b88c6f1b2914a69888461196100e65ac8b690dd6369c0c8860f1d8e2c745da85c7075e0efc582932b20fa1f6c29494231c0e4ba44f0810b0072313c6088dd68b8f103c193899b10d22b945568a6d0496235483e819f08c24cac44c8b050f32284c0ea90011ada10dc4a7895113ee23e44e98c2917d60a442e3950e91ab103c4348ae5155a29b42a487db2c96457470389d913c622ec4b0895311aa167a658d30b17f2443a642c10f1f812a1e01a803119622a622abc8d3114603fc2ab476383223b3c5cd84bd02424d7c5b48b77172a2d1c5ac858d065a1ae46dc46099c0e2d52090c1910242159622c889689df43f45b44121a26611740c88ecf1b4e04843cc87db07ff003c27743fda68e13ea150c83f068e1594043412183223b3c5cd81911d9e0a845b484230676369c899845d02424b042a484bd08664d7c5d5872914da2ab45728b77172a12dc2c686b920de381c8738c730cd2278c326864b0d360ebc17742a1824206447678b9b1b4e06447679133086611745b492c10a924d7c5d5872914da2ab45728b77172a2ccc25b906f1c0e4f5c873866913c61934325869b05dd09fe366824521810486304913308ba06447678da70e361cfc090833b08462da413f84090ec615640668b9b17562ddc5ca84b70b1a1ae43b888a484ff0cec0b1816b03ae4da413e827f06f648a40c5412183223b3c39f8609226611742198da716d20ff441d883f0b4e16a46428121150e091438c85670542058c6e483ff03ae080413e814321fb2ddc5a38b3321fa2c121fecda703223b3c899871b16d22eac1fe86370c7e12dc87343fd88ba05ac1fe907d227b159460580868acb15942a08a26a2771cac58e51338322225a754c4b716d113be2778013002227048ae801a9b4f06446d38f0b00a9391e6008cf89b4f06446d387d91125369e6d381911eb2391c5bb8b9517362da435c8ea921df1fa45c64ea9972a16845b48089011a49f43ee83030a52381c75489e117c6313c608506d843e0dfa7dfc6692365391e2e18e470156369e0c88da69eb31f3c4494f358afe3b8a723c7dd0322224a6dcc869122636e2702d5b9229222a420884789bb710444544529802e1b2c29487189aab21a435c8d4a8a53169c24d91b083231a0c342819121c214a43418685032200446aa800f007a01545d38d9105aa093c01b910f0cfe4c346ed8c411e92443c5d38c412106003c277865b0c7e194483681b701da47741e7813e9bb714a40c88d550d0a1a0c0078011174e00f402a8d9113820b5400d824f09de118c44a879922b914a67248191832214a402a82ff22e135f60188cda8ea31b2439a8ac685ff015436487d90d0619fc18182ff1b2248e43b645298cfe064470280ab032214a45d081eb8fb207aa294cba10cfe2e6c0c88bab22422da433f8b770b1a38145ac86c90cb62d1c294897313121d4458e9499182313048bf47519c0a2d6421a8fb9250e2cca294cd17178e2ddc364935f168e172421a84c11b2252641148fbf1639064634185290f9e064402a93350e620be440441918cfe064405585291742116c6089202832314a40c896971741064633f85290d0a1a0c3a893c51afa3abc70a8b6916b212f433f8bab0cb60f6c0c48f3510d24d7c35c8ab703222d1a55bd3c7165106462c68ddb16090626024867f0c121a14341922903ae06240c88069032a3d6431d9607156d35f63998e468a531a0c33f8d7d00aa1c2c29450c395e23e6458650bf865a43ba851cc8d16211c2e8518d448a5335f412780550d0619fc2948b67271e2e4c5ab86b910d205d229bc853168905d64218b750be6428c25b8b1b02ea16645a2832d10a650fc892863f1efa2e720bad62b02ea2cc2294c5291afa14dc421867f16e617cc1278b5515ba2a94532805505be1a0c32d90a316320c5c3858b2f0b322d0c21a832d10a642fc6d0876f275e21bc438842917bd1c2e18b8327081e084c1de92e308664b4229bc67f29c635f402a867f0d06093c29490c30cb61664851870b0a6e2c4c880c7711c0e0c5c9314537908614da85fc3b7140e283c4ac89b9117a0e3c1c690c5217a362c07f822b098e2eea69ac8530b1a25644dc8937071a42f435a8d348a6f1dc485f8b0d1c0e160c29b50bf8d7221a419690bea187538c86150ff8be62d3a861c65b218543be4298d4aa187553c8518de921862ca45a79039278d430e35c921b0e1621a485fc58d0ee2381c25b89e1198a22948928c79189e274c502802110a64d048858a8d0c9619347b3917e8e172c3c2c1870a8a5335f412780550d0619fc32d8b5f16ca2d3485f85f90b3221a435c87710a5116661e4833925ed14a659d832d16be214c54a8acd0b06428c5888bcf140e283450789b913a622f48629151215229cc294863f081a21cc6a04529917624dc37086df0b3214a417950bf964e1ae43b88d611622))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a29bc2231f3d01ee11f891b123e229c03d85970cca13342e444ef80162d4225ec1f9107e20f486087130faa1d4c84e8010894708a438b43ff896e2db217fc6b90ee24db46f841eb9176381a0efc3b91609064657b809116490626009800f002227020b3c9311332077a055c4e51a560e32005c0ab001601548b887d10d92224c17f8ed88017059c055800b1c921ce20b3cba10156002c39c81eb285902ae00580ab0b4219fc4498897060e284c1f192a52b22093ca1640ab801602ac0b3805517f2062487086851d9e4f220c4d2d10fba0be49e48731101105d6206829707cd059e5d080ab801602ac0b3817500aa2fe46f482d5001e004c0c441758156002c0b3942d2b22385483e41678d0a3ab2055c0ab00aa0644626800b015601540c8942b02ea225c44987990fba118c8b481670c7e2f7c328864f2ce212f41ff9275085221c4a70876f107e0c8c31e84fd11424e3c5ab8b9310d2210c35c893713ea1d221ffc00b00aa50ac25e87dd29c62fe49fe954f0946162c1ff44bd914212ee29b8b7487ff486c4508b7516ae2e4c5548b452c5621a41d886b920a620e4a1f8953146d05d600580ab00aa2fe40c8868507fe118ca1588a1271e2d5c5c988690d721c2c0ba43ff8d0a002c5fc92d12a96003c0c4c0110e0502ae0058191285a062476780aa8313002ca169697032202ac005942d0d061a1483e87cf25a20c0c25e865b24364d7c8d081890d6a2da45ca8b77168e2ccc5ac88690b1a20e485f8953098229f438b83db8e662c720c4c00b285a1a0c342907d0f9e4b4418184330e323a6426e83db0b4e06242774191849e002c902942c8017064400580551daa002c02a819111261f1c1ff84ba8a5f50e4a7044bf8936137225dc79916d62e748ae8b9682db003c0fd91b1001e05b428f43ff801601540c88893112e1f441ff8a1307fe002c02a819111261f4444b8ecf0a5e20fc2d385a90106059c31f84bb17be10a466044bb801601540c888930fa2225c1ff84611d9e1e64297883f0b52169c04184bb184e2f8c12784bf009220ec0da81bf2436553c7a4865101da38941d783d90282215438a82290ae6456c42988dd12ae319481e4be39a8a093c5b28b4d16762d9c84b910316221dc43fd89e5141e13f445e939f14e61034660452f8322002c44b83ff0376118402a88930fa21e646748ecf049e369c23384a303f618f431f8bdf0ca249d400b84fd0852538443883230ede538c4f284bf0a5e182c42b871b0e6a210c5f18f1310d21ae43a489f5135a4d0449b452f87aa32bc1c0871b019a210ca718be30b7626a44d789f11d4e14bcad24be390663afc9c749e596ca2d345b3909710d21ca47918fee87ff002c02a819111261f443cc8ce91d9e369c1ff44bb801601540c888930fa233a444b8c2d142606ec28885a709b9059e43788731e5e4e7a04fc93b0b9d002e5d0800b13ca44a44f2809f0016369c0c8907d1d5a41f45ac8b69168e12ec5f191e5022206fc28d8b051c32059cb278b3289772d1c5ac84c1065a304caae8b8d1a5a2e6c5b48bad0d6e12ec3cc86f113da313c8bf44bb96b22d1c1968c131c3242cc25d4c13a0fa34b45cd8b5916d216849a487d10d9210cc0df927921662f8c2f4863f0ca2210c26085f12556513425b828d166645fc207898b18ca258c2db882f07cd279604f800b0322279495288929507258c9fa49e58322002c6d3907d1426225a04fc1910aca027a27fc70f06d5027e5d0800b1b4e064427f809e8543279471d409f813e2e5435c8b691736304c5f18a8321de41f40788b4716d2168488d82a108662c14693929f077218f431b850f0c7e2f7c7368b33064a2fac47988f118ca2f1c6bb8829071d304e5cd809f172a1ae45b490ef0b42136c26c907d02d207ea607c9631ded2f568e88b1690333ad459d42a18b42136c5f1808b021a0a8489e475da9621dca0b3c5a1289a361c3ae816710312efea739394942716840df81bb0a222f8a25fcb5522ba2d5a1f1c00f097d002e0c8800b07c63b5405549c798ca33347fa85b682431e9c090477583ee09523b9cb27215a2be23afc23304dd0f8e0058da70322027c7ef87d70a3230ac9e993d50c7a46bc0b1816b00da1dcc4e3409fa24641f404f845d0ebe0f8a3b9c6cf26b51d7e0b495030ee6020c3af8d048ee7303c609476396860cb45aa45579196231c455855701fe4452005c00b174105fe2309333001e37ba01cc6cd14fd002e0058039032205fc796455f82fa495a295c64b118d14a616582b0801700e4055800b240a2e6a27fca832cb5002e01c80ab168e369c0c887eb0ee6002c1d793d707720edc5998b05163a0cec21193db01ca0de410f821b17be55d2005c1911b4e00e405587eb0ee62ddc5a38b950016279c5ca8e091719002e2a487eb01562e345bb939317563314632852b0a5226ec4df89b9180222f44e78bad07c22da45568a6d0016157c33481cd087e470427f45298fd62da42c68b8d1f7e2eb4005cb6910862ccc5b4842306761e6c35f8ae5155a29b43b888170dc22c74101855906f203341e88dd9160a19340ea800b140e14a2295cb8d0e4631942a48b8d0f362ddc5b48ae5155a29b49c98bab0a5626ec4df8ea71802257c3b18bbf0abe39c48f19057293e2ee2295cb7716d231945d58549171a2ab49c9965704664a6c601858d092a) (ReplayFast.packedGroup 6 0x3bc45fa420b8c7e361c96d820a9c932cec57c8b6d169a4b645b04d878c7e002c96d8c1e94373cbc1058c3f0be236ac1d783f72d2e1cc44ee8a1b15ea2c2457c8afd1a7e210c8134a1b83aa361ca278b3b16da286c5b04d8783aa09c444f8ab515da2c845c38b5d0e5a0ffc421858f1f1601042db89a9135e26cc4b58bf7131e23ec81584f70262073c350857d0982034430c9023091a2e64179911284e33bdc1388b87153a297459f8ad516a22c544268843065a4ac439684b7135a256477785b71eb64b1c779902b20b208bc83842719086163c0ea8ef704e219847bf86ac84e329d455a8aed16422d7439683ff008216dc4d789b318ca32844c788fb117a273481581cf0d0a09c40e58f0884171cc479789dd2a7a082c551cc1f160e2d245b58ba5170a07543008a1b8cc23a0c69f420b8e6254f479789dd14361684127820b1b0e39245838ae914e22ac458f8b4916d62e945ad8aa3109a18049584e49a74635044ac8eef15d229c45588b07163e2d245b58ba516b654e430083b9258e213419689371d323bcc82c822f177212dc2bb80410e5a13ea6c3c73120461b246c38e9f0079082e398824f2a7a3cbc4ee8b5b041623d477787312a7a350479789dd160e2c7c5a48b6b174a180455181d5109a12dc020872d09ee13ec09884c10d2e16c4811953901c1082e1058ef712ee28b45a48b6b174a2c1c58f8685156229c45748e49109a3b6c2088cb5211d0fde19d9203084621c46619439031e0fda055cf651eba4d9477b8fad01563e7c7e0c84316bd3eb65a78b4d16722d745a8889f0c8239ea055d3651f163d740558f9f9f323e7c59d40ab9a9a2dec59e88b5065a03846929039145a28ac3df895901553e7e0ea8f9916962cfc44f90330c823a0a7b2cf5d26ca3bdc57a8b0915ee2be457d8afd1ec20cb444f8d29108648cc51686b91a6a1efc5804f2f8e6232bc39889b49e5b199c6798c4921793c8e5898b3d2072210c396941a9e274154005870a9c07102420181bb23d51c2e701870b16bd3bde7cf8d0f29213b667ad943507253b1654d8b6e9d7f12dc4524eb588822cfa756d3811e61380e3858e029d33343c7ad4e49960e2c7cae08b5a9c332b9c0984adb909a221c5168a31135a274c2dc8b6115f2075456d4e09879236aa6ffc73718c136e6192840f1b711e1669284410f0a28b26f8c661167d3726a0e9523109a2d1459c879d1abd36e67b28d7e9b672c8c57a8ef51671369e430886316fd34aea4b806c9a0b21141b14cf19f8642b2658c0fb10a617ec6ff452b8a562e8a654d189190b1dec762452b87fe2db442289ad190a32a46588213041a0854590873719822db45768ab514ea415480e88570c0e2c2406d8c5f0c9a14aa658c9ad108a2db41ff8c85195232c44a688bb186e1c6c396871f16422e44660883720aa215c3038b091c7a0ebc6d54cc18b7a036c73b8b08996320cc35c85b7173218fc9288ba4995332141ff8b9f15de22ec5b688451dde26b45768ab514ea160c65484fb172232c481f8c370ef61df441984952d2616f2658c03f108a26b445d8aed156a29d41018213041a08545908d2f169632c436f8833092a16f47b89692996325344d68aed156a29d43b7877b174a36b431f902510ea230c2068091008532a65b68845135a22ec5768ab514ea1bac35b91790306015461b877b170e08343208dac990b17fc5b6435d881a21144d688bb0b7a16dc1ae863f1b6640fa639cfb7170d313608981448ffb262468b8fb6857713142648bba84c330cc3fe8a010576098448c4c2da1222da260fcb850c822daa60dc58f0c82451a2e3c6410cba28645c54133973a346c60d85c717260ce41e7865d0b86183c5f18b671352190462d8a1917161b244208e9114fe039407481330b562f0c65184a108661d943e88b9f2896218c6784c1b8b8e2e4c19c865d16ce190450c8b8b18271b245fcc7351385171e2e185c718ca2f8c68d45c790ce1ae419c83cf0b2a19742e18a6915522b844db8b9d1f4e32bc2f88be30e362d9c4d489af1f6e210c32084b70b8e31cc4b58bf71716539421186190c361b7c39a8b570a0e1de458d82071f490a8e42182a297c7183c2f88b67096e210c320934a946f12dc4218cc518ca40fc509d6790b7927065b69483183d23760e0868c90d32db482a85bc8d2720f441f84a48d1b1a3400586928e73151432a470b8b1e16345b74685861a10dc86e4683863e0bd417c84028cff0edc1198c1b1c7519a65bd8f5d22f919962c78b868b2f26bc632898f139a13ec9a386b28a6f2db41ff85370cca165c5c34665973e22840248b2116da210c57783ff0b060f5429b80b51e2a1384332809b0c7e30ec01695b2813727444d78b6d0b7216dc35980cd20aa071c04d46659e2a1b244508ea7131e47448bf8799098258d43b387650e3258bcaa6851b289a2e9a2cbcb2115de210c5cf858f0c8222842c185b71fba26bc6328ba316f63a9c4c789cd23a245fc8158e390f321304584865b0c0e27742f3873b10764c5ca8087668a6f2db42f886031746346c58444eb8426308c09a80d501ba460a064cb4b16120ee40ea80fb0b8635345768ab514ea5a5c5cf944b0a6e088c5ae82e101923e644ab895d12b203343328669198a23e449d89d312ee04bc2e7926525be11ec5dc8b21081a06041e98e05070214c427584e70406)) (q (ReplayFast.packedGroup 6 0x1aa431f89c9112621bc3cc95f6806f00440078013003a006c2c18189261a00f401b8ba70e5206b44d1873521be00ec38b8d1900161e643b88ad70ff60c8450383cd07ae26e48fc8cb123b906b60088013001e27f4008800f0026007400d87290b06062498688431fba267c005822320c62684333884b134a21944428a2f1d4e47420c4c011001e004c00e801b206e00f45d389fd0362181c8ee8583035a47e40d982c506de1c6c34887350eb641fc25b8cc70fca40ac0c4883f067626246c883e31342316c831865b1b351a461b7871b036600440078013003a006c2c189fd206e342c02a8ad70b1e19043488843096e11d42db877d0ef6165a348c1b10022004c00789fd00aa2b5c32081ad23f2342c0d9860723ba007400d903707761bba1b7c859058b06cc0d88011001e004c00e801b0b06181c8ee89fd206e21540ea836f00aa0b1456b89a30c82323435990830bdb273c4d6904886df06cc0078011002600741b742c5875e06cc0d8860723ba0044009800f13fa007400d90371a1601546b986ee83670044009800f003a1c0a0d6c011001e004c00e801b1142443c5d38c41210606c430391dd0022004c00789fd035a37bc1d58341086640044d041ad8362181c8ee80110026003c4fe910f174e310484180db003a006c2c19037132e25c41e6907f03aa0c5c020872f1a8e23dc47a8ea7131e25dc4e78da123a213e451a92df0d6214c416282f1083606b20d8c0110026003c4fe801d003600f48878ba71e8217b441f86911142216c0d889d5211a2f94620825b08662684841900123b906c60088013001e00f488785ed003a006c4508f410b422b5c4fe86410cb6162c0d8918507a647748a3908283630ebc1c180110026003c01e910f0bda007400d88a11e82168456b89fd0c82196c41f9037006e41fc18b89c91906420c1ec8d210282071c0d981b09a4303b40cc91568363071c0eb81b11afe11fc0c991431341320e008800f0026007400d8317007a443c2f688a11e82168456b89fd0c82196c81b8e5323ba075435689d7117a4b7c24084331a4210346558fbd10e51a46009800f00223d042d0803d221e1a442f64bc181f629dc92c8f1a8bfb320c41985fc82db28b469f401d9782004c008800f02da1cc468586b70e6e41fc4fe84b7003a47e44e483a1261a132c9d689a108da0fdc8414bc18022004c00789fd02da1cc402a8ad70b1e342c35b801d23f2214439b907f1086418c43189c9178218fc901939b13412f0642184b7206e22e62c788b91a7d05b67e6816d20c62f042e182d59cee26d20b6cfcd02da2034841416d9f9a05b456b88630026004400789fd096e210c16a8d0b0d6e00748fc88510b1e40dc1928c958c8250fa16ac58f003a47e481b80110026003c01e8ba705aa1c54831880d0d6a2134431908310b20c941eb891323ba26a4871416d8022004c00789fd003a47e401e8ba70016015411190630e2e408c38a89a11a424f3c426880d0f3220ec196908310b205b420783d70cb647744478c951ad93f360098011001e27f400e91f9007a41fc1db8fcd133e002c02a82230416464c4d0908324361ad4b334fcd80260044007907f0e5a27f442184b7003a47e481b858f06ca19043cc85b71352316c61c8d3f20c60b547e68d0a97832f049864e9d93da24ec7db4bc18742438205bc731204500760088013001e27f400e80b7079a443c5d38c41210641548ee83bf20fe420c8ee80110026003c4fe80db206e04d441b8bc0803b443c5d38c412106211c82a91dd077e004c008800f00160b54b04801d15ae342c4d0858f10d6103c4e48d6d07422524986884f1d3a244c31f86bf24a2062282ac0130022003c1e780b700160b5456b8d0b209e27f4986903d8c82197450c40b7802600440078def068202da81bc0110026003c2ff89fc9e03019c15292aa882b0f4c6d542bd9b82110423d847f057a49942c186b1082a1aca551d53d15452f4e25b90cd17091616b3091f686cb20242c28ce684570ef418b8213109a110469283251c6228b4971822b1176253449b841908363c041b286bb17a540ce2c790278c8219848a3500799761ce27edcc911fb53fd606c85ba9fb71904421858f1ca6091c25b8fdb0b6e2c24632889b0cc240da7efc25101713f6e30086411086163c39484b70b0616dc4d78c65131e27348158b211136286e3308e38841736ac10583c91435331e25b872d0c02160c6638e068c630f5419c8e691fd206d43184fad8b061cac56f902b13263bbc45e8a0725be220c8e84f9f8e6a0ce4985931d13853dfe21d872919f646ac878914911a6231c208877d179211f27b2d2990e293cbe088931284333cec10c8f612d2e4ea276cc89f169e2bdc76c8a7712b228b46794f0996962dec5b68b0916ba17dc7cc4ef195aa002c5764edb8cce19745a5800b167d2f467ed8a308ffb1ff45e846ef862e1c8c2c1804103aa1acc4e789d1124a3bbc7538e0f09f21bbc8da4e9790663a5a2c2c58500d60c7a6edc4131bb53a0e5d28661170909a642582689aa359e40984c7f8d9a3c3c80f80872581082e704820a817329fc05c87e497eb0ce41e48e6b1362447c65182512732005c6a8420b901a082a4c3c83b0b4e16a463f82451f5d1216516895913722fd2079c04103aa23d44ac8eef025e4b1c27c902b200e03cc242898697eb) (ReplayFast.packedGroup 6 0x18fc8c394491396316c69f8b6d2252329444b88950aff1f64685455d849e2d841e6885b0be21aa44e789cb1372316c7db8b5f0aba10cc22c897116d915761a08ac3074e1f7c2eb80830d9e247221fcb63285606b431f843f197e2cea21fc24f0ca615140d6942b16c64e342ae8433143e2d9c3918a55159a2c9c54a863f0882214421f8b6d112e22542b896270fc61a34180918722b22be412394490caa273c4e8852111ea38a475386f30de246d41c484c91b2645222aeca1f16ca2d9c5b0863f197e2cec428857f0a0a15ec39184c90aba27b43784cbf943e2d9c1e6909710b63bac2f8872318ab1fec50486a88aff2d844338b27064a21442bf8af9230e538caa78b5f0e1645ca2bfc63f0246214452a8acd152a512439189cf13a2275c4ac8ea7117a36248da857f1e4a1a6607b841b229106b612786530a8a18fc32d81ad152a2c9c5668a5516c2197c33086630cba2db45af8893112e32948c383a119d644a43cc843315f22d9ca158b6316ca1c8c13c89d113ae3a9c45e8f3508363c920d6c65b049e194c2a2863f0d32224c2b288970f320c1c219845d002630942a487db18121f5c87e870b1eda211c0d68c550e16538c6fc4c55908e4d8438589a9135e26cc63c8c39178e345c5fb8ea7131e254c8778d7907ae2164a71871b150e2284ae79029241632fc19283b11b12060c62a8121206246420d6c1230c0206b287ec65b15b6461c0d6858b105220dc2c785ef16562cfc5c08afd01e2305c13c91c7071d06b60d68c6518f22734732884721de09e46bccafd15ea2bfc6bc8b00a1df2e045a28b8b172635e619288511af109e645082789ccb2cc457993fd04f106b6b1b81ad151229245608b2d16622bcc59593fd165e214439185830cc6586419089cf13a223d47148ea71cca3cd40e780d909ce16e20d6c847064a0ec46bb849520d62bf45818aff16022ae454086631142214439181ad140a3cd234cc65b049e194c2a28f5d15b643bc5c38b370b1e461c5849049048b31944e689b312a623ec31f8b09008e2fac0788a9f244a2d2c34c8091040610344388cc30332063c1224a9fa8962e7c13cc583064109163b7873710b211d45c885891a760a1413c824510124c5c54f4285850a202c3894589907620f40658588a1df093c32985450c7e19841774adb8be2461412342ef9eba2cac44f85ff05de48948278b812d462bf2177c5ff0cda19ac44f8a9d15aa29746f88eb507620c941778b811cee2bf406d81d51ee6103420d841910e21e045bf8861096e337456d857d2b310bbe75a85ff113e2a7456a8a5d0b0643bc1eb8afd01b607547b9832119ba106c4eb84b305dd43be2ff889f10b6181c57e84b72d3943ae8db8b288d330c9434c42198432439e5c88b4b164226345ae50e396222d8c35b87210dc136be1568dae9ff71b047fd50e196121e7458050df80260954a8942d985b20882866c83f234d42fe36487d11a323642727c6c9011a1f4c727508f94122002846c58f1709420e84b86a8a0ff1f4c3ea8012a0fb26b45e95071a64e1c6470d89dea0df16a42d38082a0c7190459f50559ec2221270dc1c31c35021e364801312d245aa042c83d067a0cfca8440838106021c0428012a09b092c3998ebca06f2db45908b09166e396c1e095d89f9b210c82647c98f961f240094f158ce22e124ffc9ff0a3219f42d08635031e1f4c3648f15147255f45e1968a9d7b1b24886499790ca21ac5bd800b16dd02ae44f870b10ee3d744228f611d7a0d347988a2d146626e449b88bd04b21adc6d989972c32320c0554fc996a62d041708afe9f7b2bec58981f316bd3d0642593670b913cf63958b149d2f04dc0234def8e562c7a6b9cb4f065a2cf26a3c3c71fd134866df8c49005134666c1876c9a171a24343801294f700c40198a7b15190bc644282f11111320e39a8fb497cb163c338957a978319c4abb4ba796320f345a14ad788c2004a541c34d2a9e103c1b08ff32a61287e50f8b6694234fbc44a8571112d27f6046846a93ab210c37a497190921c0c4b88888859f182c63040678676108c204936f00ce01ac167865512dd27261e4837a934b17ec73d49a396022dfc5a189a18bf6165473d499f935a37624cbcaff17222dc45b18bc1168125c643187a31701236e57f8dd11715223638f86f28a8b1514127888c8a8b108c43888730a8a0cec00a88db17ae01b489b88f781764ad246dc06703323732446c42310e221cc2a2833b258a0b3c036852f033207c46e645518676108c1ea837906f6093c07480e50aa20b2c03688710a8a21ca2a8c33b08461542445c8430eb7160c7ee4703911a209444546919a1a38e2339c36f1c711546967922287c7210c3208f3d06df3434764432183aa1814359427b93ba18c4061827b00910b163308f38836710a443841b1906a0ca419588ab1ff2235c3dc86f2835b219c87540378f0e58ca00ecbc310e9006e320858f18d9004e007907c8023197488c400f80260044007801d0036228401b41898466221c5058a2d106a284207cc86b02aa072421c867301f22a0c46d403d864e4b5a01dc84b005219c47e4403783124c34008800f0026007400d9037006e342c391803b20c6199c3d1922d0aa220b474b403b8022003c009801d003600dc68587230b060624346930d206e002c56b865d1f6e26ec4dc8ea7139e))) (q (q (ReplayFast.packedGroup 6 0x4cbc154411596d61e1c2a28b4d22ee01ac41d86cf0da259bc0419225285630c4437853922424bbc3eb9319022a004a618cb6700aa2d845b18b6d0cc210ec61880c7022e33428c1c01909424a528bbcb6b2a9e30543c38545169a1b2403580691046206c40e92951ab21dac3b28015067a538414687990fa210345b6944f087652344434ced8692020a2b0c4dd0ac233b285cc56d0382004a04fc09f12710a2e12587331b2e4ba40df90b926264bf43668717022e042c2b080470516089414347c587964ca23e1c7c30f8a004a8b9cc23174601548a1516b80aa2e1c320916b172145be5b68055170e19045c8827b22d72dec7ae8a188a9b1c743d2854d0ff527f604589fc917f0ecc45f44af914e12bc45448bf864a384c45f8bf2a2cf0cec204515b980638ea78ec32d228a3d6a16cc58f16d50a7e3e98f1c83770cec14f915b0d92210454d8daf055a062c1bd83c903750a7e19d808d0556100c183916706fe45a46f6884104420b64367806b053e093c28e51699076168c2d0853b8ece1db429d851ca2cf0cec0c58288a2b70cec8ad837906f634240c58408a2b70cec1e481bb1a120ab41bf8a9b10821b3c04180bb080a456c0098d071c35456e045912908d506ee2018409194a06ec89480129ea340546924a9b8b4a168c04145cf8b92173c32e8a9a9d1f11548fa4cad862e1cac1354c618fd6512c8e845378c822e1c59b8b090c0218fc16785a10fd61cd41e98c611f3e011c2c192550a6e18dca05818b0982136499392f31d3e0df435a820307fe2bbc7a884f28a6f19f434085d9195a3a3c00942cf8a6e2fd439a82ce97eb0f24691854529d22fd4b444f17811650a229bcf1316f615148ad409b966e1faca2585830bfe3c5c1ea89dd0e361cd4590804907fe210c04d8bf71d4e381c5e78b990ede14da78bc5ff0b062cdc3f58047161209e44e789cd117626b477783ff15de210c7038c5f20562b2c2db8b990d2a2c843b7875110e2080c39a83d31e2d456e78480c91eb9455e5cf915597222db4334c0550cd2450e3208b869f973f2c7db513b97624ba2766c6b7096212e40128e290b1e218c4248d9d0f46285c49b95b7110a07945158a2f12fe27cc75391090c3243cc0598553115624c44cc850b0ee23b346148d67185d444e0f2871d0d6e210c323864904c2232c8b083690dca24641a9911284c31c740c1877d04c1444e0f28919064a0d3c286823c9af3210c6bc50dba50e48042e3c63f0e6a1cdc2e38b6316fa2e2c450888a8b8f1cdc2e185c716c22d9c32e8cbe8b8f1cd439b8c3d0b8e2e0283ed2ad036541ce4218f9d935a2b6e3208ec882432144090427584ea2cdc59a824f1656163c0d68adb0de221bc92f8b2c9e6741f44e74275849e09d43308b2b0a8a2e1213ac24f1e6615141e9918715b637cc6a08b8504ea21246bc42759a8209d45c28d791fa22c0c76481d522ed3cce5958b3110c638e44e789cb135a316c6928b230bfe4d04442888920ce10cc7934d798ce62e2a4c1d14715f518b65b789830c5932962048403037611aa4c1cce5227524563d191528ca714e4941462d9a7e2dea104c901120622ac10488b086df245435481590a96260a16ad0eb165906b6127863f0ca615140d6836f087e1cdc16a443f8e6e48948c383a110ae17c421f8b6116762be4a278b6d248234fa21fc73710ae17c442c83af0742461c2e19225087e3294403862d113e211c06d81d5170e41244d789b318ca2fdc47d8953139a04c404886ab09da13c420688710ede1e047994ca5994a21342208d79145a28c451989ad11ea25344ac89d3117a31448e08e671f3a1ab40ea81cd15e6211c1928d891a22467c8f981049af334fc692882f1b2510fe59f8b2315ea2d2c2c790da86df06b412786530a8a18fc21f8d7906de461c83983cd168a2cfc5918af51142163c8a35073849e194c1b79187087e2b6c6bc81ad0a8a18fcaa79141222641cc4508b44a0e741cc8a15141a896444e889914116620f8c59551438aca4cf41b65141896e1d6c889cb030ce62bf23adc0db03aa45dc2dc436f86de1cd46f9885707ae182a1b7c43f049e194c2a2836f16fa2cb45c58b711142211c3ad436f849e10fc0d686530a8a18fc50c8b6f165244ec423836e9af310fc0d6824f0ca6151431f8d792226461ca71870b227a2cb459893fd22fa2ca289ed187108e12dc9a589a918ca345c4e6913b1ae22df48cd8b8aa2772dd4899c8a11c71444e6bc843f035a093c32985450c7e2b6c889913316622cac9fe83e2a2670c9406d91330b1e2e040ea88a10b0612dc66e51339aee26cc4a98d6d081a21c43b7913308ea2e2a899c8a122471a446bb511395e62c0c57e8847114219ca887c957136e51fc9ae510d998a3194a954d798e6a37cc42b83d71af2182a87ec34721df3a446054df9997621c26bcc24f0ca637cc1eb843f035a151431f86f12896329442684411af2364c4318889145a28c44d689d31cca35dc80b4d939656451c57e4d79905e163c44490bb170132965c3858f288d1bc6675855d08ba116c009455d99d6157221fc1ad049e18fc5b08b67285610fc39a8df310ae0f341eb8b3b0c1651244e58c5b1a7e2db46758ca50abb225c9688689002510fe12781ad2856425c5b3863f16c610fc2ae8b3b0de232fe5b08b5f0e16538c8cd8e791ae11bc612781ad16c2) (ReplayFast.packedGroup 6 0x1584668883b0d9a387c0414cd190823a447b2405f907a549c2b08faf0e220c1402f421990ae21641d787830f1a2f7c3c08cc3079215144068caf19a208628b1d2e116aa21ac5bf42198be218fc105916304320c8ca1c8203237e2d741968b4aa37f350c6ef928d21cd458e33290e70b1e2bf444f8270a1cf513ca7f46658cca2db210cd3a11bbe4f3c77b80631072257c87382190cc237c48b18b7c84334e846ef93cf00c620e44af8937145a08647cd944ea37b21843d6888f2b3e41828dacb431a7e2dfa7c0c44b27d93c7e7c0860a872f2dc43388b7c8697486c4a690b518e107e61cb81f906951e0e437887103361e0c78f806c8f07066c035853d0f0606b4406842c9f332cdc5798b2b164a2ca459186711f3138fe4038e3e9ad7381c5934c45862e299456e8b432a32548c42683b7145a28bc519878512b23a9c45e8f4b1ad605f423c8c450ef610728d9c8a11635336e1788cda8def1b0c27281e50ded46c625b8af8a35f2d5c7d68b0e9ecb3d9438851ab88760b147e190dc855307541dc82a89cf7197473d51a7a336282461851a19bba0f9a39cc8730e7221c26fcc42b1bf1018e421806297a32f4479c5193a2524484728ce5100253db65948f6d0cce002c59b519181f60eec7058e211e9545f632e917ca31f13649a1518ba41e186a8bbc72f0b55458e5f98b14a22f26345be4e7b914239ea86dd1171126428e0e1868c9fcb227474d4fcf913e490479c4fc190de3f3c4384e9d95362472731c33d067e020a0b6c95902d93596074822c9a830394116c3c706f5018e6a0954f16d208b40318b67187e1cc44068caf041633461d0860a80c71faca1580629037185413c4063aa9e2da40318b4d0a8a2daa031c06310362db45b48cd115f207542c182471aca25e44bd8ea713a61ac432d88930f3232346188b109acb2be454994b125be428a668c063195e2da2031c81b16da002c5b0822d16d2018c5b2871b0e6a3504aa78eeb1622151418b8b4d12a233443cc879f1126196c6d08adf141a283c57c89d3117a394ca718ff106b610441488211058d33465b4806316ca1c6c116873516223504aa78545169a254440d8b6d1dd6002c5b0881d1ad628145068a0f13e6274c45e91ff1fde30a4282829106b7002c5b08a55159a2a542c18cd116be538c794865d0c8a0d6a668c55d1ca610cc96f8af89037206c5178ea7113a2da40318b650f3a3bac7314c318e5e474240fc76f0e95206e44e8b6900c62d943ce881b1d362d346a085452a9d153639d8858845b2da41168b670a9a2c445b1806316ca207c59d929b1c52281c5b1942b1861207e40f8b6898632d9c18b8725143e425c40149e5912e2254b1389078ae21a3240fc22d0a9a553c13bc73b152509965888b3b2ab20992116c22d04ee324caa74277aa9e15345b1881f045a01545b08d1b04ed207e116854d16222d8c0318b651036216c42b83af0e363504aa783a1079215145b68b3b2ab22d347f28c031d3108b602a8b6116c6018c5b2822d1a820e845b68661103e3004517944f02f5207e116805516c2207c6a083a116da19842a68b110c0e2be40208b630e4e17c40318b6514aa2b341338dbb099213141148907145a28c451988f513a622f4a2783c303aa04bc09886ad01e2029431f8c411ff2480c59385331699241e031961f16da206c40e888f0866447caa7481f845a15345888b630e4e018c5b28b3b103e3f945b683a116d5207e2a68b11045a181c57c8b3b07762d8caac8823103627bc4af8bf3086610d47c88b4d16da3abc68588968b8f3a7493d422d903e018c5b2805516c217c45af854d16222d8c393882109962f045b68a55159a2a5440d881d1a8219747db89b7137625fc600954f07ee1bdc6c38b4d045a186430d89071ac909de57c827716211536aa7880d2a9e350403183d316c6015442d942b0be22d9c38e8eeb143e15145b08b65212e27945ff87fb16be283430389d315f209e40ea86130d61018e0318b6a84ef556459d83bb16762be4411881b16be09dc7108cb080c7018caa78545001248045a6887117ae1dbc3c085c70406018caa7800910e21e045b3920117ae1e24394909703321dbca15854d16222aac5e783d5140e2be44928ca68a9b018caa7800910e21e04a158b67240215145a68bd70e5206640b9876f0c7e29545668a951046207c40d83d31be60dec5b18c8d0672436c59d94b116be394c57c82c104f2273c4e888bb12b238a475386e3071e36842a684b501ee45225e4c65d1f31171e5b3819928720e0419c83d307aa52c45888af90e560c5c5e492de8b5747447398e9a822b1cd408d4063aa9e2dac3c3917700aa018c08a8b1107a615145a694b1101a21bc646887110b62d9ca15863f081a171c7e0860715f20b040ea82a9a2c609e208ac06316762dac3c38545169a45dc02a8b6116c6207c4c68727275a256c4ac84cb180228b45af8e3b1a7e1e645b688931a163054a09889480c72dac3c3854522ee01545b08b6300d60ce408a884105522c440319121182a2a4c97787c10e75018e393833907922d34410881b103a2db4a27843b058a31645168b5f04f62be412390cd008207541e1820300c50aa60358b6b0f0e04542a283391082460c1e48b4d22ee0154912942b055230c404185ab043634f486642a98f0e01ac8908c1525de1dac94a87d71d22)) (q (ReplayFast.packedGroup 6 0x190432581a50b222cac56a8208838b39dc42b85f100be480c3c18cc310e6489496d809f0f021e2c0c681470b16064c055804710b20ebc77b8665043220a441093cf2436369420681730f1a196c2ec85db087e071412c838f00621ba40588285145a28ac4a689630272358c72486410c962dfc5958ad5034a0d64104c20902b50a163328829111e22248da87ad289e163c5be42599dee2564516889f111107166138225038a20f436582458196020a10bd09f1e1d0716142871104521e649f3838c832702d431d86370ad2147c3658dd2828f1e0c661805f10e6480c912809f1dee11943c093cf10ae17c442c83af1cee4b6c90d825f0326063420681730ede182c2e181470432213410b86b51bbe34ec6fd8013048a25245e3838f071a03c411481c50bb21c52122d0130d722c046b68b64842f096437582168433018c90d8b39113e3e0a0a3c063166e2db41ff814718d6330210bc0631dee486c49b8839127224444b2897712a6257c63c8bf7048a04e41c7838d07d20f9c05681a503c60ba411f891b123e23fc48b88ef210204143078e490432412415c821684b3018c90d93a100aa392449c8c79096e16dc89286410e3e2df2122cdb31695086625b86e6813f215c2f88859075e39dc02f92db240648943c18873081a1e043b7809e83234d845918b41167a132c4228edb1a95027e43b83a11e26018c00591631422486c0fe81ff0f321f1c6ef9361107224e44a9895f127604e4b3b809f0866378c44b8d6d0cb62ca47058b22813f486c8b180631072257c04f864116562cfc7628d8882732ce40c88b4c813f486c8b18063107223ec6288939127631e44af893713ea273c4e282b12c6e173c1c785c504b1017e3c1878d00be202c04f83a1112a224c0ff82f90d1a0c7c0d692251421027e3c1878d17be091404f81ad244a215c10c8e770be202aa04fc7830f021e345ef824500be00ac3b7809f0272086431f82f710ae4dc46ef870b066e2e1c5cc886705f50cde6ef870b1b4e0bee031891117ee0beca9890e285f717c47cd42f786461a0c90d41398272027e3c187810f1a2f7c1228f5d0e16017c4058063198606640c7863f1b5630fc10594e3075e0c7c17c82f705ea0bec38b91590d6a20ec41e86cb18fe13048b180cb1c3e03c404f882b2baa17244df88fb2c8a01e41938806813f018c19b809f0563018c5948b5f15f640e44b6424590ae181c2f882190f061e345ef863f048a0d24158843e8693215c303821910b2017c3c1878d063e0f64046808905f204e499c901f05f50ac631f82ee848b18fc59b8b6d170e2c243328e5b209210fc32d824480bf1e0c3c6806317be18fc42c88570be2086402f8e77035a0f3415880ab087e196c1778b3716da19941ff824519810bbe33082ef16c102ae3858f5d1a9a3e640558f0885631e0c3c0878d17be017c0d69163043221641e6921b1cee215c2f883af00c618fc3b7887707420e1478981fd03fe1e643e38ddf26c2139441c8911126e24e44798957136e27344a389f7138a31e4628963704b2196c7b6889708660e3cb1e8ec5286a1d2430b93f484b3458c12c94c5142a1d2c0188ec51ace026404a86aa83ff22540e1889283fb004c3468f5880bf07fc1c283a100be086442b85f110b21e0c3c68781005618fc661876f0c160f3c40487cf002607f45a08b3b243e2cf20fec3a126c218fcb568d4317be0c9415881fd16c622fc58841fda6c221dc7898ddf00c618fc0fe889708ba458c7cd41fd8cb6070c0fe8348870b3c646044349a6c2350c6ef806322c6139441c86fd136e254c79191b718e10ac60318bdf08664cd421a81fd22c61bf20fec18f22b210140fe82b083ff1e0c3c0805f0432215c2f8878d17be18fc3b78139274249b4303870b10f65ab48738da706920c940ff4349981a2d020ffcddf00c63e6a09cc7830f02086442b8859075e1e34661818f17be00ac31f876f1ef204e441493c31cb504e62f883490b1620dc09c8341080a102448e81ff23cd0d266a185f11cb60d241a08405081210cc14684d70cc20e1226bcb7d08ea2d821c2c38516c646f45b24385913e11d42b0914715fd0d262f8806322c60d2403c8807289e0c9c1c2434996a611d45a6405f8432215c2f888590f06330c0c7878d17be1e04015863f0ede017c7bc84d7069220dc77083a11cb6312c3968561064e2d340f98af69dc34abc02f4cd196ba0c9c59b43498f061e043c6802b1986063c42c805f09ae3de410c83af10ae0d2430543379f1a0cdc625884b165242bc57d4337866e2cda1a4c78d17be1e0431f876f07420d2226bc341080a115c20491e707321f240ff8712869317c409cc1391896458c1a484d698972c2c5878af1162210ec44f900089af1cb426b85608693018c41388330d720d245b2456196562c9c5798661096e497471f44d78e5a018c10986e113c2278c63c895315063b8202fc21910b21e0c6618195031e1e345ef87810c7e017c1ec4349870a2cbc585834916550e161c28b1915e21ae44b64385842631b457e8b0106931ae4396912682730e145b6405f90ae17c442c80630c0e04e43858561107a20fc191805f2a220d247b280830982135c40487990f8e1f247ae8d4d0d160714219887b1896369c91e4c4b905a312c81c487b96422db45cc872d10f515862b080190d96210424e8f648ac3) (q (ReplayFast.packedGroup 6 0x480c63c863f1d910ae60b682ef00be1cc439b871b091e0ae459b8b2117224dcc1ff82130d6e45ca247c06316de2c545be8b2b096e084c66b89d91eba345c94842b980be1cc49b88265070605b417787370e36123c9018f5d0c7e538c03184b70b6e26a44d78d1717ee263c54382b92b9e1a0c50c86170246292a341cb711caa2ca230bc86300c612dc2db89a912d6442468b8c5b1e9a00a483481a5113e336a247c86300be1cc49b8816d05de1cdc38d82fb0ce2098c596848f162d0a1652582638bea35c44dd8c01131e26dc66284cb00c612dc35b833719f213dc61b82630389099602f871b0e6e1cc4177826502720a143308b90850b017c38d87370e620bbc132813905de0a146f88b4a850b0a143308b36850b017c39b84b70e360a143308b20850b0c9492d8233070a3e44a854265962a2cfc5be8b8716560c94119861682db0bbc02f87310e6e1c6c41b870b0742199423685cf050a05b42c78b3f0466099472980b10c2f0edc1c28f9084cb05b42c7828500be0bbc38583a10e621cdc0c985890a8a180c104416d850a017c39882ef0b9e1c2c1d0873716c2199441b8b3b02da0992142c05f0e620bbc39b870b0b16413c14280b107920ce404e8d491bee1f92142c2ef0e16413c2c4805f0e6e11b441b88330e360f041098285186e317471e428580be1cdc177846d0e16413c2c487310b9e0e843328837105220cc410871b16c2035e5668a5504260f041a680410fd6091c44f866103aa0a14901863f0d5a273c4e588bb11ea253462d8e130dca04c4107817b096a035c80446118f021d9a2edc66116c1173e5be858f16c511b62368b148b132be42c78afc8ac32dc47598b7289cf2cf42ca8b3e89af520c5b644659bbe458c27242b9962635c458b413980be1cc409c83a105722cb45a08b91108a1192247ca8b16a5119602f873105de2df421f8b6287df17fc10c42b982720e841f78465108a1adc02f87370e624e842478b4b09ae0ae459c44d780be1cdc586821305de2cfc35b871b240618fc26f858f096e17fc611448f80be1cdc8dd873102720e849d0848f07fe542a247c32508822fcc177805f0e6e2c54431889f1ea211b62c78b1088cb017c39b873127420bbc59b8b0b16562c8c220925b17e6208c593843f8bfe12dc10c43ef82720e841778959145a0fbc59b8b2b1a7e2c8a1f7c957198a1adc02f871b0e6e04e41f78b0d042630dc59d43ef92b228b41d082ef00be1cdc38d8385162a34fc5904385908a256c6008ca112ae331435b823324f6084c77284e719ad0d265ed89ec8273017c398936105de1cdc38d870b02722d7c5888b63167652dc11984cb1c8e26ea09cc139240618fc02f94e305de1c2c031873126c21cdc38d84b7269626a44d789b31a2e2fdc4c78953150e52e4ae783491ae243ac2368b128693018c02f8c53096e0bbc39887370e362cb458b83251f56083c92d876f09d614847e0413985de1c2c031805f0e624d8439b871b243604e41a48b4d169e0cdc5a943498e164d841a4834b96c221ac17b43498e16486c031936106921adc19b8ab6869312dc90d8b2d16fa2d0458b8c7129ce21ac92d840f1292389c1f789610d6a377c3b783e70f82422219bc5f50d6e132c50c8d4b0c7e49448b1413980be1cdc39882ef26c21c2c19b8f6105ee12dc17d85f500c60d2c5168ef7027253e415c90a504322df219bcb3716ba2c845c88f8b00790bee5a78b29162600f45b842f7969a2c445b1803d164d0bbe02f873100a9064e0c98b3e85732c8c5868a8b16950ac677b8b4f15f622d45948b3d19e2349204fc83320721ae404f428580c62d34a27807884e30104742425995ea227c32082708433190445c42099a86018c5c38b1515fa2d445b08b3f2cd62df20c9cb1516562bf475b8b6083232c9c5888b4d15f229f405accd31de902c6595858f164d02ae7de8b28813f2d0c5aa8b1923222c0202fc8570be221641d7809f0f06017c96d92030f021dbc05580b10c0e0f3c78980b5166e2e645ae8d8d164102d690d8063001628448b181fd03fe1e643e38ddf26c2350c489891109ca064437e89491802255c21a8c7127a248c4b0a40b18c160e8463a40ab90b20ebc42b809f0f06017c439840d25b6480c3c0876f016a02c43038c4b0e5a018c0558b2716ca36345a640ab913e12dca9d89e312a622f40558f251fe62bda058c0b510b20ebc02f8873081a4b6c04f87830f02301443b806319860634901878b0ede26d41e7921b1a9a0824058858b03261c2a104d0130d7259945aa40b190ee353403184e5145602c4667872d2d2102d643b88570f06330c02f8873031a4b6c901878b0f023bdc7bc80b4838b2c3c1938b0a816b21dc30581c5028e02d42d0863b0c6e15a428f86810d9625a20e2c6610876227c5928b4d18362bda0a3c43b16a104e643b8b2b1652201c6df40b19626227c67940ab891e2c9204fc1470b161e0c661805f10e6480c912809f1dee1e0473b92db24360634206878b0326199405582ef0c222cac57e8b61113e3dca055c1c500be480c96d8783198621cc9128e7710b20ebc04f8ef7028e1e043c5818d0b16064c332821910ae17c40558829279e486c6d2840d02e610fc12c838f071a03c437482290162223c14287990b121c4a058c0b100623bdc33282191042486c5168a2b129a258c09c8d631c92) (ReplayFast.packedGroup 6 0x5b613a82470b5e171c35b816d0ba7586460b8b228b8f21ac57e9001165505b613a82472436018c2d78f8310a2244c2e389cb200205b22e3d12715f916be5a8864108e914f62c58a9b0b420e8413e853d18d24e749d885af0ba634b48b18ddf183e018c5b58b8f24362c1c5a48b3510a225b22d7c857239e216a29ec5a10b1614f459a89ad183e2c1c6bb8b6a8b47219c5c2427d84fa1a1c44b453d983e273c26fcb9d04f22c1a13ec27d112d135e5838b49166a2dacb278b5a84fb135c54d883f1076174c3448013112a215c42d8f4f04fa0f6226bc5a50b46225c34486871266530a1fbc7d70fb2004a1d0c3a10ab90f069ce84db1bad0e8654d8ceb273a0bd41ec885b0ba653543788ecf0b420bd4743834b9e92401c2474337a856554217aca9b0e6a28ec61342ef935e2fdc70342c99ad62cc2104c20916c90ae68a18b6c850b2c048438afe84eb2bfc5be8b8b16c6173c0fe864104e3343413c426d8cc205ea131cb2b0c8209d212cc05b172658ec5808b7f165e22843008641209231944e682c884132c045bf9049165d07f657f8b7d266e2cb20d8cb6320c22d9209cc2c1027105b67328641165504e60318b2728562d34207875d19a6332a06bcb51169a2bdc8248b24816b0ce419f93271ec9019628292c880bf1b248b887d11daa070c3468a111c2215b46eb405b80b604e4177805f0e621cdc38d81fd0742413c03285450792324c19c8d490be22db44aa8b6116222d8c5a68af9289e176c4318849040610ec02083c303aa4ee4444406580b607f482783a100be1cc439b806501ae2bfc5a994eb165a02d45c840d780ca07f41d0813902da0bbc02f87310e6e2d345b688490695019602d81fd209e0e8409c816d05de017c39887370e36480ca27863f00c629545668a9516c22c445b18b6d15f22c9c12386b72a624f0c43185db01ae01041e181d51dda1ab44e789cd117623d4714897f00ca04bc30d81a5036107f602d813902da0bbc02f87310e6e1c6c0fe83f72406538c593806316c22c445b18b5f0cba3edc10986b709962f844db8799198a16bc7e0806b182a14f440a831f05ea38543b4961e83fb04e45a6805b027205b4177805f0e621cdc5b08b6316be21ac42782f71926182c12c944f1f1e45ba0e2c845064e24e20bfc4cb1d9635c202dc17f00b604e4177805f0e6e1c6c5b08b1116761adc0e28b5f0742394c5b68b27070a137a0e2c4cb0b8d05fe09c805f0e622d8a02dc13900be1cc45b1817f0a8a04e40b682ef00be1cdc0318b6116222cec57c8b4d2ab21adc42883bb10d60cb402d8f1d16be0e8426b417f827205b4177805f0e621cdc38d806316c22c445b18b3b15f22c9ca9895590d6e21441e08041064a09b412089231cea333427283a110c640da09cc06302da0bbc02f8731038a0e8409c817f04124d8450882b91b0e091c13181fd03fe12dc3cc87c10b6e458c4d4943f18722f1c6b992dd1f9108260e28e150412225c6048ad6841307140bf8139074205b4177805f0e621cdc38d865b0c16098c64983370156213c142417f827207141d0816d00be1cc439b871b07ee091c30582630156216c1ec856508b2196c44a87991b5104e60e283a100be1cdc0bf83f7041204e432d8897181211740fe417f838a0e84031816d05de017c398873704e20ae41e794e304c60cdc30b878122c605fc4278ab7169d185e177848f90e2276c7e0417f82fe0bea131c2ef00be1cc435a8ddf24a21e043e08fd50ec905fe70a871b066e05fc3cc88930cb6098a0bfc0630e3635bca22865b0646225c604939d02fd0cde5968b171dae2d4a15cc3a102da0bbc02f87310e6e1c6c09c921b26c2196c4498d2d0f32377c8b1891305f62524a228c7084e307141d0806302da0bbc02f87310e36361c12c94e326c228440fe81ff0f321f046ef9163096e16dca1f8d73135209c461c92dd16f909c603184b7287e19746b78b41065a2d4a132c4351e3909669a792db07aa0e84177805f0e6e0ce470a886d063e3f0429e88150f9a07f498c88d4841315941e7834108b20e9c0e092ea838b05b4177805f0e6207142a2825916fa2e1c0a38f610412394c1328b6e84130bbc2a28b51170e017c3988b7d0e6e2c5425b806302da2bf430183c304120f2419c809d0dea080c2068cd726c6401212cc1c500be1cc439b8337057209641e48c93067202746a487e503ea07bc62085d7108109660e285451dee0cdc25b806300be1cc439b824704b22c845c88b5d16122d2c553827084b307142a282ef066e091c02f84b700c61cdc553821904b10ae619b81c50a8a0bbc02f87310e6e1c6c24793711eba0ae2247cb7b16422e445849433148e1adc1e4898b013a3314a794337838a1514031816d05de017c3988e5326e2123c7ae82b916f62d2c5c88b5d065a0cda15cd4e30571123e02f8731038a394c9b8854505de324c2f88f5d22d60ae603186411d92227c4d48c5b1a2e0b14b024265913e31620e2c2650572413c0b682ef00be1cc439b848f038a2c5459581f315f9123e5968b1703e62bfa0e2c05f02da1cdc13282b9209e396c43184b700c61adc424848f16162bc430180db0b7a26a448981c5240618fc330889f0eb5123e02f816d0e6e099415c904f1cb621244318063091e2bcc30186410cc23b246868e3e891f12dc03181f3042600f466b8af713c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f66a258d4d13823bdc40386730fb228b40f58b18900f35340318b93168a4df49c786b901c11f666a28673249e28bc5198b431d4e22f41db83170b561e546d0479380163534111806300b609645cc8b9f16ba2c847898b4b0e5e0cb43c2c3ff26a919ce8ef94848b8f425423e45478cb62b7a233cb6d1732151c5cf42db8322091c38384b71f5a312a167c3cd23b1011602d80550016011400b82231e92021464885a910de21cc16d879329023a7c01c83af0c76052ca7484670cb61dbc20682591a8a3bdc35a80632896080415982cf173e4edc5f842cf9a8a512c10082b3059e2e642a3cb09198e2c82167c2011b9228ac5198963117a358c8028af485672d9c5b6909716760b5c645420196aa2d3457b8b57198e2c3a022c05b0016088c0228f4881d71b2c3668082808b171c02d80550016088c0ec80eb1dba0114339809e83b301a465d95ba808b171c02a800b04463b74022809f8106169c706404590e603ac02a85c70016088c76e86cd1c2e533402d80550032002c1118edd18164b4c03687d9005a1c6c2c586cd1c2e01140318259289607649b28bf5100e353477b82b3059e13842a3876f18c638941d78371040208a43c28ed90cce027c78e48078016022473588e48fb3015400582231dba1b3470b89b48f0b2cf481c878489c31384045856311c91e1678e8b4e8ce70f4c5d745c790de016c7a145a389b22aca21fc84d0f09096612c800b049e4f3a12cc82f22c619cc2d1805b04b2171c37887ad0cb61f6421f8b7f16de1e3445087351e4e1f8c42b8b3f15fa17c40ea85830f2d10fe8b186730b4609643d6865b0de2016c2e3882f10ce2dcc450843f160258ec2fd880704be37cc5d38fe10f2d201e8b185a310ce19cc21f82590f5a196c02d8f7a887f458c33985a304b21f6402d85c710ce22843788b730a8a2cbc44a8799106220743f18b19087e469c503863f04262534439840d25711f8e1eb8df28fb3458c33985a304b21bc402d85c7103a1f644338b7311423f847ee8b648fb3458c33985a304b21eb422d845d002615b444884590cb61bc402d85c70a8a2dfc5958b6f167e1e341d88df30e6a0f5c42b87171d8a17c41148cfe8f5b225c6748f0b08ba004a3cbc6b11cf2382a3c6cb150a8a2cac3c5c72f062e1dc493187e08b47168c5cb42598f1a19cc5c4805b22c603045a18545165e171c1358b190f1a19cc02d916301822d945bf85450f162dcc8c3825884d70c5c1198725076220c4412826a8f1b219c02d8b7d0b8e20b46f28b608f17219c8b18545165e016c2e3882f114219042f9865d227a268a135c213183a09ac3cc8921112a2f1c2198bf281830d0422c8565112a15c4b1387e325660c046c7840b084e03040b746739b4e2e644338b8685432284150443f914230c458c435d8f163514031843f0c7e19045c08b2b162a2cfc75a85ff096e46ec1928213062e4b8c206835d10ea281c807443f9a8a10fc5c08797168910fe21f8b3f1be219ca21fd25b087e1e3459587979a7e3364764443f887e2c523c6c213062e1e0c20d85ff096e0d7409a82191846281c01080d5153a2b546548da08f1735145cf8b3705722c845a58b6d14ea2ad457683ff0a560ecc18b85ff0426281c09a8c231b42037406a8ca88b4b05b454d883f079e169469e8048831321443758b0b166e419c22081888b4b181c2d283cf18991e0e1928441113a4b8a37ec9fd22d117b644d8e3884872a6c61385d523b105b637e816d00c616841218af316562c9c59b86010eb9090e37e816d2896018c2d08a9b0b16091c2f6878304862be484b8b610bb6075435889cb18b634fc59d86ab079a09d4561843312e1090ea25875d096e2e0452e8a9d15aa2bf42c183bf03aa036c2de89b318ca23ec45e89cd17d63bd415e86b101e22d446f8824321a917b65b68b8716120ae42f68a9e8f07091c0318e5b0f062be42ed8b1115be2d9a3c1c75d15fa07cc58a475d8c8219848a0475b8cc20f8a37ec16d0b42162c02d8b6b00b62cd4a9e8c1f160e3a0c8a346f5848e018c6bb91b10b6d14f6583853d16d51aae41f883b17f11a1e0e7864917ce23ca341c6831aba2bca341c3bf07862c2a29ecb3503e62c7a13ec06316da2d8c424944082db168413e853d00b605b422c9193069516be2c19242874342b47dc8af084c72284131832716ad098e4508b8116062d5cb15904918d635b2104d0071e9105b61d085a10a7a016c13a8a9b04fa05b4a1593fd0d06082413193b1035a44a4437876f1bbe22845c08b4510a20c9438f912684c7016ca1582752436123c3b788a117022d14428871f0d6e449a104c53d00b605b42d08a9b04fa082489493b111424a22104c05b1142171a0b6c3a1153609f40b693b12252098c6ef820884c70e8429e85a100b609d454d827d02da4ec4894868711261e642d7843310621a0c13181ad04b221cc433840d1ee62bf2341c53d00b60e8430bc3d90a99171e5c08867172508261d0853d0b42016c13a858b153609f40b693b122521a1c44987990b5e1e5c428820916624574597420980c60c9448989a904122b6c8ae8b808b5f016c03185a10b162d9c84b8b6116762c9c9c68b650e3e214419288671226280c77587fa82db0e842d0853d00b609d42c5827d0866018c90d848f0e3e1dbc0b68af916c22cec5938b4d215a21ac42886b72ca9) (ReplayFast.packedGroup 6 0x27fc3a8801283f721645cf834d07ae2c0c44f8b67017a093c8198b8082171cd41e6822481a7110459b40cb9db62cf204fc3d723b101fe16d83d700aa1cd400582230216027c03f833f19ee11a441e8d96813f1cd4046824901a61c5c365811509b901fe03f80550e6a002c1118063008a0964009953d013e105490d80cb0cb60b7433e86b51a9a2e947988a2d288624da065c00b0446015439a82db00fe004c04f8415243609fc9e98ef70216018c02282592296289c041852f0d6a20f408a8d4d03f6052c31e86370a22143c38b86590452066426180cb145a03c44ac8937072a22ca297c00b1a762ef40a581fa80ff002c02a82db073e353439a822300c60114a9e809f082a2e9403f865b169254e45ad944301c1130ea9e8ba51a9a3ab20fdd53d174a353477b8c0f14563ab203fc987011607ec0758dd300fd042e16d80550016088c0228799013e10543e587c9067e042c1cfc5a10c0e044452d410baa7a3534085433f87ae1cd4005824b0d56043c3e2913b1362417216dc00b044602140229638851f1cd41e68da3008e08966978d5705a208920fdc5a9002e022c790419190ba0152085d53916d62d6c1478b34813f0114005936a810b324402a4045808a2f7c042809f0852042c10f83d3270a0e0419f9300821701145ef809f0852042c042865100b60154005822304b207ec1cf82db0322130c2f485e71a4e1442261c42910aa41f21cfc3c90672368c3f288410e024a4a0fdc085013e07ecb4d805b04b2002c11181fb010a0b6e005944b1a9a27042338763098507ee04f805503f60ace41e80b5867a02d20fdc2b3032201145ef809f0852042c02a8c0b03f6023426d82551c3a15ac38b41fb80aa385c07586cb032201145ef809f0852042c47b81fa856706440228bdf013e10a4085808500aa002c11183c9067253a46d187e50fbe062c00b8f1703f506460228bdf013e10a408580850c7e016c02a800b0446096432d86810cfa004c0c883c904a64a4c19c8da30fc90646233944b1b9228c44e9824709321ab415981d51605027e04280450c7e027c0c8805b00aa1cd40058223017a512c42b8b6d16122cdc1ff85f12d410646042800b00b6512c11180bd03222d54a9a8b4c83230114042800b00b6512c11180bd0c7e10ec0769535212e2be43b990d3064103b65808b6520022cba05ed44b1d462e7a04fc0850016016ca25822328da209c415846703220b6ca0f4085817a01145ef805501da10a4042883d2a8e03aa042c04517be03b4214805b00aa02f40858aaf0016210474f80850a82027c30393270bce188c349409f80b601540228bdf01da10a408588410646027c005944b044609646a6839f0fb22704261c00b1a9a512c77b880b0c1e07e42c6867309850e7e3f1805483f307e45b9410b907e169c2d4852f043a020a04fc3391b96350410e809e81db011431f805b0016088c12c80ed0b56538ca25810b0f0a0e7c7f0948515762dca3c2d4e328962d7c84b8b4d1f1a199c5e8439fa9c6042ca258063073e54d45ab937d271e2cc479c86b928110e7e42581f9aa6a2dd2085cb6d17322e7c7898cd11c0e1e14637934081db016c02a800b0446096407681150fb2002c6a68ef72896183c0858b6516e61634261410ba896042c4038b568217353477b944b23be28b445d810b1c0e2d32085cef71a9a512c8ef8a2d1176381c3c840ed9dee512c076810b109a20845a1410b97320acc5cf40bd8016088c02d83d7079e0f5477b80ed1a9a181c05e40eda896018c03c880b27e502f61ea83cf07ae0114328805b00aa002c111825910ae51b46a685a1017a03ac37f839e817b002ca368d4d0b42012470b80ed021a02f408540ed801651b46a685a1009207e4076810b23521e4c28885e68f2703c4a368d4d2896179432d87190f3205241598b99188a2c620a4cb9f168a10fc598410b8bd206dc0a04045821601140a485ab079e016c02a800b044620ec41f85a70b52020c12883a9074a043c78b84dd1d2652b2085c149008a0154085884106721e4a085c3cf107a03ac08583a90e0221623c9c05b0016088c7a445ab879e01542d08607022a044c5d9827b124e01240a286ff216105260058223008a1e4c77b805b2896015408a86070b42018c12c8d4502920acc5548ae116ce2e7c5ab8b4516361d8c25b85ff0d7221341db8c89198a31944b184e502523654372859105e6104c32683e902ee16e2159cd45289616ac7038eeb05662d322d5cd451dee512c4ec8cc518b628143b881d9104221348ef41d99b862c820a4c05b008a01543c981151a8a012400582231dee512c30385a100c609645c98b9916aa2d0c58c8b650ec60edc42685ab0bfe12dc644946d0f521eac6628c6512c60f540ec887b09ca16f435a80cd1c2e45b40a4487b96aa299456e8aa500b62e4c12c88330b22164c36f86e50ede1df43bd820710ea22ac20692bb1ea51e4e02280550fc61e4a3c8ceeb0e520aca339cef71a9a018c40386b91f0a19ca261d4e300c62a9456e8a6516aa2d0c5b28fe1290a2dcc3338f2d096e28b451580e117a2130c4d689b912c6193432585bd0b9a41dc3c847638ec620841968b4d2a6a2d5a410cb3b2a6a2d123eccd4d17322d747898b4b065a1e165cf806315de1e123c9c00b00b6088c12c87931dee512c6a687d910172d545ab924f161d)) (q (ReplayFast.packedGroup 6 0x43e41b344e1881a2c9402a86c90bfe160c0058b5d11361ca425b8a5115922a448e582130e6a1d443ef88410a220c8c6b48b391dee1d9c4268f730f32010c8c68a4a80d356ecad980690a2a13825dfc7290efa084481f45418d922d34031858b1066163c42086df16a2398c3b7851b09b230ec2a08692977b111464e4baf8f56110c4434b0383ee1d9a561c00b279d1cf64178833106e1cf255dc05b16b5247e02d8b56847f247c11f4ab7908a416c37086df041a12ba0bec77d0ef61fc46c5817d11912abe39583171b1605f42af88d3190a2f3a545c6cb0d9a52a2543c6b702fd298e70c85ba94b7160c5ce455790a6155a525c89f2221291e4508f7e857b228415e459f9142167a11bd5b7046d28fe44f8a3e867f008419f4a3b91423cd2513c85114c509864508ee280af015c1304a0b90a2443a4e3c843138d242642189089383016c8ab455f9142157a0a2c25b02891e36005878c8b5f22842d742b190ee0ac24c3c877190111c644f84708e034efc380439f908a0e7a16dc84505b5030600580c08d0f03643434971909a3d424b6c89b1fa125a644d8fac92ab2efc5a94951908e25b2499c8a11dcd249e43b9594924309fc9bc470d84ba1c3248dc5f31e591e5e2fd87968f070ec43c143a191420e820bfc84f02fd245e44f91aa810f00640434915913e2f42154c8a10551242e02d89e491ef22848d342698cce09a2477c6bf17811bbe45086ee91cb213450540e79092039a40bc6b7102d08964218224870b1cb41c248d590c23e02434c06310d122fe1d88db8911b1adc44648b987063a6245ac72b12a11fa635c87e881c3213407048b390863f72448c89d249d21ee424891489c71f44271482190a222fa403c85117e51f964218ec8858b227c16247df8b42261a3ecc8531f7d1f161a18d3c8c5f059431741d18c0207423c9c8a11861060e38e81828f23210c89a47858672359220ac84b22a5082e20a820a82431c7409042a780160a9a3b1c3411d1d0d1619c8d4682df1f447114161868605ba041c161010505960b28082822f045c04140e381c6020a072c0e5010505ae0b58082817f02fc04140bb8176020a0b7c3450105031606280828147028c0414017802e05ba00ac01502dd047600a811c8ebb00842c68063004a16f2386cb1715fe329c5c546ef87861bba380ca4f174a52742f288868ce719044854659910a3ce49ff463381d62c0a2a8c551202d188e58a8f3f16f907f60fe8b628bcb18cc5d240d381a62c8a2d5cd0b0b6a003a2d4c5fb1cf5169e5bc865d170915463308afc8a5f066409f4511a162429c041450f8a321f4c68c90c0868f0d1c67644bb8b86197425d937c89c71b2451c90be81d703ac5c58b6700aa2e042718607207a2dd2271c0eb1c5d051608983cf0092352431881448977002c5c0433f8c3618640bb8487179504ce4318f5081d72e7425d80eb16ea0cfc0998b8109874a1c022433f89760f3c3f18b1b1662084c6a2885b16ce12dc0758b750bea4e3c031833f173e09fc5708aa914d2512c1de94d7049e2e043208fdd17c6308c2be89b3106a13ac4a9820e897703ac5a2833f173e09fc5ba806316ce17d425b8b9d0fc6512c10c8b81008a093c94394d6872b2e4c02286b9192a2e0219fc7e3001603ac19f928904b245c422c8148867f03ac5ce87e300c62c6c5ba800b170216545708aa914d20cfc3b7886f10e218fc206839509762d140a48b930d720e7c5988d1b0aa22d5c32e8be329660cb44d68fd2873f0c94109891317f50e565ce887101d6002c5c08b75079e3de47e0813313b60db422c870511290cfe3f180eb1a8a2c6c0058b8116ea0cfc7d38b6717c604cc25b89af23022cc219fc0eb0fc6018c58d800b170205245c986b9044a2d9a16dc325042641420a4c6c90fa245c476a805f03fe116c86f868d0ad230aa075c10d0e6a2c6c30380eb04b61bc468d94d516ae486c42d8b31172658ac1d786b91c4e2d9a086c60710ad03ae3038d1b1a2a0b6c303814901d604342f586ff10ad052612d83d70c0e0b6ca258b31108a2e7c13f94d728ca093c26c8b810bce17ac431865b01e2052216dc25b022a34541ea8b3116362d9c2d08b810b162d1410982db1a8a12dc32085ff29aa308c35c8b9285b72d9c5cf84b716ce018c2d083ef170109fe5cd8b9f1092212c4268b8b16ea2d1416d825b879e044c12d883f1a6e2a6a12dc3cf0c0e3ffc5d984db04fe070c19f883d04b509fe3ef827e867f181c5d984db1ffe070c12d8c2506860d1483842db867e2c0c5cf8849171621345a2884b16ea2e6c7cf8b1b00820f245b3860307860b6c0ea808d0112094c6718d7501e2080c09788f3198a0e7a16dcb9f10922e2c4268b4510962dd45cd833905b60e5423481191882094454d870d1c350e7e4138d45186d0e565cd854517390b6e5cf884d168a212c5ba884917162e6c1ca833f07920ce465187df0bae0b6a1cacb9f109a2d145cd8c93067f2e6c5cf884b16ea05b45988b67109a2d144248b8b10520a3c29a42db81d6210213fd3270bca3352124c1c30f1d089632084b70e5a138a0fdcb6700c62e7c1a68225160607ec300873500aa1d745c0422596ce088c5c0858f0c822e7c4318607069a018c76489a918f204545c586b71092244c0e28323064a2d5c5a292b70b4a2ecc7ff84572155088e02a839f00fe) (ReplayFast.packedGroup 6 0x2dca625c58316fa22845b888b316c505fe5c58b8102fe2dd2352c9bb137e26e44c788bd1fa613e435290ac988b30943cc889328c2225422c8d0b008a182c649834a984f2e645cf8c170d721dc439a8b21184a01145c3822516d93096612800b184d30c65938af91ca62d7a615c96113b1309ea838b96984b303c39a8c1d963e4ebc5c29539044a2daa60dc6050ddd305e8748b9082ff16540bf4c0f971e395c5ce4c03a93a2e3a52fc5690ed9125e24b851109b2297a05ac6c91c2e398c05a851b09b2125c349487b90f638ac6ce49c9867227222fec7990fea3ddc38c42a79126225422d8d0a81a72ccc1ec8b2324b62c2c1538c0f166e018c2fe80d3165603cc59b8585909a01e2079c24f0021034e1ec82a716462c2c92d8c03181e2cdc0698af30b0a1bac5248a890f5218143978d3f0b0603cc5164c0f95e601040058dab16562cc40ea86050e5e2c9c3208e65139e275c47a8925117a04bc707838925bd300e5918af31806002c6d58b2b16624ff42ca865d181b07542c1879698072bcc5918485166d17f644e8dab166116166068b30854f01540588b2b164e018c5858b23165a08cc4288af324b617f430184b71652190410c85b70dde2cdc4d48b310b562f1c02d858481a70a9c597887701a62c2c591884d181a224459842a795e621dc0698b0b1646213460182a7181a2cc444e937b110d0a9e364886310ca2cac153801098072c8c92d887701a62c2c4268b2d166a016c59881890e4a20b441894ef1806201a0c4cb2d161621dc598889d0e4a0622606c05b166930165c0863320922cc25fdc6ff231d1bf67508a9b055a1bf47ab4189965a2c8c92d818897f322ec49b950d064a2d0a4c6cb49171e2c7c35b915b13192fd6183945c97e74fbc23189df0fba1c625f8c84114fe433405f92f924392f9e19e90ee876b54e458383b510a648da5edc895112e1e6432d91c496ab004490d832d101a2c325a7c05b169109961198264969b036c75f4b258e6a33da587d11f1b960b346c14af7888a3bfa2d5ceaf18d216aa048c851064a327c0484abf90963bf255dcdd7022e0e8c365871895231ccc125871694af1f24528c9df0e2d22de340867d0025202e7168d308dc7036c531467b89b205820d4c67b035119e65b58e5316f2169c2fdcc1f143106e62fd81b9002917eea6981b9002d16a635486ad0a5a2afa2a0c7a50fde36f48674461918e321410a86e286cf00445ac40d78cee111444440118022035c59c85a904b60d9c355828f9f3e0a3a1b3cb4d096e2aec5ab836716ba226c06b8011167216a412d8af70c0646ba1b3c0d716722aec5ab8b4d00c60d9c0088de909de2d542fd928f08c215742a045fb95762d5c5a6806306ce00446758541916e2d3a277d4d500bd035e55d8b57169a018c1b380110dd629445648a9101ae1cd458784b7076e0c5c2fd85ff097a13bc4138833106a1ae42db89a9135e26cc63289ad178e3a9c45e89cd0f26362c71c855b1e0615043de44ef8022035c55d8b570b0617ec39a8b0f169a13bc5ae800b16a222cc1128b4f0ee253545aa44ef8022035c5a68abb16ae0d9c25e85fb0e6a2c3c5288ac9152219e4277854188820edc4bb8a070f261eac55744ef8882213455d85fb0022035c39a880b00c62d3425b85ff0e360d9c45d89ad0dca26ac2db91cb0a822d3a100c5692145035e52b8af715762d5c1b380d709de2d3a06bca5715ee004442c8abb16ae0d9c13c89cf135a2c9400580d7192253541004b2595762d5c57b836704f2275c45e89cf135a0e0c5a68ef725be2c3c1e98dcf1649295e08685a98bf62aec5ab8b4d00c60d9c5a790ff0b0622cc25b8b511bfa002c6328b5d139a295a288c6c90a2113be24284ef0b2a16a208ec3c9067209441d28c41037e0472499c72f179d112628884490a360b7484e868c86cf0d9c5a64679961e1ea4335889b00221ca44998adf14062bdc62d8f451672096c5a785f90cf10d9e5288ac915221904325864d16b62d4402d800b16ae2d74a2585ff0b060d9c4ec89e1198a22ec4e98a050e522f6c5a78be317a237043d481d51266088c57b4be38cda47525e8c7290b06452413088050f562f425edc7291a2e160c2ff8667109619e485e84710d623d9c3d581cd17a3234c6424bcb9cc62102096c063025903d603180f501a204b62de8ae702592f0640388351c750516303814496a719048be4ac38cc225b253bc1c71cd1247e50890a28bf7228448f448594ee34a42fd86670909292e33086410b1e1c7444d887b145a26b476685b6802301545a88b4d15762d5c2ff80110c822bdc5a684b70b1e018c13885b680232aec5ab805516a22d345a98011169e181c5a68abb096e292c39d89dd028a53e4592491f923e2d6a525c05516a22d5c4509187169e222c5a648c3841a1cf477c48b79c0e12dc304c5f513c231e46fe450f9586458a277c4ef16b913862ad82e711a512f62ff8729096e1df418a8acb24c10d9e5a88b5b0e52294456484bd164a2d647ba903f042a192c45b8b250e523dd481f82150c7e2944564864b204a230c1b344bd96a218249438b5a86cf015430486c90e5212dc0318a5115222c941b3876f0f123eac36f8b0f23121cd43a887df0a1e4a3c420909d097a146c0514367964a17fc3048729096e018c5288a9110ea30ec20684e1277620cc41a918901aa))) (q (q (ReplayFast.packedGroup 6 0x5c442c8fe10ffa1e5c5d344ab872a07ec1318c1702e2215c005860718990e560fd8263182e1e64449865b02e2215c005825917122df41ca8caf1ef2181c450916516824d840318a1f0b9e0c943208e39139e1d1c4e6439583f6098c60b817110ae17c43cc88950866224c32d885915fe22841ca83d3162e4b7c4bd89d311b50e5657f81fb04c6305c0058b7d0f32303c44a843322ca0e5406082a716821e345b8439583f6098c60b879902e2228442b85f1112a10cc449865b272a25ec4e984aa84c707ec0b8879904b22e4c5cf826317390d6e32e89a085af052c122426380162e04449889503fe215c42c83af04c6151454983d30022118c5088b4516360c0c34685d900c62d9c38b858f17161afc151c85104c9098e42b85f1112a10cc449865b10b207fc0058b810c662b845348aa91662098c5ba868d0fda16542b6845907320f3400887171636103c1938b8b26ee09747db80410d4909fe5b386412d0d098e59888950866002c07582a716ce098c9c841fb854618cc1ca8b4503f612145ba41fb8bfa0a8c5ce804506b621dc13f86330cc20b5c32086ff03f63a042a28fcf00211bfe43b82a3173a01141ad82d70c82163c33085fd0dfe2d5c2a28bf31d011bfe319887704fe3f3a2fec1711a010f8e5e682c4872b05c454988771d020a8c5ce804506b60b5c2c78395204e18ca1cac87728950a8e3ce82a3172d0d764258bbd18923faa151c89d008a0d6c3ce82d70dfe0b5c022835b28d60a8c3208661113a1e7412d90bb23690a8e43b90e105ae2274022875b06b505c61518c25008a05c41ad858f05ad0d6e5c0879d16fd0a8e0b882d710ee0f8c1ca835d1d020d6c15185fd16010a8e0b882d707c60e54612887706ba3a042a28011065a20d4a3584b700c61cd438d82590f3a18cc58d8b450c060f24151840d07861fbc4ba90048fdf33146328a130dc917f60b8887728d612dc39a8b19172620d41f18c250e36096430181f300823a042a28011065a2d0c1e482a3081a51cc44e83c3062e11e44bb89751dde28dc3f784fa87c705c443b946b184a0114426827f10fe212c43c879d16e62dfc5a1825b07c643821cac17105ae018c43b946b0e6a3094022825906ba3a041ad839517262a945328add16fe2c6458084b70c0617f46628c6509ca2efc2de86bb0d7a034445585b701b2191c46545fd82e251ac39a8b1906b62c040208603096e30940228b7f17261c6c12c8923131613ec27b87ef0982449c35a83c30bf90e560b882d700c6309412c879d0c66180c25b839486b705c4075889d0f3a30940228b7f1ca60d6c0fc4bcb99761ce21aec17128d61cd416b8bf30f3a2c6443b81f316020d3461280451796227412d835c97e703ac29a4bcb869a05c4a358735179603ac29f4bcb82e20b5c61280450f3a22745bf86ff96e60d6e7f088b282e3309c3cc8c2503fe224c37f868d02e20d6c44a8433008a4fbc2a2916518961fb63198b810fda2dd23abc7570f362f2c729840f165d1bfe0b88c270f320a9c008835b0dfe03ac8c38e5322ca228420794ed17963b1c58b47578f362c64580875716852f2e3cd88a129d91bfe6128799184e22544498d0b05f20c0c15381710cb6011438d80470e76018c1238bf907a60a0410186ff143f287c5b146ff9bbe30dc4f08c7913a612ac56d8b808957228446d879b093105c66128799184e225444984ab1a160c0c15380110e6a0d6c32d8045188a394c37f942518b205c419691d7161a089459d4171984a1e646138895112612ac68582a706b607fc62286ff17e61b2c41e8d9f15360c0ca1280451bf205c439a8e53154e0044219865b18b22f2c01080cd256a09146e680f1081a091c6188aa915c218cc5c98b1b16ce01040ea858f0c8204bc47a8fd29863394c1a685c31ef61dc46188af123660f8c5884c3195be08946184c5997022c5456f8afc979730943cc8c27112a224c2558d0b06b6311437f8303284a1cd47298aa70cb6011438d8247179631642368adf0b11316672987b71ca6091c7bd87711d7d2f2e031863316362d9c02081d50c82163c53146ff89b2177c37f8bca988b30943cc8c2709560a9c5fcc045069512ae1ad8c250f32309c44a843303fe224c022868d18b212ac408c63317022dd459887ed968a1e364088cb08957309c3cc8c2503fe224c346835b18b23094613879903fe224c1ad87350d1a01142558b7f0f1a2842255c35b0e6a12ac5a18b0d0f162c8a255c71b184a309c3cc889503fe224c39a868d0a923114429859504b215b421984ab16322cbc1d98213064a1fb4a128229071a256c6508cac8fdb2114429835b184a1e6461388930cb61c6c12c82db17f21dbc3f689cf244e21ba255c8530b2a17e43cc88930cb61e843b886b918c6291455e8a851616211419289391226449449d89d909561f642e686e111ae03fc8d14c638d721dc44298595044a0b6c5934c5d96562bcc5918cb11c423e4a62cc545142131160228b73162631645b7435b8f32309c61281ff1126011438d94611a16004c2a48c4501d6312c39a8c5306b62dcc5898c59a0722d7c3b8822498a72dfc58a910116c10d6e62587350f32224c32d871b1142160ca71806311663bac5b28b11179e1ae43d0878b140e28345078b271176274c45e86e11fe208441ad4c4b984a01146258c4d8f36287c5bf88a116a6) (ReplayFast.packedGroup 6 0x181c2958977139e2e945bd834d05da2db4031802d04be29d455a8aed00b627045cf84250e6a160c36491fd170e088c12787df16ba33444208449081e343c1ff9527169635347d783b11afe08a429984791336156c45c83150c96256c9a39149131e13d2043c60b091614ac4e74085966e0bb404281230c0e2dec0438b8705723ca428e8632810f00b41118055049e082c39a84250fbe1b2456388411cc6146c84e8086810b2cdc0168b09010a1bfa245cb09005a0d340b6848b16960a3c02a86ff85722e9402d8a9e89172c245b680db03aa0bb403188bf174a2d7402d824f05722a7a16ecaad14da2eea124c2dd049112265b38d6d0c6511ce244848a8447088c0058055049e2d743a386ff1dee2db4016944b19224932111c00b005a015439a88570be2093c5ae874700fe1b245b68063173e1bfc5a5863f04462dec6a683ff15de160c4d589a9135e31945e38ea7131e27348bf84c10e2a1c44a2582290f321accab4847311711d1e005851c8dff002c0c8802c8deb0d1c20446a58af6197c3544699841a1b92339c6630ce519a6aef886e8bef53c4a3b83a68b8b3f9460c919889cf2c54595902f16a10b8600c86d109cd03ee07d8d2081e735342638b6b160e17945a48b79110e03ec2fb8a2d007625645c282e101e5131e527824f28ad0c264c18b2883b341bc42041a3868e2102064c055057100b65d281d9166e00b458481a316f617e4590805b173e1094a258adf1eba3c4c8aa80c90d9204720ecc02d03460d34184417d8e623af2016c02d0a3a512a016cb6d00c6068c0168d4d1696048c5bd85f916422bb453a83b70a3a2e7c3978583174a0ffc4598b87049e004477b93f3069a156c31f864b0c9a05f46628c65177e21a446588e301be029450a895b12b23a9c4bb81d90f2a1e4a0becb210e5e0edc5768a75156a255c4ba898b140a22e48bf81d90f2608bc263817c8ab726ac4d489af18ca2f1c4c789cd142a45fc2e28e3880d32e4402a8c72805b0bb45b681a30a3a2e7c0168669172100b628e8b9f0b0610940d18f13079e2dec2fc8b21174a156c31f82b9049e1a643b78c3b005a01a234cc72f16da2f3c5038a050a5628dc59b406996da2c8443a8069081a2cdc9f98cd10bfb0ef4275455b8a3a109459081a316f60f3c5d286c9173e160c3978b6d00c60ffc45989ab170e26bc4d9824f1d4e263c4a9801103b21e4c8bf8a7d0ede1e642608b370ece375c84c9635067234245878a7f250a03920d1c1a316d90bb6a9e805b2895068e5d281a31642016c212944b028a2d2c1db82ed0572093c02a80b50022334459b93f3081e13ae4138e2685db016ca25842500c617fc1ff82ed0b6e4d04332824f00aa02d49f942ed80b62e7c0d184bd07fe2c840a28b4b076e1cbca2585ff0c0e2bb453a8ab5135e3194753898f139a31840ec917f1c721dec260865b0a82179c5c8858b09d6026a103c85f18f9073e1018c2283472c8428e8b09078607545b68063008218145768a75156a2e7c397858307fe2b7c815898b13263bbc6628c6511f624ac45e8a07177e073c2b581310346383c8cc92df18c2029417682070ab6412a27bc4f7132623ec2b5c1d5078604ba28ec05b174904761e48339023a2fc2273c7670ed615ac28e44df9e2a2de225ac4030957115c22a8012884b2db4a258b99173e0e2e076915c84c7180c5a641fb811a0224346842482e342f44db8c651bf904364498249112903b63cc817104c603b408681fb09560e2c5bc879902e2098c076810d03f612ac1c593c900162e1452d88b316d50e2e00582591126215c44a865b0be210cc0e188590d1a0ebc04685490ada0b7450887170d6a20f43668545045209543f1838b105220dc273838d12ba274c25a85950dea2bea25ac5f10dea2bf21c5c38b1046288c4228c5c871717c426f8b7315a2296454c8afb167a2ca43b885830e520c9445081d50d62273c4e889d71176256475388bd1e560e2c4028f25096a1a6226fc5f10d4a137c2fe8b3e8d4b2bd45798853064a45148e944df8d4a137c4eb86f591423742352cb230bfb228460644df917a22840ea8f250b061034358887110e62734782863f12fe397420442d1859e2c9412582d10c1620f409b8de089571e640b880ed03f61266449889508be070c42c8013073215b438b42d19a5e2c9412583cd1aae20f41d282d114cd07ee0fd810d16f6098c2c1944b16da126402288b3170d119e2b68892821b05c40868858872b307c0318b6b09be2f4a086c5fd0956119c0058c1f021a0e5435282c909be2dac84686f489bf31944e684de8d4b278463c8b85166a2c1c8248b6a8bfb12ac233800b07a63072255c467093307ec5d24467821a03b40fd81710f3212641e9846710ae224c44a81ff19d61764528449981da12643788bf8893307ec0868045072a098c59b8b090ee21ae4577860516da19945a6410d82e204321cac171021a098c0fd8b99114203b43cc8b0109322cbc44a86f1072a10cc856801089332c0413181fb173222843cc83d316320c5c1ca8e5921b90e564bd89d304c607ec5cc88a102e21e6444988570cb617c424c40ed84c607ec0b88799182e224c44a885908660e543cd84ab0bfa0a9c685801128c222843ab83d301d917f613183950f362dcc13181fb182e0e543cd88a1095658ec0058b7f0b2a2c043cc88930cb6)) (q (ReplayFast.packedGroup 6 0x7d4a168ba12a6e05e45c681f1025a377c00592db021a143c031821b1082224c0ff858b1d221784634824d044755745ac8b1d27362d1a0bccc9b1d9e1f1c0e1951310821c642ef868c825b1f04308410d884644fc39c4035aaba244c019d4af16b100c60868b5a805f0f9c1f68179210100b65888063162a11b47e3401b955a006c54c85f9005e2ad400d8a990cce00d400d8a99005e2ad442580310ba226ec4c7802d071100be1c4801b153200c401a800b153a165432e85f90b9626ec4c7802d8e523e8200dc02f006200d40168a8100362a143968a950c0612dc27b401b805a2a0400d8aa1006600bc0188c9105ea0a3c5448a8d0ba62a541928603096e036c8e48829025900b600d8aa10c0e027c7298a8900362a8412d8a8d07620c94019802f00622a1439690f50426248c1208ccd109a29f401686f10021006e55682b91532088c4248ab510a22a348278a8100162a7441583ff150a0e4c1d783c91512084c00d8a9487270ffc54287210446212455a800b153a2a5432087e518ce0e4a1ffcaad0446212455a800b153a0ae454c8851151a413c4148035244a2aa41238583152a19042004223955a0ffc35b82228723225444993a51a15088e019802f2b6e27bc495839104460e44adb89ef12be27b46278aad07260ebc1e68a7a87272ab4017803507250e46adb89ed189e2ab4017803515120e441e9839390b62a542f8905e87232ab454495b713ce33144f782b915321bac5428391151a119c1018c3715290e4615c8a99155a394c540895f125600cc017803107760e441c9832d0022383c2208aa90b562ad2233ce53265911261e587c4884b2f64156962485732ab415c83ff8e3a0e2215ccaad07fe2a742ca82b9006600c401a86b71a02453a1ffcaad0dd6015215ccaad05720e26554805b15610ae601a80330e36213c67c89ed189e17e47d042239dca2a1205cc3c9107e20ec08e80b90d8907ae3208b5e82bf364c5b0410d90d62e1204cc45d080a057c5eb40978112022c25a8ca4812b2e0402d8b82812726742854073a886261a038d4e3183e018c5bc85a716922dac429806f896e05c202ec735009f1f44364871108ce0432026c3411825007e025801f005e2322025cae501262b3402a8ad5096e01bc038804d00e6012c02780931ffa1c7c111805d013219042ff85970fc9024e574809303d62b9402d889d15c1024e02e8abd15ca37cc0f5805d157a2b9404b8093012a0ebc1e983d7079a2b0455c8ac5088211fc4bb88f5159a091c32b41eb80ba2af457287351de21f8c646885915722b041d781ea8447088c57240c990c2222202ecae500de01c402680730096013c02e8ffd04be2ba402d8ae10e4a2b3402a8ad5114217fc3208b531836574c5688ab9139e05147298925158a032456041eb812602540318acd0b1e190430086e2825f17fc5d440c980de01c402680730096013c02e8ffd012e024c1d9875e81373b0423f405d95ca017404d8203019204bc39582b8825f0134039804f00e2012c03789a7012e02648228925140e2ba402d8ae101da1dc43ff40c9809a01cc0278071009601bc02e89a70d72026c10180970132252c38d873115c203b43b887ff140e22ec61b8acc81372b94574805b15c22284574805b15c2017404d8ac1009a01cc0278071009601bc4d381eb22621f8204dc12f15722ba4572822300ba016c2a28ae1159207ac1e18a0f117a56e404d80c88447088c4508ae085732b84111c05b15d107ae0268073009e01c4025806f134e1fac076809701321dc4400412f80ba2b940268073009e01c4025806f134e025c04c83d51b562b3457080ed0e5e228440181eb140d026e2068ace80bb2ba40978ae11142026c572894b15ca04bc570872b04460174567840d0571017604d86c9012e024c4bb8979124a3a9c137805d21e50ae62a28ac9012e025404c88710ede20145038a0f124a22f4822847f0406032621a80c88447026c0978ae10e561b2412f809701322b048208923194224946668979140e29f4567880521e62b24206876f0f323c0443a87110eca2f7c329412f80b62b9204dcae515d2026c3988ae1025e2b0445083b7158a4a1c04c8ad507862ae412d8acd11662b42097c3bd013503266e58ac48137026c2ff8acc81371c6c12f809b0192410204dc71b012e024c04d8229019209ba04dc71b013603264948c4f0445026e572871b012e024c1379045013604bc10180c906fd04be38d812f13162ba443888730ede2b3431f952e825f398c41f86c90126026488584f9094e130438c84a50ea621c4574409b8e36080c04d8ac5081a04bc19d8ac9044610344c988bd012e025421a8476825f1c6c101809b158a025c049809501920df41ea8ab90446264c47d88bd025e0e2423b40c98d920324111d10b096e2b32064c0cd131631940318acd096e2baa04dc0970126025404c83391b96447c1e48c41081a10cc0df8087098213e44c988bd08ed021e3648719262a0ea2042c8411536127426e85671472393a034c069005a4614584802d010e1cd40648084810f01a442b4085810a147429589cf153d0216034802d18ee2cda034c5f1010e02144e789ad00d2182c5d28b6d005a016c1ff8b9f01360ae429b80548137016c5cf8b6d00c6026c2db80550cc901a60438085139e26e4016860716f61f8c0344087810e) (q (ReplayFast.packedGroup 6 0x30f45b7438196fa0e044e7862287032e1404a871d0d6e2a34595854500220f4c4218a5d117626b477784b7186e317c8bf91790406033406c84c90ef61df41c093e90726103459f844705512a3606d8c5f18ca2734311cb8504f20252187c30f1ce643c22a0cb7d0f462c543928849167e3ad411986230a82221a310c459112a15c470a9609038206f43104a8580b62e12234c5651a5a11a2100c89504021d92412c32d0896188a40ecb8304b204ec5958095106220bc416881d167e2094334863f16c206b458a8f3d04260ef46368afd209e538c5d44825904a2d82234d121112611a444b4825812a2e0c12c881d167e3d8403484ef16fa1c748c98b6f2242016c416911917b6196c2348892903b2e0c12c813b16560ec404a8a5d106220b4412881d150a22843348b61035a2c5479e8213062e2a342068419083621c43b786e113b2278c6628bc7117a28146c5919d0ba22f3a546c3b1106220b47134a85970609641c1813b1ec20044034843514222a14544c76f091d2a165c1825902762cac20780951142421458a805d16fa2d848008afd230e2dbc50f81ff0f3248c2540c08d01121a3253dd2012a6e50b43e0878110e24d3c00484230a7314e46da889488572e34450805b17150da60cc842b06f508f627a836904790eee1dd880691df132c4774a7583aa0f0c2b593050261299e14a84bb852201920bfc4bb02fd11a623487d713810d9644983650ac6339a4f6c9ed0a1526564ca838894cb1e643d1889500d111a6752846894c328246e24a519216016c86d4a4f886e0192525c43900c909b675d826c948f27447538792948703b447b4a3f843650da51ec8a10c65288e02d8a22947712ec5ba4a398b06315251bcdd115f5289e44d8c8a9447228415c8094943f1a340099431112d284e59894b30fd9283e84786b09417231c27b49ef8e5218ca4f6c98109ed27a63978b74938f34fc7168f90873b05841ce82449383117c56b49ababa22cda4d3c0ed1fb126861a0801308ae2b62471c84907520e9c11488e293271e9c8f4498796ee523c32e800b1705260e75c80649297187c30e86e30c8a0ffa47ec1d3039a23f41c446539ce2194c67e475d8eba2952495c0691eba0bb44938a2d13721c2c3168a3113a603aca7194b712561904794492b9ae22df240cc5cd0be6110440c462d9eba2dbc5af86410c59159e2b389029253106c73f492380b61adc5c549198d6e2d8a484c6b716e1238e21982dc91af30e45e38bc091a713e41c448a396d6151459342c3896e30dc36f82c3114522c64588d9c919f129c1c443978e16018c5308b7d072e2d8c58b8863113a08aa2a0ca2d106a27a216ed47d0141012e02582dc8037012c00d854088c3012c23045a98036012c2d440658096006c03248cd8036012c5e848cb8096006c55b44e18096006c27048c98096006c557433f8036012c19f40578096015a463c04b1bb522c600d804b222522be0258c84915b006c025910c895f012c00d84ae9157012c50542bb8036012c15d47bd8096006c3de48a98096006c52342bd8036012c15e48a78036012c8b0407b8036012c03d422b8096006c11548a3809624622abc01b0096155a43cc01b1c0921a600d804b2095217e025801b138d157e00d855e9047012c00d8f66902b006c0258a3a8b3f006c025859e9003012c6be47ff8096289a130c01b0096098211bc04b046d1ff602590088fc3006c0258a3e8fbf012c6f347c5803624223cec01b009645223cdc04b003659323cbc04b003651ea3cac01b23291e36025801b1b59111e025801b088d1dae00d804b1f491d7e00d91888eb7006c02591c28eaf012c00d92ba8e8f012c00d912e8dff012c96145558036012c2aa441d80961072371c01b20190bce00d804b05e5199600d804b1485195e025801b1479023e025801b011d194e02590568c23006c82c45e1803640722efc04b2049175e00d905a8bab012c00d8fa887cb006c02583e48ba3006c7aa45cb8036012c7c445ab803622ba003c01b000d159e00d88ac8ab7006c45345378096006c7e9452b8036012c7f1451d803622aa27cc01b114513de00d804b177113d600d804b11ad129e025801b11a5129600d804b1199122e02588b08803012c4674059809601621ffc04b11950e4e02588a88713012c463437180963fe219ec01b0096359a17ac04b180d0b862f98a4a849b132c2fa8d1c83eb2daca9c8c3483df366429c82e082f3205498d831e825b2e145838b6b0b1e12dc3018c22803307d40f7812d02f209340bc812d00b600644508b8a80330cf409682ed03ea21042c5805b0016080c00c871b1d2250ac72994d5048e22845c08b930c823fb215cc63317922dd200cc1f503de006438a88572182175426e424d85da4f245c787311a6505e609681790a8a4f2419e82ed03ea210400585ab1d2105e619e812d05da07d4420800b03de086c74881791882175c649417985da002c126801104821adc4288178849b096409d803084832284111cb4f168905e672980630b160bb40058179183e2dac1238b49065a3e6a0bcc0630b161bac176800b0406016ca15854d06e221c43b78d4502f20cb48284179967e0894586412d83ea07bc0f8821b067a50b45d0953700164b6c031810d025a143c0bc8ddf171a2104120858b1d221f343e7801306d6088a120c33d03de) (ReplayFast.packedGroup 6 0x4241518b1f244a12dc5a48b5510a250fa151c3af0082298c06d8b3507920a8c5a4438587160e545c7800b112631a444a82a71a162704219801100620be45a4880910a21cdc58f85dd076e25741c286b711f22cd47298b070212018c3028041026209945b585b31d090e5639887c7187e326c4498c690d12176452b438b80160e2c583860507290e2e5ce800b009a29c4450838b171e018c60f8b6b0bfe163c2178bd308ea006e25e8c650ef6273400d442f87162e3c5ce800b009a2dac2c78c1f00c6296c2ff872311422f4c25b8475097a26bc3bd8ea70f26165a1c5cb9d11422dac2178b1f00ba0e2c5cb442f96d617fc0058c1f00c62e744508a5b009a097c3978f3323361aa45bc865b04b62f4c25b89af17ee3a9c4c78e07179e1e4c2798b970ede1e6426086c91b224d245819344884b022422e8ad88703353403c418d831a06e217fc0d501ba234a11fc19916e106d62d5823e8333199c32e80690016013205cc0410d0a29d404dc8eb09e90136026809b150a2e046298a851702013458a8317003a22845c280b910e221cc39c8789033206d4595854513922aac0088b3f07aa10d457e90dd1b8e25dc5b7895929aa445a0dacb85017221c43b78b61009a2c5404d821320762e1400e80b910e61ce40c7809b150a2e04450804d162a0c5c438876f04260ef40af840f002233d459f841902e629744bb8a071b1637ac5e785d10f321e9c153814916f902e65428b81009a2c5418b801d11422e1404d840d01721dbc3c380091656084c1de815fa02225dc5038e4a817310345428b81009a2c5418b801d11422e147e08c1502de2df40af8b2b0a8a4b940088a29167e59bc8c98e910171057e00e8b851f8230540b78b7d0d6e21bc31f840d00c62a145c088a10136013458a834d0426276c0da8b3f0aca0bfc8c9865b0e16057a17fc73b1ef106d61de8317064a19fc971843314c9068e5e5887083271b44212409b809a1cb458a401d803a2d8204ac7a909ed0076034804d162a2974421809b167e2e1404a8f3d1136068c31f864d036a064c2a2801108960bfc1c092df14e62bf420683d510ea00743c480e915550e0644d83b7062e0af4225884d12f225cc7538c5b1b362ebc67d8697094e22bc5e742bd909a2bdc7e18d8a8327210c31f81b5012a226c0268f3d167e2c5452e8b2b04260ecc75a83170f06103443a81930ede08ac34d86972ada11fa0dac0951136013479e8b3f109a2c5452e882d10623d842a28b2b1d6a084c1d983170f06103420c88750ede1b844ec89e3198a316c5e388bd140a33ec8ce88c8834701a45c28095009a3cf458a81a3105a20bc7b08545025e2caa0d1c069170a025444d809b167e21340268b150346151400881b50b161c2c1db82bd104a181c4ee8bfb0bfe160c2f3865b12290bfe04a889b00b60e2c5bf41b581362cfc0348b8503461514008844b065a025444d884d108606d45bf86b91f0a477a0dac09b167e013458a83b701362cfc0348b850346151400880951136213402688250d92226c42184b70bfe16dc4d489af18b62f1c4c78c111a71064e59f804d162a2cac1d98213064a21342c5870b0e7a3224303819283472cac5c2884300d2026c59f884d009a025444d84e7162a084c18b83b3064a3ad49718419081a22445bf8f3d14ba19a439c8871031e1dbc6d781a30e7a255c4ba8a05233a157c5e741a381362cfc0268b1516560ecc0348b85012a226c421884d09ce150475a889116fe1b24109832514ba08ac636865b1eba2bf454d86071d56068a04dcb85013601a40da827b012a0af657e804d162a081e30084b712d106d604d8b2b009a2c54103814515f9026e4218069009a2c5452e8b6f0e163d742f9884b009212dc3968b85012a226c217858305fe2df45bf86c901362cac2738213040e0d044208afd1d220ef48f68135019a03540eb876f115e06d43af87990dca22ec23841d7979e44c47d541b5879e0d0442087670eca1284769813f074e06d41f881d7032a21d204dcb6f012a10bc5be86c91136212c0268b150a8a0ce41e4811d10822f9c0088a7f22ee03a405f8799178612843b2404d970a0254450862300b62d841c0863f009a01742238b7f01da4532026c6230e6a013408d804701363e7c0a3c6ab1b46042a04dc6230e6a2e14026811b15fa0754034809511422d841c0864b0c9a297459f8eb50772051c335866d0f3a026c466414780d22cfc4268eb50c461cd45c2804d02362bf40ea8b610bfe02542c18729096e228403182ff0d622dfc4e789cb0d923bbc62d917f1da21c0a026c06916c217fc5c280950b061ca425b88a10702192c32686230e6a018c12f8a5d16de1c2c7ae884b05fe2dfc364804d1d6a0af440e8b2b1396280c2a28be3119a3d8474a404d8c461b244258b85012a228439a8b61138601345d881471ec2130448d42bd8bfe160c4508a5d167e3ad419283b1103a272c4b9894913120af48cf83fc903b212c62d8d170e063b4485e462396fa2e1440e8b61096e025438e86b700c60e0431f858311421fa45bf92010cd22cac437887300220c9c3b7840d26a245e45b789e3230e254c6b68afc888f1dbc4378b8487032d845c2838115fa02543f19187088e2df21c0ca8d165632441c044c983aa12dc394858304f233744e789cd139603644d68acb18b64d043bd88a8888f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ac0508229237210cca9e8e00813f54e40388b6b00622e9406c8b1f02122de426f809f19222e3c9ee871f238906460188071003a009c0bece0901f5027e5b5810916f217d40188ba5109601c4a9c801d0b1e12dc2638063166a0c9c04f410981b22c7c1f08b6b006201c400e858f004e018c5d2817d166a1694193819104b6181c5d993f1171e4f7423284c10e3e04220c8c02716d612dc0188b07051e180c06d93f1071505f601380d9163e01c4a9c8f9f171e1c7c079812d00e7080c039412d86720f34a1b8dcb032e433426a811da43a36da079c03100e200743bf80fa81b3009c12f872d01b2080ca38833907920df406680f316f2119c0798b792a722dac0188071003a163c01384b71c12096c9d78b070c062292079d539172e2dac0188071003a163c0138ba50bea23bc75f8b8f1c124eba06cc72d006201c400e806303ea278463c8b6b183e1f92039cc1f025901c602a8031004e0644038824f00222e9474383cf04b62de44258edf1b564efa038c02707920ce402a8e090062131c5b58ba5277e54cc60986c9016a07645bc811d04a2212c1d28c410866043c48d84c1010d009e5b584b70062131c5d28b49004e17c40398b1f01b2181c5bc944300e20154127801101e6082c5ce93bf1d2a064a079cb4900e2093c008807300622e9442695fc80e3009c06c80310c0e4e04a218b7900e62c7c3968ba5169221342638b6b003a307c0388a1909822e3c07d820b0e622cd4a389023064a05f206ccb6b169201cc58f8b071d6e2cd40138031174a182c06c8055016a082c8cb4073806201cc0798aa281f703ec5ce40f380e603cc0188ba5049e324444f84d681e701cc02a80d980622a8a039c02716d600c43038b79270201cc5c780550bf501ce01380310c0e4e04a218b79024617c45a48b6b096e018c5d28a710e6a01cc5ce93bf14b61ca4a9988b30d922e14127801128f209a4070881d01fe27644d489cb0ebe16f47b890a911c2118406f40738e6a510c0188ba516922134263820b166a0c9406c9023098201ca06cc031098e2dac031807f2a72027e60f943e804f009c06c80f3013e2c7a079c031174a2d245b584b700c603cc12783ef003905f6031953921ee07d207dd3bf01f62daa079c0f301b22d24008821307660c943968031174a21345b584b7081e29f4713912d129254e44bb8bc7216e2b8c5ce822902f903ce079802683272de42fa8b9d0e5a2e944268a5b270234c41878a2d146222ec4d68eef1372274c5df8f7109f61f64854801e81f7307c16c80f59a1a1f92079cd1b166903665b585ff1692036458f80f301ea2cd2079cb6b0062015400e858f171e2e9442684c7064a307c7e640d996d6009c25b825f1a364e0a013cb4916d612dc0318031160e180c2f283b901e62e3c02a86b70e3e00742c780d9066203ec020823319de009c34382f30c8e16dc23a89af0a5a390a013c027098a262461c927a81f72dac25b8b49160e180c07980fb166a2c7c07acdff01e903665b584b70c0603ec0188055003a163c5c7871f0d6e0ee45d2884d098e018c538838b09ca3f3448980d912ae191c4ec8f91077608e416140fb80622e944268b6b01b60c941c540f596d600c402a801d0b1e2e3c35b8ba516922134263806314e22e749e48c030e0228b45158a2f146622ec4d68e29126e04a475388bd11622f4a079cb49160e0ee401885e516d6180c5d2884d096e131c0318a710dd60ed459a820b24262e749e48227163e37bc18b86c901e6007407a8b5b1d42064c07d8b78832706ec54d840d0842064c23c8799199103d6301858f00820ee4343884d065a03d4117835d054619dc06b81c901ee06bc519435d909a19d43d4857901c2171436a8c8a845f1eac11788e48547163c27b84a709ea22bc4c291270d76175c26980d1054503d6338917a81e72c1c58f804100622e945a4884d0416089c9e48b9d07722dac30184b7098e018c538824f016a00445bc944301e6516c74a835d01ea1eac2eb84f6876b2d245838b6b1d6e39bc58f438b8062131c5b58063171e015435b801d0b1e44121c2c75b071109a65a4873500622e94008945728f234c46908269145a2e14260895900fe49a4364922a86ef202c7a543659ffe2ecc32d84c12b92221217ec1c313bd0b665b58c1f1d0638e2151c60319be16f2126cd7f197a2852084c9e7204100f617e8774806304245bc85f9001601342ca85a7071600c401e880d049a2e3ca43958f0e3e1adc42c9225137e2f841eb895f0f323964a31424d871600f44068b3527ca002c026810916f2165464d805d0866096491287e316920c941da403d963e00c40848b790bf2002c02685950b4e0e2c01e8b8f290e1c9c4db89bb131e300412683771c2a0d943cc87c11af509366668c6502122de44278b1f0e4e563c005804d0b2a169c5388caf166a3de45a48063183e2dac9ec8db10dee083c7fd824d21da0bfa01ec7c71d9e2a041b2403182122de42fc800b009a16542d3838b0e361cdc3988b1f171e521c35b958f109e2a1c4df8be1045208cc47d87991692224c3108011006200f459a8c4101e20a8c33c8b06854701042b5410987160e541c287990f9a1f3c0098d0b112e57ec22e801102121c6c39b898c821300441c58395171e0e143e08b970d7e0964005804d05b2215c42c8063183e2dac2f88607160e) (ReplayFast.packedGroup 6 0xd0499d9249075904365998b8d112a1f045ca86bf00162e0c433939316ee2da42c78063168e525419281791f46352c237843d138a134482984f7221223fc0c8405f98d23abc0098d0b0b6900d6a9b942d174204341ae93ef069e017c17c8b95040200d435f8b8c85f3002c3c087c103fe0e4400986cf1aa6504a01acba1285a54dc086834f16b22ccc2078b47086a00cc0058b8310d62da42c78c2d00c629b45ca82012aba00d441c89371352251c1a9420185f22da202fcb690402017a1a7c10d16d254dca168ba114f60be41a7405f80c6002c5c18b5910d62da42c7935f006624dc4c38b77168e10d46168a6d292a2ccc2078747171a14dc02f8b9484031ad41008b950d7e0be45c642018f021f04100889286bb2d640868b47086a00cca9b800b170621aca168ba119360d3ca4a817999362e3483c8b4716d2018c5368897112a4cd468587c116ee2e5435f8746821b54dca168e15021a31a4728410daa6e002c5c18b690b1e30b4a168ba1021a13bc76787c719360d6c82189c1163a158c112812f0ede2ccc0d9817886b73b3c3e38c9b152215b44e0410daa6e002c6168b6916ee261c50c8b8c80cf108c19d8739021a50e40c781f100cd0d3e53d8b95171a1afc5b4953700162e0c2c788672122018c01a89a9069d0d4e2c7886707d20f9c29b815102aa055c1488295052e197c34e83e4869f1f945b44343a5b6002c211833b10e21ce4436810d28720f4468442f9993610cc3e381ff1d9e196c005909117062e545368b590066284423182f9208620241ed858f044a1f943b789ad10e2103429b430f80322e82179cc430dc508ee11d843d07190b662be86a3118e11ea164c58312290b0e0058b7d16c60a8e1518641047e35e2151d1870c0e3982147c32522290a1e632806310664e342db85bb08e612cc17f86c70d862e22140cc49157d09c628e899884d3431c25f40398d9a1b2c072803884c702941c7424d896e1cb47954227804a00842df420ba612342a0fbc7db0fba4c944e0801319aa1c3c54d836b0cf617ba0fac5991a1607d44e087db03e507d61e48339035e328c7ef911e83e727040ecc3c109b62a6c55d85ee83932bfc4278afa8377390431941af8d56096c147412f8e5a04ba0cbcc5b0e05064e034804d143630120c8c0a702ee05620bec15b02e323fc27b413998b625ac228412783ee14ea085c7eb01da10d4435864100c6163c13c82a9139e27344e8840d0822104c4d689f31d4e16dc2dd8c470f2612a425980d116320ffc28e8871052e1b1c40f4109848e02dc1dc80630032016c196886b0c82163c07d8b8b19222cc4b1580db223903ee4288fcc81e71514008858f048e182c15c8c77002210d43208aa701e62bec589827921a64b7a079c011086a0cb443586410b1e018c0cc90c306b638e45a988f7139e2bfc3cc8d3481b32cc45798b27016f1904058c2710fc9027e435824707c2486c04f8b27016202da04fc86b07c2486c06785d3048e018c835809e819f091c57c8589016f19047e6409f881e174c1f0921b10d6027c05b8b6729622cec32282a8816f21ac1f0921b048e018c04f813916ce50aca588b3b03aa085479282a90d6e22fc126897712ea190c067812701ee3bbc7148ffb253a08da04fc0630b1e4b546b64073905620a4031801900b618cc5988b6701b6190488e407196ce12242c78c9e80c32cc459782c9113a340c774404793e2244c3a4874b066600c628385010522234a014c799192e03b2013ca2b12fe28b44d686490b7605dc30d401d9096163c6fe89a918b6345c4b580d705e200a430d80ad100100660138047003a413c00c807116d612dc0318031174a2de426f884b0bea307c50c8171171e130405b401d806201c407d801c808f00645b5803100e200742c78027096e018c5d28a71160e011c3018061166a14f40f980db0b7a26a44d789b318722fdc45e807327e22e3c1c583f50d6e1c7c19183290656080c10a8353069e027c1148d9d19f21bcc26287b90ab60aec49f81c9088a0c6423b409f879a0e94143828108661cdc18593c908f101ce6098343021501860188071003a009c0be802707922dac5838603006201c400e858f096e018c5d28b8f0d6e1c7c3f789e700c201cc6ba82291b3a20345ce407380e22e3c38f86b700e501860388b8f004e1c7c1e486b700e6027200ccb6b006201c400e858f004e12dc0318ba5172e54e404f8b5b0682018458f872d01b22e3c0798b070a7a180c1e487ef13aa0274515841f0ff208848dc8019255103ce5b59539006201c400e8061163e1cb406c8b8f174a4f745f28b79028a009a06cc06116d600c4038801d0b1e009c079853d01b2096c5bc40f380c22c7c5cb802716d612dc0318031174a382481a40d996d617d40308b1f0e5a54e40188071003a163c59a8c1f17510186013809f16b60d041e680d900c20b3c35592e918163a5c085406181b2009c1e6809f16b60d04a9c803100e200742638b6b174a2e3c9ee871f17ca2de42d280610c0e044c7ff865b11c501865c7871f00622e949ee93f101b22cd401383cd2a722dac038801d0b1e12dc0318b07008e180c06d82630b7a4ebc4d489af0e6e30e45fb80a100c20fd206cc027013e2d6c1e69539172e2dac0188071003a163c25b8063174a06449f88b8f27ba1c7c5f28b7901e62c1c30187ef13ce)) (q (ReplayFast.packedGroup 6 0x8a429f887b04e902ae127802b010e013c055826d0f32065412b81a723720f3c4da41a7a9c6016c1368d45049e1c2c02680630866116403482ed1eba1c0c1cc8a2d145e03144dc8ea726ee52dc1708bd4832b11540d340879d22429a027c0ab00560d045f48195009e01a4a71824f1d221c2c2a2805b04da013443b82ed1eba1a2c1cc83f307ea021c1e7853f0c821eda043c341010e0e9a1fad0830d52160c0dd43f39096218c02d89cf139626e462d8abf110a1304014439996ea2d7c0f582818d221f920cac6c90156115c3c7862b218103161408dbe8157093c015870b0a8a016c136804d06820fcc5f486c91d22012433480ab079e031422b845508b2004c03482ed0d161f4c043810f0e72065429740c58cd21b241a083a5037e1c1408740ab80560fcc1a0866929c61b24127870b0a8a09b4026860b0156216c062917100d20bb443181bf021e1e643828a53007506fe7868738821f4b2c5ee8c150ec90316127870b009a10cc22b845508b20e64009806905da3d743e98dbf20ca28b426089b91e81021ea7186c90682031424e84a1037e043c043931507461d942fb8787280906fe0788863015629bc93f803b037e1e642028bdd0ec90fce02d826d0e750fc66028b6687d70b84589419390922b0a041c6cf0eb2020c204402b832600ac1f5419384da05142a2805b049e013412c80ed07e2030403482ed27861984a8d8a2d146226b44e981930c82440a0c9c069009a1984123819321050fc602d80ed0a8a09b412783f087d715142d2891d04da0514127834117d237b4367811710e23f042138c1501de09141f983f9075a114c3b4402b8a8a169448e805b049e0d043b783eb0056068c39c8759227d0fae334826d028a151402d824f01da0fac1f8c6f100d20bb40b6910287d7016c076825904da35142a2824f009a018c1f5827500d20bb442486612a3628b475d88bb16ce2c6c1268b9284db093c00c81ad10ba0fac334826c87d719a4060426d80b603b4176804d00d20fac5b38b6516c63bac13643eb80d20134330805b01da0bb42a2886307b619044248885145a28c44d689d303250d96303836482db006402d82ed0a8a01342c783eb035e096c0b680d9123a14d435a87070cc2006402d804d0b1e14d4320912287d7006402d80ed009a07e420a83e9a0e628b21f2c6410fc90f6e33083d38c82006402d8d7887830734222847a86bf0084011835e8183016c060426d8e3a09b21ddc25900b61904a158b2716ce2d945b183252aa2214438e83bb17fe2d7a1ddc05b16ce183c8c380cf1b8a3b0479243b58f3a0ec424092650832233a189c4351afe42549fa430d80d22e8a163c30d09ee0e4c3bc829104220c4c16389f90e990c3621b8295061a171c1f543b38a0e1404469439d88360d8a1cac6d118ad05961a0891d17d21b34365862f022e4c1c1d6413d82260d047ff85ef09b22edc7f483ad19aa04f41ce81651d11098e054826287230ce400487851a550e3e1288a7f1536326407241b986760f1c22c878519ea06e41d342f98ef61df40e988fd115e0fb40f184f884e309c428441798f8205e444a41bd837a1092026c04d17050a7e19c86c905f22a6c12882ad053e12d21c5c5790f4a1fea1b5c3c71956062c2ac435d842632b20c6c341096a06342054305860e070c2b88012860316dc2dc80cd2bb61a520d3c34106020c143b18403031a0eb20afd0cb02bd05f6207832712ee25d44a6896306c60f9c9fa82eb034e029c0bb817c86a724f418c4243912e30244e042419722002c5be404790ce139419a8046844702c45a3415f8ba21ac2065ca1114a102c659d8b4900b62d140af805520c62d040588b0d0196306c57a415f81622c340658af504462d3c5a2815f1675088e058835282bf331c1038b4329aa2d2a058c0cb0162057c39a89b482bf02c4120815f169601741ca80ed168a2d0c8ae8b3a82bf088c43b80b116762d240658af50c0229340af8b2307a615141218b39099218fc83180450ea222dc347940b0c6d057e0658af503aa2cec30080db0b0612dc66e9063049e2ce477b900081632cec02a8b3f20c62d2402d8b45019602c457a40cb96762d2402d8b4502be216c30380cb167a44645a087e306a7090459d8b4900b62d142c18b3d116601340228353250e2c8a0afcb4906d60e2c02d8b4507ae2c3418b824107aa2c8c1d782130e560d7459c840f1512057a1aecb3b16920dac1c58b3f04820f5c02d8b450b060d74459873b0de22cf21b5cb3b07162d241eb824107aa0ebc5a58df106d50e2e5a4805b168a0f5c586831704820f5459183af00c6002c1c5436b9696016c5a28b0d062e2c8c423836b20c60e2e1278b391dee486c207969486d72c3402d8b451c72273c4eb89ad117a42dc008824f0fca2cfa1aec3d707aa2c8c02d8b450b06090442b860716762cf41a988b3167d0d4e031800b049e2d2c6a68fb516710d3e19c8be885f31b24750420190d624e449b89450a6e3ae45278618821b323cb074067aa4a302201ad537001650b45d08c2d006a017c5d5810d08b205e4100806725b508060058b83172a219c9af8b4716d2163c0318b33064a410c754943e82f3117422d80130f9a1e0460485690ed20fc4438410d806a50b4a9b8c9b00be2eac4c383e1001630b45d08895112e1f043e6890711ba067c0de8cab021a) (ReplayFast.packedGroup 6 0x213422085db1a7e271c5168a2b146625344f988bd233e24a477586b90a2e30a4099850103c60bcc1ff40238002006402d80ed28561514881802b016200643788b5f10a6538c1278f6b0a8a2c9c192800116ca013403182590fc639d435c816c8003000400c400f895e13da000c00f02a60bb4011824f009a003c0a9806910c600ac058884d011e00042a2805b0cd221c40d6840d02de249c44286c90f32043a0b7c24f005602c41f08a2d146626b445e83f1109a0134031844124b611e418b8b0b08da05620a9c2a707e615fc44b40238cb6054c011830c82a7093c330804c801f003c047c63f0cd101f612f804d03d602c4385885300d2218c6928a2d1372256440c80ff02021ba451988bd129a018c3208b27064a2b4c1d8813300fa054c0f0820529c601ea007c00f035a19a2045c24f0e160134031802b01620f845168a31135a274c1f881591c722c9a007c08b011e00042a2805b049e00ac058800f02fe06547eb816e82ff05fc045808f049e1c2c2a2805b009a018c01580b107c201a46a684411022056643183250762349421f81331c6228b451586e903ce25344bf861b0c3202b40d284930a3a24040c8839d02b105fe00780010a8a2ca45968b0b0d92151402d8b31049e0134438810f0f3223da007c08b011e093c000854500b60134015800f164e2ca45a98b3082e72c2c392831710a253bc40b867f13ce1b7499f400f90e23f042068521001d023e127865b1eba008e44983f3112d003e02d802301620c943858153001e023c588415381622144375804d00c601a40d388631ff628ac493400f80b6008c058832510a21bac385804d00c600ec0078069034e218c1f587a30d8238ca007c02301621adc00780a3864a21441d8808f162617cc4cd905310be255c4ba89b7140a08ec8f1866f094e1e744578e4a811f1adc428826b073d022e000854500b600ac9fe8871081a020e4508023947603acaa1400f804a008c4fd400182fe151402d824f00562f745e180830cd2022c42081bf153610cc40888a10cd206b402d854502fe2f745e180830c7e00ac0c7824f011606fc14488410b162a6c2048755031a052401d9361001e1524449865b086620440b9876f009a018c3a080b107c2065405184830002023c35b8331126e244489289c505c6186c30c81530a4a27b2000c831037a00040fe8b2716522c2c92d85f301fe08cc67f41fd90422c4458985f3076222b445540a3805602c402d85450cd218fc0bf8bdd1786020c0458841153606b40c7824f037e0a242c584090eaa06340a488930cb6065401d9361001e1524219881102e61dbc026874107c2028c04781bd9062018c0de8b2714922ca4585925b0be608cc40388ab19fe256c6628c65159604041a48ca11ee212c432b41bd904229145888b130f2e17cc1d88cc51155023e9b0808e832b2d8c5b88b2d05862fbc57f408f80c61adc04788bb126e47c48bc8c33064a0cbca988b0b144a229a047c6b712ee27144e78a070c3618640478325164e29245948b0b24b6264c2f988c904225394243852506dd023e35b8063122644944ec84870a4a30cc04795310cca2c2a0c6c24f005610cc408804d00c602c40348d4d1eba218c4fe82ed111206f451584dd032a062419283971ff6069a045cbc30cd2063c5ee805b005620fc1ed8755080e0c1c1f981fd04ae022c2b8856f0319095e3a9834704ae1f9a0fec24f009a0f6c5e18669031e2f743aa840707e601a42198753068e016c7ae94e305da07f41cc84c101890fce3eb800e87b70d1c2418323178605fc5ee80830a8a016c127802b07b60fcc1fa889511260fec52f800e87eb0bb40d343f387b60d1c015817f17ba19a40d68bc3031e0fcc041854500b6093c38c849b0eda0aac1fd889505da06f21edc347005605fc5ee8669035a2f0c0c783f301064c7c1ed43f3807a4d1420343db8cd206b42a2805b005609b62a6873b10ae181c1ec425789b207f62a18692810720f404141ef8d6e19046bc41bd890601a4026806301623d740de81a7064a2c9c5948b2d05c22cc20dec0b1032a1304a718399088203120d3cf5d0e160134034886301622134495892726ca174c51689ad11ea25644dc81fd18a218b47c885cd0a9e0bd20caca8f0e2106362f385ef0c0e161a0bfc17f17ba2f0c6d7818f0cd105fe12782ad03de21ba0b6c5952ce61732060c7931615003e22e845b001d02ae02d8018811b2c4c3c98b74809f00ec00c805b00d2218c076941512421584517887b1d4e49da01dc01900b60972015c0190076016c076854504da00aca159102805700ac01d804f04b2093c0268641011a030403482ed1eba4dc44b683da811b00ec015824f0682021c0468459112a15940de8906811b05b40344087849e43f2027c259049e1c2c2a2805b04da01341a08b6701d618cc5988a3b07e219049b2868301b607544d489b3228e25ac47d82ed0c3604ac22c80c103f6052c0788cd515b100ee127802b009e021c055854500b609b4127804d0682538c01d843308b2069c03482ed1eba0e6469080c501e24ddc36287a3079e09d201dc05b04da35142a2824f009a0d0444a806905da3d741cc803b011a46e41e781950a7d0236a71826d049e0d041148257011a0aac0c68dd5074e1ad41e7817f032b1e8c13a403b809a0e6443194e3007603c41d383ad079e))) (q (q (ReplayFast.packedGroup 6 0x22842e187e329c6016c07580c10e1601340cc80010022043c68989cd139625fc62d8eb9058a022c023410f8b861f8c02d80eb01821c2c02681d3021e011e0318001002203b44458a5516222d9477587930d7228140238a02807320f401c410f8b86538c02d80eb03320004008920109de18fc069c2c900d100b62e194e318ca1d744f98c65039a074c2e194e3009a21ac01688f70c822d946148fef116a12ea065c6ab10760ce41ea800114fe03a40728bc30942460c6ac84291b95030626180188147348c1a7804481231ebc85b408f841607dc0f98898811713bc1864087828a1a0a030c00b009202ac12e81450032091c8c980830ede16bc760806081070004247406180c2020c005804d009202ac0a2919301da021c5858af3164e1904377408780c6002c026800100220c9c20783a1298210cc2c78641223a41e406d8e37148e2bc2041c00b009a02ac000801127fa0c9c8278683147a1814031942b0b1e036c039c64100e3103c88e406f80020044207832710d6018c039807080c302ac13b4049815601240008011162e2e2c4508583062e01840418087165a18c40378aff139e281c1e192df03aa18141908a350d0a24cc21c843b1ede14c446d81850482197c7fe408791422c5c0008011081e0ef47f394bf14ee2bfa041c00112ee2534638806f924a23d40308b170156012431883c915fe1c341e181d50c0a01046a8406181562e2c4508b1704ba000400894e700c20c3439d806f12ee25e44a68ea729d62f544ee879915fe151c449406f862e00040088fb921ba2cb44ee8afe80c32c5c05880010022539c0558b8b062e228403090b721ba2cb457f873b13b901864b98c5b00aa34fc026404f8c660f0c58d403b8002032a015c8511321008e0f88528800300ec00080ab279215149fe4001815600ec176800b00de008c000802b13ca10cc45087ec807700ec00c81ad009e3df4030404f809e093c026806f004608fc1e9406180c20004027801900b603b4037923116e50186000804f0032016c076824f01061514026806f004600ac9b080b100c2242c21981a3081a0eec04383252d59021e38e8a20809f01bc5af801900b6021a01dc03b0032000402d854501da440a01dc04f049e0134037870b00c600040118ddf005602c400c803b00b615140768083034615cc32e86410be6103496581950a421e440518172809f093c026806f0e16018c00080231bbe00ac9b08259016201a422087bb0ce222249198a2d0032013c4ac89b90a8a0e1c40c4087849e0134041888b010d020e0378023000200ac0588b750c66121400c830d0a8a242c219881080df02ac0418023005601bc00c85450c2d01be00c80eb000203b40418545066e03ac45080830056008c00082590a8a018c127804d0b1e00ec075806f01da377c058808b0586068c42d840d25960ebc290808f1616482440b408f90a20c9471989111072291458c8bf7180227dc4a98cb30ee2060c6828e711e6e123417f408b849e01342c780230106151403180011bbe096401580b100d24e840c48661026501be041860700dd020e04180ab010f228c01580b1064a008c5b1871f10a200045b28a55049e01340318ddf04b20f840768b672856425c77587fb140e281445d8e29126e27cc7268183111a39c42ce81b10b5624d489c4083849e013403180230002377c12c802b0162163c00c854501062e245978851064a190449c8c790fc9020e00c800100b603b40118083171610ac8ae4083803206b42a2805b049e013401180011bbe096401580b1230e21cc20680d910a201342c78063064a02440674061805602c442880190002016c0768545049e01342c7802304b201a417680631bbe11040309015128101be127804d00c6008c0008259005602c4076825d003215140698275064a21440378b6717262c6c2c791ac80df2144069832504ba018c037858f050a19044a880830d7e2c62041c7250106163c03740838e4a01bc320879304661c944288317076e018c5038a05135a24944a68e29044e09bc71d929b0df220d459784e9041e0a1a037cb63271a0a8458840238046006404586f129c61eb432d806f035a37cc3f1887310de0ebc206876f0032151402d824f00c6000412c802b0162021c04193fc810f0134320858f0612214c4d289a3010e2bcc19286b9107250fc4a986db06c1021e02686410b1e214c4d289a315e60c9435c9053122250fc5fb879b0dc101be045802300321eb432d86f129c6021c0fd800100b603b42a2824f009a163c0318259005602c412a81a3084e06dc04780eb0092190407780cd0182050409f8855021e214c03784c11eca1c5c10b890680df1904037410f96522c4c81c812e8183190432d858f01e242e40e092f5284a0304594812f1625030642985cd02da26ec1928ea7018103be2c786410b7631944e69132811f06dc1ec811f01de3c7c42d408b8046006402d944b011600ac0588069109a00040768545049e01342c7806304b20f842208887145a28bc4d68ea707e2190433081590181022e034801900b6512c39a8023049e006402d854500020964076802b016221342208887145a26b41f88a3113a601342c7806307c219043308e410116056408d8af28047093c02680630002096401580b114aa2d9400c805b0a8a50ac0768b67164e0c941d8802300d2) (ReplayFast.packedGroup 6 0xac075800f0586394c0498b530fd22dca015c02b001e02ac03f804d005a377c076825900020044045865f0cc60234320864516c62d9452a8b670e3e1dc440a9649006d0236016800f015603b4046942b16c6425c5b28af916ce0c8438f877114c10236015800f015601fc026802d048e022c32d80b51bbe163c00c889320f232340d19627060e1c6c05c8ec2811700ac055800f00fe091c00c8c8d0e360134076808b0c7e1904437942b212e2be45b3876f0ff607542488a0c811700ac01680ab001e01fc1238c8d0e3601346ef80ed00020044046858f011628f408480b1017312dc0e7812c8117003c05580ed048e00ac03f8c8d0e360234031804d0502022a046d42b16ca2d9c3b88a3880b7002c026402b8032003c016805b04ba02e40588aa7011a00ec024800100220cb402d80ed086a03bc11988d70056280c3c98b9281df091c022804d00b600040088b1115e2042c58d408d8172003c022802d00b603b403482ed2742023205cc05b005a09da017c58f0c82000400880b1065a21ac42890b5138a273c30c861b0d5206ec352852302aa1adc488943f180212c409089ec801f000400880ef01620cb40168055009a21ac01780f7077200b402a804d001e163c017824701de0064000801101620cb4435806301ee02e4511802d005e01540008011009a21ac07780b1065a03dc007801900b6018c05c80f281ef013457f8851019d02e605880010022163c320805b065a21ac084804910a242d44e782791246099458d400f805e00b402a80ef0032016c000801101620cb4026886b00c62d8c52a8af916ce50aca5882c110a21c8c05c82a904f210342088413139e27444e5891910e222ec4ac8ea712261dbc50a8f5b047616741c58a010dbe03dc00740ef81560f24016802f016a032e42d91930c1502e631f9201183d02d602a804d0002004403482ed016a1984123886b0c822d8c57c8b67087621240ea8d1319ca222205ac055009a01a433082ed048e0004008886b00c602d46bc88490cb23e7451640b596c62d9c2c18849122900be0318001002200bc005804d10d600b400c805b01d6394c900870b29c618fc04988a1016a196c0cc8469121212dc6b99361287d02d60178019240218fc729800b005a016c075804d05863f2c1cc409396c63dac65f402f80020044034886505da1d040168055009a198402080b11e7628b45158a2f1c5225fc753801900b6018c075802f13ba1c6c04280e10b3616742c785cf14aa425c3d181211ce23bb415f90290a56001c049804e810b07bc48c402f809a1c2c0174041805a0154026827b0e1602ac017c06326e201a433080010022219417680eb0cb20e6451689b9296e19041708d78805b00bc7298019005e0104042873500b603b4065802c810b1e6402d80ed0d92000401485a30e26136c7318e17024e0212046c04d0cc2091c000801120aa28c44e9808d0c823f3c2a8408d81de2d9a027c94b0c861872020c08d192200b600c805b005e03ac5b384b700c618cc3028a69005a00040088d45009e2c6c05a804d0c82163c56d8041135e26b4176898f03ea535481581a3016252cc5c986a1081a0cb429b40b5816a0112020c633008218145348001002226bc4d98c65131e23ec45e89cd2056072c34281bb0aee13dc05c843505b102360178e53011903be8bb8b1081470114775804d0c82286a046c02f0032016c0008011048e03bc12c8045009a3244051830d03ea15740d180b10866103400485211142023432d8893021e046c022804d00020044085915d1601046e1548af8821f0134331865f0c82191430a86130d3629545888f97058e2d92046c8a1048e1edc320808d141238da051c02f10ee028a077cc91019700bc05a804d29aa01a4051cfdb0cc21eda046cd451b8a1dc47bd402f8032016c017830d000213bc076802d16e62dd4450915d16bd00de3a58a670e9100be0168c911626006402d8b75114200040088877087600bc1e4803715f6028c96f804d1eba25ec4e98b5f03d6390201bc02d003232440178037140e3bbc502800129c62d7c031805b162627a41e48b75114200440fc84b722fe13041a7858b01961fbc6eb88270f3245da01bc05b162627a45ba8317011a36843cc80ed0ede1b243b3834f1a12032c6e58be7006e0022017c001002200b421d88770032016c5ba8c9116260c5c450899714b202c46b98d4d076e0af4117802f15f60f544f4806316be538c8bb879901da1ea436484f7096e0fbc0268037001203bc4bb8a0714e6104446440ef896e22ec4d68bbf0bbe0c02017c05b16ea22840008011132e02c41db843b1ae608bc18b82bd10ee353496f891712ee25d44b9892512b2258c62d8f4b23be32d427b88ff125e00bc883919881830ee40ea88a124ca282c8024047877207544508d25145a28c4519895913a622f477986b121364994802857b141500b600c85c301821c2c02680010022016c0169365008e182c64980b111420ae2023c05b018201340318199008e2d9c320808b83763e744e740478b8600b49b280c1009a018c0cc860b24261edc3208e37139e26b425b934a805b016c2e180c1009a0664000801107aa03aca7180471096214c18680b106721f8c2778be714fe03b4066808b11162c4484b8eeb062e1e4c507802d1409022ea71806301de50aa023c05b01d6)) (q (ReplayFast.packedGroup 6 0x17e486290a90d622c9c320891b1cce0be441140458ffe01ea017c02d001e000401580b10022018c022887700160134789886b0032011c9b082fb05ee00bc2f98a22805f00ac016804726c2018c022802f0075011e00c8063008a002c016802b0156003c00080830292082201dc00b009a00b401580b10156003c11f8b630c820652017c0010022018c022800b009a21ac01688771e26003c01580ab0dd6006401d874105f60bdc0cc85f3005d0116016802b001e000400882ed070100b601686eb005602ac007826d003200b43758055009a00ac055800f230e091c2e980451662248c0374045801e00040158011005a1bac02a804d016221440558723013d00b6055800f005a01545b18b8b04ea2284151804c805b018c0228047005a00ac058800f000200442c28068805b535401640478156003c00082ed27925354005834a808b0004008800f005602c490d804500d20bb477b8115015602f42e98061048e21940398a4915e61324023864d0c9619ac33688cd1d820302039c0010022003c01580b12436011403482ed1dee045405580bd0ba60184123884d10ca1cd4031840f20d640048d889ef0432013403f89ff0e821d44009819f00e628b45158a33129a258c46188bd1a0a40c48cf93f507ce03540d04073805602c410c884d0002004443280ab1d363ce465a90f1005205f425384c11afe24a4457917f0d3648d2030c247109a21940318b2714aa1dcc57c840f12f6075402383e3024a274c6e0804982fa3a6a022c05d005b006400580ab001e00041a5402b805a011402a804d0c820004008886b0056003c0398049010e02340c9806106190236016802b00e605141238045001e021c02a804d0c82163c03180ab0002024c00840738056023400c83cd008a0154055800f0002024405a40458056011404782ec808b00ac01681af04b602ac00780010022028c0228b0b15e603641038071809a002c18640458002004400780ab005a00ac12d81af01463514341824700c60c9c835804515e246c420785831c4e075c41986bb0d7a1dec3be82ff026901160008011064e00ac007802d0b4a096c0d78683048e006403180db00e20114026858f00e5011624b804480e300ac00785a5003201c402680450d9214444ff84d92256046464340718002004400780ab005a00ac12d81af0146163c320807122461e6433084990619028e5988327283d024e3198b312c56036c193911c80e319042c7800f0d0600040088327048e018c20780a3223a281c06d879315e100b601580ab001e0004008802d00e22c9ca158b63064e103c12d81af0d065304049897680e302ac5b3402d8056003c0168071011a002c1e680ab00020064048c08301960822046c3cd1a2901c6015800f0b4a1bac0558001002201a4176886510922d9c59380550f4601341f1836515f100b600786eb000200b4176827c805b1bac015800f010e02ac0308b66805700040088091064e00ac02a870b005a2d7c7b58b63109e00040088055009a21ac03184cb0bf224646a5402d80e202ac016802b00aa1c2c026800f0c82006404693710586020ca71925e811b00ac02a804d0c8201c4055802d01d60004008808d047e2dc416185f301a502360158055009a1904000801110d61c2c04883270bfe3f32038c0ab01e600b6000801100560154026886b0e16024419380ab005a4f24a158a3d085619040388951109e3912038c02d005602ac9e486b7085500b69b2802b00aa1c2c026809100c60004008802d15f62d7c0f583bf00e100b600080110122103c9b2802b00aa0134435870b064e018c0558199005a2d9c52a8b6315f2246442781d5077e03e441c8911126e1c744a988bd17ee30044e783630a1a060c0af402d812200ac000801100aa0134435870b064e19048a38aff0392033a015c0ab00562d9c5af8199005a182c16787b6805b00ac0558b670122000401687e316221e2c2778b64805b00ac5af819914aa02aca158b67212e538c0488063001e000400880691f1a3ed46418f3905a228b45178a310f323bbc75389d3028e42a45f1803f0e5240a472f88cc8057538c03180ab001e000407783cf01d603dc0158069005a1cd412582cf05a2051c09b808d07561304384856f09ba10cc1248e93216601347ae80c5073100b6034800f0002004403c884b005900ae05580eb001e0004005804d09de1f8c01540f7815603ce45080ea81df02ac007860b059e03bc450853e81df02ac007800101de002c02684ef04fe00ae445802a81df018c055800f0002004403480bd00f2212cb5540b996be2be4207808a80e30c9c57d80db00e1028e1938093929a2a0a048c0ab001e00045938b2916620064048800b009a1904041876f01262c2c05184ef1485028e0078b270122002c0268b2901562cc49fe8b531659024e1e68df32d5902460078f6d16522c9c05593fd00c60004008806910ca212c21d8f3900f2246c51684c113723c6c07882d5011b0f3439a913a8117219421d8fc480831dac027402d96520244589402b96522c4c5b9878b16e9003e055800f01da00ac075802d00aa0134020864116c64e343918e5329c61c2c5af8f6b1f7501060158caf0e3600ac07588a1005603ac2c1800f005a0154026801901da0004008808b00d201043308d5f016228c451389d30145022e0168055009a) (q (ReplayFast.packedGroup 6 0x1320d0c6510099066e312804c82c7058c026416982d201320ccc62900990656313804c8327193c026418d8d0201320c4c5190099061633e804c8307146c026417f8a2a01320bcd06f009905ce2d0804c805f20d4017401d8ce200720b7c8430fdd05b638e8ecc80af1e8c3f0405180a2015a01bc867006d0586423911c82bf212c0d44159a3e2232a0a9c7270541052628794d8828f028ca4940278b1e009a0a2c89f0579050e425891a8283210c170413f81463cc209dc89f0781002e00581b8826f210c126413390a208ea010c02105fd035e43180d6825b227c57b412790962ef2092c89f17c5048642888d4804b0094453411f80d639b208dc3c707210456365931e821f21140c1410187960402086c13b061d0406089844915360402085d2b705fa03d2084c6390099040612592e9075620f40b084d9263e0c142f740f98c7a013207bc733152233dc24f883d051503d608983cb075103be41e86cd04a61b2c07740f390ca2222056d21b01b20d9c0348055044621947af840f087e38c45158a3312c622f404583e7125211e405682b703c60682077c117075903b6207948c8003000483a4035800200d2075c00102190366000949481a700044c340cf80020f72019c0010065032e000908a8097000402540c58002410a060c0011e2102f60008bec8173000475440b580025572058c0012a5102ae0009536814700049da409f8002501a049c00127ad024600093cc811b00049e5408b80024fea043c00128010216000935e810700049c9407f80024dd203ec001176901ee0008d5a80ef00041ef407380022c72038c00114d901be0008b9480d300045cd406580022dda030c0010c1901760008b6880ab0004599404980022c12023c0010e7d01160008bac80833d8c2ca80af20d224e44a2861a807f00045d0878110e2494401f878102f21f04005819b085a0b4c166806725561b3c6a992be807f1e040bc87c1269e21c49008539001100ee0008b8c805f1aec35e8556805b00040ef8b468057218c30f4029800229b45ac8b9502ae05441d94019883e0a748b340118c8203d42f6400f80ee056a000c029061a00bc0008123007e0062000c02f0156003c0168001002200ac014830d0016284c450804d008e103c058843500d22bec79281d512f60c4c4e99365103628da017c02f0002004401580b1086a011c1d8804112b2214c7ad8029061a002c02685950156003c0168a131142486c034804500c624dc376803a808b00ac0588853033226e4022402f8002004401580b1086a011c1d8804112b2214c7ad822900520c34005804d0b2a06644dc802f001e486c034873500c624dc35a8715098201162fc85c8808302ac007802d000200440158029061a002c50988a1009a02c402383b1081e10d4017921b00d225944bb89c507ce42b429989291afe11e418a83110032284401f8a1f033216540ff8799008a01743f1963b14820cf403282970ba2190c020879d099a243a022c029061a00040238011081e002c02680ab001e00b40158a13114200645088a1f03fe1e64058843512ee42b401f859510a60ec423c831100d225949fa81570a66486c0228a4112aa211435b871d09ca279c329404580520c3400080470022002c02680ab001e00b40158a13114200645088a1f03fe1e64058843512ee42b401f859510a606641d8802f243601a41eb885900c617e401d80850e362f84272816d09a21ba4455403f805e00b40158afb007e1f8c9b0403f8156003c0168001002200ac0058a13009a00bc90d80690fc6020c5af8d4f12121dbc8934029805602c402380010022103c21a802d001e486c0558069113e2134422803f12ca28b41f393a71d360a34641879901da00a436482690ed900fe0238845005602c4426889f07620004008840f086a00b40348045007e1984335805515f63c94092804880ab00b401f866d0cd61984022802b01620004008843512b2011c1d8884d001e486c207894d1a0a098c7a5889f0246172c8648b5f1ed223a4818959a807f00b4055804516ea00ac05880470762003c000921b12b23e4411480111e9603c4422840f129a332c1068215040610d44268d0504c603341af8eef113e00bc0348d9b056228cc09283d7117a14cc4948d7f08f2081486485d1038e0c2c4748143027e0a0c25785f1007e1c6c27d4045808e00ac05883b1108a0004008840f129a332c1068959001e486c7c8835f113e00bc12f802d0332011401580b1008e0ec40008011086a02ac44f840f1a6228cc45e8479061635fc0e3894d06be2114665821512b2478c007921b1f2208140458633125217440cc82291e9603c41018d05019a213443b802f005a0f5c0a182830be21cd448a805500f901166988a33117a0ec42078205145a26e41bb80ff0202213421a80b926ca1634022404780c2011c034c001002221ac432807080c300ac058800f005a2ca44298f6d01562cc49fe802f04be00042c187290bf201844d58a2d145e28c47778ea713a61ac45938d85096e399c3be83fc80c3003c0558b310b0600b459493fd001601840264047801e02ac598802d16524ff4023830d001601342c1806191662c9a023c02b0162003c0168b2910a63db40558b3127fa29240008011086a486cae88e3106ee28b45158a2f146203fc4dc89631d4e274c2c191510e52) (ReplayFast.packedGroup 6 0x19040978049209226cc4a9814c82df210c18688610d7201c403294e3011a16346aa8937038a48f44fa8c79184212542a985d482930c3421d82970e8a000c18688610ef21ddc35c8121011a0c340a4814d806a400453e8049020201ca0a4c94918b600d43814147809204be080812f00e504fe06e8843135a25342df86dd200504864218071247a223c2c685e1145a01941c489ad129a193480186dd04261e340398101048d000e186809f000503b6111844b07c200d4076813e8007088c42188610ef21ddc35c876f02420a5c0a48003089601c42c780351b3628ac518896313a60f9c1f6840d10ea18fc47e85ff0d590486111844b02421ecc3da8745028e052601a80e0828f01c42c985910bc214741c480350eae104c0a3412190c201c491e888f0bc228c401a838913a617fc8e040678ede01bc3b887770ef20c3c0df802900ba02a4421830d10c21ae4038803b012200040a482230242112c5168a2b146648f47148963117a05341a6803513d605d40b786110bc224fc1c4841303a6019c1f3416f852e05ba0bac6d91ce21e520a6c22310c2210c35c8121145604a44b18a2d1c522534225923d14661de43bb807100aa05d42f08389082e400c6b183e70db2053414a82bb19f905d635c8297041a05be11c88de82930c3c03786b90ef200a4186805d10861dbc3b88777037e02a4000803b02de05220aace8d07cd052602a807100de0c34048800102aa0f84430803502923ec421d840f1ed228ac51885930b2223f44b189d307ce0a5414b85ff1b8214743ab416f90860c344308071067200d4745817b0b2616445168a2b146226e44b189d3039610ec0248e4103a218fc1c4887502ea13e20aac8610b1e190449b923d138a113422789830c3102a603780a9061a0004193805506660f840198335105620dc191884300de1ae403880351d3607045168a31146626b44dc8e2913a622f40aa865b01a619b433581731082070c0b783450bde3c5c68341c39086012412381c30c9a3fd20e1c03b108601c41c4802510d213e42de8231090603340398a3f0da50556186843b006a000401d884300de218403881c302e621040e58049048e39040e8863f0712009443a84f90b7a103424180cd200a1b4c51f815483970c341e3816f0e3e238a0e1c07100ca538c0a191c1099e234a0b7c0f10226070a054c32700aa0ccc1f08033066a20ac1918843061a1ae403880350382072c5168a2b146228cc4dc89d3117a073c05483c7007221040b9817900ca538c12895a91a3d02a6186843b064e015419983e100660cd441b832300e2091c02491c11c82075420080250c7e1ac44a188750aea1034802847d075e0f0c185816f00e602a438d930b1e2e2fd440941cf8cb6034c0b98841245e072636581c8839710ec4308f391d3604b465a865b01a61ed402581730906210491781c98072045c06541c1905620dc3308641058a070451541c39e3601920dbc94707d905561e1807282a3015411180d9064a341207bc91d02ca1b3407786cb030a05ac4d040f5a5ba1c7c03280a1045203d205ac1d3039a233a054c07305ca0ebc6cb408380aa0ebc04983bd01ee01ca015c97f12c6198443087b30f6a1d143a180830c8a0e4c27b8155005620dc1f6408390c21ecc3da87430c3a05540a888ce80ff055427b406788fa0a5418c402980ba17fc02d86410b1e01bc433830f037e019c3e38029007601940db805f016a00cc7e64067a3b6016c2c786b90ede01fc44a8893006a02a404180850386019a054c05b0c82342c98d85750d5234349a0407f80b61904421858f0ef21ddc35c80710ede01fc03281b7054e22540ff803506ce118c0e0931b139a3fda03fc05b0c82163c35c876f0b86072402a81c30083286401d402980b619042f9884300de219c0df87790eee1ae42e180d300e21e643e787c70f9a00ec03f8013033e02a44db89e700523bec020866f00e6133c39083710de502a602d859500de219c0388c6512fe13940e08dd90b6e4424191836701520cfc0a581db084900a60df87cf0f9a004c3e3807f00b619042f988430b2a01bc433830f0ef21ae42e180d300e226dc4e6804103961b5c6fe943f13520c8c4b586192212052c0148425006a076c8e083b280530d9c199802883971f1c01d805b0be6170c069807f136e3bec26785950b9a19bc4f387cf0f9a004c3cc86410d7201c40e486f300aa08a417a8223265600d48a380488387016c3208ecf19361f1c54081c30026158c40791750e6601ca0e4c05b0b2a1de43bb86b90b86034c038876f069a4b6c438806300ba00d431f840d08460d9c0e089cd0ce6286401d820100ce00ca0e0c86712fe07042838618838325fc272910906661daa068c0d1004906e60db9193037d04761e2833910ea532c1bd836904362a6c08e4067837201541878067038106ce4e087db04160762033c76f1382117c0df835b00ce06cc18f41c18372326c0dfc06f0ee201a20decd0d1c8100e636686cb06720f1c76992e9007106ee105911b113249f427f801283731f4484984ee836f090c70a8d0a8363088c1db807282db030c1818344805f20cc017401d90c6007202bc84302d9014e333805680a3014c02841af8c1e195200ac60f0029005e3078016835b183c748404d8c7601320d4c6350099069e31b804c8347526c026416b82d6))))) (q (q (q (ReplayFast.packedGroup 6 0x142c9858d00ca022c2198035016211042218445068202840248247010201542119223023a34241b5809c810307540a783bf01b623cc515812b0102026c08340a182264adc1a28fe9075a01cc02a83af04521c8410989bd0141022e08c822300ba00142c8859300de1ae4014830d1086000c02c803b0122000408f88610ef201c401a8e01145a28ac4d6894d1c5227cc04580730e42435c0508cfd0a3a24c44cc91391842154c293408b80060d9c1a08029061a01640008091007603d402e80050b1a019402c830f00060d9c03787790eee01c43b78049048e022c02a84230239046602e800500520c3402c8001012200ec001806f10c21de43bb81190cd6223c51589f3024e0c3433585910b260004048803b00de218403882390bc214741c489310c9a44e4610854b006a074c35741198b22164c35c8843023e21843bc8071023219b44478a2b13e6056c11c851d02cd056e430866d024f1c7c16e411980e21bfc0938c01145e0462002c029061a0164048803b00060174421806f10c21de435c8937145a001408cc0351c010016186806f0076024400081190cd619b435c8861108613944f3893713ea047c220844309ee24bc002829903c6049e38f8dba800b13dc4c088610d7230842938005091a099c37d8721047904664218118823f19842c78119806a3a2a02cc05d00de00a402c85ff0c82163c186866110c21de403883e51352319462d896b139a18643a18505006a1c0c22185a880b30174421806f00520c3443087790eee1ae4038805900ca034ca71808d0b1a24dc4e78a2d006a049c8e0838511090166187800306ce00a43b7801900b210cc0b980f7016100660b9896f067648bc42081a103261b2c036816b023e00640728a8b02da032a02cc1bf00ba05cc187800306ce00a4186806f0ef21ddc35c876f00aa01644bb89cf145a00d408a81190c7e04f40248ddd1e49053e6328ccd011505161a08dfb08aa094c03b83a4827b027c0b9813d027f05b422a80f6823320a405e80491c82196c6bb8ae7000d045602a886100e2221c65a80a90f321ed405a8389010656aa05ec829025e027a054c861025a1d6c44340598bfe1de43bb877100e226b44a680590092022e06d8843077e40c471e800d07121b742f085bc80b322ec2ff830d10c21ae403880590c9a0e24045810100e6084c80c409382e604f40b684550f9603bc923408b929a210c04f8093126e16c400685e080b302e40918959135a22ec2e1886100e234449a0878d0b72083406e902d0916100403988ed1286040411180590632024c6c481450209016635c8293041a08d448240078092032c0788bea80070174421806f00520c3443081bf061e1de43bb87710d7201c43b780a90006196c06986610cda19ac08a8055023210ec045894d017a04fc27b8295000e24dc0a6809e800f1ae42c98591000e0164245899d1206149c0ad81b713f1001e2c885930d72105c80183e7041a259c00389f7133a149a09fc94d0bbe0e4c09f9003041a184205ec94d1086218435c87b510fe24dc1ac85930241022e02a817300de2184038896513ea022c1f3816f082e0e12045c05502e60f840378071052a0a5c27b86110bbe0e4c06e84170116052c0a781a701f2012c0c984830a3e590c26d80bd0106058208cc055061a19ac336884300de1ae40488001023105be1f6874f029613f407c412180e213dc0258393041a400a08cc861006a3a6c21d840f145a28ac49b835912c6164c08c83e6822b0c34335866d0cc202a4421806f10c21ae403880350876019c01d8091000238045168a2b126e0d644b189f30b26045408cc295052e012a08ac3e70a4e104c4ca4067861a10ec069866102e619ac336865b10c21ae4917800f013e088c0338e6309b217bc07880cf0f321f244438111145a00b44ac8a14819f1364241822310861ae455981150e6608a412a807303623c7416f81ed0b26012a033c22302e648bc21d884300e22104365802b019617bc2f480e5017217c4122814b03464c3c16f84f7094e02d446385df127a358ca1f896512c618444ac8975258e06aa015c17310821b2c91795e929a62a2c0d380cf0342064c004906d00d9003e19c81ce80071dbc03787710eee1de418781bf0052017405483e110861ae40338003001e0154090802b26224c2c399824b1e2e04645fa8431022a045a015c035061a10ec19c83e110862184038876f00e605241238049078600ac0b98841245e1b2c08b80cb02da094c1d4816f0c7e21d42068373200a09144ba814b20f505be4308e41139e27344e589ad12c6316c079870310521d142dd83ed019a0b5a015c6411c8227344e5802b032d05b60c68185002505561288a9b04a60e8c4d880ca82930ce41e3834502da030c08989b1071d04861868065011a163421d8861126e28b4090400f8006210c18688610ef21ddc35c80710292003c3d987b502aa0194a71808d0b1a24dc0e2896518f224ec24a8d1f0726175427b81a507d9055621d814d10c225244b0840f07cd048601a80f2801f0524001830d10c21de43bb86b900e21dbc0b7843b02ea055441485930b220484447820d145a28ac4a6896313e6400c1f6805909162674481800f0a4d0556186886102aa18fc0e081c3929205320e0c9612341055643086b9025e01246bb89a912c205520bac6b90b1e) (ReplayFast.packedGroup 6 0x1304046806501a6434485e4011861a061c3cc80690f4600ec364817d00aa01740558063008600420bec86310ca065c1b34011830e01a418687a300761b243d4879900ba02ac692822302fa10cc21d8367068200440a7401d80ba190403194e300ca16348a384b70039053e780804f084e053a0bec0ab061a3494111805d1112209c414808d012a051e3209147028d025602e806900e2061c0cd8367029a25342cf404380aa01a43d587a900e2198443f866d10fa220c0cd8095094e0d9c460840f200240bc0be804308f211ec49488790fe61fd43f8869f0d3612e4565898b09f504360c3830d00ba02ac00483e90012198408680690f4600ec3cc8d3f04460d3c19c81a3011a06b444482c508660d9c98880591e0e05d41e382210f0e485a0d1c6c9153609446eb87130bc64c2c023419dabc612520cdc669033306840c992cb17ad065e780804f034219a2004d2010342064c0048bd683171c6c67b8d44830f0c3403789a700ba01a4055915c8303027c0588ee882eb108c4384171842a1ff20b7ccc518ca139480586e682d733342d684e482cb2a5c1c4415990c619d42a9861882af11fc6fa847a81ff163403880b1044636248e9822b12e203fc0b2410989ee129c1c988af097245e2054d22326220164684942e810f0d9c02a840f064e021c2fe807281131b2419d842301123a8437e8a9b055a380a044c423053d01fe3ea87d3002605a4084817f0ea64b3203ac58f21c9013e5e180a8806f05e404440318b06000c0628031139a28146c286b0806301bc0018071198a258c4bf89f30dc22a5c75c8037041a00c201bc0750f4200da018c06f1d7221ac038803102ae4fd4525804e806301bc001886b00e200c41d981590f3e01fc30f41679d9e1f1c0ae873319d6342c18d880882cb1aec0da415d9936247c767415b80aa0ebc06c83bd00fa0db20a7c163080904ee0808048825b2474366891d02ca1b2c22a8457022e4c3c2f7412b89e213b479541278d9e144c3b2411f82fe013408cc11902d21f0a018c8670e82000c038874900621d2a08ec71b0e660b6c039411b800601bc02e80b90c1204da03dc6b500f61d9a08cc16301ea38d40b540f583061b3c3b240e38d9a3ac205fc83d0d9e05ac20440958f560252054c0a90ec902ee3b28273015305fc03640a18d6e1e8c7d9409d8342058c6d7819d02f2038c0c1804c812f058c0d3409382fe06a2045c163009902260b581a6810300d47204029836606ea012c5ff00b9007e0398877044602c4119801e80430194069951c803f088c01a81b111c9005e0de85b6802b06840504005905620dc418866123162212001c005105620dc001836700ba01bc014830d10c206fc18787790eee1ae4038876f006a007c00a832506520cac1118017145a28ac51989ad137238a44f988bd01020d541ab835101ba036c010813b08f211ec245840107120094024875b11da24d48968103185e1c6c78d874f00ca141c281848d012602d401d82050df5020642180810c9a00942ff85bc8103210c0444017869a21840388e011dd204b465a8889015201ac01d87b5016a19841c488ff0bbe045406e841b02ba061c4ba40158ede01bc3bb8779061e00a402e8003000a007c01a882b106e0c8c1b38843061a218402a896f0c7e005c00a8559287203340408247243a13542dd94a9017e26a462d8cf31112019432d80ca81031564066876f12de18fc41b8861078e088c0408a2d1c0233cc69f803b00320192040c843011501ae4308ee90f6a027200ac3af0c7e0d9c02a8423006a0c8c421806f061a218435c807106ea0204011818f002a025c1e283c704420124123805900d607541cd81af033606640b588410d96127c01d85ef1c0225f40328a2d083a06044cf4097802a063c0a5863f061a088c04b806d032619849088d3e812f00d418692bd043e11ac16f8096802b063c00a821d0143064c036409784460cc41978073031e080c4158071044201ac0d780a102d5005e0018367061e1dbc4b7842300de1ddc3bc802900ba001400f803506460c341bc837b06d20204011818b012e02ec0368193002e00540724023a2ce0a2401140bb84460cc4197832306f60de4101803510560c3443086b900e2087c165821d00e6329407282df0143120c2ad901b013b04b465a84f6812f0c8c1b4842306f218fc4158861012e064c03682cb043a459c0bc819b01362ff44d48c5b1c0222240e7803a813717c47ff94e2812f0c8c1bd80cd0c7e20ac41b88430cc22224516808b935a022625b85be810302240118096803f0c8c1b3830d00de10cc058801f010201544b78423078e488c655818f06f20dec684802303e2046c04480bb002e064a040c035105620dc0388329065617fc2228443010202d425384a509ee0e2448185df092a037420d8c65135a23444e6815d0cc24702040c8610f6619ac4428a2d145626b44f9849508020e2449a84f90532140c610401f888a110c2198035105620dc1918367108621840388049048e016402a80db06520cac00f85df0c9a13dc01287b30cd632e42de401f888a110c8a3801f0cc219ac0b8815c803f036c1df81d5088a110c8a38d7714c619ac4d9801f0836236202cc423244632ac0c5837b06fe0f146844005861e000c1b3805d00de00a418688610ef21ddc35c80710ede016401d80910002)) (q (ReplayFast.packedGroup 6 0x3941be4043861a19b4335865b0162162c02e858d00ca48bc4148861000a032c078802b1a4e398c07c80cf09fa457a007c0c500de0014001805d061a003c051808d002a015402188f312ea0134080813d00e635841b3404d80aa05cc02480071dea06140b68367095603bc0a2404380ba018c6628c6500ae012406d9046802b05cc02e8015009a0ce49178841030a0634365803913be045c0248c7b00e612dc03081370e5a17ac4f084c1189e4282007c00f018a01bc002800300ba0c340558063008605cc029805500ce01dc5158f3901920d9c21980f680ef218402e806300f9014e002800300de0314007804302e60c34430805d0156018c0178011245e28b445d8937064600cc420804d00ae1b2c0aa811718f6014a021c30d10c2017400280ab00c6019403b805500ce25c403f89b71456057c78d90bd110a3ce406482f109821e643d98367086612940418a910682010c47680730246040c052813480ff218403ec4b702dd01de032830d10c201740558063005e28b445d89b9126e3c6c07880772616014a03bc05d000a088c0198f8700920144029400f80de000c02e830d0156196c0698173001e028c4408015025a01541b39001029a01244a78bf700ad003e06981730cb60314037805d061a00140558063001e0154033812d06ce10ec49681c280cf015418688610162088c06c832509ca244c4ba8a2b135225248cf8f710229003e06981730cb60c340378861018a017403880050fd602ac031800f002a004451580b100660d9c0358913126e26a44b28f7100ce231c14883e680af0404029c13700e500be4308d2504463ce40648367086600ba007c0d3061a01bc4308063001e004404f803309c9014619d842307a24f6c976837901d2064c8d2404d82e60ce400a884101de05b2021cf1b217a03c426083a7152201da017c341084602a200ccd9502c90056917833903922102008c173245e00642118cc302c644da004d2db269e0052002c02f00760244008805d00d201c40c38741061a02ac03180450012010c43186410b1e22140508a2d145628bc00280b3117626b4714805712fe3a9c6ce8a170b7e1864814805103ca05640bb848d14f1010e004802f00760244008805d00d20c34055804306ce10ec7f280c7145a28bc51888bb1dde3a9c4e988c48087066c0c34009808600bc022803b0122004402e8069030e0c3405580630cb61984335866d001205cc02a804d06ce013c02981a1012d014e9658bd7030d013e0c98092809b1adc432843b1fca0c9c2078a2d145628bc49b88bb129a38a44b18ea70b22164c0878d9d07ce40a41748120808700bc01d86b7008a0244008805d00d201c40c3830d0156018ca71806501a616340a08be10012133c268805523da3ec40298367117625644dc8e29021e1f7c78d8d9d044603c41148341008628bc5188a331d4e274c45e804f2c460132027c44508860422026c05313723c6c2c689ad1ee222ec0878e290d6e01340e6812501fa11fc3fb8796809b1e7411b847f10061a9c688404394d61ec4084402f830e1b2402e8069061a010c03f8055145a23d4777802f10c621940be83670faa41fc0b4807d009e013203ec1790cd2065450e404d861a01c4034801100fe28b44dc8a2f1d4e00bc41781870d9205f483f819f29c6019402e8a3113a6021c05591c1135a3dc43948f4d04c100be03f8a2d135a01741f2808700fe28b44a6804300ba061c3a0802f03360132027c16d0112001a026c055061a02ac1b3843b029a02b2017c08700fe28cc45e8a3113a628b44dc8959129a28ac021805500ba01a40c3830d0156018c04694e300ca47042c68f1b239a3d1c078804f005e02c421d804d06cd00be83f819f01e216344b1805500e200bc026836727ea3e5483490810d76159a026d07f0fa605a4255834119aa0132017c05500e2088c06c832512e2467c017404f830e1b24186804f086602c421d83670682053a027c18700ba010c375818b010e01fc51988bd145a01543648069061a02ac031807d062211e423f840d081e071c0ea836700923c0404e804e810f01fc5168eef11ea010c02a81870d920174034830d0cb6034c3308173000e022483f817d010d02260888c110bdd021e186866101a6025403f8a33117a28ac4b18a2d129a010c02a86eb00ba061c3a080ab00c6062c0cd892906ce021c193840f27ea05448cf836107ce0354b3f407f808601540c386c9002201a418680ab00fe1c0c6af843301620d9c1a08089110a218c0be87d50fa6004c0b49503009b1014205817925961d840c9804c811301744138829011a051c0cd407f8086061c3648011061a02ac32d8661012a0224432817d06ce066403f4095861a19840c3843b03360d9a044c66101a6017403188870146066c043c05506ce40040248101010d010e008805d030e00241f4830d030e00243308069015610546af806501120d9a008c05d00d2061c18680ab00c61e643d187a90f5600ec364810d0316010c0088a2d135a025421980b108760d9c1a083e5029d02564d6830d030e00ec364817d00aa017403480ab00c601f41f28055030e1d0418680ab012a066c056c09f015901f64ac892500760234032858d02863d1c26080ff20ca08a41ae807c8317015401d86c900d203641de83bf031612dc039807d0092160c2ff90650202) (ReplayFast.packedGroup 6 0x19042c788630cc20f944d489af18ca316c5fb89cd01ae0bc425686ad1fe2155405a86b70e3e085461b400980ba17fc0038009001a0244008808c801b001c02e858f061a218c3208661069a00043a08063001a0d9c1628915145a28ac5188027135a25fc4e985bb0b6e3dc48848619010212c4053854b0a16037c473899c801b001c02e858f0c820c343308009067202ac0318423027226a44e585bb0102033411680488013001c186805d04460fa469f400780021d0400287eb0156018c038830d00ba001c00983670876002402a8015001a0ef4039904d012200ec07986b7145a28c445d89d3096e17fc733871f23821b940b886de801b004c1b3840f064e0c3421d88650e820034048803b01e61adc5168a2b146605ac4d6894d126e258c45e819d233e0d842c9829a802b0c340028001000e004c1b3843b01560174004805520020124193886500c6196c069866b0cda05cc089809b0bde12dc00a83bd00e64134048803b1b021adc38f81a901f218fc0a58fcd1ed24fd42c885930f72259402588bb0d3100560098367081e0c9c186843b10ca0034048803b1b021c7c0d480f90c7e052c7e68f6927ea16442c987b912ca012c106912c801b004c1b38327209a00742758072800f0174186800500021e043a080ab00c6027c05882230012015406c8325000e00341b38865081e03cc0768a2d145628cc146894d12c622f403d8ad32062467c6b181292cfd003600280010f02005c00080050f0204649658daf02f200540068cb7055602fc9d2400da596101c152800d10e9001e111800900aa0c9406c80b1013e01741868071000200143f580ab00c6196c069866b0cda00840b9800700761adc00a836710ca03ac207801f12ca25dc51683e708f23a6c17582b709c20d4a00ac78102324b2c00a80f9054a060c37a4007813e001400087810156018c3df86c9000e1d9c3b2836724d601e43998dfb01c6204c18e82ae8043196c0698173009d007e4ac89370dfe22e200ec7810f7e1b24826876500f205fc1a781952b75004e3c081190026005e0c9817f023e36640bc40138ec60d049658daf080a10240bc8457054a004c03681890342022a00ac04f034e00360d0806c800f000400287810f7e1b243b2817f01ea04642e0839501760d1c9658405196e068401b400180ba17fc02e80010c82163c186866100de031400180ab00c6001c007800d011a004402a9147017a0122008c30d0cc202ac008804900720404061814904a23a72008c05d0c82163c03180b9002d003e320858f08ea00ea006c0630156017400383830c82163c1868661001a01548a38049025e0fa43308861110a1ecc00e400d80ba0c3433080ab07d200ba003c6410b1e0c34330886100e2027c0588223019203845168a2b146226b43e2897f13a616ec48091090ce60642000c025061a001c000803b012201bc001805d0156018c007858b106e16442c68593004200441c1800900aa0034024802b0cb605ec5168a311176274c8e08014801b07541df80db003e00340bd90d9145a22ec47a8042801b19ac336800c803f0efc0ea84431c0225f4516841b1176005638f8796801b036c1df84a5009623b4006810719c1004602e85930b1a20dc186886100e200143f580ab00c602c41118181003e27ac5168a2b146622ec4ac89f3117a41840088123002a015406c8d8923a604cc11c861111d224fc08281cd02ad00561a6805106ce0a4414b87950e3e30ca008c223106e01c4024802d03aa239409981570472184449f400f861a001c000803b01220314037800300ba02ac031800f0b8605cc0048055002a0e0c00880490056196c0c2817b1d1628b419188bb0216384c039402b822617bc260922080232184015801102f601f4515402b81b6244c4d49046802319b4335865b077e075443083290056110c7008e7d12fa28b427e841b135a00440d4402b86520cac27a804b11d612c4083816f11e62faa00ac30d10c2088c80a81808013002400240118c7e06840c985b70b7601b415a80d0801f2184038806501a6008407381dd0a9e02bc5168a2b135a26e44f98f71217a41843a484cf03d209c2003c05d0bfe0314037800300ba02ac031800f0b1620a42c680650022001c00a8367027e04b200ac055061a10ec03c90010275001e02a805d106e20a418680710156018c05880d9000e03245168a31146622ec4d6894d13a622f40ce919f096e399c3738389041a1782003c223016201742c680650b2620dc414858b061a02ac031865b0cd619b40038123096e005410686e713b2316c5e385cb030100562c9858d0b2220a40388611009623a40358105145a2564147400780ba001c06588f101e22f1c6c4401180ba003c2c680651052162c062806f000a000c18680ab00c6004400a922f06ce00ac0178a2d146222ec47a89d300a612dc09b8f2b0dce01cc38d820307a2013436584d90b4637ec3e4816d022217ba029c049005a075404086b10b62010e09581308057088c058858b00ba1634032922f106e20a4186886100e2001405580630cb6010c4ab8a2b030201ac3cc8611052e4b1c03987330b46398c01580cb07a2039425b804d27b6080c20686e718560f9a021c65b0b1601742c68065245e00140318cc513e6010c25b81371e561b9c039871b04060f4402684d90b463cbc2f7404d9cc6))) (q (q (ReplayFast.packedGroup 4 0x19042c78223000a00ec0048367006621ac07d4009800a0004004803f00d200ec111805b00ba00d4038800b00e61adc320858f07ca11d400d8152801700040048005007e01a402d805d001602dc0244009800a00ec000805b00ba19042c7800308e90016000805d006a001c002803f00121f4400a80470d920acc38887131082136c01e9168802b097c008c03f00d2016c32084b701820f942c184bd135e31944d6898f139a45fc27d86b309824d1c271877b09fa2432002c05d0002016c00180c5002200140b3822500e50046037800100b60174034800d85de0f92003c05d00ca000402d864101a60104006800100b60174320803500ca018c00380110027046c039401180b60d6c445806880170f44000805b08460cec0058099270e4f6c1bc876f07ee0da40d7821b024e0392005c03b07a2000402d805d0c82163c03184230676002c9ed8379008a033410185bb18de30ca006c00100b60174320858f0446019401a80d3134a012450c88b30076160c034834302b9002e1a18000800f001c27780008013108c19d809907ee0a9a003c3390002108c22c800b00b1001696d8423067605d46619439031e008a000c0ab000a0004003800900ba17fc02e8055061a19842c78641228e01240068827012202f4046400d861a015403887410fd6) (ReplayFast.packedGroup 3 0xd9c0b3840f21f601ca006c223064a1a34042856d071a0474251400780b60174005895712ea262c4e68a05000e023c0348641006a3ca4032400780d2016c02e86410b1e00d41118325001a1ca4003400d81ba106c0b04007844601a402d805d0c821a9433986eb0b1e21dc0318007104e00343a080170b021dec814880505ce1ef200bc071076a005625b91750b0612f41fe400d801a01ba003c3250dd601c402d8877002a1d04003902904c10056192858f00e2000c03780c5233a219c253891313b20062005c05b001331941f240079e061ef2002c025000e000402e8005067200a40dc800f00b50016000805b00ba)) (q (ReplayFast.packedGroup 2 0x12e45e28074800f000402d805d0b1e00d4002805500c61bac003815b01b20ef40398367011e0d6c06980690182004401840078002016c02e8641000a01540318007007e002c4ab800d011e0d6c0098064801b000402d803f00de219c64d8433018a1f1c0ff80031d9e01742c7800500aa088c192800d00be) (q (ReplayFast.packedGroup 1 0xfc001800e800b001c01d86b70002016c02e86410b1e00d4002805500c601a4022800b0012262c4e68583002a1aca004c00100b6002402e400b8ef6) (ReplayFast.packedGroup 0 0xc3c02e85ff00ba000402d8007000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h48 h50 h60 h62 h100 h106 h114 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3825,Z840,Z840⟩,Z1471,(R u48 Z2236 48)⟩,⟨⟨(R u71 Z303 71),Z3230,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3943,Z998,Z998⟩,(R u32 Z1613 32),Z2421⟩,⟨⟨Z493,Z3445,Z493,Z493⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2624⟩,⟨⟨(R u6 Z650 6),Z3625,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4136,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u48 Z2025 48),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2917 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u114 114),Z3866,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1513,Z2303⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u48 (R u32 Z3284 32) 48),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3967,Z1035,Z1035⟩,(R u65 Z1684 65),(R u48 Z2443 48)⟩,⟨⟨Z526,Z3508,Z526,Z526⟩,⟨(R Z1213 u96 96),Z4047,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1905,(R u50 Z2651 50)⟩,⟨⟨(R u7 Z688 7),Z3674,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1362,(R (R Z4165 u60 60) u62 62),Z1362,Z1362⟩,(R u121 Z2102 121),Z2810⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z924,Z3903,Z924,Z924⟩,(R u32 Z1541 32),(R u48 Z2330 48)⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3983,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨Z575,Z3548,Z575,Z575⟩,⟨(R u121 Z1255 121),Z4071,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1389,Z2143,Z2834⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3116 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3927,Z952,Z952⟩,Z1579,(R u48 Z2385 48)⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4007,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1797 u100 100),(R u50 Z2563 50)⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨Z1291,(R Z4114 u106 106),Z1291,Z1291⟩,(R u71 Z1991 71),Z2742⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1428,Z2209,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3829,Z850,Z850⟩,(R Z1479 u125 125),(R (R (R Z2270 u100 100) u106 106) u112 112)⟩,⟨⟨(R u71 Z311 71),Z3234,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3947,Z1002,Z1002⟩,(R u1 Z1649 1),Z2427⟩,⟨⟨Z501,Z3458,Z501,Z501⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,(R Z1874 u5 5),Z2632⟩,⟨⟨(R u70 Z661 70),Z3652,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1339,Z4153,Z1339,Z1339⟩,(R (R Z2063 u100 100) u112 112),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2921 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3881,Z898,Z898⟩,Z1525,Z2309⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z3971,Z1043,Z1043⟩,(R u36 Z1695 36),(R u48 Z2456 48)⟩,⟨⟨Z540,Z3514,Z540,Z540⟩,⟨(R u57 Z1225 57),Z4053,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R u50 (R u36 Z2659 36) 50)⟩,⟨⟨(R u7 Z703 7),Z3707,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1372 u123 123),(R u121 Z2109 121),Z2814⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u57 Z3010 57),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z931,Z3907,Z931,Z931⟩,Z1546,Z2336⟩,⟨⟨(R u65 Z412 65),Z3373,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z3987,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1752 36),(R u121 Z2525 121)⟩,⟨⟨Z579,Z3563,Z579,Z579⟩,⟨(R u121 Z1261 121),(R Z4075 u62 62),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,Z2721⟩,⟨⟨(R u32 Z745 32),Z3756,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1405,Z2191,Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3123 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z970,Z3931,Z970,Z970⟩,(R Z1584 u96 96),(R u48 Z2389 48)⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨(R u7 Z1122 7),(R Z4011 u62 62),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u36 Z1808 36),(R u50 Z2567 50)⟩,⟨⟨Z622,Z3595,Z622,Z622⟩,⟨Z1295,(R (R Z4120 u60 60) u106 106),Z1295,Z1295⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z809 1),Z3787,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1451,(R Z2219 u123 123),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2907 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z858 50),Z3833,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u32 Z1483 32),Z2277⟩,⟨⟨Z315,Z3257,Z315,Z315⟩,⟨Z1013,Z3951,Z1013,Z1013⟩,(R u1 Z1656 1),(R Z2432 u112 112)⟩,⟨⟨Z507,Z3483,Z507,Z507⟩,⟨(R u32 Z1172 32),(R Z4037 u106 106),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1883,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3658,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1346,Z4157,Z1346,Z1346⟩,(R u57 Z2072 57),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3885,Z905,Z905⟩,(R Z1533 u96 96),Z2317⟩,⟨⟨(R u1 Z383 1),Z3327,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),(R Z3975 u62 62),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u50 Z1701 50),(R u48 Z2460 48)⟩,⟨⟨Z553,Z3521,Z553,Z553⟩,⟨(R u57 Z1232 57),Z4059,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),Z2678⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1376 32),Z2124,Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z3014 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,Z3911,Z939,Z939⟩,Z1552,Z2365⟩,⟨⟨Z425,Z3380,Z425,Z425⟩,⟨(R u70 Z1095 70),Z3995,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨Z1272,Z4081,Z1272,Z1272⟩,(R u7 Z1968 7),Z2727⟩,⟨⟨(R u48 Z752 48),Z3761,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1415,Z2195,Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,(R Z3935 u62 62),Z977,Z977⟩,(R u32 Z1595 32),Z2394⟩,⟨⟨Z474,Z3432,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4015,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u36 Z1818 36),Z2615⟩,⟨⟨(R Z630 u69 69),Z3613,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1306,Z4126,Z1306,Z1306⟩,(R u71 Z2004 71),(R u50 Z2754 50)⟩,⟨⟨(R u65 Z824 65),Z3801,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1456,Z2223,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2911 u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3840,Z872,Z872⟩,(R u32 Z1492 32),Z2297⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3959,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1676 65),(R u48 Z2438 48)⟩,⟨⟨Z519,Z3491,Z519,Z519⟩,⟨Z1186,Z4043,Z1186,Z1186⟩,Z1892,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3665,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1353,Z4161,Z1353,Z1353⟩,(R u57 Z2080 57),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2929 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3898,Z913,Z913⟩,(R u32 Z1537 32),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3335,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1710 50),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z563,Z3534,Z563,Z563⟩,⟨(R u121 Z1246 121),Z4063,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1940 70),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1381 32),Z2139,Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z948,Z3919,Z948,Z948⟩,Z1573,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨Z434,Z3386,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4003,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,(R u50 Z2554 50)⟩,⟨⟨(R Z601 u5 5),Z3575,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,(R Z4087 u60 60),Z1280,Z1280⟩,(R u7 Z1977 7),Z2733⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3775,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1422 u96 96),Z2201,Z2847⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3216,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z982,Z3939,Z982,Z982⟩,(R u32 Z1609 32),Z2399⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨(R u71 Z1144 71),(R Z4021 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1824 36),Z2619⟩,⟨⟨(R u6 Z641 6),Z3617,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1317 u122 122),(R Z4130 u62 62),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u36 Z2017 36),(R u50 Z2760 50)⟩,⟨⟨(R u65 Z832 65),Z3809,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1462,(R u48 (R u36 Z2228 36) 48),Z2878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3826,Z845,Z845⟩,(R Z1476 u125 125),(R u36 Z2238 36)⟩,⟨⟨(R u71 Z308 71),Z3231,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3944,Z999,Z999⟩,Z1640,Z2422⟩,⟨⟨Z495,Z3446,Z495,Z495⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1864,Z2626⟩,⟨⟨(R u6 Z651 6),Z3629,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,(R Z4137 u60 60),Z1322,Z1322⟩,(R u48 (R u36 Z2028 36) 48),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2918 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u114 114),Z3868,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1514,Z2304⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨Z1037,Z3968,Z1037,Z1037⟩,(R u65 Z1685 65),(R u48 Z2444 48)⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨Z1216,Z4048,Z1216,Z1216⟩,(R u6 Z1909 6),(R u36 Z2653 36)⟩,⟨⟨(R u7 Z695 7),Z3683,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,(R Z4166 u60 60),Z1365,Z1365⟩,(R u121 Z2104 121),Z2811⟩⟩,⟨⟨⟨Z162,(R u57 (R u50 Z2954 50) 57),Z162,Z162⟩,⟨Z926,Z3904,Z926,Z926⟩,(R u32 Z1543 32),(R u48 Z2331 48)⟩,⟨⟨(R u65 Z408 65),Z3352,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z3984,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1748 36),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨(R u121 Z1257 121),Z4072,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1392 32),Z2170,Z2835⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3117 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z3928,Z954,Z954⟩,(R Z1581 u96 96),(R u48 Z2386 48)⟩,⟨⟨Z448,Z3415,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1800 36),(R u50 Z2564 50)⟩,⟨⟨Z616,Z3591,Z616,Z616⟩,⟨Z1292,(R Z4117 u106 106),Z1292,Z1292⟩,(R u71 Z1993 71),Z2745⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1430,Z2211,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2889,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z852 50),Z3830,(R u50 Z852 50),(R u50 Z852 50)⟩,(R Z1480 u125 125),(R (R (R Z2271 u100 100) u106 106) u112 112)⟩,⟨⟨(R u71 Z312 71),Z3235,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3948,Z1003,Z1003⟩,(R u1 Z1650 1),(R Z2429 u112 112)⟩,⟨⟨Z503,Z3462,Z503,Z503⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,(R Z1875 u5 5),Z2633⟩,⟨⟨(R u70 Z664 70),Z3653,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1343,Z4154,Z1343,Z1343⟩,Z2064,Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2922 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3882,Z900,Z900⟩,Z1526,Z2311⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z3972,Z1045,Z1045⟩,(R u50 (R u36 Z1696 36) 50),(R u48 Z2457 48)⟩,⟨⟨Z550,Z3515,Z550,Z550⟩,⟨(R u57 Z1226 57),Z4054,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z704 7),Z3708,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1373 u123 123),(R Z2112 u106 106),Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3011 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3908,Z933,Z933⟩,Z1547,(R u48 Z2340 48)⟩,⟨⟨Z417,Z3375,Z417,Z417⟩,⟨(R u70 Z1089 70),Z3988,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1754 36),(R u121 Z2528 121)⟩,⟨⟨Z580,Z3564,Z580,Z580⟩,⟨Z1263,Z4076,Z1263,Z1263⟩,(R u7 Z1962 7),Z2722⟩,⟨⟨(R u48 Z746 48),Z3758,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1409,Z2192,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3124 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3932,Z973,Z973⟩,(R Z1585 u96 96),(R u48 Z2390 48)⟩,⟨⟨(R Z469 u106 106),Z3425,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1126 7),(R Z4012 u62 62),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u36 Z1809 36),Z2594⟩,⟨⟨Z625,Z3596,Z625,Z625⟩,⟨Z1296,(R (R Z4121 u62 62) u106 106),Z1296,Z1296⟩,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1452,(R Z2220 u123 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z860 50),Z3835,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1484 32),Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z3952,Z1017,Z1017⟩,(R u1 Z1659 1),(R Z2433 u112 112)⟩,⟨⟨Z510,Z3486,Z510,Z510⟩,⟨(R u32 Z1174 32),Z4038,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1884,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3660,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1347,Z4158,Z1347,Z1347⟩,(R u57 Z2074 57),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3886,Z907,Z907⟩,Z1534,Z2320⟩,⟨⟨(R u1 Z385 1),Z3328,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),(R Z3976 u62 62),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u36 Z1704 36),(R u48 Z2461 48)⟩,⟨⟨Z557,Z3522,Z557,Z557⟩,⟨(R u57 Z1234 57),(R Z4060 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1926,Z2680⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1377,Z2126,Z2820⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3015 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3912,Z942,Z942⟩,Z1553,(R (R Z2376 u106 106) u112 112)⟩,⟨⟨Z428,Z3382,Z428,Z428⟩,⟨(R u70 Z1097 70),Z3996,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1772,(R Z2537 u114 114)⟩,⟨⟨Z593,Z3570,Z593,Z593⟩,⟨Z1274,Z4084,Z1274,Z1274⟩,(R u7 Z1971 7),Z2729⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3762,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1416,Z2197,Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,(R Z3936 u62 62),Z978,Z978⟩,(R u32 Z1604 32),Z2395⟩,⟨⟨Z477,Z3433,Z477,Z477⟩,⟨Z1132,Z4016,Z1132,Z1132⟩,(R u36 Z1820 36),Z2616⟩,⟨⟨Z633,Z3614,Z633,Z633⟩,⟨Z1307,Z4127,Z1307,Z1307⟩,Z2005,Z2756⟩,⟨⟨(R u65 Z826 65),Z3803,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1457,(R u48 Z2224 48),Z2866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2914 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3841,Z873,Z873⟩,(R u32 Z1493 32),Z2299⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u48 Z3272 48),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3960,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),(R u48 Z2439 48)⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,Z1895,Z2647⟩,⟨⟨(R u70 Z679 70),Z3666,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1354,(R Z4162 u60 60),Z1354,Z1354⟩,(R u57 Z2081 57),Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3900,Z916,Z916⟩,(R u32 Z1538 32),(R Z2327 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3337,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3980,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R (R Z1743 u100 100) u106 106) u114 114),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z568,Z3536,Z568,Z568⟩,⟨(R u121 Z1249 121),(R Z4066 u106 106),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1941 70),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1383,Z2140,Z2829⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z3920,Z949,Z949⟩,Z1575,Z2382⟩,⟨⟨Z437,Z3388,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4004,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,(R u50 Z2557 50)⟩,⟨⟨(R Z602 u5 5),Z3577,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,(R Z4088 u62 62),Z1283,Z1283⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,(R Z1423 u96 96),Z2203,Z2849⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3219,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z3940,Z987,Z987⟩,(R u32 Z1610 32),Z2401⟩,⟨⟨Z484,Z3439,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4022,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1825 36),Z2620⟩,⟨⟨(R u6 Z644 6),Z3618,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1318 u122 122),Z4131,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u48 Z2019 48),(R u50 Z2765 50)⟩,⟨⟨(R u65 Z834 65),Z3817,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1465,(R u48 Z2230 48),Z2880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3827,Z847,Z847⟩,(R Z1477 u125 125),(R u48 (R u36 Z2241 36) 48)⟩,⟨⟨(R u71 Z309 71),Z3232,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3945,Z1000,Z1000⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨Z496,Z3452,Z496,Z496⟩,⟨(R u71 Z1155 71),(R Z4029 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2627⟩,⟨⟨(R u6 Z653 6),Z3645,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1330,(R Z4138 u62 62),Z1330,Z1330⟩,(R (R Z2059 u100 100) u112 112),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2919 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u114 114),Z3875,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1516,Z2306⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3969,Z1039,Z1039⟩,Z1687,(R u48 Z2449 48)⟩,⟨⟨Z528,Z3510,Z528,Z528⟩,⟨(R u57 Z1220 57),Z4049,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),Z2654⟩,⟨⟨(R u7 Z697 7),Z3686,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1370 u123 123),(R Z4167 u62 62),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2106 121),Z2812⟩⟩,⟨⟨⟨Z188,(R u57 (R u50 Z2955 50) 57),Z188,Z188⟩,⟨Z928,Z3905,Z928,Z928⟩,(R u32 Z1544 32),(R u48 Z2333 48)⟩,⟨⟨(R u65 Z409 65),Z3353,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z3985,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1749 36),(R u57 Z2505 57)⟩,⟨⟨Z577,Z3557,Z577,Z577⟩,⟨(R u121 Z1258 121),Z4073,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,Z1403,Z2188,Z2836⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3118 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z955,Z3929,Z955,Z955⟩,(R Z1582 u96 96),(R u48 Z2387 48)⟩,⟨⟨Z450,Z3417,Z450,Z450⟩,⟨(R u7 Z1118 7),(R Z4009 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1801 36),(R u50 Z2565 50)⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨Z1293,(R Z4118 u106 106),Z1293,Z1293⟩,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3784,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,Z2214,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2897,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z854 50),Z3831,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1481,(R (R (R Z2275 u100 100) u106 106) u112 112)⟩,⟨⟨(R u71 Z313 71),Z3236,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3949,Z1004,Z1004⟩,(R u1 Z1653 1),(R Z2430 u112 112)⟩,⟨⟨Z504,Z3467,Z504,Z504⟩,⟨(R u32 Z1168 32),Z4033,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1876 u5 5),Z2636⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1344,(R Z4155 u60 60),Z1344,Z1344⟩,(R u57 Z2067 57),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3883,Z902,Z902⟩,(R Z1528 u96 96),Z2313⟩,⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,(R Z3973 u60 60),Z1048,Z1048⟩,Z1698,(R u48 Z2458 48)⟩,⟨⟨Z551,Z3517,Z551,Z551⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),(R u50 (R u36 Z2663 36) 50)⟩,⟨⟨(R u7 Z706 7),Z3710,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1374 u123 123),Z2121,Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3012 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3909,Z935,Z935⟩,Z1549,(R u48 Z2342 48)⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,⟨(R u70 Z1091 70),(R Z3993 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1757,(R u121 Z2529 121)⟩,⟨⟨Z583,Z3566,Z583,Z583⟩,⟨Z1269,(R Z4079 u106 106),Z1269,Z1269⟩,(R u7 Z1965 7),Z2725⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3759,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1410,Z2193,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3204,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,(R Z3933 u60 60),Z975,Z975⟩,(R u32 Z1589 32),(R u48 Z2392 48)⟩,⟨⟨(R Z472 u106 106),Z3427,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1127 7),Z4013,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u36 Z1812 36),Z2610⟩,⟨⟨(R Z627 u69 69),Z3599,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1301,(R Z4122 u106 106),Z1301,Z1301⟩,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨Z814,Z3791,Z814,Z814⟩,Z1454,(R Z2221 u123 123),Z2861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2909 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z863 50),Z3837,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1486,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,(R Z3957 u106 106),Z1019,Z1019⟩,Z1661,(R u48 Z2436 48)⟩,⟨⟨Z512,Z3488,Z512,Z512⟩,⟨(R u32 Z1178 32),Z4039,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1886,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1348,(R Z4159 u60 60),Z1348,Z1348⟩,(R u57 Z2076 57),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z3896,Z909,Z909⟩,(R u32 Z1535 32),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3331,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,(R u50 (R u36 Z1705 36) 50),Z2488⟩,⟨⟨Z560,Z3524,Z560,Z560⟩,⟨(R u57 Z1235 57),(R Z4061 u62 62),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1378,Z2135,Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3098,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,(R Z3917 u106 106),Z945,Z945⟩,Z1571,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨Z431,Z3384,Z431,Z431⟩,⟨(R u70 Z1099 70),Z3997,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,(R u50 Z2548 50)⟩,⟨⟨Z596,Z3572,Z596,Z596⟩,⟨Z1275,Z4085,Z1275,Z1275⟩,(R u7 Z1974 7),Z2730⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3763,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1417,Z2198,Z2845⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z3937,Z979,Z979⟩,(R u32 Z1607 32),Z2396⟩,⟨⟨Z478,Z3434,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4017,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u36 Z1821 36),Z2617⟩,⟨⟨(R u6 Z635 6),Z3615,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,Z4128,Z1309,Z1309⟩,Z2011,Z2757⟩,⟨⟨(R u65 Z828 65),Z3805,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1459,(R u36 Z2225 36),Z2869⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2915 57),Z35,Z35⟩,⟨Z876,Z3854,Z876,Z876⟩,(R Z1506 u62 62),Z2300⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z3273 32),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,(R u65 Z1681 65),(R u48 Z2441 48)⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨Z1202,(R Z4045 u60 60),Z1202,Z1202⟩,(R Z1900 u69 69),(R u50 Z2648 50)⟩,⟨⟨Z682,Z3670,Z682,Z682⟩,⟨Z1356,(R Z4163 u62 62),Z1356,Z1356⟩,(R u57 Z2083 57),Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3901,Z919,Z919⟩,(R u32 Z1539 32),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3339,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3981,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1744 u106 106) u114 114),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,⟨(R u121 Z1251 121),Z4067,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1946 70),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1386 32),Z2141,Z2832⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3102 u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z3921,Z950,Z950⟩,Z1576,(R u48 Z2383 48)⟩,⟨⟨Z440,Z3390,Z440,Z440⟩,⟨Z1105,Z4005,Z1105,Z1105⟩,(R Z1794 u100 100),(R u50 Z2560 50)⟩,⟨⟨(R Z606 u5 5),Z3578,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1286,Z4089,Z1286,Z1286⟩,Z1979,Z2738⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1426 u96 96),Z2205,Z2850⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3225,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z3941,Z992,Z992⟩,(R u32 Z1611 32),Z2419⟩,⟨⟨Z487,Z3441,Z487,Z487⟩,⟨(R u71 Z1148 71),Z4023,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2621⟩,⟨⟨(R u6 Z647 6),Z3619,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1319 u122 122),Z4134,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u48 (R u36 Z2022 36) 48),(R u50 Z2766 50)⟩,⟨⟨(R u65 Z835 65),Z3823,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,(R u36 Z2232 36),Z2881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z849 50),Z3828,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1478 u125 125),Z2259⟩,⟨⟨(R u71 Z310 71),Z3233,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3946,Z1001,Z1001⟩,(R u1 Z1647 1),Z2425⟩,⟨⟨Z500,Z3454,Z500,Z500⟩,⟨(R u71 Z1156 71),(R Z4030 u62 62),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2630⟩,⟨⟨Z656,Z3651,Z656,Z656⟩,⟨Z1336,Z4139,Z1336,Z1336⟩,(R (R Z2062 u100 100) u112 112),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2920 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u114 114),Z3880,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1517,Z2307⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3970,Z1041,Z1041⟩,Z1693,(R u48 Z2450 48)⟩,⟨⟨Z529,Z3512,Z529,Z529⟩,⟨(R u57 Z1223 57),(R Z4052 u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),(R u36 Z2657 36)⟩,⟨⟨(R u7 Z701 7),Z3706,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1371 u123 123),(R u121 Z2107 121),Z2813⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z2956 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z929,Z3906,Z929,Z929⟩,Z1545,Z2334⟩,⟨⟨(R u65 Z411 65),Z3372,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z3986,Z1079,Z1079⟩,(R u36 Z1751 36),(R u57 Z2506 57)⟩,⟨⟨Z578,Z3559,Z578,Z578⟩,⟨(R u121 Z1260 121),(R Z4074 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1952,Z2712⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,Z1404,Z2189,Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3122 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3930,Z963,Z963⟩,(R Z1583 u96 96),(R u48 Z2388 48)⟩,⟨⟨Z453,Z3420,Z453,Z453⟩,⟨(R u7 Z1120 7),(R Z4010 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1803 36),(R u50 Z2566 50)⟩,⟨⟨Z619,Z3594,Z619,Z619⟩,⟨Z1294,(R Z4119 u106 106),Z1294,Z1294⟩,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3786,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1450,(R Z2217 u123 123),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2906 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3832,Z856,Z856⟩,(R u32 Z1482 32),Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3237,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z3950,Z1006,Z1006⟩,(R u1 Z1655 1),(R Z2431 u112 112)⟩,⟨⟨Z506,Z3481,Z506,Z506⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,Z1880,Z2639⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1345,(R Z4156 u62 62),Z1345,Z1345⟩,(R u57 Z2070 57),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3884,Z903,Z903⟩,(R Z1531 u96 96),Z2315⟩,⟨⟨(R u1 Z382 1),Z3325,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),(R Z3974 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u50 Z1699 50),(R u48 Z2459 48)⟩,⟨⟨Z552,Z3519,Z552,Z552⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1923 6),(R u36 Z2666 36)⟩,⟨⟨Z709,Z3712,Z709,Z709⟩,Z1375,Z2122,Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3013 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3910,Z937,Z937⟩,Z1550,Z2363⟩,⟨⟨Z424,Z3378,Z424,Z424⟩,⟨(R u70 Z1093 70),(R Z3994 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨Z586,Z3568,Z586,Z586⟩,⟨Z1271,Z4080,Z1271,Z1271⟩,(R u7 Z1967 7),Z2726⟩,⟨⟨(R u32 Z751 32),Z3760,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1411,Z2194,Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z976,(R Z3934 u60 60),Z976,Z976⟩,(R u32 Z1591 32),Z2393⟩,⟨⟨(R Z473 u106 106),Z3428,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1129 7),Z4014,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1817 36),Z2613⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1303,Z4123,Z1303,Z1303⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u65 Z821 65),Z3792,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1455,(R Z2222 u123 123),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2910 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3839,Z866,Z866⟩,Z1487,Z2291⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,(R Z3958 u106 106),Z1022,Z1022⟩,(R u65 Z1673 65),(R u48 Z2437 48)⟩,⟨⟨Z516,Z3489,Z516,Z516⟩,⟨(R u32 Z1181 32),Z4042,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1350,(R Z4160 u62 62),Z1350,Z1350⟩,(R u57 Z2078 57),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3897,Z911,Z911⟩,(R u32 Z1536 32),(R Z2325 u125 125)⟩,⟨⟨Z391,Z3333,Z391,Z391⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u50 (R u36 Z1707 36) 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z562,Z3531,Z562,Z562⟩,⟨Z1237,Z4062,Z1237,Z1237⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1380 32),Z2138,Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,(R Z3918 u106 106),Z947,Z947⟩,Z1572,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨(R u70 Z1100 70),Z3998,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R u50 Z2553 50)⟩,⟨⟨Z599,Z3574,Z599,Z599⟩,⟨Z1277,Z4086,Z1277,Z1277⟩,(R u7 Z1976 7),Z2732⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3764,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1421,Z2200,Z2846⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3211,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3938,Z981,Z981⟩,(R u32 Z1608 32),Z2398⟩,⟨⟨Z480,Z3436,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1823 36),Z2618⟩,⟨⟨(R u6 Z638 6),Z3616,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,(R Z4129 u60 60),Z1312,Z1312⟩,(R u48 (R u36 Z2016 36) 48),(R u50 Z2759 50)⟩,⟨⟨(R u65 Z830 65),Z3806,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1460,Z2227,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2916 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3861,Z882,Z882⟩,Z1512,Z2302⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u48 (R u32 Z3274 32) 48),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,(R u65 Z1682 65),(R u48 Z2442 48)⟩,⟨⟨Z525,Z3505,Z525,Z525⟩,⟨(R Z1210 u96 96),(R Z4046 u62 62),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1901 u69 69),(R u50 (R u36 Z2650 36) 50)⟩,⟨⟨Z686,Z3672,Z686,Z686⟩,⟨Z1360,Z4164,Z1360,Z1360⟩,Z2086,Z2809⟩⟩,⟨⟨⟨Z141,(R u121 Z2944 121),Z141,Z141⟩,⟨Z921,Z3902,Z921,Z921⟩,(R u32 Z1540 32),Z2329⟩,⟨⟨(R u65 Z403 65),Z3341,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z3982,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R (R Z1745 u100 100) u106 106) u114 114),(R u57 Z2499 57)⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,⟨(R u121 Z1252 121),Z4068,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1387 32),Z2142,Z2833⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3104 u122 122) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3922,Z951,Z951⟩,Z1578,(R u48 Z2384 48)⟩,⟨⟨Z442,Z3410,Z442,Z442⟩,⟨Z1110,Z4006,Z1110,Z1110⟩,(R Z1795 u100 100),(R u50 Z2562 50)⟩,⟨⟨Z609,Z3579,Z609,Z609⟩,⟨Z1290,(R Z4113 u106 106),Z1290,Z1290⟩,(R u71 Z1988 71),Z2739⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1427 u96 96),Z2207,Z2853⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3228,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z993,Z3942,Z993,Z993⟩,(R u32 Z1612 32),Z2420⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1853,Z2623⟩,⟨⟨(R u6 Z648 6),Z3620,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1320 u122 122),Z4135,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u36 Z2023 36),(R Z2777 u62 62)⟩,⟨⟨(R u65 Z837 65),Z3824,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,(R u48 (R u36 Z2234 36) 48),Z2882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
