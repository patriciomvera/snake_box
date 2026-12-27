import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2464318 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359011) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 131952670539816) (lf 29140078338083) (lf 29140078338083)) (lf 105015844126878) (lf 7315431461)) (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (lf 102816082649251) (lf 1044953874766020804) (lf 139104127639725)) (node (node (lf 47830836371475) (lf 3359091) (lf 47830836371475) (lf 47830836371475)) (lf 1080961229026295952) (lf 8781650092566125297862) (lf 9445818463007429755056)) (node (node (lf 237589) (lf 10201653272) (lf 237589) (lf 237589)) (lf 11584834533905444192282) (lf 6107586635) (lf 141304359002353))) (node (node (node (lf 873787397950718084) (lf 3260715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 128655343566906) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 16712016041)) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (lf 7315234853) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 1261021641035644936) (lf 3375485) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824083) (lf 6107586627) (lf 3080313)) (node (node (lf 6375596059) (lf 16107233392) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 6107602973) (lf 3350935))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 138552827412566) (lf 26940786647049) (lf 26940786647049)) (lf 5704884293) (lf 130307900334251)) (node (node (lf 29138736029715) (lf 3473761) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 663629) (lf 140203773485231)) (node (node (lf 1269787) (lf 1106053) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 1761367) (lf 2072701)) (node (node (lf 1318945) (lf 14228267092) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 6376054863) (lf 3293453))) (node (node (node (lf 1286277) (lf 3522881) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 139654889193596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 963883583311200390) (lf 8389501035)) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 5302214727) (lf 141303419363565)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 1108004270018969750) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 140202699612319) (lf 3326229)))) (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 3020234789) (lf 102266661453876) (lf 3020234789) (lf 3020234789)) (lf 139650795946142) (lf 195720318058532)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 1044953874766020744) (lf 1135039063399415980)) (node (node (lf 87421443301523) (lf 3506547) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 7583965261) (lf 2023603)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 122610245001371) (lf 141304291885296))) (node (node (node (lf 303109) (lf 3457325) (lf 303109) (lf 303109)) (node (lf 335911) (lf 139650460008506) (lf 335911) (lf 335911)) (lf 5570617411) (lf 61030211084331)) (node (node (lf 3422740499) (lf 3408215) (lf 3422740499) (lf 3422740499)) (lf 11611234469) (lf 129207314800843) (lf 7449960495)) (node (node (lf 101715094462613) (lf 3473789) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 5704933445) (lf 136905775456441)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107771) (lf 1024085) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 3522871) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333091880732491784) (lf 136354072559706) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 117111747289283) (lf 131407411765419)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 14027432139) (lf 1144046262788145326)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 52232641372183) (lf 17181941996)) (node (node (lf 270367) (lf 14630920282) (lf 270367) (lf 270367)) (lf 139100906021037) (lf 8523603999) (lf 3244303))) (node (node (node (lf 1679517) (lf 3424579) (lf 1679517) (lf 1679517)) (lf 58827026554915) (lf 14027382921) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 3195245) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 7449731143) (lf 141303419347177)) (node (node (lf 837756402579759250) (lf 16107044869) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716906541208) (lf 119311441764505) (lf 141304358887647)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 1040447) (lf 1004422578034032798) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 128654940913716) (lf 95119098552483) (lf 95119098552483)) (lf 4094042145) (lf 24025874470)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (lf 3288703019) (lf 58829174300739) (lf 1957999)) (node (node (lf 711652314142883974) (lf 3408249) (lf 711652314142883974) (lf 711652314142883974)) (lf 417827) (lf 1080978823360118928) (lf 16712130775)) (node (node (lf 846764701413228692) (lf 14228185172) (lf 846764701413228692) (lf 846764701413228692)) (lf 105015911276699) (lf 14698496154) (lf 3187075))) (node (node (node (lf 1351813) (lf 3309873) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 131955623329876) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 13355938164705535279146)) (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 1053962173398221003) (lf 8523735087)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 141303956054201)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 8389304397) (lf 3211529))) (node (node (node (lf 368645) (lf 3522875) (lf 368645) (lf 368645)) (node (lf 101716168335497) (lf 136355146301546) (lf 101716168335497) (lf 101716168335497)) (lf 5302181955) (lf 1071986469458493610)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 15906513101) (lf 62129856946225)) (node (node (lf 10404224882845128286226) (lf 12080021509) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228276247) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 270361) (lf 16107315312) (lf 270361) (lf 270361)) (lf 851282596235411612) (lf 69825364451359) (lf 3358995))) (node (node (node (lf 647199) (lf 3227973) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 14564335813) (lf 68727060930605)) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7583703081) (lf 14027448519) (lf 141303419314385)) (node (node (lf 2214830107) (lf 16912449541) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 16711885013) (lf 140204310257855)) (node (node (lf 12013854883) (lf 138548666662936) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 778321) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 774711505958748292) (lf 139650057355316) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441185969645944864) (lf 196819963920422)) (node (node (lf 1450129) (lf 3342675) (lf 1450129) (lf 1450129)) (lf 3288703013) (lf 12175328519692063703115) (lf 62129856929839)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 5704933395) (lf 3080313)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 1024091) (lf 3260675))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 119861129461846) (lf 1384489) (lf 1384489)) (lf 1017924579749298371) (lf 131407546245347)) (node (node (lf 12013723795) (lf 3277151) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 5167996997) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 3506559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447603) (lf 14497259668) (lf 1153058410315055288)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 6376087639) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 3375425) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 138554572243056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13893165251) (lf 7584194667)) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 5436465227) (lf 1657386792662171696)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 170428463464470) (lf 135804653068439) (lf 210015244632126)) (node (node (lf 1335331) (lf 16912621692) (lf 1335331) (lf 1335331)) (lf 1135011022027194524) (lf 122610245099727) (lf 3178773))) (node (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (lf 129204361732267) (lf 14564237449) (lf 139104396091627)) (node (node (lf 2080579607) (lf 3441009) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 16040714443) (lf 9445818464107210014896)) (node (node (lf 2214830101) (lf 1187847) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 1117012018962530456) (lf 1153061708849987774)) (node (node (lf 8338730055520019054755) (lf 116559507521576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341871) (lf 193520355377184) (lf 3244315))))) (node (node (node (node (node (lf 155655) (lf 3391779) (lf 155655) (lf 155655)) (node (lf 3020202019) (lf 136350717116456) (lf 3020202019) (lf 3020202019)) (lf 139650796044462) (lf 23891640388)) (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 972891882010476680) (lf 139104396091597)) (node (node (lf 5838659603) (lf 3391859) (lf 5838659603) (lf 5838659603)) (lf 1080961228892078224) (lf 1712209) (lf 679987)) (node (node (lf 499741) (lf 11274616839) (lf 499741) (lf 499741)) (lf 105016045559987) (lf 6107586587) (lf 141304358969585))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 131953878499386) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 136355549880488)) (node (node (lf 3422724115) (lf 3490133) (lf 3422724115) (lf 3422724115)) (lf 7315365933) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 1261025489527685128) (lf 3391869) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 837768498751226002) (lf 6107586579) (lf 141303956300009)) (node (node (lf 4228112407) (lf 16643981319) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 8389353549) (lf 3416479))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508196) (lf 139652339056726) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 11953868503918561476612) (lf 130307900137643)) (node (node (lf 46730922074131) (lf 3490145) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 630853) (lf 1144046262788374734)) (node (node (lf 17044376608787) (lf 1187845) (lf 17044376608787) (lf 17044376608787)) (lf 103915996881045) (lf 52232641470535) (lf 8389500989)) (node (node (lf 2214846493) (lf 14362001425) (lf 2214846493) (lf 2214846493)) (lf 103916399665325) (lf 8523604055) (lf 3326221))) (node (node (node (lf 1417349) (lf 3547567) (lf 1417349) (lf 1417349)) (lf 1400875) (lf 15637995717) (lf 7315742797)) (node (node (lf 99516339658901) (lf 3441003) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 6375989323) (lf 132507192107185)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 1108007568553853078) (lf 141304358953199)) (node (node (lf 3422871587) (lf 102264782405656) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 140202699579599) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 3557105701) (lf 116560312827956) (lf 3557105701) (lf 3557105701)) (lf 4228358193) (lf 195720318058532)) (node (node (lf 1187857) (lf 3490127) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 1044953874766004360) (lf 1080994218401956012)) (node (node (lf 118207768879251) (lf 3539315) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 12396716465226540220432) (lf 1859763)) (node (node (lf 10805813397) (lf 12482723847) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 14899962058) (lf 141304291852528))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 3154436131) (lf 117661971955796) (lf 3154436131) (lf 3154436131)) (lf 11880072519325024026691) (lf 59930564976683)) (node (node (lf 5570224147) (lf 3424599) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 101715094462601) (lf 3506557) (lf 101715094462601) (lf 101715094462601)) (lf 29140480991253) (lf 5704933397) (lf 136905775325369)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 696349) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 3359035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 138553095848026) (lf 128104447402149) (lf 128104447402149)) (lf 14295867589) (lf 129207851638955)) (node (node (lf 29139004497941) (lf 3424613) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 13758980293) (lf 1144045712696787118)) (node (node (lf 50029859659795) (lf 10201636888) (lf 50029859659795) (lf 50029859659795)) (lf 846776247694688404) (lf 1540282755446358086) (lf 140754468831420)) (node (node (lf 2214830105) (lf 15704342545) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 52232909938767) (lf 3260687))) (node (node (node (lf 1679533) (lf 3490115) (lf 1679533) (lf 1679533)) (lf 58827831894059) (lf 15638143175) (lf 8389533805)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7583703087) (lf 7449862223) (lf 132507057856721)) (node (node (lf 981871590655615122) (lf 16107217008) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458792) (lf 16711885015) (lf 141304358756543)) (node (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 1144036915530088606) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 131953475846196) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 196819963920422)) (node (node (lf 663569) (lf 3162451) (lf 663569) (lf 663569)) (lf 3020251173) (lf 58829979639883) (lf 7584211051)) (node (node (lf 963853893275631750) (lf 3424633) (lf 963853893275631750) (lf 963853893275631750)) (lf 417811) (lf 5839167571) (lf 17114783959)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 122060489179290) (lf 3195139))) (node (node (node (lf 1613957) (lf 3375413) (lf 1613957) (lf 1613957)) (node (lf 92370185240710) (lf 136353669906516) (lf 92370185240710) (lf 92370185240710)) (lf 13624729795) (lf 13355938164705535279146)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 1053962173398212802) (lf 110621361578709332567638062)) (node (node (lf 119309428007049) (lf 3408255) (lf 119309428007049) (lf 119309428007049)) (lf 1387137825643986964) (lf 119311307415701) (lf 136904835801273)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 8389304349) (lf 3227913))) (node (node (node (lf 368669) (lf 3178813) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 138554169589866) (lf 128105521160359) (lf 128105521160359)) (lf 5839052867) (lf 1062978719843958954)) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 15906480325) (lf 62129856716849)) (node (node (lf 10404368998033204142098) (lf 12080685108) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3422871575) (lf 135804653084887) (lf 2089087)) (node (node (lf 88521290514576) (lf 16643981329) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913260) (lf 69825364418639) (lf 3391763))) (node (node (node (lf 647215) (lf 3293509) (lf 647215) (lf 647215)) (lf 10994736881380318609451) (lf 15638077637) (lf 8389501005)) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 14966989007) (lf 141303419314353)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 34638710399027) (lf 14564368537) (lf 140203773386943)) (node (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (lf 8523341883) (lf 778273) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 116560715481146) (lf 810740302977712260) (lf 810740302977712260)) (lf 175926021586976) (lf 16712081641)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (lf 4094042157) (lf 120410416455883) (lf 8523751535)) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 6107619411) (lf 3080313)) (node (node (lf 6375612447) (lf 15704342535) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 745501) (lf 3293443))) (node (node (node (lf 319495) (lf 3506485) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 128657222615126) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 131407546245323)) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 630859) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 3539327) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740181) (lf 118761551593620) (lf 1121531562716496056)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 6376087631) (lf 3195149))) (node (node (node (lf 1286289) (lf 3408193) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 139654083887216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14430036163) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 3506535) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 5436465223) (lf 1657386792661942320)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 170427658059798) (lf 1108007568621101254) (lf 210015244501054)) (node (node (lf 2617548835) (lf 17046683665) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 140202699612375) (lf 3195157))) (node (node (node (lf 1695889) (lf 3227975) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 15637979273) (lf 132507057873101)) (node (node (lf 47830836387863) (lf 3457393) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 117659019165736) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 15772442819) (lf 3277083))))) (node (node (node (node (node (lf 548871) (lf 3522851) (lf 548871) (lf 548871)) (node (lf 3557072931) (lf 138549740404776) (lf 3557072931) (lf 3557072931)) (lf 139650796044446) (lf 23891640356)) (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 1044949476048404616) (lf 139104396091565)) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (lf 1466419) (lf 62127843434573) (lf 24830951474)) (node (node (lf 10805813403) (lf 11275395112) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 6107521051) (lf 141304224751857))) (node (node (node (lf 73733) (lf 3326251) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 136351925076026) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 1925227)) (node (node (lf 5570207763) (lf 3539285) (lf 5570207763) (lf 5570207763)) (lf 90673421238059478307651620) (lf 120410416439491) (lf 8523735147)) (node (node (lf 1261025489527668744) (lf 3416479) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482805) (lf 102157552558725185994768402) (lf 141303956299993)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 8389353501) (lf 3449251))) (node (node (node (lf 1630343) (lf 3473719) (lf 1630343) (lf 1630343)) (node (lf 1333088032240467976) (lf 128657491050586) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 13758931139) (lf 131407411962059)) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (lf 3154468903) (lf 7315497029) (lf 1144046262788374702)) (node (node (lf 32437673631771) (lf 1089553) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571364) (lf 52232641470487) (lf 208915598770236)) (node (node (lf 2214846489) (lf 14362484822) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 6376054815) (lf 3162383))) (node (node (node (lf 1679493) (lf 3359043) (lf 1679493) (lf 1679493)) (lf 58826892337187) (lf 13356277897) (lf 7315742765)) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 7449731147) (lf 141303419363561)) (node (node (lf 120409073901723) (lf 15704342533) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 14564384981) (lf 141304358953183)) (node (node (lf 3422904355) (lf 116558433779736) (lf 3422904355) (lf 3422904355)) (lf 516143) (lf 140202699579551) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3557138469) (lf 117659824472116) (lf 3557138469) (lf 3557138469)) (lf 4228358177) (lf 7449665575)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (lf 1053944578930204834) (lf 1663051) (lf 1135037413930401964)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 16174948559) (lf 16510632114)) (node (node (lf 12684894365) (lf 12483354682) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 14899962010) (lf 141304157634800))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 319523) (lf 119860995244116) (lf 319523) (lf 319523)) (lf 13356277955) (lf 1630363545496281162)) (node (node (lf 5570256915) (lf 3473751) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 981897982156300482) (lf 69826438324271)) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (lf 33538661720085) (lf 46734814781461) (lf 141303956185305)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 1024077) (lf 3383707))) (node (node (node (lf 11342651529) (lf 3391803) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222823) (lf 139652607492186) (lf 101716705222823) (lf 101716705222823)) (lf 954875284410613892) (lf 1071986469458690250)) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 15906480331) (lf 1974385)) (node (node (lf 50031738740763) (lf 11274616837) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 1540282755446358038) (lf 17181941948)) (node (node (lf 2214830105) (lf 15704662122) (lf 2214830105) (lf 2214830105)) (lf 139100905971885) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831861283) (lf 14564253833) (lf 7584194637)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288703017) (lf 100949364644900102929465414) (lf 141303419347153)) (node (node (lf 981886983818403986) (lf 16643981317) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858458776) (lf 14564384921) (lf 140204310388959)) (node (node (lf 12013838499) (lf 131951596797976) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 1144036915530023070) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (lf 175926021685296) (lf 24025546790)) (node (node (lf 1187977) (lf 3195219) (lf 1187977) (lf 1187977)) (lf 4094009387) (lf 58829979607107) (lf 69826572574827)) (node (node (lf 963857191877664902) (lf 3449251) (lf 963857191877664902) (lf 963857191877664902)) (lf 3959840803) (lf 6107603027) (lf 139654621749462)) (node (node (lf 2214846491) (lf 14362402902) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 745557) (lf 3219847))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 95668787273862) (lf 138552693194836) (lf 95668787273862) (lf 95668787273862)) (lf 15235342531) (lf 1630362445917274154)) (node (node (lf 12013707411) (lf 3342685) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 1679437) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 14497259716) (lf 1153058410315186392)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 12839492371139302883356) (lf 3293449))) (node (node (node (lf 630813) (lf 3277117) (lf 630813) (lf 630813)) (node (lf 128105521160329) (lf 139653681234026) (lf 128105521160329) (lf 128105521160329)) (lf 5839118407) (lf 1071985919098699946)) (node (node (lf 83418980732527781374738436) (lf 3408231) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 1062963875027697860) (lf 62129722499121)) (node (node (lf 10404369013426501156891) (lf 12482723845) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228177943) (lf 122610110881943) (lf 69826438225983)) (node (node (lf 88521290481808) (lf 16644186232) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022429913244) (lf 69825364418591) (lf 3490067))) (node (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96218878664867) (lf 14027366537) (lf 8389500973)) (node (node (lf 1677910035) (lf 3375473) (lf 1677910035) (lf 1677910035)) (lf 97318524526761) (lf 13893198023) (lf 141303419117745)) (node (node (lf 4093878299) (lf 17046683653) (lf 4093878299) (lf 4093878299)) (lf 33539064422427) (lf 136903762026649) (lf 1153061708850118878)) (node (node (lf 12013887651) (lf 98967321215016) (lf 12013887651) (lf 12013887651)) (lf 69823216705583) (lf 6376005665) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 117660227125306) (lf 810742502000967812) (lf 810742502000967812)) (lf 175925887369248) (lf 136905372803241)) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 129206509478091) (lf 7584211023)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (lf 12148170899) (lf 5839151171) (lf 3080313)) (node (node (lf 2080595991) (lf 15704580202) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 6107603021) (lf 3318163))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 131955757547606) (lf 22542605918217) (lf 22542605918217)) (lf 5167947843) (lf 131407546245291)) (node (node (lf 801725406134829203) (lf 3375457) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719403) (lf 7315497035) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 1105925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 14295793812) (lf 9445854497302006923448)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 8523604059) (lf 3244301))) (node (node (node (lf 1417361) (lf 3440961) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 138555109113976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14430101703) (lf 62129722712141)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 6376005711) (lf 1657386792527724592)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 170428463366166) (lf 999917878962077846) (lf 1720444884026638398)) (node (node (lf 2885984291) (lf 17046839422) (lf 2885984291) (lf 2885984291)) (lf 516155) (lf 122610245099679) (lf 3227925))) (node (node (node (lf 1302663) (lf 3293511) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 15638143185) (lf 132507057873069)) (node (node (lf 5838675991) (lf 3482023) (lf 5838675991) (lf 5838675991)) (lf 797232803100295312) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 270365) (lf 1187975) (lf 270365) (lf 270365)) (lf 11584834534455803985946) (lf 6376087635) (lf 1148553160883421374)) (node (node (lf 29139809902627) (lf 119858042454056) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 15772442787) (lf 3490079))))) (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 23891312676)) (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 1044953874094915720) (lf 1135039063399416012)) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 434227) (lf 7583965263) (lf 2023651)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 12765570287405265141786) (lf 141304291885304))) (node (node (node (lf 172037) (lf 3391789) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 138550948364346) (lf 3154452519) (lf 3154452519)) (lf 5033746499) (lf 61030211084363)) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 129206509461699) (lf 7449960527)) (node (node (lf 84122774184073) (lf 3441021) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834789) (lf 1744981) (lf 141303956299961)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 4094124061) (lf 696397) (lf 3482023))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508168) (lf 131956025983066) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14295802051) (lf 131407411962027)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (lf 4228243499) (lf 893005) (lf 1080995317913600174)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163571348) (lf 47834326425623) (lf 141304224653501)) (node (node (lf 2214846489) (lf 14630469649) (lf 2214846489) (lf 2214846489)) (lf 139100906021045) (lf 8523604047) (lf 3211535))) (node (node (node (lf 1417373) (lf 3391811) (lf 1417373) (lf 1417373)) (lf 58827831877675) (lf 14564335815) (lf 68726792478797)) (node (node (lf 117110136316053) (lf 3178861) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 6375989319) (lf 132507192074417)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 136903762043093) (lf 141304358953151)) (node (node (lf 10699336765825203077155) (lf 117657945423896) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 516127) (lf 1144036915530088654) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 119858847760436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228259873) (lf 24025874502)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (lf 1417261) (lf 58829979623499) (lf 1135039063399170220)) (node (node (lf 118208171532435) (lf 3375481) (lf 118208171532435) (lf 118208171532435)) (lf 483379) (lf 16174948557) (lf 17114800375)) (node (node (lf 12684861589) (lf 14227767303) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 122060489179290) (lf 3162371))) (node (node (node (lf 1220741) (lf 3244337) (lf 1220741) (lf 1220741)) (node (lf 385063) (lf 128657088397396) (lf 385063) (lf 385063)) (lf 13624713411) (lf 1630363545496281130)) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 1053955576194228418) (lf 8523735119)) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136125476) (lf 5704818709) (lf 141303956185273)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 1024029) (lf 3178761))) (node (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 131957099724906) (lf 128104984289447) (lf 128104984289447)) (lf 1630279) (lf 1071986469458690218)) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 14027432133) (lf 62129856946257)) (node (node (lf 50031738707987) (lf 11275378728) (lf 50031738707987) (lf 50031738707987)) (lf 4228276263) (lf 1540278906820018198) (lf 16980476092)) (node (node (lf 270365) (lf 16107044881) (lf 270365) (lf 270365)) (lf 139100905971869) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 385055) (lf 3195205) (lf 385055) (lf 385055)) (lf 10994520702001000833058) (lf 15637995657) (lf 7584194605)) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703085) (lf 14027448523) (lf 141303419347121)) (node (node (lf 1286173) (lf 16644087928) (lf 1286173) (lf 1286173)) (lf 136351858360472) (lf 136903762043033) (lf 140204310388927)) (node (node (lf 15235063971) (lf 136349643374616) (lf 15235063971) (lf 15235063971)) (lf 4228341807) (lf 1144036915261587614) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 175926021685280) (lf 196819963920422)) (node (node (lf 1319057) (lf 3227987) (lf 1319057) (lf 1319057)) (lf 7315234859) (lf 12175256455500821782594) (lf 62129856929871)) (node (node (lf 963857191810515078) (lf 3473785) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959840787) (lf 5704933443) (lf 2039929)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 745549) (lf 3227907))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (node (lf 95668720124038) (lf 139652204838996) (lf 95668720124038) (lf 95668720124038)) (lf 15235375299) (lf 1630363545428901930)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 5436448843) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 3473791) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136010772) (lf 118761551593620) (lf 1153058410315186360)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 1826911) (lf 3326217))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 136355548954736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12027664488512300269574) (lf 1941613)) (node (node (lf 83418980840616371454885892) (lf 3424615) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040468655) (lf 1695823) (lf 1657386792662171728)) (node (node (lf 102815008792731) (lf 12483338298) (lf 102815008792731) (lf 102815008792731)) (lf 170428463464486) (lf 122609976533143) (lf 210015244632158)) (node (node (lf 88521156264080) (lf 16912449553) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022429847708) (lf 105785658223678075989245982) (lf 3522835))) (node (node (node (lf 1302673) (lf 3162439) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 15638143173) (lf 110016824881924623630434348)) (node (node (lf 47830433718291) (lf 3408241) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 14966972619) (lf 9445818464107210014928)) (node (node (lf 237595) (lf 17046741118) (lf 237595) (lf 237595)) (lf 94902964506261946789871642) (lf 16711884953) (lf 1153061708850118846)) (node (node (lf 15235113123) (lf 102265856147496) (lf 15235113123) (lf 15235113123)) (lf 69823216705567) (lf 663585) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 16175145129)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 120410282221763) (lf 7584210991)) (node (node (lf 1261025489527685140) (lf 3219847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824099) (lf 5839151123) (lf 3080313)) (node (node (lf 4228112411) (lf 16107044871) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 8389353557) (lf 3326211))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 136353804124246) (lf 26940786663433) (lf 26940786663433)) (lf 5704818755) (lf 130307900334283)) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 5436448837) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 1089543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 8191210140627843104918) (lf 14227767313) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 6376087583) (lf 3260685))) (node (node (node (lf 1679505) (lf 3473729) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 139654620758136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151171) (lf 62129722712109)) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 7449747535) (lf 132507192107241)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 1396149972701069334) (lf 1108007568621101206) (lf 1720444884026638398)) (node (node (lf 3422855203) (lf 92369177608216) (lf 3422855203) (lf 3422855203)) (lf 4228341807) (lf 140202699612367) (lf 3277077))) (node (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 15638143113) (lf 139104127639757)) (node (node (lf 2080563219) (lf 3539313) (lf 2080563219) (lf 2080563219)) (lf 1080961229026328720) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 6376087627) (lf 141304359002361)) (node (node (lf 2751766563) (lf 128654135607336) (lf 2751766563) (lf 2751766563)) (lf 140200551866527) (lf 128658095751330) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p2464318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180a600c58b13912ffe1868a8e97fb152c298844f08761212547c791151d2fee38089d097f3033c1984bf79662248a3aec3e30eb9220648e888087ab10bc265844c87a70f5403383d297eb02e40884bf38abe119c2b14bd597aa20d25f8c5690ac12fa65f4895897df14c4598889c97db0fcc5d74beb8cc225925f4c71d16b22c7c4884be787d21d625f2c3650e712f8e1b2873697c31eb4453854a97bf2c344904bdd8ade1cea54dc96d15362f6e4a88bd98052009c183833310721e9c4668bb697af1ad45644bd5924a204a5e9c5c317952f4658b833697970fa43ad4b7b95e2152a5aec91511552d1649888a695372d143e7894906ca2d7454d89750e1e15dc39c4b5d968a2dec391872d16ea25341148b5c96f71f3c4a48365153625d43bf870f12e21cec2ba8bca95371f3c4a483e916f62f3c54d4bcd8f5a24bc5d74b7b8aea2a6e4ac8b5915362eba5a2c95d0e221f3c4a483650ade1ce45a289750efe2f445e58970968b257438887cf12920d942b787390e762dec3c28969179a0d5434d8b45176d2f0656e88c696bb2f045ae4bd18ade2f3e0738538979b2edc34d88cd0eb21e9c49b4b7b8ea62f344a68789005200945bd8bc104892f363a98b2b8c3a1e2240bc029004e0c1c59547cf902e1f3a5bfc3e916fd1f3e4b68027004a1c7448c87a90fe22f0a3d0c0750f421f3a5e3c41b0da617e240bc0fd102d2df61d7837a96671c2c327481792ba1c445e388170ace25645be83db07d22cca5e4c7030a612df62b38b7c966725d42ca8b3312c1205e4ae8bc7102d2df64ac8027004a074409287ed0f4a217420b85a907421d344b84817804e009440b87a70fde2f0a40bc7110e6a205c5be8b5c978f257438880f3178e25d43bf897117922b6c5e5c5a912b12f262ed859912c12f1e1f4895d0ad625743888027004a2f1c4ba877f0f0625c44b481d1024a1fb43d2885d0836105c17883b7129a2dd44a84bc792ba03cc3888027004a074409287e90f5a24bc2af8bc58b6e1d6a5e1c1d102492f065d68bb6977f059c1cf48198f56206240ac91510292ef658688c697771abc3ab4bb98b8e1d7a5dbc02b0052181a5cbc683172d2ed6534883697671a6c3074bb18d3618425d7c5c30eb52eb65cc881297572c3445e4ba98052009c0128125066e2e9e5ce87ea95372a6c4974ba5973a216a5d1c7f10f522e8648c871c973f171c2fc84df0ead2d7601480250c422d725cec92510692e6e596875696fb1c442b58b7c973324944644b978d0a01b25cac8c50fe12e4e3888ada97232bbc3ac4b8f8c361cd25c6c6a50c312e2e2258534971320fc5c3c93110b12df65be8734970b1e9448947f5923a1fd25c1c3a1082d2e06489891510b92dfe34d875896f718745bd4b7d8c422dee114894c96f321745bbc7a512261c6a5bac62116392dce0de840896e30e843a64b6f86320e625b6c07502a61f1c3fbc91f0fed2dae335860496d32d844194b678b862d8a5b2c69b0ead2d8e38e8b0f0eb52d863d6892f0eb52d7e1e3839896bb09144a64b5b925e1eb447a86d896b300ac0138b578a2614c25aac7a7102d2d4e2ec8b518952164a5a7c911169b24944914b4b8ace1ce25a4c56b0e692d1e5418832968b23243088b438f4623525a0c5bd0eb52cfe2db855e967b17742b14b3b94fe20fa59ccae5065d2cde4978758966b1f1c3588074907b1eac41e4b338bb61de2598c7a3165f244438e4b2d961e1c72595c71f12222ca6492883506652c9e3d488a2964b113c2b04b23919a23f44504b21918a20ea58fc92511392c761b1873a96370ccc58cc607162f2a9441c4b158d5e1d62589c69b16231c843ac8b0f921e2c36498892e9617183c584cadd121d2c1e55c871e960b244c48a88f89607176c2b14b0186f2212e3d6884a95ff0c143824afd86122bee014802706652bde40b87a715ed2be62278ae695ef245c38f4af58ae21cd2579c4550a9613ac3074af191562bbe48a893490f7243443d4aed8a36172c575c4550a952ba6227860e95cf15942b04ae58e3e2ade55b883495c71fec410c8f110412b8618483af065d2b7e1838229066618544198add9262234a56dc5670abd046e183892f126a1eb43d2883310b2210c198841702360d6256cc2bd04dd2b5e440891d10d92b2e27e8aca95ab0a1c32a4ad38cb218ba568c6610c592b3e3308a710c5a2b3649088df9262237a565c2e301112b2638787830ee92b1e26682ad00d92b1626685909587090c469893110212b062668748957f0e2c2c64abd84ee0e6a55dc6bb0f021dd255cc8c9156f24944884ab5820a040c5374ab386ae1844558c845155f23f446c4aad8e260ffc2f2877c955702fc1994aa9873206f42c64aa782ce1632552c7a711992a8e07e8358954308a41ab4a9f8e121dda54ec7a3106a0cc254dc7ad11352a26006820d15112a661e58a7a952f193c32a82b7099a01b254ac7c7152701643ca87ba95231a4c3084a8f8f1e0032546c5fb0956194a545c00d151301643c7891d0f712a1e38f8357150b243c541c931107d2a064538a7f8f5a29f6487871894f71a0433f806c94f312a453bc5df0b1529d61f9875894e719ac538c3b70e8929be116822f14db003403a8793123e1f1a535c7c700e929a63d2892694cf1c1438d89011262243a532c431085e1932531c02f0166061c0b4807700d9) (q (ReplayFast.packedGroup 6 0x243c3d6892f19171a943ab4c8981e2017c02e8c8913aa1e14345874e99132c1c64384130c09321e07889cd0cae19843a789d898ff0f8c5a04c718f021d2a078c9cd074203c44ea8c710cae198432c89d913a231fc1e389bd0e3e244c3d2885d190a32044ee4b038e262c0a642c3e31907074420b4c818f021d2263fc0f113aa0e8405f841313722b9419b4c7181e227542098c3d960e1812078c11900b6251c61e89c50e22159c07880ed067a311600d801d18f930f61d089cd187a31c432b8659188931f62ff870c90c324ec20b87ab8f562182638c11918e131ee49787ad118e181263bc6cb0dfd31c620989cd18e2181446387ad11a631da63cc229136931de310861b136a274463ac69318e708a43084c718a82026c04a807b12fa017c02d89470ae203b400e8c6f889a11842424c6d8d4a183a628c3a1017e0d0419b89b898831a543094c3d882627344ec8661187e30de49388358f4a232c30247b993ba184e2e18756882727340fd86130f461fac420885b11aa1e544ea88350f7226d410589b908260c641a48345017e0f1c2b589d9138a30dc63389b0986f15d462d441383f61ee44da820b1372104c2bb89b0907f1eb44808c34882726d44de8413017e15ac63389c4882707ec04b809506920d3418283a107ba0d641ab80f3047604d420981d1136120d63ca89d50c261e8c420883f13720d8c4da8835137a2cc61ee889d861e2a8241ac79513aa184c3d18841107e26e41b289b10e661cc445487eb03f60c6444e89c501fa310c05f834b166210ec41a4b31939a2fec1d083c713b2180c534c7a9187d22763ca856b13a920fe39981fb0132025410589b506ce096c4d8821f060e0d6c07e856b13891fc611d86d88f73026404a825704c2087c30e8a9113a11ea653488ca8f2b2cc4309478f8d4a1842309c9cd1206248c30989b5187a275444e878f06de0e8438f89130f4a217448787ad107e082c4dc8c4106720e840fd8c37078e1c0c4de83dd06ae1e4611d84148f1f1ee43c7857313611e3e61e89d518a2184c4da871f12321ea43f8890f0f5a20fc3dc8527041626e40ff890303f625e44a18c6d06960c1457f851d0a3e03f41ad800d188608f43c781230f2205e43ca4c6d98a230f44ea8c6b8e3e24643d487f118d302fc633c0fd1885319628e8a8e98c716dc2c54c4383a2047a44ec7b9187a275462885410c2626d410589b903f6310c4d8871f121e24643d687a9107e1fc444e8345069a0c1405f80fd06b608f40904c6181fa31561ee8358913b0e840fd8613136a082c4dc8c510a821ee462189b1187a27544918c551139310e04b809500ee25f40738349026a0c7408b489d988227323dccc3d18a2184c4da820b137207fc1048903119222744e689c1188e27042a081fb0af2144c57f89791286022c2d485ab13b201643dc87910f1e30dc6218345087e0f1c00689bd062e1c1261bc131186e0d2a628cc511389317e32b874e98bb08a430a4c5198a227642b28c5b8b522702628cc510ada26c262cc5ab18af145c28c8a8a950b1c7c542835898a3184c4da8c3d13aa082c4dc8c51074231561e389bd03a2314e39089130f4a0f7442e841698a3273402f805d0e9a1d3c34587210f02243c4ee8b378f5a1a941f48b36989f0c6c18e8020988f198c2208602987b23244e68c3d188d31361ac8c4b8246312641f89310fd1311e30186570cc219644ec8c4598722742621c51315fe14c405f834897f7026c04c86570cb22fea620c9d9187f19843a24c3d8c2626d40ff8209120625e44a1808b0ad627142b889c1088210fc28985ab00b21ee43c8878f001a0c4c38248358ae22704289809b012a1ccc41a8484819b25e44a1808b018603345454c3b8e1e1c3261cc7850e9130de1e389bd186b0c3c3824c338efe1d22618c6590c05304e0e580cb023d1e4e48f8792952b2a5403a4835889e153a3cec29f053210723cac7d901ad184e4e6861313a219643498239119207ec4bc89430132025404586031826275438c890f122624643d687a50f52234c47c87f10c22183c36b86d9043e076c21084bf09b60a6412b88351372083c1b08807101220344d887910f2a1e7460b878f0f6221cc006804b088630b60618120982710ec04d8099012a01ec03c897d0ad6188412d8c13090920d641a89791286022c38c890f12261eb43d2883f11a623e4308860f0dae1b6421084bf09b630b43ca87930f7621bc006805908860c340638c2f83060cc2616c2bf12f2022c3e3887900ea115c615c3e7020a305618383588c2707ec3098c14897b18dc31784bd092d30963308a708c272734612873113aa1c6448787ad125e234c464809b0132025402f805d185227743c089d90d1a1984301843b0c3e121412d86fb089e087c348861298531a945f34c2783920f9c20d4c258132025430f8260982b273460a86570cc2308e3a489d89843032c1984b57819e2d5a60ac8c9182a180a53fca7f11a530560fd843b1829307e0e885f8983b0e8c20b4c1b878e1d3260cc1d10245305e4bc8943011603d407c8a6e982b026c04c809500f601e44be861f0dfe096c2428691043e113c30988d30f5a243c38f89d50ad6304e11b801f08c1304612d8691181f087c3084c0d86120e8c1974c0b8cae1812604c7b900b130062db85bd1801301e12d89b4980b1c644ea4c03960e) (ReplayFast.packedGroup 6 0x1cf26e9c1eb0439374602681349b9f140c22784889b9b0a2c1cb4dcb809a15dc09e4dc981fa27926e3caf1190d37165ef87449247249449187449b8715dc39d4dc1845a18426dfc7110c4215ac39e4dbd850e0e5a6ddc5b7173536e622d85609b6f16dc3ab4db586320e5a663c711198d36ce388873a9b63196c5174daf88b6156a6d6c5db0ef936a63888da89b5710ec281848299ef19ac6d048d399ee234a6d4c621198d369e310873a9b4b129c21c4da38a3628b26d0c6d91b3f1d145a688f69b3b0e7c1cb8189152d366e03a87c50f5d366632b86dc8d13195c32746878d0e01ac3444877923a21da6cbc30f07e60dea5c8c06900ce1a2a5c3c74d15b716342c582b703122b040364405837206f456d4403880a020c20148a783a2321c20b8b87114d235e5c888d69b2b17042fc84db0a95364e034806b07a12c2638d8b090c2936461d48a209b1f0c3c6c6c3dd06ad362e30e8c989b130f3c3a6490392061c126c3ca0f1b0b16545054d5b8452356c3074d83836a16326c0c7831af135fe35e83fd0eed35f617c86bd0dfd35ee01780330a7535e6388856b171d35de15883d0974f2e9c1984d758ace14e26b9c307162f082c58b8cdc9ae326940444d6f8372158a655c70f0e2628fa61acc351956321a6b6cbad04891f1648e87c4962f2c5c1974d6b885e12ba6b4c5711491359e3078bc10c053596017818f172d358e3828cab0a95358601780330a79357e3c68774919324944644d5d86120cba6adcab106ad35363bf8d4c9ab31c3c3c187349aaf186c696492f926224bc5e94d558cae354e17886dc9aa3026c04a844f0905353e11486169a9b1c3c3ba4c4f928e25f4627489f922a227a465c91511951fb648a87ec9a97082c56f4d49882e2e241ac4d478c96164a6a2c69117cd350e3528c7296772cec1ae4d41924e210c1ac484990c6212269fc9350eb134f6325839e9a770fa44ee4d3980ee016c69bc0bb02d134d61db83309a67251c4be8c4f0e1934c638c89139226245449a8be69a5f2abc4564d2d813602544be807b0912122c2238460961f2c3c3ab4d2b86461c32694c5bd1969330e661891511f231da661c8d71985349e68d885e9a4b026c04c86910dfa19e435289cc95df1c143ab8aef1209348e4da86210911347e3ad8d1f126934862278bb29a3f245446b8bb296ff1c644898915126a2dfa68ec2f10db5346e47e88fa9a331c4c2ad4d17863a1c32590c5bd17352366390891711fa236463948a391462c8419847c78e261dd23ddc0750f8e247c17787bb00b1345607e8c8707d232c41ac4795939a19643ca86049a270d6455a83568f931f2403a4b0b96161c62688c54b115a23f446c860e9187231446147a58f4a02fc41b83309a1f19643024acd959a18ba686c0f306b1342e33586029a1319242574d078e26157a682c76d0c99340e5a288bc9a03187c4da4cff939a1ad437e4cfd80f601dc2f74b4b8e222d2a67dc6d719f324bc67bc93111e933d634d8b9a919323243024cf38d26183a678c3dd13792b562fe8ad499df0c1c1974ced87b61dda651c44f194533ae05f8cde99cf0f6c67386d899d30f6c673c6910eed3396070834a99c70dbc1a44ce186d6039c1b74cdf887614ea66ec20b0c09336e1f4875e99b3191c1cf4cd78ade2f9266accc90df9334e36586fa99a31a443ab4ccf91ae1e94666c9350ead332e364864c9993195c3014cc78ad61cea662c0cf0665330e3108c7313692d0e11487050c222d0c4814cc187d22f2c65fc357197b24d4421c915108532ee49a8cb9922a235a65bc5b7196b1c743d6c90f0f5a24bc5e54cb387460dea658c8af118a211a657cc3506ae240c492884092031eb44808704995b006c00e85fe995722a4492890298f331e430a4c6f8136025403d897d00be251c6374ca984160cda653c2f1048d32965a2890e97fb2ff44874c978a26321a647c30706612a06540854c97fb03f43d688a70a992fee5fe833095ff0f1c20048a18136026435a86790df91e8e4e6841311421e8c30288c70f5a24044698bfb0e1e026c04c809500be251c3c186ff0d22183c2278571090a2704226851308622bfc38647a38cb21e8c4e84c7785e21b625fdc9dd139a2284209809b013201ec03c85c3191e27443d18605118e1eb44978c770136026402f805d0f0a1d5c34686910df5233630d89d09143228464b48ab8cae1d22450c61b0e5a017402f868b0e911e9e02f805d0ae227043d3872d0c361a2c2d48c228f4f22ac3d3877f192d1e9e2b889c10a26104c4e6809b0132025402f805d17f6181446388cd0f5a1e9c46988a10a6216a421d89d9090a113c3a4868b0dfe328e348860e99432d1c1ac4bfd968a20ca455c571138227344ee85c311562ff44e88c9f8d2a1d5a5fec571138201ec04d809900f216a44ec878518ed22ae289809b012a24bc49a87ad0f4a226c4558bfc991f19646474c8781fa15323d1c66117f61e144ec40f181e226c42bb80f113621e8c2b689c48f4727544e6841301e226c464389d90e32243c48887ad0f4624bc46486050cae19644e88c8113ba32762e18c8a99370e843a74c878cc216a44e08575187a2752078c413190e03c461e8c9713a932661b18736992f276464ac5a90ae22702649c1c70bf132462898a6699131dfc3a640f181e232243a64c8f8d2a31ec3ab4c8d8e3a))) (q (q (ReplayFast.packedGroup 6 0x165450f4e83946e3a062ca8a4c96d30f8c5b489629cff1fdc5354e7d8a36153273dcb9f0b4e2a5273cc71d121e39de5868e3692c70e8c4b14e759cea16f42e18a389ceb290c2dc8a4c9ce70c3c1ab4e7184f21942737c599149139b627984fb091139ae1438d9c9cd314242838a949ccf2884732c3dd06f5398e23884770df5398647488bb1cbf1c745a78c3e9cbb03f42a84e5b836e05aa72cc5991499395e16e82e103f139561438e030c9d394e701864c9ca3021c27b8e4f8caa24c41444e4d89f613dc21c4e4b808a01042b0411583760452724c4fb08c1391e2cc8a449c8b180c721c66114a9390652a8a5b1c7f1a4c3164e3d836e05a271dc6610c0538e63358661149d38de1f9875a9c6b31745034e3381061b22718c4ff0d9238be04185ee8bd717f418d870c8bcf17ac04285e69c5b020403e85ee9c571b94374864c9c5317ec3864e278896120a712c4470905388e0dd81169c430c6c38681ef0689387e1a3834d0636086270dc5390a6a03a46b58dd382d216425dac00f00220c8a4d6c0fd13d126a600f81f5095a19524d2c5fb0bfa00824d0c599112926062178449130125ee00d831d12f526761d7866b12fa26665da8744932b01a40b44991806200bc1a6498d845226264818615130b151c1ad49818c9a24c4347497d84162b824bdc0e112e70d241a382b30431258e184894784160cba4a0c3dd082924f62558438926319341568654924b074420e491f861e0f741148357123b2e2420a49158b32287a486c229048e321c024490b84121812484c3071c3500864b58020920b257c48248fd92b623f2478c97311e123a64b788e8918b25dc46248bb92ce22ea459c953116522be4a588ae9133253c44c489792ae225a44ac963112902264a380889127251c449488b928a222a01fc02d007d00d649f803490af008c42b49078062374a027c02d009d01260468048809702340254049806e0122025c037009502264a08088803300640444017802e022200ac015011100864d08020920b265401048fd93220082478c9a9004123a64d28020918b26b401048bb933a0082459c989004122be4c08020913326140104897931a008244ac9990041224e4be8020911725ec010407f80fe008203ec07d0041011602280208087010c010403f807e008201ac0350041215e49e80208103020401040418082008202cc85700b1003642b800c904b215c412480f90ae203a3dbc8570f6d1f8642b87e080eb22ec03a479b91761e6a443c8bb110d21f645d887c8f6b22ec3da47bf91e21efa3cfc8f10f3d1e664788798900724344014797921a1e5a405c90d10151f9648687e48fbb24343ee47b3921a1eca292c91f0a49220e48f88e890d7247c441481d923e2072404c91f10111f6e48f87da904f2474413481b923a206a432c91510c9200648a88008857249421547d7924a1f5a0f3c92503cd02be49280ae90c72494459484d924a21323fec9310ff91f4e49887d28f8724c43e147d590c61f520d4c86303511f3643187cc90a3218c42847f390c61fca276c8c509d91ffe46287fe8fa323143e847cb918a1f2a434c8c5115d0a9647e82a48e0b242c382486792121c12432c9050e0920a648387048a4b2254292482791261492402c8990a49200e44b852489db222c276442b90ce10aa400c86908551ffe435842a8ffb219421542a590520a923ebc8270549079e40181e68fab20140f347d39002079a0d4c7ff03511f463fe81a8815f1f4c05747cd8fae02ba3e5c7d5015d1f0e3e880ae80eb1f3403a47bf8f9601d202cc7c300b11ef63de80588f3f1efc02c400d8f3e00323cdc79b00191e663cc800c8f2f1e5c0064ab580722ad2537c03b14dd311605d8c449aaf15c46ab4dd986ce376239ec3670e79372e1b38dca96bf0c645af41078072041a179c09105e5035601380d481af009c06b420f8052083a22bc03d08ad110e015844280930094024450b8126142a025c0250095034e01380d29ba70aa46e944058e221012450c78111412fd60208bf488c30114230451181361442075c02f01d503b601780ec81df00bc07742fd81320bf2180c09906010c0e04c830283ab025c0ea404f807e013a0ebc09703ad2b661488ad89597011456541118082044208ac0410229044e0208112846b010c11a41178082045a17fc09905fd074e04b81d28467010c1194237808608da226c03308990876018821c843300c410c421b8062086a6b5c4cb1ad50f5601983d49c3b084c10b828a9c370c4410786049c3301ac1ec4e178b7a2d8a70ac4a90b15384e67c8758920724944814e118cf21d2a707c4a90c993836254850091cb23f4472492392461c72705c6430b2138261978837922a20da470c92511c1381e38787769247248c4884e05836e0e62701c67b0cfa01b2700ca7b0e9537fe13f83968f8b1f1403a4dfd8d361b6a6fdc2ad051537e616782cd06ad37de1fd8df58b921d6a6f9c181066137c6381835a8f83016445d87c09bdf196c3a24ded8b3228b26f5c2e704c123ee47d88fd1181367e6cf86d69bd31a6c51847938f260032439c8bb10e52cce59983969bcf016422187bd10e324344384de585820afc1ab4de3850a0e5a6f0c3a1072d377e1d08ddd817e0cc26edc703190d21be48f886e9bb318842bb873e9baf188439b4dd58cb228ba39ec6210aee) (ReplayFast.packedGroup 6 0x2c0676f8297160220ca19ac0d106693c6e1848ef5066203240a94ecf955e20a25c3c4e90a952dee2e98b7b1775209e4138b871432285c4fa83e31d9e26e44a98f1a9ed71a6c5094f6184123d2a79dc5c31e652e1e1848b871e7629847b089f107c63d727b4c5170a321e4a7b0ca0506123d8452e83e312c63d9e4198b9d161a2ebc5208f658e2215bc59fc84112660d643ad80f3167d3d8e40982429ec3275c4d38f5f8e3a24445ce83e3040f081c6064f3b970e3cec4134f5b81a2032460487bd151e1ecc111804904893cee79d8f5a9ebb0e8c79c4f5b87ba281c18489631eb320cc5418aa09eaf144c5214f55811a02441244f538a2624027a8c37b028216327a7c2c3059a090a59ac2c91529081e38e890f161a1d6c2e385c90eb2081c0148f0f16693d361d0814106f53d2e7878a6a9e930c244d189d31e9220cc541884b06b23a64053837a9e930c2477a83310192268c4e98e991e92210274cc3591bf23a640834f49909a0dec5b6837890431fec41086a504e13d1e49a88371dea0c2457d893b0f5624cc4268b8507c60e8c798837b06f2357419881dd01921c640a989a31e8b1fe479e87969e773cec7a1c7490cae3d0618483a3162d2b8e0a98ae304e13cfe2b5848a9e7b145c4324f3b936a253c78d83aa9e73033c6418f37974a0cc279aca7b1e5717f413e864e87570f8c3ad893b0f5624cc4268935106e0e8c1f1894d136615ec6ae8f3107563caa799c5130a993cc61d18f2f8392105a1d5c3ab06120a4c1f183789e5b03f44ef4f2b926a20dc77a8933109a0c241f183a306f60cc405081530ff6169c3cf4f298a26219277ac309075a3b2606883309cff24ec3d58933109a24d441b830907c60e8c1bd8379066210540508153057a39fa5c3c8271dea2e1c7648a609e4f006400a80429d932974502857b1d913c963fb881d04e20dfc05081529d93275c4d383e31d8e1d643ad84eb0b923c625c3cb87140e297c3a683a11e412e1e5c38ec914653c8e33685090dad3bee1058cdd0d623bea764c9f9131e26fc76485c90b8e3c6638d891112362e7442687ab1e270c241f183a31e312e1e789874d0e920e846b08f1d1c6e16dc5c389d51e43082c5728d5c9e3f082c3054f1d8af63b1a789ca03165a35844da8adb0b6e38da77ac8270af63c4c51a8a0514c23c742db85c314822e4c07983091de93c7671b8ec792761eac499884d126a20dc18483e307463b1a789c3711e2627746c38a369e273c4c4e0895b1d923c6e2db8ada96db0b245b64f1986620dec20a8c83082e02840b882e901aa1f743e44adb8e9a2b6c3a44ec9861215ec1f183a31d921d6a78bc0a11d893c4e1b88f131b0d3c5627b8d6a9e271d343a482b706e2016c1e84f119e020dea6c3c74d0e920adc6b08b871636063c0368ac10b2202cc71e4b1b8ae214e2413c8271636361a780c85112752c6e4138e83104e2c6c7804f0f8b56169c5494edf86123b7a783c3330a5b14b43034b1b9e0e38dc2de8b1b14593c3634d8a7496372c6c2f98e9107c6216c60e4b1b86122c6a785cb4712c52c6e105852b0a522c6a784c59514913c1e49a883712c53c1628b8519151d3c0e2ca89fc9e0327f42ca89f89dff16dc0798b9291571a943ac48279156209c4fa8a0f0b7a3bf61f18ecf9d9e1d6a77bc5230f2d3a5e1f9889c904f22ac74b88271d3e3bda77dc60714d613145494ef98cee01644764ef796d20c242db85bd14922e4c0798ef587c632844b14827904e0c24455852713fa16f41f183a30eb624d4499893b106e210c42687ab06f60de46418149029e0e8c18484151aba0cc414c8de5040a035475ec27110421f7a413c8ab1d2e209c4fe85bd1d7a280c388856706121a943ab8935108632e4307844f0ac203cc761482791563a5c184882716d216dc2de8a490416159c388855b089e3bac46a8c6c9de7159c3888734904f0c242938541191a16f44b089c704161c6c4888b99173a240c3028607065e0ccc05286630cca10941d6882718113bc61058eea915728641848a61140e0e8c4558b169ddf1a4c63b4eed887614d2775cb99173a181c67583329dd31a9453a4ee78a42240a772c227044629b2771c3a306613b863e2886c9dbf0eac76ec207065d3b6e17889249db3148c290814d14d93b5e51a859514952f865f0890e9d433a845154af195e21d5a76ac11b175d3b4e3d5893a9da302fc29d4ecf926a210c44e4ecd85d22a52765c2f108293b2649a8933127620dc42687ab1d8f0cc41bd8c83082e05c405081951d8b054c06a87dd0ff13b0e1f9835895df1a945774ec192661d5a75fc1491d693af63528b209d771c6c5244eb98cbe2a4a75bc3f707ea2a5274fcae512c52f365e6890e9d2f39d474b8a4313f62da45064e979d2e3a7c5264eb581aa1e643ef42a584120e94176826705493a5e28d8e9714320f8c5d78eb3926a3ac618788649d47053c5454e978a360c247518e969d5f1f743de4ead898e3022755c093011e17e2754c307120527264e48019002a005c44a4ea787463a96178891e9d47146c7494ea18b2a28e274fc9fd16d2283a74ec70f0ef10a9633282a49d3719944854e998fca1f2274bca07120624cc71b4e95920624ca749c3090e0a20f44b14e918612240a747c5a718113a363cb88849d17240c4884e89941e16e45064e87945a16e45154e859436)) (q (ReplayFast.packedGroup 6 0x343600282070f0a0c247bd83e307460bc43ad84150b6e39d442e8b93108634327bdcc7f148d3cd600282071f723cd2278c4f10a213cd63c283e306121d6c3ac8b150b7a17244cb89c7148e0e8c7db8fa30d4621743df88370ff6308419880c102a53c4e10385270af60f8c79a8ec713ae269c29383090eb62ebc58a85b70b9229043888567172603cc7bd89f106b22cfc7b38a83109a21647894f7b8eb6172458a875913ae269c2bd830907463edc7d1885d10b620dc4268c2106623e2c1bc4f3587c615ec2938f351d8e1d6279ac2070af6149c1b886911f623b1c6b0875b175e16dc7bd858b0b1a14e429a84cb085e3d6407280db14c605a402e808500fa3cd46b54fbd9c7a16427d9cf591ae93ec62bd85271d8e3e8c3ad81411f4b16dc2c64f479eb21632784cfa50b15081e00282070e821e1a75ec7dd01a9081e75e8207165a28cc78482071d7a2cb4519857b1e8d3af61038fb11f66280c5248fb913a6268c293893b0f5624cc4268935197220dc1848edf07c60e8c7988f1306f60de420a8d5d066201cc0a4814f03fa08ec06a878f1d793eee40d82709f7324ec3d58fb787c63ed61d18c829f672cb41034fb1840e3c762938f1c9f5f05f42fc4fad8bfa1c327d5c3a118bd081e1038e369f531a945294fa79eb216427d2c1b70b213d7e26085f89eb3061c05980ea840f081c18483710b6e16f47af8a0314ba29242c6814107c63d647d1c3090746320c1bd8f93909a216a7acc5bd1492170c51f85b713de15a47ac8f929f4308a41234f939ac214d429c858d0b1602fc0c380b302d210bc2658331010a01dc1d084af14f61d3a6f9c3091be53d7e2de8f5f1f2627f27afc5b70b1a050438e8911109a0e8c6cb4b6d86120cc41bd8379019206845b64207840e38dc2de8997138e27f45168f5f1491081e1038e369be70eb46f94207861216dc1038a0313f216340a08983129a26cc2e385c907c61d647ae8f9f96ee213a7aec38106f60a541648f4a840f171c2e48f5d040d20862638a92840f171c2e488210af6081c7c989d2840f170c2e385c9040d3d2638d890f15062272103c20707e629d41d18f48840f0c2438d890f15060f8c103803900760d7a103c71b12222e741034f9b83fa0cca7aecf191041308618483ad18413c661f18e9786123d72413c2630c9d20864df898f1e3228ca002c005143227d4410893510863a5a14bc3b10e8a0a5c1bc4821800a209c50c85a914163e6c71b85b70b8620845064ec3861e3b0a7cec3e31f213e6e0028f959f2a28627ccc0df03213e5e1bc837d062e054a7caca1513ea3e4e18783f3150f08a45434f918752320a7c6c9b9002a006400b88b29f13082433a8604800b209c0028f891cb139de73b89209f1300144138f890b3227f27c4c005104e0f8c2d7859912c2265c4e3897d106620f4586892d1f121d6a7c3c5991ee716a45164f6d97be1d6a002cf6d000a281c4ed89750af60c2441383af07ba16bc7b98833107a2a0c425892d06f60de43a282970b5a3e163cf87fb06b23de60ce80a702a53dce51b8b3514be0ebc1848331017e2c6a650c1a70b8229aa59ac3af1e41200e5728330800b3db42bd882707c6001440189f89603005c44c4803929a26cc18483af0b5e200c3ad8935126620dc5a6884d1aba0cc41bd83790526077405085ad0f821e7c41187fb02a630fc0378270900716bc4c189b306120ebc2e485c71006249c490883710962c34198837b06f21d640508b6c9007170c4fd85c70b9216dc2d78983129a26cc1d787450b5a200c38e8a0310431c442b38ef30a6a205e231855a90070c24488890f173a21345868d5d06f21d641508b3480e3005c47440059f0e15ec18483af0b5e00140018927124220dc4258b0d1aba3b7c198837b06f21d643ad81fd01420b242e4882102a5000e2d78309075e1d142d68b0100061d6c49a8933127220dc42688c315f635741bd837903fa3aac54987c100e1000e38b8309075e170c401800313861c442b38d75167e02fc54e48039536328457d40038b920ebc3a28b010b5a16bc1848f890f3e000c01c87fb06b2054c420884d06f500162bd8309075e205c4938921106e2e144258b0d15f60cc41bd8baf0eb602842e481530ff21f7406a8865100600147c6871d13a5205e2bd8309075e1d142d68b011ef2205c7c840719ee6223c4118070902f3e1440b896c9f231d6c49a8933127220dc42688c315f635741bd8379152630240fe8f73111e206c038c06f00e20654138865b1f1f142c2fc4f859f0a3e2438e89a29f0f3e1c7b2c5af137e25642bd8309075e3d943ad8935126620dc421884d06b20dec0ce85ad1ee53d964c789bf12b215ec18485c31f123e345158b4d1eca27927c6c5c70b920c241d78f89124e248441b884b161a0cc41bd83790eb23e2e0608b6c9f13171c2e48309075e1d142d68b01152629ac7c48759126a24cc41b884d1ee60dea7c4c309075e0b241bc884f106e25f2580c30916013abe75780d49f0f26fc4ac857b14661c6c7c2c309075e24444878b9d109a2c342d7837b0eb616b42e48f729f071ea43a24f81813e147c2a64f7f8d4a29427bec0bf1ae93dee2b3857513cd1f3e01380250f9e04827bcc3af1e42274a7bbc83b172a04827bac51f014e15327b9c3091dbe0cc43cf80a11ee31fec0a94f6f9bba14e27b6c5a9104d) (ReplayFast.packedGroup 6 0x1cac1b390269f933f2466e5027860e27cc07e902720721fac42083590a6a28dc816811f081a0cc281cc9f3204e2e7481bcb7106612a761ac8a9d108140d639589f3204e1c4452180fd0e522984817902d0a6a28da819c3dd145140c63848399073e0aac1ec502f860e34d2816c513106620ec5a28b950a9e0484815c44f008e121a814c39905560e7a812c3070e564084503836713e60edc81286030876409c1988837124e29ca813c0bf019e14ec51b502591a220f41989023817e033c29c8a36a0430c1c1db8b16a03f0ea47524b058dae2c1438d501d858a0784137501b96de0e7416d8dfaa033082c41a50179dda180a80ac3e9060e3504538501398ee2e6447b50118776072c20e4cf986b23fe41f387c48ebb1d7467c8c76a01f12e4221500d9f92180a805c30b10c92a261028a88a0130ef4803c6750e891fc61858902869f19ac34d87f10eb20d3c30788d519722d3447c874508161b621a7c69b0fe21d643ab866b007a139c80388f9119632e43028603176e2ec4210900910f2115c2a1834ea013130c0ed886f0f26110c28c834f869e2192800c03d2001401e34d87f10eae19ac802c5f10dad1fc634d866b126a24cc49b88cb19722d3468d86050c062edc5d887f10e8a3b7c14f81db0986060c3e0880d14e2083a801c7110ace156a800ca931ff9234e46986d89fff06cc0884ffd89ce3fee0d38a6a9ff30d64165835a9fef03047fac30d06613fce02684869c9f1c2c7274ff188963c927f7c017003201022e9c5d317753fb621d8f449fd702c40754fe98d222e6a7f3c0bf10053f967f083789fc7033c4014ab7956e0cc27f0c1dd052609c2540c51315013f7e1648a6a9fbb009c0128a9b15f63ddc4a44fdb8fe622c27ecc66b0dad2f8638d851317c12146428892c9faf041c1ac4fd58a2627e27e9c839154a3f3a7e8ce950eb13f3e1058d0e9f9b30c47e5cbbd193d3f2655288289dbf024c76f46a38d461d627aac20b1ea93e5601e80390a9d3c7e34a87589d3f1f143d78048866b0c241d683348f2311043368f1e800b3a7c50c89f5000a3e547e485b70b7a17242e385c3141e28341f189b7130e1e443ac86a50d62284453589b712a20dc42d785ad0b52162c2c68a931416128c1478a631ae93f261f189f50eb61e464998b4d0b52282c2d683a90e8a16bc49d87ab126a32e446583e3136e25442b885350cea10ec5498fc90c0e1e443084fc987c626dc4c386af0d623cbe7978a6a9a9f19c42d785ad181119c61d886710e891fc65d8866b0fe21812002ce9f143227d40028a171f2a1e1450983e31f9216dc2e18a0d0e2215ac2ad844f0d361d6449a8cb91a9d3f261f1875b12761eac4fa82f10836072420a83a5074e3f1c49b8d1b126a20544db898712a21a6c36d85091cd22a4c3d88049044e091a7e3c1d108353d7618783591d32029c7ae4fc58cde1b627e1c2230c213f062c68f590a793e567ca8e9f80063a7c5038b3514be082c4be8839154a16a451b85710b5228dc29a843b0c0d3efe2d48a369f4702fc29c4e9f800600145308fa31d3d3ec617889409f47281c3c28ea714b53e2e3d987bc9ef7074406a4f67861224027b2c509098a1b5a74fc003140e3a7c52f4f45817e14f2792c5650a693b1e04f8106955707ec55543ab8aca14e2103c8370661000e1d58003040e16a44fc420780060eac1d7820706120f8c2cc8ec70eb62ebc2db89fb172603cc1ac8a830be6216420b4ec78a4e3b1a78ec06d1e2f132c2c840038756081c00183e30b5216647b28a2c80070eac1d782070612149c78e85bd0b920f8c79285af0006249c490883710960cc478b837a9e4b16f4001892d0f563e4278ec52707c61664763875a9e0714742a54edf81221b6a686c0931cd12db633a8c088757081c1848d0d1366260c1f183a31dbe27e41d585b70b7a171c2e189fb0e223a5c4ef856f0abe03cc59f8359173a21344248ef516da24ec3ac43ab87563c0a76fc2071a1a0dc476f85b70b7a170c4fe89fb0ace2e4c2c68539036602dc7ac80e502d13b7e2938d0d07c6260c4a6875b126a24cc49d88370f563edc78e89fd06120e8c1f1884d06f6053c0a4837919820cc40f08f7a9cff146c4814d0d840e0c240028d0d1dbe269c4eb8a3507c60e8c74b89f116d216f42e485c70b8629047b387110ade3bd473f8a75167e21345b64db38ade36ca789c5130a953b7e18487851e263c6c1f183a305e2105442e885b10b220dc4268b0d0662357476f837b0eb61d6458a817303fa06842de86a30d2a265c4e38f2514d53c6e5188f198b2a291a789c57b1e263c6449a8933127621343d58fa31e353cd643c84569e3720dc1848a31133e25a41f183a31e620cc46ae837b014207f47a28f1a9e3315ec1848f1916ca17241f183a305e21d6420a86a30d2a217442d8837109a3b7c1988d5d06f60de4050817303fa2b8a78cc57b061228c44cf89cf13da0f8c1d1875b175e1d6458a8a3d0e2215bc59f8b9d109a3bd45b64f139e263ee47864f139e3228c2686c3090a4e3c4c68689a712e2292c2de83e307461d6c49a8933127620dc42687ab1aba0cc41bd8fb703fa05240a78f7a9a1b149c10380050f0a3cd46868935126624ec41b87ab1f163e8e1f183a31d953e2e4268309148e267c4b483e30746105c1988d5d06f6073c05081fd1ef703543ec8ee7151d)))) (q (q (q (ReplayFast.packedGroup 6 0x53e019802f001e004c008814f166f14f447e41718e3223a20a7c0130022003c0a788b302e20e841db874d11e1264638d8b37121d16761058c3c8aab06f40db839a82e300440078013029e22cc27888e9060a05c47f188ae82e300440078013029e22cc0b889770e120184017802d0b3a26444828555026a413e825904f03a515563848555021a414c3ba49918026004400784f111d21c241828061005e00b438e890f12362a0c5a287ab132204d40798f330b6e1de45a4c3db06b1264638481c1082e0f6c82587788b3b0184017802d20e505c60098011001e13c447483051fc6252c0098011001e13c44748305005e00b41f4871d121e246c54187ab06b2105c07981c10269053e18c899112ae0e845a4814f12ee259c6b0895b0026004400784f111d20c144a2893f00461c74488890f123621345868a830f56365c1bc8759162a0d6420b841503420b240b8829114d62a4c3fb859d1ef1259e0098011001e13c465a88e8829f2d244c883a100c200bc016814f12ce412c826894b026a1554842504d8026004400784f111d2356e0e88d4996f2105a4b3c14f1692004c008800f0e120c1401680310ef21dd434886bd0d7608dc04481b90abe158c227846b04ba356c44c414f9692004c008800f13220e8418c89570e120c144a2893f005e00b4011806512be35243bc87750d7a1aec35a808912ce12bc0c981af037206d42c98135112a22bc28d80fd06b22104423884d10d20de41bd854f04da09ac0a7889a9a93257c5a48061005e00b40078e231a9241344a550538d7a1aec0444d498026004400784f111d20c1407e8a8496930c644ab80130022003c384802f005a0f6c1f989770eee1de435e86bb0b6e02242f285e1036206ec4af8895026a146c61a88ae89e32d244a9831909e226448298d4900c601843c283d69a93414c6bc8d48a0a713c40098011001e0084829894f0c4241f283ccf0520d3201c10750539692254c27889910632255c1d08ea489e335242b58d4909e21cbc8298d7912d5414e5a48953002600440078363113213c4397831912ae0f746a48709060a08a41ab8845155e2ec430889770d22414c3ba44f19a9241544ad87090e6a004c008800f09e21e148344b499a92004c008800f20f223c45a487852106252c2b790850e5e13c2842c061005e00b409f813b021a074a841cd490ad6003c008801320f223c45a4878509e2352482a895b019e003c008801320f223c45a4878500420c14310889904160bc4199883916aa41ea83ec063005a00c412e826105a60bfa5a4cd490e1241f45a448d385e208a44698610a1030d9c39c507d801e0044009907911e20c14310861b11320084105907d11a2337432b874b07420cbc41c822916aa41fe1788242a0fb2064178907b8452090a83ccd4920ef415483ac5a912b526664cc833097f7144c0678bfb190d20d610582f1106a217420a5073827e04ec0d681d289e300cc0168065090e13c424550718632254a837c229113141b63358020a0d70d3c0104d499ac2256c007801100263524834c5a911e1419e2209065887e2a2a831c2f11131417e2ca88949a9335244bb895f1ac2256c28985c3060a34544a58061002600440078595112a417482f8e23022e41860d9858ca0bb074c0d5904b0b19416e27b85909a931dfc3a6895f1ac2256c289870900c2004c008800f20ba35241c187791c46412c82f88af01fa0744643905b1161417e017802d209315dc09b4d498e1201840098011001e2ed419c90491a9222ba82ec77f0e9a1c240098011001e16dc2dc8d4d0ef222541c182e30b1a06d4200505b860a004c008800f0fe6212408f8359019e0f7482cc95320af0c6444b50538026004400785db112a414c82ac5671af5414e2ca895a9a932ed44c8895707ba0e84384877f0e720c140098011001e3524828c56b120935260e880fd1a91413e0d78778a0931dfc39c802f005a003c824856f1c46413609a904b8362074a824cd4d0ef20b8c20081b9035e04d2820c20d0c09409e1b28e9f81ce0d1a697c3a10695228e2a78d2f0c29226e229845514d910361e683cf00d9072e3888a43204e10ec0e589f306ce3a7a0e5c1cb204e1c44521872701fa10ec1839041146e144c06788a30a62226c4528a830fe60d64206811ea08327744bb9043149a146c82390411451411e1ee9045a0720d62821cd8720831d343a483c90796134c036503f920622a281aca7114c140960af8590a04728dc7bbc5a914c1228e28980cf114614c20e5ca61204e10ec183871114861cac74f836713e60edc811833110722a943018a61204a1c44521902708763a7c1b389f301fa0c1c1db872b206a408c198883315063fe45ce885b041a08e44ed89750ce6072c3888a43204e10ec74f823900963dda812c66b204940f621684609eef1c44521902708763a7c1b389f301fa0c1c1db8f77066140ee2e08e5ca073240c420503594c20edc21d902d860e2c6419741cb876e1ec43d98a93105e072c179841c9d3f0c1c4ed89ab140e08a41058607118e234456e8a83103238d4308835b048a11546fc810501fa3a7a813c3070e521c9c8138a61206a0d9c503822904160edc197883916aa2abc58b86570cd6090c3088a5b05ce1a4437c50278e4e1d248138a07060e195c81683a1162d40b6393874ca04f1c4452187290e4e) (ReplayFast.packedGroup 6 0x1dfc3bb87790bb6178c2f28e5b01120b741cf509d801e004c0088689120a41544ad80cf03a20c1c08f87eb0fd22e74541833106b20e841f48c8912ed1a260098011001e4264344509b851618f43a4509981fa074418389450046033c289811f0fd61fa45ce8a83168a0cc41ac8ff91e66153c2d385ab0766400284bc61b20d5424e624835aa1231aac3e2508f87f60d64843c1a50eb541661fd80f906b1329638e8ca50a9d21563cf88549ebb0fcc4a2893f00461c74488890f109a2c345418baf07ee1d6458a8f5ca0a7211c4348c86a09b095c83744e589ca3eae21184969e6304142a64df595060d6a5dcc5e10b152cde0098011001e1454289909692cf1a4c5a147cb87c23cc21fbc3f71be91a863508bb882f7106c0bd841489e3060c19cc17d082d053e8268305002600440079053121e2a0c4b3835901e60d5c19c814f00421c2449f802309e208bc3e58d0d020a03e4482907112951f2e4b380130022003c829891b0f56073c20b83a7076a4162278c96700260044007905312361eac48b8d1b211e053c01084f10dba3eac20a44f1a0a624644618d6112b62514011904d1e1e1f8c4878a83060a259c1ac8b450f9624fc6f284f10bf207240e88a6b020e2cdc57544f18026004400784f111d2414c6b0895b128a008c8268f0f060a243c541896706b2246c3d5908f029e008449f81a50be629ac20b84eb0742317c582504d92ce004c008800f20a6246c3d5814f00420bbc849841492cf0044007801307ba225c18c88b307ce0f948298911173a2e64487814f004235844ad904d0a0e259a826c3e912ee0ce438483db0efa1a440098011001e414c48c88c3122e346c0a780210db6103c84385f892cf251449f8a6b0f8a004c008800f029e00841828945127e008c4b3866f0cda24046048f6901a208141994967860a24fc01189010c0a08147b44339867225dc2db89668673423c0098011001e053c01090910cae196445d83390e91255e1c48288867342641d080130022003c3858061005e00b403287692096193c326838909ee12b44ab83230bc2176c1ee8339022e413409a894aa1331d3c84750918026004400790910b561a22848c0130022003c0a7802120a6245c68d891b0f56424417786dd212617dc20e50938026004400783a507664162848c0130022003c8498d61112a256c2ed90910a26257a84bc9050bb6225284ac2eb1bf21b62849c0130022003c2ca8688a123004c008800f09e223a4829890f168a16dc0a78021128a24fc01185e10bbe176c044895f057615342a581051cd22c142748a6b1ac23c3c4ad508f801e004c0088912a11b0ea43a24e11875e248a3e5c0130022003c3e5810301ea24144a58e11211723f4844c5691af538463e580f51296027c0798e1100260044007905312222e741828061005e00b42ca85a9112a23c43a683a1066241744a98339026938460098011001e1f2c07a894b0206241407987091c2225dc2ca88950bb641c62b6855e8f970c143e59053121e2a0c1ac80130022003c82989171a3624445ce8d6112b616a447887490cae004c008800f07b6053c0108709060a0fa41ee8977112e1ddc18c869111661b64064840b06611f2e6b0895b0a320c140098011001e414c4878a8306b22d1448c8e1112ee42242a689050b2a22542ed858d02820f743e58897019241c2844c30520a6243c54183591ac2256c7088977210f1c241ed85b70efa1a440098011001e13c4474814f004216542d485f1112a23c458286570e9e0f7455f88969c231d4c0a784f10f15053e0098011001e13c4474830500c200bc016814f12ee1c744878a831ac2256c1f4835901e642247089087020603d4482894b0b2a22542b6905d026d38460a78977001e004400983e909e223a4708871ca11335844ad80130022003c27888e90e3a243c18285171201421e0a78977001e004400983e909e223a438e890f15062c341828945127e008c3c98df70eb22c546fc8a6aa0fb08341d9832e9c23243c5418305045a0d5a0a7c14f001e004400987811227244c4784bb5850a193a489c0130022003c2d486899ac223f20a7d0531c2225dc00780110026243c0a788f112261c243bb8775037a13c4474870b176a177c0448d7f05b6255c1d489230d1239825dac00f0022004c4d088f0829f053c48987091c2225dc3bb8775037a41f42f180891afe2ed419c874ca0fb244c3848e1112ee1ddc1ed830515060d5c1ac8b450eea16dc4a2893f0046257c0818105166e152c117822d11352cde019802f002600440078513166d38460098011001e414c4878a83161a0c144a2893f006600bc70883e906b241f418c8957179629d458a81a51bf229ac59b8a8306ae24fc011822d1ed2240283ec14f09e2187c1b54e118026003c008814f20a6243c541907d12361eac5868305005a00c41f48c2906ae22ec114894f04b60b9c20d84150742421c1b088b3076e3844478508780260044007908383a222ba83ec305043e39fe1f483569227004c008800f09e223a438d8e7f12ee1a444894e7f8d22004c008800f09e223a43848305128a24fc01186bd0d7602240c9871b1222245c4878aaf15061844307844f1cfe1de41ed81b90ac63704117835912be040c44d4e7f8026004400785e50bc2257c73f8894a0e73c1448050538026004400784f102e1)) (q (ReplayFast.packedGroup 6 0x4c00883dd112e00cc4898952950b1b5420e49778066254c0098011001e2a141ee8976950b004c008800f00c24144009800f002200cc4a9814f005e00c41a48363113208a41b288af01fa0d74421885d06960e846414977912e244e296891280c3003c00880130066254c030830f112e14b44788d7b20e925be0198953029e00bc018834a8a5b053c017803102e30f1c1a54065915e03f41ae40618066254c0a7802f00260044007803100c20f7444b834b078e244a030c03312a6053c01780130022003c01880611086212442e891b0e3625bc1a4834b06ca0e8464188ae80c3004c008800f00ca21745c2817100c20d5a032c35901e600cc4a9814f005e00b40098011001e00c41a583a1082e070409b908280c71c4c38640618066254c0a7802f00260044007803106920d8c837403380c225dc1f480630066019449d87ab0a5900ce019895f00c225dc497c8430d1324d45e940658066257c0308bd312ed018e019895f00c225dc0098011001e018c474871d125e243a031c0650aee252a030c03300ca252c192802f005a004c008800f15d6225c6b0904f00c20ffc8244061a0be0c94007801300222bac44b8d61209e01944a5802f005a018c09b80610269018e82f8d091092246c6b0870f001e004c0088aeb112e00cc1928e2303662a143bc40618e1e053c03180610e62381c3bc8e5b036e1a2282fc325001e004c0088aeb112e3584827803300ca252c017802d2093045c8244d09864a003c009801115d6225c6b0904f005e01944a5802d1a12412272dc14f00c6004404181b721360e7a684cd610e1e003c019895f064a018c03081171c4606e46848e5b0ef1413e387814f00c601840e981af0356417c827452d80ca252c1838061005e00b41ac80f30a5a04da76ec3b31db9418e1fe83969ebb0ecc1978de5853210526b0c0331ac20c1c4af80130022003c474871d1222256c289890284e71f541d98272975703243e6452d8382074c0d781ab0a592e0e1da81cf1a912bae032894b002600440078aeb11fa15cc007801300222bac6bd88fc966f3a940104aeb864a018c030837107a2004c008800f15d61c744b785a9191223c2575c3a312222e746ae803312be0f744878a8318560c1c48d87ab168a144c4a2893f0046105414c8de51e9617045754adf8d6a1e32019c065129615b40194a85829e018c03080130022003c1cc83d90efe05c2296c14f002600440078417183a0e845d5403380ca252c019810d00c200b401781372096157c032894b00660434016802f026e06ac0d781c12112256c0a780130022003c389871112ee23a41f48f5d0e3a225c48d83990f562e0a044c5690a7500ce032894b00260044007908b006625dc1f4806512960c1c4a2893f00260044011800f011215bc474871d121e246c5868a830f5637dc3ad8759162a17cc6fc841714d60ecc7874089801e0044009803312ee0fa403081d300ca252c183802f005a04dc07983591082210c424893512361d6c2db8171173201944a59085060e004c008800f0e220d9c2ad8899089e240c105852d15bd00ce032894b0112003c0098011060e00cc2b7856911d2256c38e8b371d1500ce019802f0a762a144ad505f8732396e3bf83d8950b003c00980110112176c82f4089950a1c4c03081d31cb60e840449063191225ba831c06512960c1c017802d0e3a243c541835901e615b409b4e5b950a1c4c03081d300ca252c183893f00260044011800f20c60f6c1f283e71cb61de43be88e90f021a44010871b1222245c5ce8d1b065e15b46bd895b1d92429c36c86db05423432853c71b1232230c48b8aaf128a24fc011840f05de39a47a585f920ef139c30750638a8201944a58307128a00bc01680130022008c007906306b203cc09b856f0ad223a44ad871d1222246c5ce87ab065e0cc420b84150532027c0e48f0f0fc6041a831c0130022003c421884910ba246c20a817100260044007856f1b024214010836720c52a16389806103a601944a5832500c6004c008800f11e20f640448a850ad241d2542c06512960c1c017802d00260044007813701e641dc54288e88113053c03180130022003c1ed83dd112e0e5c044877ca14b0a1432a4d3f908634fa851c2e30811428614283fd073d427e1db83e9060e24d449d883710861eac19783570476426284ec6b10ec142661db8414a0ab0f941178356a09b0ecc100832e9d930ed47644c1d87ba3072044c2dd01121afc1454d098a820c1c0a780130022003c079811703660d640dc83dd17570e6444b41ad835a045a344c3d9073101960098011001e1a24474832502320db4183802d0062074438e890f12362a0c3d5806506ae106c10f82e720990196007801100260f7444b83e912ee0f9c1f283db0d1223a4183814f128a24fc01180651ac2256c84c8fe30b2a169c2d5890507420ecc44a8a930e26176c1cb8a6b0b161df426b8d088d4316e46434689801e00440098913001e004c0088689120a15ac007801300221a24482905512b6396c183909f1e720ed41d9877f12ee1e14010871103a2427407980f9128a24fc00980110046003c2ca8f0f112a15842af84fb0b6e177404482bb1cd229ac2fc8bab0d41427e007801300221a244828e5b20aa256c1838b711e71396e388814f00c2004c008800f07b60f741f4889712ee) (ReplayFast.packedGroup 6 0x29ea54cc00f153142b638e890f1ea70c1c7a950ab8116250c78ec0cf03a22bac4abc1251e1e1ec402546ed920616bc21285ad0b52379a021c00f008a00fc44989570cae3c74856857111d2010c010871912222e647de853d090a3594376874c8087003c02290ad1e3a15c447489570cae00fc021871912222e647de848509a242aa856cf1d0ae2003c3848041008a42b45738904a15b3c74474871912322e542b98477115e31a429e5057817e342278ec00f12ae195c022803f112614e429a843b09a642b45cb8a7b00423c7445d874d2156122482b88e9215f2c1c6185057801e1c24725890500fa010401f877f0c421cbc0e988c5113204f434d85c30eba415c07550ad801e255c29a84d3087614e432b8045007e03940c788af0e9a42ac24486e90042180c4688aa50f56245c38c88e90efe1884462889905e20fa47e350ab801e255c04086ed0a2142a62b980eaa1132e643014fbd8876180a021c00f0d9a255c021807f007e224c3a683a1056e3c7419d8a7b153222cc10e909b031e225c7de853d1e4211dc12d88989e3b0adc3458b91089614d429e8573067a03aa572c573026d255e3a4874f12ae1dfc00788c500fa010444985710a7214d40c7833d089601b40e988b301d60f246e58003112d255e007807f0e9e255c78e908900421c2c04088e915ca14f421d871912222e648538653186222ea853c4cb0959255e1558956a1370ac417f4fbd8a722b9657290a89e3b003c03e874f21361d248448893214e1dfc474871912222e74854853d1e3a0c8c20683cf09963ef278ec00f07920e2c1e58f1ca1530e8418280bf067a0cc445950a7801e1c2403e80810f1617bc2b38e4aa113003c384807d0082011404087490e9e32043c283a1118a23a41f49089213617bc5f88d5b115d426e2c68abf211706240b45089918a0fa470b8894a0eb0aa41444a9f953e0d2a59cc30716713fee26e8ffaa0df14542de8aee86770cec4748721001e243c54189171a3624445cc867900420cec474889314f605bc32b80351116215c83a8b050db231dc791850705d60bbc60487c120de20344848cf8a10b0bc4841cfc7115d41d60079075067623a433c8021112629ec32b871b12361eac48c8b9512222e641e780351116215c302869d03f60d2c05f80e301d222bc47e81d10f3a1a7c08f80f91e9541d6007833b11d2224c53d8679004219fc32b8319112e41d446283f3162541d60078319112e1c24182807d00fe020401a888b10ae10041ee871b1222245c4878b991a362a0c5a2909506ae0d6483786911c9e1df425685b70bb61a7430689050c06152c2128d12a0df003c38d89171a3605bc020803f006a215c58286d918ee0bbc44c8d0d01f20414457890506c2038c2b6813a8677003c4498a7b079e322419d505f868e0d2c1b182188677003c021889314f60f3c33c867f0d0201fc01f82ff067641bc1a2905f043141be00783cf008a00fc040836304320d2c074844d0e9a1cc428884828677003c4498a7b118a0f3c182870920de0cec1b288af0e9a003c3988e4b0a72241447e85c30a263452837c00f118a0c1402183e90cf20084340807f05fe224c53d83cf0cae00fc83780bf01c60cfc457825703a222641788fc710ba232c3f68843024a0d5c11e8604a0df003c021803f1c3e417e310825e8bab17541f6875e9513110421f8a889bbf1d3c6ef853ca0a32bcc22984990ffd412672d8e231e9e4122827c54f09ce1532711c6051216388a824cee514d6090c14e8a929e9f089c7a786109d5b03ec2a6819b023d396e1048e2383fe2a2a6bdc5130a62082c697843f06660cdc18681830c0a1e5c15187bc9ac317345b24d2f840a0c2c1994d0981fa047a671c7810eed2bae1d9820d066d25de28d85b90a9506a60a683e1035125be1768209048525ae1ed877892bf146c2e6854c92b732e45d8495385d634324a7c3ed1529252e2e6875a928b1e043bc493f8a3616e42a649138a26153a0a7c58b00cb13fc32640618d7e177c3be40338332066c3ad40318efa1b943bc402f85e20edc6d0402d969a216a011c30d1205004616580108027078c0ed832e80230afc20a400f80260044007897711d2253c4b589130066254c01680310e3a243c48d8a830f5625bc20a841705ce01844af80230c3e2bac130821f06c20192011c91300260044007897711d21c7448d87ab12de105c20a814f053a251401181cf005e131c3de402f80260044007897711d21c744888b1f121e2a0c5a2891312361eac4b78417029e105414e894b00c2257c44c82e9005e256c0e78ce30a26245c5aa8033127e008c3d987dd0092034c2988601087e0914110879699c7144c4a2893f004603f40e28c870a9e139c3e28eac80c301840098011001e15b4841494b9226004c008800f00c20c4c1ac80f50206252c2b689048a5b0c4c28c8902829f004c0078011122625dc474871d12361eac4b7841505ce253c4b5852d043e2bac837402f92ee01840198953029e00bc018857319c52bae01680310c3e096a296c0130022003c4bb88e90e3a243c54189130066254c7398897124614b4478496f8066254c0a7802f006234ba4a7c0130022003c4bb88e9122600cc4a9802f005a00c438e890f12362a0c3d5896f0742105420b82e705e207040e8894f12960d8409a825701e6087c1ae4913801e))) (q (q (ReplayFast.packedGroup 6 0x14f231cc8cd0ae218e44e888cd0136025402f91130ad6186c63746398c72308c4ec4c6f98de10d42424c23992a23323d3c6450b1518e63d389b90d9a1c1c03c807700ba017c61187490e9a1a2c31c83c71a1e277420087769a1f1e9c4dc8c230e9a0f1c4de87490cae026404a869b14ea24d449b8cb91a362ec463b821f136a18841b1825e9847308c4e288cd0136025402f872d0efe27742e18b65126a32e45d9844f0ae2444c2424c238ad623323d3c8cd0f4e343c2b58c229a471cc439682609a1f27342098d0e98471e9c2fd8c229a431e5c2d787bc984723342b88c6f0c421cb44da8cdd0cae19ac61147a7919a25e40458943119e2344593883d0ae227042b58577138a26c428980cf0b5616a429887a713b217f42fd889318de02743968a890e9a334e1d08336919b34844e085350862334c4e885390876233404d809500f201dc03d91110bfa224c0708f8d223627746008b65126a232c65c86071766082c691511b8efe276488cc66b0c06445e552892914e5444666989d11a42270429a843b119a1c1c4e686590d2644444ee877f13b238ec5528b99125223dc5398c7713722dd44da511199a627443498659013602546008c9f126a24dc65c8d1b176631dc691c44f1a45334e02f8d21138214d4218861b119a1e0c4ee878513b214e404d809900f2017403d8d572222445c44985fd0d1a334a88bc9d900f201dc03d80db01c226c47c681d1076e29c41f49115805a105a888c7070136026403b807b0cae198437d89cd0c8a17f444980b30162164487ec5ed0abd3486466911100be149c88988cd1a4227743bf90fc9a4330046908aaf126e2d92889c4310899348604d80951a42120a600c70700f201dc03d805f0b6e170c4e2855b0abe16f46008435139212bc2c685fd016e224a888c9d10f0a43f2887c1670b21443611b825a995332e46394b8f98b62762466c8cd13ba1c1c39c873500f201dc03d8b8f13a21a6c88689d90e9a1d241d0865719863e3488789c10a72405c05f88d10c4220f465489b4a21f01ec03c80770e0e1cd439c8b8f13a244344ec87490cae23344ee869b00ba017c3458cc31f1a17ec04d80950a4e11343108483136a113c66e8bc11765443646689dd171e0d3c4e84b8f8e0e2e3a87ec5a913b12336383873521fa233267fc09b0132195c3308cfea20f1ad44e651038a6a316a87ed1072206276438387390e6a1c2c02e866b21fa26e46618693139a17f42fd889320be038462d50fda2062764383873521fa442e3359020a2132a944948a70a20f440c8834cc386c6330c4da510793b21c1c39c805d00b60f641a091058a72316a881c6cd0e0e01e403b805d00be1d343a4868b0c721ddc57f874d0e0e1d2402e86cd00be1cd434586390eee0f6c32b83a100f201dc03d8f8d106a43f631089b48f4736043d189c4a1ef0c3c7674f9b920621045514eed8a363a544a54d51812e025403b8a6299ab0c2c7cd4a63827e04f405881168ba7170c38c890f168a245c5578911173a2e642a0875300f601dc2f7808b00f2250c38b85d31362440c7768539017e039c7c68cd51a5e298c22984551aa210ec6968607041626d455a90f699ab1c644878b4512222e6404d80990aa22e6c6a886910d3610ec66a89d09ddb3bb430390fd0ea6150410589b51a5a187c3c54a63968a2c344bc808b1286152c2a8861521ca147c28e82cd0d5e2ebc3cb81a30f91174e38c890f168a1d4c2a0807700f617bc88185391dda046438c89191186243c5868911173225e4045807900ee250c03d86030c0e195c15080f71392298c4ec8613069e16bc33985d30d622c8602c8a93112229ac0198f8e94c7017402f874f0b1a298c1e38f5881ef1c644878b45161a24444bc808b1286146c4a5895f1642240c2a582cf01f603dc0ef889aa20701e403b807b1382144c2a58d5107aa44062ca90ff8b16272287ecbcf137143ee244903d091543e623084350866193287bc71b122e2abc5d8861f13a143d61e38db4a1e7196431649858e062612878c2870ca543ae1a48345031e43aa877c319068a43b61e183c500d943ae15b806ca1d30ff414286c10efa1c1c32750e7850a0e5c171864e8d470b0435150e595ba183a871c36306ca013a870c32b1205437e1868a8aa1bb013c24250db82c6163286cc5670a693bde2908ef6a1af0c6474f50d5862a240a869c74d0e920f2c5cb4d899b1229ea868c8cb0c0d433e2f98d48a19b1d6458a8033058629aa865cd8d144d432601580290c15431e29683110f2d416e82d858ca18b26c400b8019002a22ba861c3071ac543061838356a17f063c07550bd8d26284285dc9f514263a94504489d913a287285cc1d10e42246c3d590b79936105a635c43b18d614f2781c4211e053d1621d85271e8a10843908919172a07444bc8943023e049407b84c3088621b443a8a8f0f6e07fc02550b588763c92859c6570da242c63a783a10839410e3908919172a24445ce8239215626c42b690ad1389003e0079042881b003c2064fef801e3fba700c00f1c012b6e0078ada9e4f003c7934e55801e3952735c00f1cd501fe007807e9c5b003c7164e53801e394a03ec00f00f9010600780408103003c0404e4b801e392a022c00f008936760078d9c9c07003c7014b97801e2e5a563c00f158d01b6007806c952f003c54b4a7b801e) (ReplayFast.packedGroup 6 0x22c4a181fb04b63d844da48ed80f630bc07b805f2226026c04a848511da120a69dc0b70b1930be21a846091db18e44ea89c50e32246c3d58917155e1c044ec808b1286377c61786570e9e0e8469d89b9078e26f41ee84f1082a0a7486a87a7098e104c3de80590c4a202c47686770ba60bc4308910583b6083a86acc2f0e02276432b874f074218e44ea80f71382271438c891b0f560f1c4de83dd082a0a7448884f10a26435418b8902a1ab03dc4e0843f08821c044ec86570e9e0f1c4de863913aa271438c89110a2625e404589430f7a43543cb4d3b8e02276432b874f074218e44ea8d3b1671438614e84149a7718e44ea80f713821c644878b45122e2abc4888b1f1232144c4bc808b1286104c30082a1040a189429884c701a203243de8c090f2e22042ca9050985f18e44ea80f713821c644888b9d173225e4045807900ee250c03d86030c0a110421f84130bfa17ec449809d1a763e3454483070a5e30ba69dc4130bfa17ec449809d03f618e44ea871912361eac38089d912f2022c4a190e1136a188c72d88a11a7613c2870c63901ee026404a825706c215e26efc07903e608da2e9c6570da21d3c1d0841481ef18e44ea870113b201e403b807b1bbe10ec21880f70a7202fc2e985fd112603847c6871b12222e645ce86030cae1d3c603c3a1191d174e4e680f71bbe10ec04d80950ba612242278c0713a21a4c70dc6591acd301e31c89d501ee026c04a8489089e29fc38089d901360264636860f13ba1a443c086fe8ba7174c4e289cd01ee14e46ef843b0c722754383846315ce156c0588c070c3e26d458380f71bbe10ec38089d900ee01ec30186070cae082c3a78c81137217b41e38e1a8ba7273407b8ddf087618e44ea870113b2174c4ee8c0719023ab632b8c02980f18e44ea90af13a103de6ef843b0c72275407b84130f4f1c6455c860681ef18e44ea8ddf0aca27142b989b108ee10ec04d809900f201dc03d87191222243c5cc8b0d0c06181c32b8c0713ba17bc2e18b6501ee27444e487a70df5301e38089d90c7227546ef843b0e3224445cc86030cae1d3c1d0860703f6246c3d58917155e15cc4d884770132025445089d103a242cc20e861105e2087c6034ddf8136025403d853d0a6a03c42fd8ddf090a3c942304ddf80ee01e403d8ddf13921c044ec853d0a6a03c42fe85fb112603847c680db136218e44ea80bf0e3224445ce8d2f12322e544878b45122e2abc058809d12f2022c4a190e10aca271428d8ead0b72152c44d8453151e1ebc88288a122421ac44ee51058c72275438c8919172a188c11c804b178543866ef807700f63c942f44ddf8e02276429e853501e217f42fd889301b626c431c89d500f601e403b80e11f1a1c6448d87ab12222e74059870b0b2218fc3258ddf0e9e0c241d089bd073e34b61ed8c828f73059c1ce47018c72275458387b90b52270429a8701086210ec870870700f201dc03d86070c0619ac33089d1139a17f444980b101c2157c7c68d2d1a03082c68050e18f7244127adc6610c09304621d809b012a10d424147b98e0218e44ea807900ee017403d911b0bfa17ec4498719013a24445ce87b91f1a08746089125138216c47ad89c50ada26c4067859f13922a9c4de830920cb0ebc1984f5b8c72275438c8911169a40245ce8b1f20ca033c31c89d50e32244458f8b9d169a402483280d10a26245c5aa89790116250c870843f1512449c7ad89b4a1c32e648708606a0cb144c4bc808b128634bc29885b30b624192892c07b00f201dc3dc8f8d00ba446c2fe821d182218e44ea8719122217ec44987010a7a02cc2c689c90aca271428d8ea8a2431c1c4bc808b1286183c308844f0ac6271428d8aed08a63ab430f8ee51369304631c89d50e32245c55789111732026c04c80950876180c30384770cae19ac10589d1136a304437d47b98c72275488d8719121e2c344888b990bf617f4449809b01324494890853d0876180c23b85650cae19ac4e289d10df61a4435a87b8a24317ec2fe8893224a1c043a0870b00f201dc02e805b00f6017c4e09113225208648905129a24a1c043a0870b00f201dc02e805b00f6449c0fd912186960f5c5539120a24f18e44ea8719122e2abc4888b990136026404a8b6b187a274432b861f090a328c37d51258e0201e403b807b016603842c689c12243167c4e443bf973a0efc0c08336a23f08dc12b511b8c7227544e684130cc230f2380c70113ba16dc3d6863918091c06380874100be017434685fb0bfa224c31c89d50cae16dc38c8911121e2e645a68b450c0610ec88e89c51e064482380d11b223e2744380863913aa01e403b807b0c3e26d488e85a9138a270429a853d0ae603c44d887190bfa17ec4888893173203847c6820b18d6181a891c88f0a15447e88f9102a23b01e403b807b2239447e31c89d5223e27142db866b0e3224444878b99169a2d143ca86030bfa17ec78188932243130c045807900ee250c03d85a90b5e2704221853d01c221d47c6900900b1447e7928c5aa23b176c611511b886210ec31c89d500be444c88d89d10e02187c23b89b50a721c644888b990c06181c330820b139a26e42fe80e11125446e31c89d5087644463358c028e03026c04c86fb0ed21c0287fc5951391343e3d58eda98df16dc2dc90fe984716644e448cd81c2)) (q (ReplayFast.packedGroup 6 0x1dc02d912500360a1c0b4512580f2017444981670511446e2de8bca9c47026c04c86ff0df619e43c34d519aa234c44ea4d5187d235443ac4ddf8cf21d226a8c72b13a218741f48099012a01e449a8909155726e41b1826104be084c11b4909908620dc04c8095060e43044848d51043e27044e2825b155635d26a8c099012a0c1c8608aa3043e26c41b3825e9213210c41b8099012a0c1c860821f04b6097c0fd8367198a26c2395c3e90136026404a89090d3634c44ea8711138a170c3af893519722ecc5d8844f043e1884244872b04bd24264848b7f13a9242688d8d51121226c41b3856f16ea388a484cd51223627041f489790116250c0e889090b8e17246ef885d082e106c14d82eb1e95377e41b87ed047242ac310856b163a26e2484c1d104720fa4045894316ca24d449c893b1196210c46187ab0b5617e420b841b0a12141c14d86d51bbe1ef482c880b1211354688d89c1138a170c2898d511362321c890cb5d0d1135461b385771aa122f60e88b61117a17e288dc3e901ee026c04a807900ee016c03d857116ea18847c684890e760c1c22783671362446c4e28d7501d602d4386511b8b862a8c6588e5ca20302fc19880e71371435638989c49ec3068c2a64e7ba13e2f2a711c097012a016c09f813d016203ba6efc9790116250c3ddc2eb0f7534e68668416970f13ac5c34ce787d61ac43ac4c5181ee163438683191a7130b605d8d39063e224a26ec4dd09d61b5a60bc3e915453046255858a98032cb464f4bfd809604925e4cce708291c06178841c8c732ff438f45d78d92193a0cdc3c718bd03de38089d90c7227540cd87191232246c46187ab1792277407b86570e9e32041d089d10bae26c4476c1d11509175e2eb856d11d92a1654285f881ef18e44ea80f71382175c38c891b0f5624645ca8911173223b44bc808b1286180c3028441087e104c2b685fd0bf626c4449809d0b560744711879d0a5e1ef409287b300952f2631c89d501ee27042eb871912361eac48c8b9512222e6447689790116250c2d5856d136207442d38bc90c06181421f852f08261e7409285fd0bf61ef444987b3013a388c0254bc98c7227542eb88ed0e02276407b89c10e32243c5868919118616ac2b689b103a2246c3d589790116250c32b874f0742105c20e83eb07da0a7473d4941861e315245bcfe3019e2f222ebc63913aa03dc38c891b0f56245c5578911173a2c7c2eb88ed00be444c38089d90136026404a848b0906113c2ab860f0c2a087c45b874f074230046088229136a095c30f81fb13a230f459c86d113720e8438089d9078e25044de4c1193620e8438089d90c72074420b83dd137a0f1c1b64c01874203dc4e08979012e0254045807900ee016c4a1807b027a04dc05f8c5106823e3407785ab066202743818a890a6122de31c89d501ee270438c8917155e017c889809b012a120c22786150c1e175c4768557086a122c4888b9d17321c044ec8979012e022c03c8077128601ec32b86030c0a10fc0ed88b7136204f409b8c010bfe224c33c809d01b2188c5478f8d0472201c1068a8912123b22600c0f70e02276402e805b00be006c2fe80ef0d160d04374874c916f03dc4e088ed00f201dc03d88b70bfa273435289dd0bb643fa45bc63913aa03dc4e0871912222e6432b860503b6180c21f82cd12322e5438089d912f2022c4a185ff112619e404e89d10c461e4c34e82390f6229ac02580f9038e048a2ebc8ed0e0e156c2af84350bae03dc4e0807900ee01ec02f88930bfa12bc88045d781ee270403c807700f602dc2c690fe8337305c31c89d501ee270438c890f1506245c5578911173230b42eb8603087e22dc600819b03b6077c1ad4c0189d61a4407b89c1087e16dc02f91130e022764383809b012a022c03c8077128601ec2418c011822113c4ee86150eea1df43c089d10d2627342fe840111262a9c04e89c90b7e29ba0cdc917155e22dc275891b0f5616dc476854112f2022c03c8077128601ec20985fd0bf6224c04e87930f2e21e422b8615059a1f242df819b139222e631f858a916f16dc47685410e0e25e44a1860f0c22113c273845703b6156c43c84130f2617f42fd809d1125175e616863913aa03dc4e0871912361eac48b8aaf12f2022c4a186570542175c307861109ce066c1178f4a8baf13ac32b863913aa03dc4e0871912361eac48b8aaf0b6e23b42a0870712f2022c45c8615089e156c6ef88b7033629ac35885d6985b18e44ea80f713821c6448d87ab122e2abc2db88ed0a821c1c3d38c3d087e30b430a8611089e139c22b855b1bbe21e2616c63913aa30f432b80f713821e9c21f8c170e32246c3d58919172a245c55785b711da150438389790116250c45c860f089e139c22b855b10fe21ec2b687b71362066c3e4822b044e00340258c2c83371c044ec874f0742069c0cd841691730b3445c81a703363d842e489dc9ec31c044ec86570e9e0e8464089d10da2106245cc4eb0a8203dc4e08979011629ac3df88b91bbe30042ebc5950bad377e38089d90cae1d3c1d0856d1362377c4e88c8113ba1d546414ddf81ee27040458943185f19bc7874c178c72275407b89c10e32245c55785b711da1c1c07981a50abe158c227846b0c1e18542b684eb059a26c461787a7087e305a617c21f01ee27044bc8099012a) (ReplayFast.packedGroup 6 0x2a4c41689cd10ba20dc627841f185a163488e8b771aae27525c7c07900ee01ec61140f183a20c644de83a907ba44543a2405f8e66274439589dd01e21ad407b807900ba01ec02f86570c9e19343d189b9171e12b400f8e2906320a225c7c0f7095634ca3d1c73313a21cac4ee823d13b233fc3c189d50e32246c3d586730cea0744045894304160edc2d787a2939b105c20e82c105e51e8e20b841d15260b0441682f281e308f44ec89cd0cc203c4066423d819a1ccc4e8872b13ba22843c087490cae03c6301843b01e103364e0873313a21cac4ee8b8f0f46275438f8919172a245c55788a1139a311c04d809517fa18143018413087610fc24584830c3e113c4da8615121607fc11e80cd17852ff639589dd15ff195c64047a38e56277445087a30f2b186c6ac47338f2a2764335860308762dac0fd86cd0e56277407b87330f1a1c3c3868aff136a440c04c80951a452bfe10582f113720c644de83a9123d1cce39989d50f2a27643358603087616a45fe89c08e671e544ec866b16d607ec03c807700f61ccc7c68cdd15fe26d2627c9790116250c1db8ff71a411cce39589dd0e1e1e544ec866b0c0610ec04d8095189e26d41788c6f04521ccc24584831986113c34886150eee23741ed87ab1f8d1cce21d809b012a15ac3998571138a12144e080fd089e144c4514c6f8e5627743878c950e71313e39589dd0e1e2a161b18dd68f2b1cac4ee879513aa1dfc3a48a850cae01e403b807b1f1a337430289b503f62bfe57f8099012a188412d4aff8e56277438780f700f208dc0f8870c950b074439589dd0efe1d243a683a10cae1c3c03c8077078e26f457f830f07ba1ddc20b869110ba217c4218d1b154631dc4e289b506c636fa3cac71912361eac48b8aaf0f2a2a140e88c4f0c1e31bc32b874f07420f1c678841698df18146378602989f1e5438c891b0f5607448598c4e950b1c6448d87ab00f201dc03d8f8d150a393c0e890b29c9f1e54627cc4f0c0531be7a290b51389313e21d8bfd9e4a31ac4e24a858f2a149c38c8919172a245c5578d1b12f2022c4a186110c1e3c8c54286050c061b5c36c9135041a108428382bf088621b443a8a8f0f8a016407f8c12950b1c6448b8d1b1e462abc307861112361eac48c88c3172a022c4a186570cde1d3c1d081d1150a0044641900106aa304a3cac07900ee01ec4e087950d22313c7c68bfd0cae31ba5fec719122e2abc3088d1b0dae1b6428382bf17f931be38c8911173a2c7c64d80cf116e180419b4c4f8e32245c68d87950d223c8c557860f0c22270448d87ab1232230c0458943064a313c32b866f0e9e0e840e88a85002242e42d59000989f1c6448b8aaf0c1e113c30889c11a361c5c08c809b012a181430186d70db244d421d843f0a0e0a6411d820f0906201c2bc88770a82115a3cac9c10e2e1cac4ee811901ee026c04a807900ee01ec63790ab13724494301843b090615e43ca87130bd61c3462783191c9e12ac87f51258cae1d3c1e389bd07ba42e2855c71912222e744e08c6f12322e548928cdd215544964e0871912322e544888b9d0e2e1b3407b809b012a195c32c89cd0c9a0f542428623047242aa637c9c10e32243c5a28917155e1cac4ee80f700f201dc03d805f089e185430782cd0d3a1a4c4e68c6f08b644ec7c68bfd0cae193c32684ad0bb644925fec719019e24645ca89790116250c66e8605041a3c3c7a587b1038e2ff289dc72b22762772637c9c50a2631ba89dc0f70e26116c6994c6f889e01e403b807b138a11842a5843318dd44e6183835a81e314d4078853ca26f0ee43a25125a24a163289ac1db0c0944ce32c86d8a263196461e512f8b8e2eea896c6b10eb20b2c30850078762401a895c307154544a600e80eaa24f32ec3af4ecd853a0a8c20e4e2385360bca709c3ed0eb534963d8804899fb198461f860511270e840fd83448e571cac4da8893121131463378c0892130fa448448939126314449a8b850e36275434d89d10f0a3492628c07700f201ec88d89c911261a4439589b507d21d4c20480f70d361a9411489d1139a349433c87850c9a193c4ea84ab0e3644944878a83218239cc4dc8b5f1379224e39589b507d21d4c04d809913b2224c628866b13a233f437d86fd0c361e1a628c9d90e5626d41f480790ea601dc2049021137231444e686a50eb224cc5a688e10e8a18bc1d083a904c636d44de4d518d2a3542628c72b136a0fa462889d10d3635467098c7698a301dc03c807b13b216644e4872b136a40844dc889307d21d4c07b809b013233f437d86fd0c9a1e1c25587231a65224e4ec872b136a0fa44bc808b00ba250c02f86570d1e1a3444989d50e362444487891b169a2c343d587451bee2f2c58a81830b5a17cc1dc8ecd0835224e39589b50cae40844dc83e919fa01dc03c87530812026c04c88930c361bfa449c07700f201ec32b859913921d4c449831b1aa21d144908b0d17a62f2c4e285b70e2231426a8c3a1075236f44de4cfd8d2224263ac8ca91269224e07b86e11212313c4498aab8e4e1c32484c0f700b60074255858b0caa164467e8e3d072a1c443864893912625ec62d472b8136026404a80790e5627446a886911c46275430e86ff0df61e1432b89d915560fa4484892714e1388e39589d11aa21a4438b87530d4a273430f8e22a24b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e403b8f8d060a017402d822507a1026e045872b13ba276411e878313a219ac04d423d93b21ccc04dc07b00f201dc7c6830500ba0edc04d89bd044b0c7c10e8099162e26d204cc08b00be26c404c809500f20d9c88f409b876e0c14045805f1362026404a8079211a249c41b8963065e26d40fd836704ae07c411b408b844a026c02e808b11420f6c1ee89bd047a26e41e390f506320d144a1c1eb043108f639589dd047a026c3c089d1011626d417889d50e32245c5aa820b20f5228639589dd047a026c4ea871912361eac3c089d1011626d417884150742106c48b8d1b0e9e195c2fb8d528117026c4ea82250e32243c5418911173222844de8c05043e022c1ab90c1060a27044dc81fb078e0d12045c8a1137a089404d808b13720f1c18c8c790689022e39589dd047a026c1f383e5180a087c4ea82250e32243c54189171a3624445ce878113a2017c4d88979012e02540458943060e0d6c0798135017e2bac19883a1076a102c7348d990e9d301645089bd044a275438c89111732026404a807900ee017403d825703f6270460283db18f23e3410e890716720c7c6f04c7983f6275404d82478e3224445cc82469383026c18389c0985b0f1c3a74c05812a0264112825703f622844de809b13aa1c644878a8312222e745cc805f1362025c1ac80f3026a02fc19989c19372091e1e382469143026c4ea82250e32243c5418911173a2e6402f89b10132025c04a83dd061e0d5c1ac821f01e6095c09a81fb181a26e41a1824798161d3a112c9d50e56277411e809b0e32243c5418911173a1e044e8805f1362025c04a807900ee01ec12389bd061e0f741ab835901e608944da83611f1a0e8c19880bf026e31e402f89b10ae62702112c91b0f56245c68d89790116250c7d882f1044a0e841d283a7184e1d3c7348d54848f0dc44ea872b13ba08f404d871912361eac48b8b551a361e044e8805f136225e404588a113720d841e389b50e9e0bc432b86dd0db2137c2848c27180a1f1411487af0092091a602c72b13ba08f404d878113a20bc448d87ab122e2d543a0808b12860f94112841502f625bc42ac855078122864ea871912222e744878307185a270464a88a118092ba6574848291430c1c39589dd047a026c4ea871912222e74764890f1506245c557878113a2017c4d88979012e025404589430cda19bc45087bd181202fc064813701e60d6c67c822d0d3a1e5c228860e992b0c941b58c79a0862752616c30713aa1c644888b9d00be26c461683a122022712616c09b13aa1c644888b990e9e195c61689111732017c4d8813118b73ef429e4c2d81361d3c32b9016813708f404d86cd0f19026e04d89d900be26c462d85a91859316e02f89b101ce316a627c0e70a79026e4ec807900ee01ec7c689d10136313c1db8d0113aa1c844888b9d0ce619d402f808b12860efc19783370f3e0c342d487df01a931be143864e8137313c39589dd0136026432b8661220e1bea627c9d50e3224445a6874513aa1c644888b4d211a26f41db8c6f137108f64ea823d13b2313c390873312222d3484689bd18df0c6463740f781ee1c32637c9111732017c4d8860503f6248c1d085a9138231ae073834a989f2764399807900ee01ec3d1cf8d08270edc491423d93aa01ec03c807708263e3402f89b1060e1c6c4888b9d0f4608f4616c9c1138b15cc29c423d80f601e403b8f8d047a274438d8911173a0c1c4bc808b12863b24616875107422ce4198820d040a27143368c091e0a240a616c3070e3624445ce890f0cae301645089c5973214bc30148a19d9225e404589431a5e2bac2d3907318111e8e03d807900ee3e3405f9036882708f44e8874d07420f1c4de8413136a017c4d88361137a026404a8721121e2a0c3d1834304ae087c6c747a3812e017c4d883611ba203cc4a044138e36246c3d58fb0847b1cac4ee88a10136025438c8911122e2e6455787490cae180c302843b0826120c245844f0c3e31e2078c1c9019b0f9c20b405f81e208f44ec873300be2a9448b871913aa1cac4ee807900ee01ec3d180cd076e3e323d1c0f1047a27643998f8300bd1cce39589dd0cd633fc4e8423d81e2017c46887ab0e9a0e840e88417047a0f1c678423d81e21cac4ee805f154a245c38c89d50e1e23443d581d10e9a0e8420b83db0ef216dc20e82c1107a01e403b807b1f1a33bc02f88d1107a3fdc4638b4512f2022c4a18205060e0f9c19880bf019e27046ba89c511363972078c05f154a245c39589dd01e21dfc60240f180be2a9449489170e56277403c807700f6276438c89d50f06274433580cd14e63e32066c70f01ee03c4386405f8e56277439989d1047a276402f87a30f06275438c891b0f5603344de8bfd87ba3e42066c0cd0e56277411e805f0e6627443d1878313aa03dc5fe89b90f4e0c643868c6b21a92ff64ec83b716711e8e4ec872b13ba33fc302405f83f61ccc08c872b13ba25e404581d100be1c24389870f138a275407e8719121e246448d8b45172a1eac08f879d017e1e8c4dc834906960dbc1d082391a9210744e682c107ce20ac5e1c7c5171f115481d47a380be1cac4ee87130e1e27544e280cd0f4631ac301405f8e56277439989d1019a08f44ec81d101ee022c03c8077128601ec02f870d01e23e34105820d040a0edc5c785ad0b5e) (ReplayFast.packedGroup 6 0x144c65251bd878e30b41a380e3172d46ee043808500da05ac25491b906021a1c15c51b98de61ba415c51b79aea43640c784d300d920862c6858b02be128c036417d876e217449389352132105c538829d219a05f441051b58aee2f928d9c415174a0cba6ffc3c91bfd1e562b88794a363309c6864ccf8d4a333c3c751af85e23f1a8d6c213068946ae3a6874923531a0c20651a7990a3b4c88d489d913a27ea8d2d16714790a0e1418016a3470c3c1bc51a1873a06d40b5519f810e10228cec6c70ef9466e1cb839d07fe05aa8ccd18d1481465e1d08ceea32b1d3c8c9c3cb079201b28c8c48f1529463e0428e32a31b166451c518b8f02434a8c4c345230f33841a551858d2628f2870cc3f0cc22b326f2c2a321c1352614f8de484430c441108e7e82db15cc29a844b0a721b1414790e3088e22cc072843b028228240b681691c7a2b6c04280830b1635ac2fe8a7b04fa1d3c32783a11a9228543c2877f0d91352634881d9136e25448c28a190d6a284c38c87a71d4a0f7448b820f1a92346c40681cf1e461f028c2ca75230724cc8c0c84d1b2d45fe13d8396a2fb1ddc3bc82dd09fe00528bdc6b70d7200528bcd1790bf617f444c51798c9a194c16e86b71601438e06d89c480b7016c87150eb80b643aa877c05b21dd437602d90dca1a7016c869400f80b6003a206c05b0819380602d8e0095b7016c56d4d8780b6361a72ac05b1ca939ae02d8e6a9ca7016c729401780b6005a00ac05b0029006602d80189b3b016c6ce4e0380b6380a6b2c05b1ac92e5e02d8b96958f016c563404f80b6013a565c05b159501b602d806c952f016c54b4a7b80b629ea54cc05b153145de28b851914dd45d6106860505460cba8b9c2b3043945c615a834a80e3016c00c80709ae3016c2ef85e11ae145be269853ca2db0fa452d45578aae04528b5c3e906b119c6338871aa1db016c87651699f3a00b484651678e3a0f74338516580b629ec32751638ab6158c2b68110a2c3016c036849f0b15457e02d83cb07920e1c03684a30b1d2c0602d80191601457627c858aa2b7157c8acc0b10221455e1fe839705ba1df2702c1bd1c0935b66b68606a2ab08a41058607118e23445418819107a0d5c121840b065d45461788fc713e20d9420a83a102f6275c4d3897104524544513831921ae0d1451a81fb0486204c4088b9915ba2a0c30286070c2a0d5c336866f0842454e86387bca2a3309c20a817b1ce60e944228d1b155e185430884e90d3e343453586dd0cda2a4a8a7c75f229b32ec30851278d36449c5d8514b80b6005400c833aa293194c32682dd05113f161778fc4a28f016c00b80150032225a89ec64d227a19428a2c7070ede19328a1c3dd1a2545063ed87e2a27f016c35a8e530ca21ddc89ec5fd1b130b6c14447cd80b636243a4414789ea10cc25640c795261e4c06381470f9944ee190831f11653b3e0d98ecea24b06f46c1511f82be0e7288ec45d0ab5441e8838a12a22b187c6025107869e285a882cbf72119440e28386d69d1b09b47464fbb84524412338c91b0f56243c5418911109a2d341d4830f211a19c4739837b06f2131c0bb865b181200440f08fbaa20301342bc50f18d761dd286ac5131d170c3c74550c3821e01f285ec93314e942e607e89e0a16b0fcc187835ea167042403e50ab800a28225efcbdf179541d615382fca0e707246865043920624cc3b0503785660e5a807cc09103609ba800ca191fff1a945084e779cee42327fecb4d21193fee35289089fdf0c3c5044fb19446442c4fb4f45841627da793ca09075242ea772c66b14453b3e05b81689987016c3bc8cc30ee93ade4f08bfd141139a602d80151fdd396e85e8a129ca30a041cb4e4f8b16378627784c90a21375e1ea858a9ba304342af4dbf8382372a6cccecf19e5355e0678c429aab063c1ec4273860e144c86187051052240c699845508a620f455788a907ba0f941f38f330f9201d40818ab50f2e208c30882050d2609cc1974d338a26358c382845508a621246894d238bc61afc3ba4d21860e03f406781d11546312408f473d940a1cf44f84d0180b6005c00c801511e133fe2438489099e1132678ce9713e1330e0dc8aca992b07ec5b54c79947a27ec1db866b162d3016026825e97f70b84450c05b1141000e192800297470c1c5fd4a898cca4102362c05b030e01b2361c6c3010e1b124eec0291cb527660148a88913700f444d40038ea6000a4eac03b1dc92606218898093531c2c4d449d189fe39424e0c0931ff526f601e8ffc937317f487849b58846403a0e5c70f039526c60f5907492f302dc7ff48a1802e3c9a399ca3514c23cec520472b973a357219fc3f31ce50cf60e880fd1746047a11ec3b719dd08961f48229218103de3c58748813716bc75b40998d262c1204bc01b01d502561d7899881170edc03dc3e902362f2a03cc0e706c20d2203bc3af0e89017e6ba80b1172501761f490c080b7022c39589dd00b61c3c07b405b81161cac4ee805b00ba0cf402f86570e9e276433587330f06274202fc05b0636017419f8099136a0c644de872b13ba022c387805f136201dc5f2877f0f0627644e883a9211a00b47d8407780be26c42bb808a80bb017c4d8808b00b60d9418e8097012a01dc09a813f0ade045a02dc09b01161cac4ee877f0e9a0e843a4865700f6)) (q (ReplayFast.packedGroup 6 0x4afe45d8719157238ea94cc3d524de10ec53b8019002a340445d86610c06231c5528add122e1c64038861b0c42008463a8b00a48b101c1ea824f07b60b8c1fe82d50b22162c0b38387072201fc3a79244a523210c60a5245886211cc21d9245249b16dc94852458b6e1bf492289678e461c32203c3d524de093c4b3924d080e0f549378a77132a4a642c7524d87aa49bc20383d514ee265492692bd80324aee00a92b99a024ade2d488fc932b006400a89950899259e1ea858b12ce4a6420152b5a1161d3a959ca551862296a94cc76b0e91259e1ea824f0b164a644b352b1816649a24b3c3d50b22162c20185db0ee24aa431092b1144e294c51a8a59140a2904187851312cd4ac621d8e39188a4ac4218807ea5631c3418292af8c0640345529251255b24a484652a988764a96950928f8e3224445cc928ea54348b452e529985aa0b8c23986fd0ed6100a948d29120454a5e71c8744a44f15842f75117869e295a6e9c06900d60f5a127c24f224a005c94c9297049e374c892801707fa480c1c3874f1ad6162c2db815f05aa0b6c1ed843b25424a94954861d222e29845298a590eb6196491351179c72445c913875aa557232c30151179432296c88b8e44a55348ec953875b126a232c92352a79432281c7219020a54b112c036821505714a8e39787231c414a8694b9203070e1d3c1278d6b0b1616dc892801707fa0f6c21d9244a52f093c8929297002d4a7e51089ff1b223a9294ec7890e714a6e7698f9ca52f4a5c94cc5fd24ed4a5e0418dd30036480c9349260a52b0c7c16f9289850207e2941c3fd07fe005a6e9cdd3049e0f6c21d83d51372162c0de801707fa4a0c310861b25124a4e2db928125231d6c49a88cb251f180c946ce3914a6196452c5283837a005c1fe928925054a2e9438a5ea5131d3c1c38590a50f29548578a5aa5070f6c4dc84eea4cb181c94188c724ca294a942ccbb1a854a0e30388c7161a0d3c4558a4ea503281c5308a5514b6391411488c715ba2a4293fca2f146227e434a8908a4fb001493dc71b144949e63ad87590d3648da93bc2e305b6193a93aca07150e297a6e9c01f089a0f540348dd2a4e7281c5308a2914aa296c1788693075233da938d24f14bd374e6e9926f837a06d42c74dd38036374a936d267000a49ae514834f144549a60c38168a4cf00145135265961a22aa931c21303f1498623b8538a4bb497452c525f86122df292ecc3114a5093e127925b810e021420052599d2e285292bca2314263a5c4f652559462144c51e52539462284c5ab89eca4a328742898a1a902f11dc40b524d8bbe163a277c5b72489093e127861b09dd492649a875aa48f181c71d8a11041627fa277d24720b60e1c3a7824f07b610ec92484ef0b6e13dc4dc9245a4962d8c92744ef849e491c82d83872492162c25484f909de11dc21d874f07b614e43c386fd05ce492c927924d249e1c6c488890f170a2e6458692451156294a922d245005238ec4e5899b02fa2842926c0e7249a1c82927ca5114ba22ac5de8e3aa49b243c48d8b0d0f5622ac7e389eaa497297c530871915723912922d2450f4e3dfa924d05b02be02142ef8a77093613d423b847b0c3e346403681d30a7233845318f59042a43ba921d2431431491e1ea8a77245149163ac90d11269490e52f8a072483082c3d3523f85fa1e1c37e51ad86c646b291ec363068948ee5028a1722ab0c1c8aa523994c2170c520523794b6170c51e523594b6333c527523394b229845208a530cb2180c5de8c40a46308d40fc522f96ca3efa916c5a91465093e1279228a457170c51f5229810e02142045227977a180a912c7150e19488e1a2834b06c203b290fca5914c23f3452951bb947a30c451d424f8bbe487c127870f063e006c82d8393070e057c2c5870d093613e40f787750c4246ea910c5a91455487e90e849b232948762c783870e9d486e50b85a9141548661838a86849f093c1c3905a849f177c3c686231bae177c18f905b08960e4c0af858b00da13e4108877505721c1c12781f8a42f2104488871913de44ac51f5213a426285290aca59215e294a909ca13215e2842908c3cb00d9483e53783568ab3057c38887090b1a17742ac8553002a01c490784090731483e00a803f074243b40c6818f1f1a14e409b830711fa3f8c862520d80da128c729520b8632193c33d8e03223f43b488f4117836602dc08b52098416091253fca7f0c210fbe1f783f187e229aa903c227240b1aa430851d7802e475a0b8c31902e1480e82d8d6b0b2148068e0834a9fcf3f9c29e51ffa0b616446b5853ca3fb05942c651fb97ee29ca8fcc083010a1b1a8fbc317120147d63858348a3e715a45e7507381ce0222751d073083505260a48ea2a3e30f5424251ef8f0246aa8f6c10b017947ae7e78659202547a61d7807710a321441bd4ce38d7a338a88ec5652239479e41889cca3cb07441db8a731399478e1028a8ea3c307dc6fd51df895619328ecc3b7082d47568ea91d8a3bb21ec3de51db85aa1bf28ecc1bd09fe0b8c8ebc015003223128eac4ff037a0b8c00b51d390161ef28e8c4ab2291473e1788da0a39b006400a80171209472e3d7804aa3931e343bc51c784be097415782fea38b1ae417c86faa38707c40f6825aa3830c7418d88c4a37f194432681f7051142463569090994b) (ReplayFast.packedGroup 6 0x162c2c8864d1c7a16dc0a08d371d9e1c1c2fe809d0ac24d0c99f8fef179624d44998865266a4942974c005144a2e6c51452c7887638ac2db8e7925d141d63278e79050641d413c92bf89de340283ac06d0512037c03f4e7981d203840368f2b118a225c73c88e8966b162c99d859089df0054580914700e22cd47c642d18c3e11cc23b92250d6a13bc383864d0c9e128c1ea85391c561d9437e82d120e938ae2c691130d8a02cc629cf2b00f913be23b861f049e489435a877709de1c2c1828e2b0c9e0f540fa8539016a4c82277c24f244a00c42f086b50eee187c23b93290e1a17f49988c53257e112c29c806d256213bc3258590a57f10ec1ea86510b22098c0a0922d0e3a24444268fef258e4afa629d3430a722f3c07088af112e23a40e883a918a54d0e22683d500d6374c2c8821926834ac41a5533180d2113429c80e901be3fbc990c899112e23a41ee8a86a58f0f741c04fef860e3fba938ca3b26622eba365c08501061b2c91f5225a4e24cac23b933d089a01ac1ea859100d238f400d828d195a02ec963861f049e08cc91281b70bb24c7c3a486e526414cfe4ed8975135628a452f8a07146e0c3c114871f1222245c4878b9912062abc54186070a2e38d4308835703fe1e4c27483eea67b480c29c933b836e4ac299cc4530a9549c699592c703593ba62f7808709fe48fa0d6c5b7087604fe92592710e3224444878b99161a3ba43ad83f3267104ee09f897b035a04ea774ca271dd2294a99cce3b14414cde7a28606a66b21341d48d96a6670f8c513533187c62882938ca2507e649c2997c20b142d4b1e64084770c3e4b1a996c5df0bc23c5a98fc01502d14b1e99585e1258e4ca421d931ea6574c9c6eb5329944e0f747a453278b16444c992c0851ad54c8e2ff81f7002e07cc35e877726431bcc172531fa4f64c762d48a2ea4f7198471d8aa5122e4ab493d531b8eca311298cca27142e3ed44f853178d361a9452752aba556249a985c31926154c5616d82d50571494e9298a3ca6270ff42ef8018a62309fc329450187fa0ffc00c85df0d761402987ca5b1a162982986c5c314754c2e18f821aa12f1c2c2fe90969597176c9838acb0f8d4c265208a17225627c2706c5df0d7e3832983c5db1a31101e18c8406a60b49dc13f864f0ca612a43645303837239a2980c78b0e994bfe3098a1ca5fb1c5497b52fb971246ba97ccf27142d4bde38685eb063a01f297ac70906360c7472552f1943a03f44f1527d85c61dd293ac1f900fd2f36002927524fa2f3450e52e9800a289495fcf450f4d48765138a1723b70e8c8415097817a01f27a4ca2714ba3d24502508585c6476a841ca2714b23a945024f179a0235c400c8017002a4afa532d2ad154a38ea4e8c30f1921101e876834a849f2744127874f07920f2c1c38f1700d9093e20392e9224a274497a92f125ce093c1ed8447118a23c484b88c5010216dc90e4407a5d244944e892f525e24b9c203824f08761dac3b985df14ca11cc23b874907b6340484188e90c36188401088990cd6442c3018f8d11a22f3c3d59084a10734041ed9082a5e34bd4974912513a2101c127808707fa49dc978870708ee118c871853922b22b9c2f752f5a5d244944e88407049e0f6c21d8c11154e20842c6807f010209fc1c3874f08ee11cc68092f7118a4bd41a780210c3601c48418b0725f14bd6462807f01020f6c34892f5162201c297bc24f080e27445538c1100fe0204892858d070e1d3c6808045008211dc2ae8391104209fc033803f0b160f6c21d92f70e0e19143ba92f911a22a943d589170e3a23a45eb86210e5e269444c81d314c6421297cd0170c0e19ac0fd91b900414bde327876f0e194ba64e88407049e0f6c1ea926f221e162c97892f30ee613fc00c85b701024ba497ac61b0d914bce32883930b214bc61718a6500fd4bbe00a8019256d4bb670a8014a43b2d8c03849d1a24a27442005083803200543d387191222246c5cc87ab0c0619ac01086fd0c3e0b9c44c820b1f1a2f3c8415113a43a16324e8c24f080e2744892843b05c649dc9758a650e0e128c03f847708c614e495880b10b1a2b9c8898402a5af28a450c8ab78e360c2455b511794be445c52e511381c2438c16a82db07b61dac3a492d703f6086c31087a7142a181c5cc921693a30f5493792eb132a162c4e884ff222601ac89e499587aa26542c852eb85c639c489e4cbb997622aa974c8e916c62312973c01509ee443a972caa725c74b2c2c54ce5863a3392970c5a9145e37bc51852df861247a296ec5630ab615bc4bc52db8b52297293aca29061e49d296cca25142a0c241bd52d781c2037c1e982b900d91f3e3e78948a5ab494450e8c8713c54b4e95b88f099670c2465952cf8b52286a922c00514512bf657e8954880f101c922824f2406059c9658391224a4b3c204844700fd4b463528760a59f162c1fe8a770ee2006463e52cd8ace392a965cd6b085e02027a2cf4514114b26070807ea58f14e49589202a5374a6c71b52c5988a01fa94cca21144a42bc511524d86c20d1a922c407240606d490ed2b124c113be379861f04360f4c15c4407880e0f54277921d0e921dac922926f081113be922824f07b610ec94c84ef249a375a961c015004141ae478906b118913be12792450c364a641ed843b09de375a960c8f111d2))) (q (q (ReplayFast.packedGroup 6 0x39e2706ce2d1c623caa61dcc3b14c130ce58c813d0c361884936813d0c42186c23b844d00d2118c1ea8b1918661c1c2c585911c1a311471e4c3388760f5403580691ba630cc0fd821903d6194c939935f24c94e6e4218c54a73328a452d8ea5140d4e5e63989f4a72b2cd49018d6b272702149585385966227d280fcea513fd3b968a4814f199530ee5148a5b203e281a619d37b166a0d2a58ccb19186604f25e8cfb114112c66127813d1876186c772843b0c422c649c28a26963304f41278c3b0c4211dc30d8ee5087614e405f8b191e8a288c5048b6b076e2f4258cd39314022c645095393a5f219ac9904ee58c423b945138a5927232814598923f87ba210c42e91509dcb188421d923f1dc94e3e0f789729dcb1c3c4fb8a231dca180c5cc88f718ee1a44349877714421cbc2f5897b112d48fe31084770e1e48fc29c85eb01c22cdc44c538d8d82005a9c5c833270f2a0c5984c3b827a10ec22683d50c3618849678c3b270e28d4518938993f2267450553878b524e165028a171633082c58c89629877374c034937b00d630ec59a834b03de417a9c1ca31203e27e29c0d22114814dfe2d48a58a6fb0d2c1a2836501d94dee2c88f091a6d4de659889f8a6ef0ea41db8a08a2cf01f48b353759e2229d29b3c1a314d549c693886a526cd4dce98e8a52a6e3196c36c536f9d9e16329b6ca230006284a9b5c0b700814da69158a5e9eaf3d5c51b517da2fa1d5a9b3ca7525fd4d960728538829f12a40a75363850649d2032c4a900c94d862e18a1ca4eb193c5fd92750d914d7e1f192cfa59e289a9aec58d0b22177c6b5535b86fe0de49acc19f02a54d5e7528a02a6ab28945018ea514ad4d4e36d829d0dad09c61bf837b058e09c29a8c15900d92ee62f08085177216342658d6b0d6a06aa9a7c01502ba4c9c036516780e2005c8a38d010042215c44591669ee31e7c7b8534d95f62542732c30f1cc94d2e50e83dd11392cde1d48b36a693005c95c534798ea27e29a2c10511353416682858aa3a71e9c301866f1c57474c107499583022fba09fc30f120504f609f813d0e921e2c09f89951e120f5423b8539017e1d240428d6b09461d3c1d0840d08c6064c2f093070b1a38ac0b18f590d2219143b1807d02da1c340ec8305100625b44e98a25147e0cc441c8833155e2a0c308860f18aa4d0e11792ad8206226a68ac513061e34524cad2ad027e04f4127847708f6118c4ca874f089614e43a491130742103405f92b1031e1e2c1e8905b0bb61da415882ab18a63fbc9a18a25142a23a487183dd06622e7490b5343a686438c00a82e50e42087c488890f173a2a0c198835b217342e45065343900622ca96ac0b10081265622683d500d2162c2c88b351d9e16dc70681410bbe176c4ca86c10ca21d3c13183a103a604dc96a8a25147e28cc4f7851307ba229a96ac719121e2d14488884d25aa0c3c1ee8376a63f0dbc4b952ad827e4cac09e8477267a11341ea80690b2203dc9568168a61f2e8c4f752c7a15e28ba956d31b0e9148969638a34a293193416e8652827f04f421d92ad0b6e04fc88b87191222243c8a48b99161a4c3c8bec69b1c6e288a8a4c911121e2e645868757261d383622683d500d201ac2c88f091d9e38f400d91490e0e158471885ef0ca2021c144424b960e342a09fc43b027a04fc9128477255a118c2398e0d049e45f49a1844b0bc214e498f824aa68717845128d7114ba295c360866b18a6180c29c88e9154a0384494807714294cfe3608e70849702fc99f806d165e093c21d8b99173a342c36082f504f20b9412582b91fde0e849a193450662285a9a2c66b202d4d0e1988a129a170054685533f81be1c644888b991a161b04629807ea63f14e407080e900da1c644888b991a161b04795807e9a17340400b8d0b004145f62f0844d07aa01a403585911c7a4c7c00d86c122921944383878d22f92d5e5208a35142e2d5c4f852ad827a04fc9568dd7089611dc7195335842207e2998c1d315c938ce2c584a90a72444c7198e2aa64f1b0413c864ea55b04fc2c6858b244a04f423b8dd70896093c29c91131c561b1405986910c92191403e821123921c240fc821f14fe289452e8a570c2219ac55792aca643180c3d48076a5fb288403b8a10a5d31df4913858a827f04f409f8477247d46fe10b8344827f46fc21d83d5027e162a963c34f146104fe2db813ea37f4aa423b91bea47f4cf4993522789f235aa912c13d0c4546fe99392030a721784958413d8c3e48942318477027a320421d8ddf0e9e1b948df844b0a7210340c783d11e560aac8b287071cf2490c5e6c3e9179946fe22683d500d201ac2c585911e1219348df8e3d016e1c1c0439226a2f73c041bc5075875e0dfa73cc5610162392a629c5fd0506193a46cc5fd04fa194a09ec61f02790b4678484a3010606ac2c681bb017a314c91f41ab82b2058c629806c827b0b44912846308f611dc46c8e790d223c241ea86450a72338409e85b70bba4bf4974413d8b1a061c0598ecf0356157409e871525ee03aa73cc8d9244a11cc23b82d11cf2112c96385389cf3020c226806b247d23669128e790d221ae48bd86b7160223640384e79a44a0b44994846308ee093c990844b0a72444c59a85b7095239e483a85fd0c964cc4277823300da0bdc1725321a65210ec22683d500d2) (ReplayFast.packedGroup 6 0x162416883d508ee14e42eb818f20621c322acc0ef027a1b2c1278dbd01ee1d3c2ac8aa70b1a2084020807f00fa00fc040804511e2057c13f839716661c242b186c90ef24174396872f14c603ac29c92b68ab303dc127813d1b7a03bc36585591c8a008445988f10c42442c44c455981ee093c09e8dbd0ab21b9e887906a8ab316241cc832120d503de30d80ef81de04f4127843b0dce34f407b8fe90ab20b4488785911e1223a403f8081071a1c6c32889110d922e643b487491a15156621d8e570996464c69e85591c8a4e7a7f4c0f7049e04f407786e71a7a10ec7f482d10e9e443c9cf4fe981ee093c09e80ef0dce34f421d814f1fd2443c619864d0ed21d449cf4fe981de03dc127813d0dce34f421d85890e9e0e64190939e81ef187c874824f027a03bc3738d3d0d9611cc07b4d3d9372162467a40f7874203dc168910f11d222cc9d8889885a31c2c2c48d3c81ef10ec72b84cb2326485472b85890b6e3fa41cf827f050a1924036818f01ee0b4497350e981de04f41278dbd0c3e43a26dec31f1b7943a637380ef027a1b2c127843b21d21c2c1cb83991c0a192c0b3917911d2490445950e98dce03bc09e86cb049e10ec87492159c8a03da874c5b7087643a42c48399064203da2acc5591cad175e190838900fe175a874d10f0c9a4b044744fe986420e2447488c51fd2193a72bc591071a194a2acc5890ab233d618f924a8ab3053c2db8cf50e120e7c13f828500da15640c78e2d0bde06ec05e4e458bc20c840b390a125cd1b9e077813d049e10ec553858b0b1a20849dc84a902ca09fc373861f1c8a0e5c18f88e900fe092a722c27f02ca2a9c55f82b31c8a49d42fe906a9c8b0594874824b00e11b9e36580ef027a208413f858d02ca162c254824f0876188c722839716664c2c37382b89c8b2a9c55f82b301ee17f47358e57002d03de47488b324822262077c0f70c3e03ba666c1cf139922de11882e481df22dc07786cb0b6e10ec9218e45142a29446668a029c8b1c6c4888b9917363ffc303820b191b1a944ff4bb994aa29a453048b781ee04f4646831f0d96093c21d93bf0c3e09ec1cb83a1079222da587c71b12222e64923932f0c0d22de91d8a6927650f3e98b8b0e81ef04f41278c8d01de0f3c78a859102be03dc2db831f0876487c45b929707420e5c13d806d08964a9245bc9271242232c5868e4508c74c5c3ab43cf863e10ec9df827b072e0e841e49215222d03be077861f01de04f464686cb049e11cc1e78c8126ba057c18f843b265a1af4140839707b20bdc17286fd03e64e8a1e7c13d063e093c97493bf0e0e09ec81b8bb881df04f49ae815f02ca323418f801b0d96093c21d862308ee11ec2319307079e16dc2ef801705020e5c1d093c7079201b40e9844b01de045c9098137116e28cc9878a3e916f1c6c4888b1f24a64b1c45b90af13d54f1e18f935d02ca0f3c2ef801705020e5c1d0843b242a4f1652893c394d2297290ad28d24290f3e18f843b25d24efc383827b042243441cb821f07420f2494683cf242b48549e0d2ab252d323609e92e50b6e3c5488788e91176323409e92e51e2a443c9e0807f0876320499653c1a5ca3c5488788e9117610ec8578020a513057c1ec4bb9827a0c7c3868bb92782177c3b2847325114f0618f858b277e35ac13d808724614efe2c5858d0996057c03653bda62e2f9a1e7ca5114ae0f3c52e4cf58e1a0c8467a53bba76e01b29dcc13d10424ede1e4874e99eb23a40108cf511894ed63d386030cc24cba9d9ca51142227fc9d8c20b16712d6e64f869516b5434613d81f89bdf281c8aa8a18959b196c5668dee999b082c35290d119994cbe9978a04a75f297450a8a51076e29a29d6cea912214eae9bf8a30a753238431753a5876e37ba380ca4f0e0227fa925c287073d1b2e23b86cb0a7204f49258c2d049e0384074831908964e94876806d0e1e0e5c386827b04fe17fa9d2c3190896186c876806d22fe41aa925c47724954b063488b9b1189492e365853901c203a409e8c2d049e10ec225831921da01b41cb827b04fe4b02646cc8d11891b2e09e824f07aa443c616843b089a01a4365861b0c424b4c4dc924b07424e869468603154a2e6449488f7252e281452c8eef14a5492e18c839703d64df2774cb4d252d1b2e09e8c2d08e6093c1ea910f063210ec9d0861f25a626e49d286cb0b163c242db85d9002e0a041cb83a124964dcc7748a6994d238ea774cc8d14b91b2e616910f089a4b4c03589b9185a1b2c774858aa513005c9448e5705a61bf29d2c24f027a0f5421d8c2d221e4e8496989b908e629dc5dc858b274e07ec9d2870726454e9e3d392a0a74b005c35e831925120b4c37e93a38eca1c329d0c13d185a0f54887843b273e26e4952539f91d201fc040807d04954e768968a94a71f27ec7fd8a3aa6f727e47fd8a2ea49f0fa49275289a512005a9afc6b5241930ce32691490d912c6603e9348879f37bc4938cb9152104f621d813d163230cc3a4874f0f0a0e841e78621217600148fad15513ed0f3e619813d0e9e0f3c20684cb26f61d24397862112ce2cd49c791f4986704f430d8c329c5f021c7175265966a14e2619c13d0c422c64619926c9c6729645028e0d8d362422619c477186614e49ca8c33089604f423b853901d201b40708463163238cc70687110bd6)) (q (ReplayFast.packedGroup 6 0x272c4cd8965142227fc2ce820b0cae1c6c0778911173a334c0118a2e898b19dc47388eb0f82034466a8bff0665008e105871b12222e64303843f0b3a131448b8aaf16aa3d3c48d87ab121e2c345ce80230d5e4f841f693dea7c31f14473867700a645d41869048a7bf379433b88e711d61f143e08033076a105a011c20b0e3624445cc8607087e245c5578b551e9e1c6c48b8aaf1f86183c308890f161a24445cd875909ce069c4de89d51ed2008a669c53d0e9e02fc66953dd81a24f6e1da8336a7b314f42b98f58a7af3c0c43a8442a7ab2e645a68a89248e3d6c61f86ed864e1bb29e9c71b121e2c3448b8aaf1736183c3ac84e7034e3d2a77dc6af1df54a9647092a515a14f4624f807ea79f1a9451053cd94ea286a9e5c30f196631540ce80a714dd4f2653a8a22a78f123431653c191ca24da9ddcb7711c5473e1d491cea7734e8c03644dd89ba139c47c8cb918d94ec6006880488d7158c235855ea74f03a429e53a382ba16329d0c7f71ef14e1e1d7830906f14d8e3ad87570d3645b29a0d3170eb14c3e071836ea61b0fa452f52e788262862038c3ff07fa005403852199e264e0253bd2e7154d01c61ed83fd07fe01c2252c4a514ed01c60388b0124323e32878c5df21e14c2e1cb87090061350e1148d43258f0c1c5588e7e96c32c345b088ab26194b0618f839f05ca059400b47b986421ee295ac27f10414aae22d8438a55316342c5815f093e01b2952c48d0b154a4e98b8d30a15314f48548534a51747f4940c01500e12ed635c8bb4a4f712a435b864ca4eb1ac43e244a5894a0202929c4a500313ffe1f4871b121e2e145868ffea49f2dbc1ce82db05153ffe3ac8fff1156272c4cd896502fa294a925c8b311d2486444c524198da294291ac01902ca164a919d155140548be3888816a43f0edc50a52158e22158a8bfc3e3206545e663989faa21343b418c937ca1d329845bfcb7f14b1417611489f88ab3101c18c82a90ab13fa61ee8a269f9708c499a4def808a01042ae4b0f940e29545148c75157b2ac45984787940208a491a472393f228bc8f58a0a8dfb1e0c39146e7879e296a1c5c1c914d5093e38c9387121d06161e48abc827b0c7c13d839e81df03bc00e842f086204f412781850b150a362ba8bce849f1d3c3a485911e12259c1c5908a830b1bf4077842f086203dc09e801f003a093c21d8def0f0e4d742ef85e10bb62cd471e908b0032019c0c2828d08ee11ec223862104320c0c9468603173223dc08b8233026e0b9434886e706960c1458792af16af31dc50246e7a51a180c4678b2725f21b9c5ab4f838bb2177400c4def81de10bc2c8815f1e121bf421880f7027a093c3c385df0032111c3108dee9ca30c643864defa51a10ec222806d274209dc30183a1072e2e6498588f705720b9c9d586d90d264dca3c3c0ef085e1bf421880f7027a188421d87869a7b28c451e8ba313d92c3e92a900c8f0f4a049498e33069e45b2391c70f0bbe17843bb86bd00311bf630d813c88e7177c5dc8018827b03bc217813d0b1506b68459340827b03bc217801d027a06b42c88f09256906b60778431085e03dc23981ad01de10bc2ed843101ee04f400e85911c7a05bc20f843b088e187c9d380290dfa289c4d389d714ba28d45028a41041207fc2d38c09151e0c5c64846fda4f64dca365c7430cc2399a0d6c0ef027a10bc21880f70359175e505820b13f107ce5288a570cb207ca1e7c3cf0e3104f6077844501de10bc2c8815f277603bc217843101ee04f4239c447255104f6077842f0b22057c09e8f090bbe006423985d68d8703f489c44f389e646e22ebc4310876111c9d381fb088a1af4036827705ee1bf415c876507161c322acd0ed072d13ce985839683e7294452b8fcb0c0504f609e80ef085e10c407b85b70876445c5bb893508c64a2a09ec78701de10bc2c88f0902be093c0f98319088a01b4876839704ee0a9c09e801883e703bc217843101ee10ec30f9243161e493a09ec4f309fe1bf207bcf09029e452400c40ef81de04f4365843b0ab2175c1d080f7277e0f2430d928d1ca103de2eb855901de04f4365824f0b6e3c5488785911e12057c1c5838d01ee0f243a4877f0e461cb43c289670d9207cc3618d3d0bb2005c1728621060534f61e4806d0876112c3108def262e49fc9c785130eae24d45ae8cb910ca3ccc1a9861081ef04f42eb85591e2a3c241d080ef0d9634f407b85df002e2ee494683a10876394631093c124752ee638787831afd03de2eb8559074216dc21d80f717724c5c3ab89351266232c5a6929724b934f678a910f087622ec478861b00424a5c32d92aa8baf1564077813d0d96093c3a785d725ca4efc18f917e8baf10ec78a910f1e12175c2ef8d3d063e394400b4d3d917622cc478861b0042196c373d1090c05175e78a859102be3c242db843b0c36175c18f839704f60a0403680170bb2188422592332756491c4638b0d245d175e78a86e68ab303bc09e824f0ab2175c553858b0b1a20849dc8abf02ca0acc69e870f0ef21df432289669a7b186c2548d3d0bfa4d8a69ec61b20d5175e2ac80ef027a093c69e85d707960f243a4806d0efe1c8c39684cb221e1b267258e2c8baf093c09e8d3d01ee15641d0843b0bae391401088f10cd63e0c30145d7849e04f469e86e7049e04f469e86cb09ee) (ReplayFast.packedGroup 6 0x434aa1dc27b042a46e2a0ec02316ee249ca1d943f14c20e8461f8a55104219f488f8aa70b1a50744625443863e4342a1dd43b287f008c514943f14bd5106003831503ba4d6a1bfc37f07c2054aa1fc61f049e281aa1dc0232876008c5bb892714c2390c3a28183077229541b888e314be25d44ed858b091a2b4431a8c3d0b5a1aa4a1ec1dd201d50ee5538c11118a0a1c18f8dbd073a06d40af94399c0650525bbc02316ee297aa1bc31f073950d616d8398a86712342c7543184ee0e5a8ffc74d1bbe1d245cb8d65031247fa597c20b1e0e2cba9e3c8df278d3c1e5cc8b9d1e0e240aa17c01b01d9008e30f8022a85b32b4190870c98b30c241028c59120550ae80e84bca85319e407793fb0f9a1bc49f14751a3261d42a13c32b17dd50961d18414a847050465954219cd6477c4748e0309564092a0fce37141150760b29414a8370cac29847a995121ea480451ed81b647b293ac22f0c2121ee33e887a8137171c2e485af0136302493a8758a5574aac2c954198786085c18c8344a82f020425754158bfa49eca0a8016a3a3007c2fd91d0a82b1ae462953eb8bf612ac21c8ca31ca54f5e108827d057126e625189b8a4672da42518652a23f17ec255927b176a48d25b4c319223e01b243dc3c305f609fc10b82b880472da443d867900464faa5b4c02327d6008c52e887b0cae280c70192a124c2408450a487b80464fac9eb80ef0046280c9ef887b24661d3c9fd853d142a063c5b4806d07922892919c02327ae03bc9ef93fb142a280c1058a33261a48cc1148307218221045ce852f066521ee07793691e4a28cc2db936901de0a742e485c70b86280c4e989a3282a28941148b3112120c3c42088450d62240c55787c90a2e185443d8456a82b20841e4827f0f7223a46de831f1e560e740b290a2a7af008c9eb93eb94063fec52851df9cd623a42fd91dea7af4f5c9f5541382ce0c845538b53073e50362ee8285002939ae2fe831f1cd54fae0118a03142a082c52e921f27d5253e0be83eb129d4fae4e989a312da4c34677883702f94f5e0118a5d01de280ca068c4f13de4f5c51293eb2535324e02c8a931122324aa08c6af08aa183a649ca6b0a16324a9f5cf2526d14f5ea058efb07b64fac3ad8935127224ec4658b5d11861eac7c48c4f13de149c4e9896d03a2105c1dd8f25147e3d7c3a1805927ae180aa07cf0308854fae9f586911211503601192a0a55726e40b388e8979b21045984b9b9f121ea489b429d8bf612ac955402380460a74a058b9b0cf203bc3a793fb1e4a14f40c7806d07922f32a00ca090b3a27da930d3a701d249825cdd40119692c8638c8911121e24645cd85af0b5a2d3458688c30d5e1ac489b8b20a803008c14e9401281719ec25194098a1e112c26a540180460a742db94010cfa16343628b0727c214f2a03c911122e243c5a693e7155e2c3489b912d27ed500659694010e31501618b889aa80303bc011829d28020fa448b8aaf27ca24445cc8bb712361eac5c287590d22500ca02800524ce05f450454058b6e49a2a01c08f0122106a934c58d1822233429e81ab24d150061f480ef00460a743ac869127d716dc55388211e4a170c9f5429d853a32d29ffd19327fb19e43a753f9802a2c029f6c4db0c1d4f7e33c92118946143c26a50e7854637fc90844c5934e25c450b932f19ba45d4303843f09893bee876831905470e641cb815f27d90a7601193df0b6e0a744a68983136627e438c890f161a0a8c4fb83e914ea1ac438c891b0f5624445cc8fff1a92379430242a38cf2208413f83c9151a1ee444c85fd063e49ec873839d02ca2c0214ec71b053a26fc33c87410c4a1b341f482a327f2015425a85c9137e245c55793e512222e645db890f161a1d6477d8a0b27f710343a753f98b92245c55793f527ca171c535888310de24445cc8bb712361eac33b8a930c0618140e784430842183c30a87550476106a14ec91b0f5619e414e808f012242c214ed3f912222e644858917155e4f945db891b0f562d5414e8de4a7bf4f7c4fc85a9140944de33a9136a7bf4f7c38c493d8bf624f29fcc917155e4fd49f2891117322edc7ffc5c71ffd4f7e48b8aaf27ca24445cc8bb712361eac4878b0d16aa4fe44eb93df14694fe69fc85a9137d4fe64888b991f124f9c48b8aaf27ea4f945db93f78b8e172453585af15254fd611386b10c210a8e48d87ab12222e6415153f3946a11049f8c4c70c054fbe048808d1f414fb613f806ca7d709fc7958a8d12094fa648d87ab07760ce29f3cb990ce6130c30153e5807a00ec30a53e389461352011c02319694f8621d8cc901dd3cbe54988551e5d334e1548942929f16cc4a74023932227fc4b2899b1396008c38c8917121e246c5aa8b0d19a62a943d585c314764f849ef8a2ea7c346ac79286e901dd4f7e2e485c7053a1d643588f4b05473794485429d8b92171c1f58fff0f92242c104829d05461ecc12489250091334e38c8911121e2c3452989ff19a616dc2e18a3b122e2abc4ff93df13fe15944878a83122e2abc114861506ba113c079855ca7bf1d546394fff8b923d2a669cb99145e245c557912d121e2a0c7c489651336272c6698b151ffd4f4e22086730c053ffe114835d034a3d2a669ca2f12ca266c4e5875527a523ae2718faa91cf2e645a68cfc80471b347ff87411322)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c5198db70e9a48ac15b81f300da0f4421d84cd221e42a2165c1d10cb2274c4b680cf0596322c5ad893505de1fb44ab49c190c222aa165c6590d36274c4d1896d0b6e162c24690f311c6239447088cb197224dc47b8a8917621d6436b82cb1e1e270269cc1cd004636ec5908d3925fd36de34d85651e4a14e423d8f59285236dc2c64d398c4a285452b878b1a72415e54c874c9ecb18144ec86029a7328941d1944a98c721ac4e041cd8046188c6dd84db25fe195c11c857b1a724c5ca22905728a2149c0e6871895d314e47b28534839b15ec48889171232318c5748b99155e2e5402a89eb0c062ecc0e680cb08420494221804b0f6e21d2a28c719262e245c4878c631a362c3436b85ab0be2322c517544d9eb214e27b2cf59240534e60118623164236ec97f8657047215ec53d816f289a34e438c8c638d36244448b8b991a362abc5db86050c063b7c36c86d71eca4f945d98bb1040a083415f850700b21ef42108d0d10ea21fc3cb85c90886115c0648c62a89b284c7b589b712a21c6461e8911122e2e6468d8aaf0db23c8c5d88299226a38aaa22ca1314222ba438c53018b1a11ac05b908a9d8309fc3dc4c6388820c1c2898c631732181410689d90f3e040c05787fb1e7605545ae819f126a1d7a631ce911d812ba6488890f11c22c348798c9f091a318a4c8c1670101136e6dd802315d2136c4d189d314ae28545288659132215cc2b68a33245628fc0f984630a2624d457788cb061a18142d589d89323008c26d8a5715d2294432c93170c460134a14930d1155136e011878b26020e843118dbb15d2415c98b804d16424bfc32b82b717220f440368ac109a6443ca268c3d215200a4106871d122e243c48d944514fe2c145578b0d0f5615b401d801101262ecc4c88a3b09b628bc2ea8f4aa89b284432c944ca89f15cc29a544d94221c644879445161a15b46208a0c95d336ec59080230c4a2ba452b930107421e2ca258a990e91512e34d8a15134625b451283e3061229d449a8933106e32e4432884d17622ecc21492d906f202b40f082c50f36208c7f08ceea85324d449b88cb1972346ca144ae996424c0469c92ff0cae2a6401186230e320134a22847d15d14bfe011878b0e922c82574c69b009a1c6c4888917121e2e645578b0d15d229d42b692fe9a734c046dd8b2100461c6c4888b9927c21e2c3a48a7b1532063c29e8d38a893128c8c953019642008c9804d39942634e41d18a22a88b1a6c48889171732346c55794298dae140c574c69b27c22ba2920ca7b0e9d256e4ad89349a73273c4b4899f142628c4511871907c60c24488890f12363c1c4818b0d0f5608147b48d39284936ee6dd802314ae0c9431182390af650a452886590d364c344558935126624dc49d88cb1972238468d87ab0c0618149208dc10c5a1b5c25f8d4909b6083c7d58887101950a60118b210f161f32a03c43b0c15382e0af8e0b16d14d6624d849f08c14bd60718a7a9b772c84011878b0f9a4c5c6dd8adaa3db0f6c87a50579322293a498c93110413b860b3832123d91bb65a686ed0e892c86590802314b62984335911725ce2c840118a61222e3b844f981d10e32244448c8b99172a4f8497a8a430b5228dc82b853ca5eb16a47928a369dc32c845308023222e1c644888b9927c2313c7df4daf9016083a5bfc32b0c0d2dde2968a6e9643008c88b8b7f0e320d3c4cf8969139e501c590442b8bfa07e21f8c18b031a0d1a160c7091b5e4bd2120ca3d069e2902011c61f0046297c2158b77140e16dc4d589db0e36244448b890f1232246c5cc8aaf168a2e5446187ab27c20fc4293853d24863c9429a80bf0742290c2b989f303a2356c4928f5f0bf2049408f81a30582090411f86070c223c0c26f8ee108850fc60118a5f140e2ddc38d891117324f845ce8a3726b228a492289632852490c52a83a1081a311c1f886830a1e123426a53598046297c38d8a3726b2511450c5359a87e2dda768c309075e2b8419882051fc202941389359270d2dde30f8b769bcf029406a43bf877e379a5bbc023140e298421585b714be25d44ed86cd16ee1c7c45f8911122e2e645ce8aaf27c23e247df944713e6313c2b98a19076e082c7688336a88f07442d685af0bf22a4c447850b09be4fb2a22ca07041624441838f06a83b15cc5e75233981247de78291f7151d403e227861499ab1aa480749b98cf626e262cc21903de07ac919442b8046511466a8a290742297c2158a1906121c6c4018911017e2e645ce93e122ea14f45148a190e3624445ce8c0d135625d44ed8a370b4e3162215c023283a511466a83a114be103434180ef085614f407389f30e32074448d87ab2066105a215d445283a10340118cd50d0603bc3a486f109aa123425a942914aa0c9451483a114be0fc651b871912361eac48b8aaf12222c7c4d5897513b6187c50382a5240e16ac7878c090f7a1f74a2387a703fe3c142988903062e2774069842b03a211441f88416a88f10fc2948903062e0c545474cd5a88a50740118cd5283a51141e58aa723261a0c07783c7215133568c9868307960f248b08aa7118a26e41e38cd4a88b5074921c74d0dd21d3a66aca1914aa297c38d891117322a245ce897513b628dc62385ab0f7a187c50c89ab12ea281c921820b087e14bc66a8333061a1e5aa1fcc2d0dd2) (ReplayFast.packedGroup 6 0x1e0476891d18e3224445a691131a8d4516330908c9da33b4401187810dd203bc12793a70b1a1c64466853d1d9e2444487891902d202fc0738be917322d345418b95036a00c430f870906de4ca49a58cfd227f319c4f54ed180461e0437480ef049e1c644888b4d173a21347689113144e285c4b1861f1409444e967908d1e93198498e4ed18d9636de5138a17128f0e8c1848fe68d9716340a086cb211a251a365cfef0d952fa6389846a8f4700649a444c5a1421c246bf424f898a380c5f4815f00461ad433e86790cae093c4108a790b22178472284ab1b121e8c6804d8987fa39ac03f4d478c3e4ca25f4c4c50cf2195c127861f0e3624445a69401211a4ca24a3ca711411250e2c6815911df444c277447d88fa14d2277c9470b191316262894323fe23bc011824f098a250c5f485e10bbe03bc30f92bf282a086c1e980f700fe13bc6a38db689df0f4c35a84ef262a1dda5f4c02312861dc435a87750ef61c1c93b91450ea2193a580c6b5182216349f18b009287008c3c0824f12860f4c26280ef0c3e2fa42ef85e1282a086c07b92bf1a0b502c03f8d0500da351e0ae80df0a6e06442b981d49a0b09e48dc4be9898a502c4a180ef00461ad46088b338b1a2c060d58947a56214f24a1c0230f0223be30f824f00461c6c4a1891110422e7472280f70bc25054459889911e20edc4a3477180d201ac6db475189561dc207bc5fb095603da262c61f09891bce0b38d470f7113160118c81049e1c6c3a8890f1506008c35a8b33098a1ddc1ed8f49259d1316011824f0ea21c6c4888d8901de48440368b3323a2213435a86cd0de6131496994150bfa1784327803104c60f6c9948fef259e0ea41bc44c582de1c6c4878a83122e2abc4888753013a057453c85910b1a16dc2f085db0ed600549c084c50c961c341828b00898b1c6c488938117d20aec48c88c31d56245c5578b9d173218942bd82e5043e4b3c9f286110c2a13a4359845311de1fdc40e8793062a341451a8a0527e61312682d2cf109a2e745a683a90e8a240c64886751da2282a599c71b121e2a0c389934b1fde245c5578911160332444c689f88ea303bc0118b010f024f7c3a84b01849e1c6c4888b9d1b12008c35a92d702be341489f85df2456008c925913f1c8a17842ef86b516661dac1d09261050a3e345808947860e251a930c64f0e160e7a925d41507fe33d2599c0230d6a44fc2ef85e11c8a1dac599828500324ae2682c6b50e0e341493d864f176a163425582870bc2391495c522b80e21dda89fc02300622d440384d898046320401189430d6a3cac10d83d31b1213bc87887750eee178498a92bc89df1ad403587071a0a49ec3279327265212ac3b8922b09dd3626011894307a61ad4795821b00d646e413c8d89227e177c2f092bea27f304401892d31b064bb26c4c6b50e0e1d9493d9329182216340d584ee9287008c35a8f2b04fe2a343278651095211341ed83fd07fe0054925444d8e0e0b44018424f849e11349308e02889b187c127940b089a1bae930806c889b008c12780ef0e3224644618917155e502c35a828f1e561134627940b227e1ad4366853d119a49a459a85b709563aac45788f110ae511a226cf2b189e3bec876827f1d820f6c1fe83ff151a12945808f250e3a241445780fd0452243c541835c869b1c241a3424f8c3e008c89f86b5049e1ba497f871912222d3433d867d1c061bac32b8943069a007c22693290e8a0e84979804f0af23622979c31b01c62a7e1a581fb18790d3697f871904322a7c027857925e612ac59a859103120d32979c44d1b13120c53c8460953f038c97985fb095619542c88d8903122a7a97fc5db0f8d4bce0718911121e2d345a292d3063a057405e858d01e6042c2db9381265215348469250928719ec33e8e0306320f145b4894321d64c3c1a54db7a6be36dc036522b8bc21dea127c61f049d3d267a49378849f48ac9798a1b049e27e2979d22b25e52c862f0858c8ee31dc4590858ca5e7008c89f85a926513d262d48f48a457008c89f86b5063248ac034806702be3bec5b490a107fe4bcc1438a7709564b4a96bc0ef0d6a4d7c036870709464f8c97986f10eed48ae077921100da008c89f86b51e5609fc1e18ec1151a4b4a89fc7810f9941461ff92830032005447e4dbb821601021a6c36f069936de38384a3227d34e62ed856d1bde042c2354b2183560e4c200495781ca27120e6caaf1a361a7c30882bf0db1070e6108c08828741445474023839a008c52d8a5f1356276c590862304721e2c4ab8a550cb21a4c0a18a190e3a42bc61e8b051222245c48789190876083428185090a0e2e7468d8aaf15062e5436c8cf305d6113c21081c3146e110c792886d14861f4661587c4838726ac4ba89db04723d2c78e89f3009a120c2b68c2b1485050e52d8a550d26196452f89ab12ea276c19281f3146e1c644888917123244c45cc8d1b155e4acc62386d90dae33cc548843f05d60bbc28381db041e201c4068877151e1f143e084570286070c1f385c5020a1f424abc9ab13b61f3450c871d12222e649f087490cae29ec82b8c3d0c0605bc51483a325ae02fc26d853d146d136e06489d885974eec87941f38e9a1d241e3840d09a6133459a853c839b008c3118b21039a295c6dd8a1509b627bc69c92ff1722294432c82390f16)) (q (ReplayFast.packedGroup 6 0x274c4d1896d07b60c3c61285b71a6530960118b338f022b6a4c4c67919010a963bd85d70d6a0a9446a4943861e0ebc58b48278b8a29ba3b8ce0324f50a961528a508437089c52e821b2459175e3bd86910c2208a43a8421b8436089c52e8a25075230fc49388430ee111f63898dac8437089c52e8a250046294435a821b0bae11f43bb870707ba0c3c4a183a9169a213484683790cae209a23ec22708fa250e420877196621d4630f8a0288fb089c0118d7114ba2e645a693e1211a195c23e90848baf1ad43bd877512861c1c701864f0c9a49dc3b887508437008c1138a510dd203bc2eb88d5131217846b894150c3e086c9d393eb1603233403f421b8dd21784a0a80ef07a6086c07b8d049313089c52886e9004603bc3788b008baf1ba407786f1144a2e7407b93e30bae1784a0a88e90c3e280c4b188cd1429175e07b80ef0d6a2cca279ca2f14761c6486a8a20877f243c5418917155e2444114830f13110a9695286910ef5093e2299152844f008c15284f3077e50fc113831915961c644888917121e24645cc8b4d11c22abc5a288c30c3e093c2eb85b71d563094755938112e2269c51a8a0527e6144c79985ab240e3a6c5798105152930962f085df0af613941fe9313250629dc95b45d7849e187c113802309e60efc19282a52316008c38c891b0f56244456583710bae1c6448d87ab121e2d1448b8aaf12222e649c08971134e275c51a8a0527e6144c9038e9b18e62bcc348877b07b613c479745d797324afa127c22700460a941278c24844f089c01184f323fe0a941df83191596187c38c891112322e645a68b9527c2313c1b7853d19fa02fc5974227804613cc8ff83bf1596093c36689cb1336259451d8a530e32244448b891917322abc5ca88c327c2187c62789ff245627ac7c485c50b8207442d685af0a7a2a4c05f8a6b023e089c2a48614877f0a94279861f1da20efc0118acb049e175c6124ed1a316008a2ebc71b12222e7458f8b990bae4ed44b889a713ae28d450b8a41140a4fcc8e84c25a3164dca565c5db23510efe0118c250b6e187c38d89191186243c5a28a83122e2abc48884f3159647fc293824f077d309630f802309e62b2c8ff82a506e2093c6128ed08dd70c1c7f344f3854a0dc412780230af61e0492585b70bb61dac89f8325063213cc38c8911122e243c48c891b17322d344708aaf168a230c3d58eab0c3e4dcc2728971134e28d452093f3140a16ac2898f33240e2bcc74d8a9326ce3cba272ce3b187e19847ad802b09860e840c1829f072e302413188810c5e139431a44f38632008c3b2876b0bc2177c37480ef0de21c3499184370032135430f86eb21da09dc279513f8046492c2ed85b70f02093c89f8719122224645cc8b1f173a230c755861f26e6175c4b889a7146a285c52093f3140a47449da45d78e3224445cc85d6a27f008c92585db0b6e1e0412785270e32244448b890f12322abc5418b451186187c1dfc3bf227e2d345cc9247187e2edc2618183169a30fc5cc8f5b053e491c75593d50f7a2834438940e877f2e645298a11139625944ff8a3b248e3e24810820b1e0619cc1df524b80461e0437282a5049e492c9308719257a4dcc011891b0f56245c5578b5512222e6430f878125ae25c44d389d7146a29049f98a05045218544b784531922431c2d587bca5af2e6401192bf9c7600ac2618b4d187e2e647ad829f03060e8433088e106e24a942c5848d0c6a098c0ee82c904de4c2c41183db28061f0295ecaad0e2636b423583fd1cd211745539162a4c30c6430f86e50dd203bc3c08719189e244448c836f17322d345ca897b24c214f405f86cb19fa2cba930caad0e260444235524b8046093c15287810dca187c9258ed106e230922ebcf5b0b52175a925caad0e2636b4038924388ba4846a169162984b1c6c4878a83122e2abc488913f0b16123438d891111c22d345cc9247187e19847ad92a5184a00ac26181830c6a0a7c35489b7287944fe50b8a41140a0c1c4c64ed194a628441db93b29a8f18541a98900965f290463389f08d9744fc51d42a580460a94365824f0c3e351c2db85db0e32243c5418911173a47fc7688b2f0e3224644618eab12222e7458f8b9912aa262c5108a1d143627dc5049337188e47462978d7a965f4e141848b2f19224742597c30914562cbc4fd51d192c627e28d4c71325fe11ac87880310d7a4c0a8bcc5131ecd3b4664091a92485351e1528adb0d97093c8e88d470e32187c36585b7049e1b34488891712322e645a68aaf11864844a0e924a8d97008c152824f0e32187c488891712322e644708aaf172a1b2ca0e8acb0b1612342c693e10a7a02fc95881b50ef61a448bc8ad1227d1b2e5a6884d0d952b2e2ed871300622fa42b28aca97d3176c0dc8be8854b093c01187811da216dc2ed92610e32244448b890f12322e645a68b451186444c9c08eab12e2269c5138a53146a144c9f985ab1202152c30f8315062e114c5028797054a1ef2930c0230f021c644888b4d1a8e3b442db824f0dd203bc36692110c3e313c38c8911122e24645cc8aaf1186492e755924b228a48ae4b289ff245627aa925c95513ee278c915cf89288d484630f871b12222e745cc9247242242341d486610c02357450852119732491c0158a0913764f54510483f8a2620fa768c24f0046) (ReplayFast.packedGroup 6 0x2fa63898be908d634e462980f31d9e195c1ac816f10822e645ce86030c0a136c198463f865a289401192d707ba0c3c0a0911f14661c1c31f877d1b061d3c1d0930125ff4afc979c84f06f54b5e196803114ae29743358a250b1a0504428c30f075242341ee8850a57f3ca451f52bd85d61a7c67b52b7903e3f82955d2551ece284a93dca2318ee27da93bcc0d142145e64fc89fb22f227d2915c4f9095d450e5988a00a1372cc44ff4acb94762a8c4f544f383a227aa196c03115960cb48fc80230b1a162c24684f90c9223bc27946498e2611ac76780b700d2458c22d84ae88ff44c4511432d8062188c565864900460cb42c59261091a1c644888917121e24644708aaf15062e5423f84f3a1361c6448888e109e647fc09f509b8e3224444708b991446288432c8c3122621a4c8a182930c6111fe2c5932b11de14d429e941d010a020c23f80bf0d961f3c8b3922b0e9e0e841a183412136095c10f8a9107ba356c4f65263947a4614879522b891a195c266862d095e107c8c28e3f139e267c3539018a2cf287463389e2a2871c644878b45122e2abc015898b144626ec50d8a21143a494432c843f039a2a445798f4b156a17142a6432d80622b2c3248023265616340a091c91fde49848a183a10e9e195c19683a322cd0cb638d8911173a2e647f78a09143a49449158c3d065a040c05751439fde450c50d8a09253214bc40151438e3624444268fef228548ae4c58a231376286c5108a090cb248aa930c58d0e2611ac5f48ecf2602492e5c8874e97d31c4c5f48daca4573b247b251339cb644cc50951ff8d2643ca8efc18900d92b2e0188acb0c4541ee51189f705e241ea8e8c4a30b152b2e0118acb0c922b6c2c6858b0ec6050432284a30c761c34077874f27f60c1405d83a12116317438d8911109a472489f9143a2860dea8e4d3d90a6946e623591b9021e39a2571c415082e0af40ca8ae2a3730a74020846aa3534fec251864c9693130c9f84acb8046192456580230c921c644878a831222213488f8fef169244fc8a1858d028232cc8b3ca0b22a73244506514387ba44fe50d8c9114392d267f78b48959716346088a790b16128c9fd8a7b0c7e190c0ac815d0676005c1188aca96931c4c2358dad01e62d2288fc58d11de30442c58159094629ec0d54dd39ba612ba707c6bf1c1d447622d9162a1ef1c4c8e450d58032434600b92baa0f741ec4fb506da1b601f2682c48d1c7d303e629934f00fd24c600a92b68ea31e343e346498ea200c4011864914b225c44d389d7144e24c451a8719122e243c48d8d1b155e2d1460786911e461844307830f1b8208bc8368a410a2611542298ab51e6617146828a6aa0db1c4c8368778981f1c6448792ff0de124c63248a27004624c4348871913ae269c4b88917121e2abc541860f089e303c520909388aa114c80c4c0f8aca4c1a498c649144e1d4401192ff0ef629041ed8719061e24444878b9915064f8455189f10ae6313c29d8a17017e19c61d188028c9300c4324871912222d349d58fed259d192601890d1212624c438c86710e0e434484988ef0e12245c55780230d821a440188623182216342c5816302b2128c324916700da303c99a509380461d44849877aa1a3021447746718ea200c4011877907b6434438c891117322edc2d493ab259e26fc33850d180461d443bc90939b0623ba842c453156941b61718be908d645747345019861e450a1ebca9705560f5a7f6c66b21193b468a38c2521193416063866f187a0a6436c4c5d8b1a06cc2354c25802a005c8364acb8636498a09fd255027d24c6363808311dd20fe5a688e10e8a36443168693211a288a3a8c0310f191bc65138a35107e2902374ca592262294a372c71322391a3692d877c8a031e048ff44e596622ac462e44c58e2610046d6444d954e01f21c3c49b00d90a9650d905d1ce5089e11489f48437163429e81b5256100c6011821b2316089c011821b006235c41528a5107fa176c51f8a5d13a615ec226831907261fac916838701de134c34690ed2861113652e8a510cc22854538892720321d42152c2a50dd2380c0af84c4854b0a1435e83fd176a113432842539ae21af41fe8e45284100c61138023043629744e9857b04a600c43848cab154e0a9437486e501de477c52883930fd648b41c3c227070e0c1c50a8c4f0a7a31a44f7439397322d3447084e4870f089c378853d189e02fc30f89ef1406074407e822921263422129c2270046086c52e83fd07fe4a0435d850121e21c1c384922d00460ff41ff92810bae0e4c1838a15154e16342c584a502be0e1c24d806d042a0d148c4825321a10e4e01183fd07fe4a04553858d0b1612940af83870726126c03686f1042a48c4868825306891bc652e8a510cc2285490f93c51fda26622ebc4a9126114061138a5d245a1ba407780230ece1bc4113821b07fa0ffc9408a5d0bae2b2c1828307142a4e9c38685010bfe3094036849b0b1530961e1943a8a0310dc21a850095970ff41ff92810dd2175c5288661154e16342c584a502be0e1c1c9849b00da46e4a1d8211142a487c58b8a028baf12a488f92aa8437089c011821b0f022b2c51f91ff146628944e989a312da30942eb85b707ba33f61878d328baf1e048ff8a330a2643dc2eb4c25844e008c10d8781159628fc8ff8a33144a))) (q (q (ReplayFast.packedGroup 6 0x1a445eb91131fde100479481b528653ca6493892910ca2394788851315a228ea788cad1145d2f7679489348e5b1c441818bdc81371cb4788809b144e28d4530933323d2285c9338e9706ce27c28f4ca270e220d8c5028b3104522114557858d0c2a113c96e409b8e5a3c448f485a9013628da8f4c71106ca16342b589790abd1cb63968f1096fb21940be472da6f21cb42d493888e5b0d8c1b292cf0b521cb2103c20702f9026e50d8959137e263c505830907c616340a08b7d23d2213433986751266026c71b539b8a264e4671b8e9112654e267df8a1b1456282c18483a907c62ebc499884d1ea13c4678893858606331a788cf1126f3289c51a8a61148248e42898eb39d6638da788d2cf270216340a085a9146e0f741878bd307523c429b7c0b3030e03b27cec3670e7533c6530933319e1345681989f31d2e2862396ca35146e0f744f282a517123e72196cd1513e10c0e19683030466361c39685390b1a14d40c380ef14f64e529b6ca1d14563a5c4f353678f563ed29afc20b23653c2e5008a2314263c2c8a15349941a27ec8f58a3aa66f1964508532b98ee27d2993d257146108ce181832d04664c8e3bf8ada84670cb43108232a63b0e8c08d5315946245b492b4233865a08cc30d9245260300144fb8e0d258508ce1968621046536c69f193fa84670cb4181891d046635446d8871108d615ac2c5855b086613d488fc4af00d24dba6a8ca5b262e447a63cc6591aa108ce1968303123a08cc63c8db19b6228a470689f69b633c9c6d88e0d243b0bc44ba89ab27322cc41d283a7108a210c68d81cd10ba46c46a94fd58d36170c3ae4f27940e3f5434d8eb314e936c632b8c9b1d4931e65e68a22923b1e148d548af9b624c02324c91d21810c0e19683030c92188490e864906060cb43108c790ae222bc3358fef17a23c9c84683a9124e232c9f0853b017e2662457ca231402284c7a08657115d4c4e10293b0a3030f749e54e93840a2b8a6e9c141230131e61818649065a374c3878c790c4211ac07992f91d26476e8ed8a269d273fbc5e893ab0cd642349cd892698f30c0c7f78649065a188463c8a27140a285c1148f0b219531e6196862117a23a4c3358c791287286c505894313f13a4e511925514023a4c509530f8c424c2c9d592cf18f319ac310908d124e232c5b5860327a610fc9878a0d061231e2987ccb927ca144c4328317061227d44db85ab13b94c2e51893891435374e19686211ba54b0e9b68a5aa4e70b7c11b526d94b21a6c5304df5944e28d453089f1142e4ccc74b4dd386061924936447b91c238fa181c32d0c420c0c19686490ae249cc6e9847b120b1a1c457c0ef0a6911ee38785eb254610ec077844b088e11ec32b868f056e0ad409d8ce5120a226445788970c0603f418782291bea231a939c3030c924b0c93993171c660d3c88f52ffa62e1a4c52a52c38c920cb496180ef0896111c34782b7056a3394835831b0bd61ca487552c3865a4a8e2b88534a50b16a49c18a1aa45f005c96151b9961e296a88fca4f14024a149e443038606188419643038606192452c92ff1ba6298434d8a27065a1c44502856b08d6156c079844f0c1e2374424911e86074bfc1818dd3865a188419687110ad611ac68c82c10b16117422d8cc30e1a1cbc8dc85fd1ba64a8a8dcd2d512e50c0e32482afa7560d3c8114233865a1c442b5855b08b61174160846b245e17ac386858b237208cc96a86450c96100c1728303055e0ac41a54abd957a31ca981ce3314c14c068e789f8a5ff0cb431092ff0c922964513939106594bfe1968621259e19249c18bcd0cd63ac6846892710864d2c2898eb0979b280409f8bcca5af16a491252bf97122cc209dc0e706ca15d409d5261997a0d727eacfd513f5447e11490b49d9f10ec86c4dad87e6286a62eca2f0d4a28da324c61b0659031e187851310521c148068aaf088210fc30786111b8211541178ab5018e29aa31fca891e1d0cb619680230062317452b8a2514a2196431f91f90b1a162c477848d09f228cc71f88e30c920c3c95f4c5da5ae0cb431f80230d821afc940911f1d9e0cb431f80230d821afc9408031144a295c62e8a3f142a0e8c18486c10d7e4a040c9869113a6268c4b6858d0b1641b40ac84a30c76076403680ef051e47241ee8dad14662a7444d8d670c1e10fc22088d50f2e2e7477a87bc9d9f4b5c196863f00461b0435f92811d9e447e3e687630bd641b6608906c9d9f195c077832d0c7e008c36086bf2502289450a830918ba16340a091c914664afc1ee884f196536b6175822f082a184456e885898bb008c3898c5c9a730f7474b4be981a2136a31fc02300620cb4512857b14ae188c11c863f17d20f7452886590d26274c4d1896d0b16123471f88e311c2210c65c88f70dae141c9308a3f19e60c3c2298d1299ef203c1074c0f8e26496c6d64be994a2196434989d3134625b452e908d075233dc4938929278a2b3495e82ef1196346c472826d16d61b5c71f84bf084613647d58889101e01643d0800d041e0f840a2830d23d12a7608180c9153918fe011858b09464b5c2c68a79182200c4311832d15b618fc6078a7b0e8e05744748be9030e0c6c109834a97d30cb40118a7925ae163451283dd061e0504608911f1466274c4d18a1507463a5c4f78be925fd303e0d58c0f2501) (ReplayFast.packedGroup 6 0xcc441c883310762e745528aaf168a2c9c42d8af30a621f2ca2586050cde20047a5544b841a18040e68f4a89b70e8c28984db107220cc5ce8aa5155e2d1442d8f6515e6169c3e5866f18121f14400c69f0022184226dc3a30612144c1988d5d041a081426d85a7074630245498881151e114c400885d0f961ffc46d86150c1e0044a23c69d14d51ffe43487ff0a96170424c480188a62d7465c880115e61262a20c09b146628fc2898a15061229447b38833118e0e8c1988ef50192365652b89d3134619647b241438192144c2d39175040a136c02c8c091112050a095c09b0d9a3654a238989025625544dd8a25143628749288a0914521c742e18911121e2e645ce8b0d168a3cec2a585ab08aa4274a20830b061a2ebc1f6889aa883262c4dd89550c4a1d04a20917502023d2a84ec3eb2139511e04d812b12aa26ec5128a1b131628749288a2114121c744888917121e2e645ce8aaf15062d147f78ec9185650fe2d3917515e630243e28f718d5249d2095cf71013650fc7f7812aa87f50fca22c30907461c744888b9d06621c7448883090a56240aa1fc09b142a0c2451f8513120622a47b3883310b2274c4d1896d0d9a169c18483a3066203247648d5d0a26258c10682051e1e30244168a8f139a114c2f9854a9ee3026c5198a0b0e3a0c24488890314561c744888b9d06120e8c198890f1506263c4ac86cd280204643ecc51f0e3a24445ce8c0d12361eac5cc83a306123c848ba820518ca1f644158ccd01a936569678f710c4a365408c809b0af650fc8a986250d9a0c241d192db0e3a16a44888971134e275c5cc8b9d06623b2406494418b4e45d477c8f64a87f28cc51a8959137e282c1d4871d0612248c4888b9d109a16bc19783310b5a0a843cf8c090ff61f7c40d944101aa50a605082709ee33654967811901363dc4a149152a87b3fbc432542986124b6c2d48c9114813dc65198a3512b226fc5158a0b145e1c7470883a9061224443338669173a240c2d783310a3e3aba6cac09b259e36549898a349b2b3dc46ca91538b52285a6cac3091b293dc62d489f09b2b16a41d18fe314b904ae8a98a148137026c181812b1b29345651b8d15145104ae388856b0abe1cec2c58de107aa3cfc0958dc792f216326cac09b06061cb4a148f7101361c5c6ca943b143a49444f1869b0b86371c66d543b8d3629d449a89371276210c65c8d1b0f565004a1d895d1386264ca07830f1b823c8c1d283a718ae2192a1dc69b14ea24e4461893516ba144c65c869b0b863cec755854b153650ce22a90849b2b288c4b4899f1462495451e89ed246e074471b893512722d7443288c30b4e152c18a83170bf236542298793224550a6181809b0e5a3dc44f9809b14b628dc5218ff783a2276c4ba8a2920661cf407e884710862e5442e85a7024613c420b91af1fed3c061f18a751e0232ca396c5770b1637843965421827e24ca6dfc8431fde282c1528c55183a03cc6df540f990a279aa00ca2b0e7a279281cca43145227cc7ab830f20721cf29f9c56b0abd4f2650e925127914fc69f5874f03120f429f5c4cd0d154216842861097bb0c241f18a7517ba4c8a9f1c3e3264d4ed652189751356276c4f98a19276a296a9b6c7851bbd026e04d878515b54c8e9b68a0ca17328ac50589e5208b3ed45c4912a9ee34c8c04d4a9da08a2a6c6e490b907463a5c4f389af153a3d9c43288591066213c2d384f11eba3dc465953df8fea054a6e4cdc914554afe4f99033140e4afc7c84ac9946a2b2450b53d983a227029eacd41144627dc324c3b704520bc43244d419a8242329e5cb31140937ae6f5841898cb147c63253c99442170c57753c58f1237629dac3a30612144c0e88e9717f20f841ef883310762e745a288c310b6365420e8a6b05de3c3a9d9c22d15c54ec61b38736a4e3249c4908b0d24e23d5c4325389945628dc5058ed393ca0f8c7db8ed3175d4e1650583a925c23d9c490468d8912122c81e84fd0d194d9e0c881af03a93d461d48f50a6270f7451589e51f2231865c4873d861e3182396c3d5090210cc27a846081371cf43968a27146a296404d8ac9142e0d8c1b28a0513e20f74942d2bf235d2b2651383a31a7227c41b3908281371cb451a809b144e1cf438783030e7615dc4f88ac9270a47a61ee830f03a229644eb897114822a8c07e884710862e5442e85a70246454420b84f11fef012c1d28f8a9593289c50b8d3914691cb639e872d15920d8c9424ac99592026c38783031b852b262d48ac89e532ff44f34ac98e7a286c51889e5075219ac3a2892b925a1eac5fe472d8e7a1cb42d48a1b141628c49858a7306ce24b41ee936713c91cb62d4892b0a821cf42bd8a1b12b2263c5058a31075219ac53983090e5a249c4f288cb106e21947fb8b6b0c061094989492b8e7a026c38783030b52286c4ac89bf131e28ac5058a31075229cc18492bd124e24ac4968dc3119620dc43288c30f5627945b5851d0a3e320c61081d1041a08143c987cb1a1a32842fc473d81361e0c74e870f060635642b583db1592289c51a8a410a260c3c382884915462cc439e4ac981361e0c74e870f15920c0c6ac856b0e6e0f6c3488bd71e520d8c8f45379861e40e459851e9a226249c490884319724d2c152851312020c3c63989f69e53026c3c18e9d15921af41818d590ad6)) (q (ReplayFast.packedGroup 6 0x1a7c3028203113525fe196922c92871dfc3e6432d82560cb45048a1d143626ec4aa9251013616dc4a18a2312fe28a434d83e90ebe24d45ae8cb91e7650cc2a54be3956a18424bfc943144625fc4fb92cf0efe1f345108693179b1964469497f8e1e286c542877f0b52289a4a1c91d259d1bf649a8b5d1e750cb60958be30dfa250c04d85b7065a290c51e9363126a210c59889fb036250ea196ccfd0256026c5f186fd128625fc1968e310b6e2f347938d9b18760d94758865723521c2c2fe85fb12e603647164eb19faa48726cdcb0f25fe242267ec12b01362f8c37e89430b6e2f340d88c3ba8763fdc4f94bcd94b650849b1497f8a2616dc50c8fef1d2a507a196c6fd1286026c2db832d036230ec96b8e3292871bf404d85b70e1e177c2f089430efe25fc5068a3d0f9a28ec349865911a62a144fd497f9b362a148da8513179a30d44d7897f13be431415d8cfc9cef22a446a8f331bbf2ad45484d9b8a2626dc4c38a131f1a0aec67e89f5186a37644f04943813617842ef870f0dfa16dc2d48a4113ae269c50b8d0114b2144c15d8cfd1286281267ec2f116622114423884316aa2abc434885d15e624346138d9a92872dd42bb91e913e11bf604d85b70dfa250c48e8a19141a507c2898dde928716dc19681b11286298477e8a04928723ac18792210a26219449a875b1f7d0cb62d48a41065a298237ec09b0b6e1c3c2ef85e10dfa24744a889b7130e28347c6894307b63fbc69946fda2a6026c3c1870f1b1616dc73b861b0dfa290450289f10a26414c59846fd8bbe17843c1870f1b161d4c2db8eb112861bf400a801707ba222c01a885719fa4732758d1d508020b5475886570df12f8e04d812b14162f8c7a1891d146e0f8c51885b7224e50ec0d8905c9e87026c51a8a370b6e38dc49a884326262cc40d889f897c71c3c7a18a35123a1dfc51887cd145e1a4c32c8be311a618844fc4be387ba2f8c39b89e528020d8c42189f910ba46ba7a1cf430e1e4c4c9c1857716e93d0e73b93129d4f43cc623849684e72a0c5a28c2b2182152c116889a825709cc5198a3f144a04ac18489a313a625b42db8ea69d6b05740c84ddfa87a24d26dfc73503961cfa676ccb122552f7664389f2953b005400c8dde92871e0c35e877684e704ac54e894304e52b36117822d255909ce51185b7143a286c4dd8955131609ca564d38b12c5250e0958a9d159a0c944a18005159206c62bb804d0c4239b42f781bb0362372a564c325276a4f8c34d8bdc928704ac54e8acd128616dc6768ac9147a29041d1877f1d4a37644fd4ac987461c3c1928ac90efe36fc6ec83a31d4a26cc4a6898304e536fe1928dd91e152b2656490830aee369a676c12b153a2b342db83251b7e0c247ee8ced135e25fc753c3dd1a6536fe1ee932297472dc45d14ced87462e8a566c5b7064a28c45668a3707c638dc9c4893512761eac6df4acd928628d4566877f19d9377e00b88fc99e333bc19882051d6933b66ec8ea713f1338e3498a2e953b04ac4a18a9d143a289c50d8ce314521e141928ddf1fde4f22671ca270e1e177c2f0914719c60f6c6908e7713c52a760958f43128616dc1928a9d000a33b467887851bb133c6520939b14c133b61848cf10f0a40e43a68bcb074224d449d88650f56144ca074a9d8256250c7a18e770f0617842ef870f19da1c3c18483a3153a47344f38ce307b63ce254ec513153943e61d1830917f2258c4ef4a9d8af60c241928f6710b21f2c1ee8a9c99db0c244f88d0107463ce435e8cec9e87250c51a8f43159a1e141928dd900093d0e3878785159a42e47a189f8a1731e1430e93b09cef186c2bb8d58959b0c941ee90b892871d049678e770b52177c1848943064a2b349898a310e824c2c33592af261e15dc6ec804d08761da4243848b21f24b862688510959b263c4ac8a2b14620c941d4938525c228bc49389290cb61a4c46588e51c7e2b341368c6510da26d430152719a1a17e24a1c741259e250c73bc5a9061216dc2bd8a37137e28ac4ac8e371cee0f8c26385af126a24cc4328b4d109a147c92f8297028230242c887f509ee054c0c985ee928749c42f083250b521e0c38786b50eee4c4c20082d50c361be432b8dd9128549c61848741289649c488954518a3a114c6b1544b86121d048898927124220dc42188652896144c9c0544b8f060c944b191791bb250029a7cf0f208319bc820412b81362894192812a8ddb00a43765331809a4cc293cc75324f1383e0b18e0ea12f17ec84b4bab861a2eaa97fc6cd25fd348e3898d22a41f0d640828103241d3cbea018f2e9af72d646bd4c939d56324a685c0191a15382e705806ca19b02448664e0f9c1e4d3a0b6d41d02d92dee22a8b7aa0f300a483c524f8632493a99ed33d0a6946f618c91bca0370c6480d4c25803230922acc06b0ab14b7638892dca297005c8a551b78bb6162a04ac309012931561838c54975714645d54d898d823622722ce45154d41d61849074a35b0c6c8d6517f856e46da72ac5fd1ca923ae1b8917e897312e44754fab89723eaa8eac77323a944ee18c913aa14f10bc853544195263024535822b151d2c9e14c82a10f3a17d436e44db811e024420e412b8256026c5198a15288216ac26d422b8d3e08ac30844db8c4a15ec52b83a3061228cc51f851313a6268c4b684db0192) (ReplayFast.packedGroup 6 0xabe66d8bc10a2603341578ba911f62c8c1c585c30d3616ac5d188bf1d561752591cb5916462eda5d1c8cb102a2edc5d18bff9eaa26ca5d1c8430a26170c34d8ba31a210e2e2898ba912ea276c50382f11a42217447c838b0b8217145ff869f14d630bc2f88d5297ff0bc460386db0cae17d4858438b85e2348445f820b0a262ea42d58bff0d3e1a746928cdd0f2241043678a93071617e2692c8c711a22d1440c854b0c1a090a5ffc5ab05e2348447c820b0a262ea46038f230db63444337850708a62a4c60487b117fe204c45488d51e9e09247998a6b01f601225ffc9030fe22ffa690c20b0a262ea4465889f102a20dc3c88d7b269e09240678d2491f72f042898cdb17520cb4066871711f622fc47c8d211ae6170c34d85ab1d56175454d8d57129135ce11c8513175225d44ed89f3019e07446b985c10b8a3ac434f8a6b0f8a1ebc02581250fd63f3e5cc934e9d63144c5d48f23200a19bc2d585c50b8230243e282eb1bd717c436d4d7393e603f46abcd571fb63cca47dc23911962d745db8d211ae6170c79d869b0a262d7465c8af30c1e37ac75588fb1dbd37ae65c90849ae7276c38089f299b72f04066832d19b6280452d8d73126a45b493c4c9383a23d7c6494d738416273c4b488cb108632e43039411087e209a66dc32d019a2f0491b85ab14b6336c42e88bf126a0cb4066923714b642744cf896922da1d7c3578d2113da07446418f5f0766324a690c6210e5b06c43964cdb939e25a4289884316ba152c5d1c45517452f0619680cd14562f0451b4c07a02633725e0ca310d36170c4df895919b624d44218cb9176650445d1c453104d25ae0238122904f0c1c1f4920e819b0abc38b80c70efe1d2482b86570e820cb41b880cd1cb628345058a13104e234c4fa48279cb6284c4a88987136e28446ec89e103a2030c42e88f922663c8c36b82ef05d6141c2d58f2f01e30f9c68640c381fa144c46587ed16ba32e43018d09190e413c308843f0186209a066c2af0e2e031c3bf874920ae195c196857b17821dfc078895d1386264c51e8a3b230a4d248f58dd913ce0744380885d11f21b6436b82ef05d616ac3a68d0d07420332380c7ed106e3c72078cbc106e2301c42e88bf11c623e4078896a8c6334845d183db0b6e3a72078c77f01e234f428385090126144c5d485f70be216ac3a683a10e021a4c8f586d91a222534177845300b21f044448823092e18c480e861111aa2e64175826f000e3d9269ecd530dae1a4c4ff40f18a262ea43bf85a70b561d341d080f097930bac36c40f184721c3c6ec8bc905de0bac0784ba9807a00e401d88a281e3136c07880cf03a2320c5d48a930f62328402585f9024a41443f480fb168a3cca078c94901e227ac34990510dad25ae3bf874d074225ac6b98a0092d71c3c6ec89ed1a7a34842db896a980f232c41b877f0c0614bc603874c97831dfc4ac898f146228bc3498bc10e46217447c86d90dae0bbc1758dd913ca3724183874d0742320c1f38d0d03022e9c6094bc19972210c3f68a2b137e2564517869319e62a44391845508a637644f28c2b14de07440608d08855f486c1968bc1055e290451a8971134e275c9368eb097830cb438b80c706e215ec6f58a41146a25c44d389d714b2144c81c8a53251a3f3c34988e311f23c8c36c86d705de0bac28390510b8a16ac68887c100b2114c4118889092e18c4137901d000e18445e08f64a0a316ac686503994f236246808ff787fe3f727e7ccb9106e1fb44658a5913ae25c4529925d1f9e33cc21d8a051e3a113c31089f10aee3fca6c4cd890642059c8504fdd82ca33d47ea4deb865a16a46f54fd5810617847b6844c9f8b15dc7cec6211f393db625592349bd737ac5184d898d820a146c485fb095619527a1c60f1dfa11543e8886c9e4f0ff48284efd8c1e3c8c22984429bd70edc515898f137e256453992bd124e232c5b582051bd53ac652c851314c248e42d58d1108a63ac22eac5131a22115447c89350b4e42742ea87c51f8a3022758c757126a232c80588652082169c86f4deb9972210c1838c2b10ca147428f889b0f2e183c34e87c8865b1c5c063832d1b871e14869497f89521adc7148ad501010cb690d832d12fe3efc9c085a9076e263c4df8959060e2f4c1f48b7d023616bc49a851d0a3e366e41b8cf09ac7210c5ae8c2b21820d649a1854a92ff25fc5304d338eb61d5c1ed86911cd52df618383e916f933f630d8dc288e70c1c432432d8e2e031c3878bb90f0643c419685e108e64342196c78317723a741ff832d1a0130ee7b68a7092ff290451a8971134e275c91c83e9060e34ca196c78317723a7494183ff25dd0b4e9128a36818f0cb451280c7147e297c9b48a330a262dec71b893510862d742a5845307c6274c4b6830f241d08ce130825d05a608da095c1d10e7a312468440c7865a04ac50a8a3312fe29748f78a57147e30ec2db82330b8a16dc2898a251346274c4b6830f07ba1c1441488490f562394598873d140627bc1b080c714a233f40718a7b0be61d3c1d08343009a37aa67eccfd063a0c6c60888e8818f1a4c32c8ad304ce031a61dc32d025628545198a2512fe29748f78a571346274c4b68c3b147d33f61a391d1081930ee289830f10ce20a4a288d6310d22a9455784550b4e3ccc2d5810502062ad4a2086110cde)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10222eacd7b2325093e38882498e1a15ac078410986ce15bc3888da681e30c7c1908e4b095603dc8128a7a819b32fc3ac40658e2e031c066806501e217549c040f180ca4e0403280f11476290c38b80c7019a0c6448e83c7147a19649c783e9247a22ac0fd8c7a81e301940668717018e4e0448e80f1155617ec17040f1923a17f456240658e2e031c03280f1049e0424124937b146d042606680f1123a1c5c0638c2f0211184e5308fa91ae5093e06680f1123a019438b80c70632093c0848959137e28dc62e8a2f146a184c3308935126616b42d788cb169a23843a291371e220e843de923d10e207ec4da8608849f1c3c3c18d8a82130334078891d00ca15ec08485a90a2625c45309239134e294c5e98fa916f62bbc49a893316ba23842d3854b0c5a114c24b90c7110904262d4851312e2298491c89d7134e294c5e98aef0cca198c49a893316ba152c2d5824e81e3019438b80c7019a04242ea928d01e22c645188a2f13f22c8e34988d2963303c40328717018e033408485d516324eaa4b5c96b14a500b6016892496334a349b985a912d71a4c4698a0481e303344b58b1901e246b24b5c0cd06c6019438b80c702121754946870f063228c45178a350d2618845ba88e70aee1fac46a88f713ca2a4436c81d1043e0b9c12f8dc912d52c66066836300ca1c5c063831901e248f41a382171a4e493c0348165022e4dbc0e98dca81e31c5c06380cd00ca042438785d5251a0e84078432d954e4aa445d40f18a264dfc9b9869316ea15dc5918ba90b5216ac4eb89f103a20cb406182eb05de217447c841701e21b5a2eac3c71911042608485d48e672d5c52c41098212019438b80c7019a0f1c8d68c2d0e66195c4dcca5b140e4bfc46947338212033438b80c7078e019400d8319185a195c5c8937d03f607ac87a83db18f62c62084c1090bab0b4c61b82d30f1216a49bf85ab24da25c4530923913ae269c2ea8dd90e6504260328717018e033418c83c7021232b45eb89b89633170c58c4bd780ca04242ff8717018e03341e3831906c648f41a38217249e4aa40d8936e82131c5c06380cd078e019418c810902ce1ee4386924f20360aa43a587270689042638b80c7019a0f1c0328319021226e64dc815f26fa2da610c82b518592c6698b875e93730c64927839d00d6019c669910882131c5c06383c7063248f410b8d27249e30b426984cd02ca162c6f58e2c80cb1c5c06380cd0632019448e893102121c3c6c4878317ae38a487885e1257524c618c85fd050e2c6490586b7002e05941ce89b921d904260668065123a1c5c063831902121c1c49887711c5e019438b80c7019a0c6448e81090e0e24c453b8771037a0b44887477182ce1bcc70585928b1f04147994109819a019438b80c706322c646ab877102ce29dc2c781091c622da48928b6e9c6343bc6bdc4a3221d35ce53089091409355e38b80c7019a019458c831906c621ec3b88a771aae48f4877867b0946395a6abc167063204246ab83431c0a20826abc167017a0454553410981b2042405e47718e2e031c0668065163224743b892d296331ae4142920a8ee312ac06680650e2e031c784877092ff07444f94771803210243b880691df524c6714897f00fe2c62032c717018e033418c80650e1e36247148943207229e462c8fd5126131666c4801725063f72032c717018e033403287070bf617f4170878905a62a1461bc5a926052da60b3831921da0d0425180bd022a164a2c7ccd304320acc3dc42e186320f1c6ab8ec11bfe01fc6bd40658e2e031c066831900ca0a1c2c781f916d208d416f82e11b392da638b80c7063248f41e183c5152e38c4410458f8e2e031c0668065158a0a1c0fd8213042a31645b48657099a2b54718858f02ca428c6de83a1260630ce61b8744958b0a1c00d8319078e43d48d6839d02be29ec9be930518b1019638b80c7019a0c645558e4d00ca0d141a5836526de0e745b78285224a1022032d0ed0786128c6b9906b02ce2b142c980651865393638b80c70632393410c8cd3056a0acc98283969c9b1c5c0638319042e35cc8358167158a208403285ef18663814705c4a321d92b16562868e9ae712ac6b9868f09a630447848deb9c9a17ba6b9c4ab1dc92aae18c83c70f9a35cc55583449af701f42044d73863235cc10c82b5260a37fa6b9c2171aaf30b433f8e0a889b17842264d27a1da01b40af924e9a4b2e241ae4d218766343266dd029051533161f282eb083505563fd8154985f1c3c5dc878321e216a45d18d00980f114c3074bc199721fb46e080fd151e472c091473396ba1ccc07e89f0974717843c8c3ff0ef11cb61838bf883d307a411b440f916a16d2196c6d91a4e1072124c70f17721e0c8788f27153a178474e40cd865a033412489b7130e25445068a0b142628642898f6b0b86344420785ab0ba9103e229845512a226dc5ae8cb91e762ad45d842af91f21b6c1758fff126a23e445f840f0bf1092619682af019a2f0412489350e5a23e42d58a430b8e172451e869b1e46264c4e1895d0f7637aa396ca3d16ca290a124ca3d14861a6c4c989c312ba232c40a88371972410439689fb04160bc43c88fc30c0e092421f93dd152630243d88a8f00920c34662472d8472188439689c312ba1c044f348fb839217e2207c75f081e1b6a1c5c3e924f1) (ReplayFast.packedGroup 6 0x3cfe46586090656219233ec27f0cfa193a70cc0691c313c4634a81be9dcb3b2c50341d78d2a19640dfc62d27821d62089c11303ae06fa758c019002e10da74ac087010a494c2c54abf8e1a208455f8e7b8d021d3a58bcb1727f1395e1ff83fd25060064726c0151a024fe4010866b11a519261ff83fd07b63e349418019002a34049fc86490041301631083671809392e18f92c1072e0e7c15892889b7736ec4f84e31893e1352717ca61142e281493683071c5b08a40664e0d860e3a525dfc321177d382e1f48307044f08a41134dc59b8a1d6a6fac2fd054e0ac41cb41cb839628626ebcaa7050209dc954807e9b8728a4511834f144d36ee1a789ec9b7304440b28aa719ea01f2088c083010a3db204dc0650e22043c2ed809b0ad64c1c2af844f08ba330c3bf87831af239a41fe8d8908fa2a9c348928d0222042430788d512d64a949b9496b92d629626bcc085155a0ffc7ee91f8923b19ac52d4563a20e28622abc9651336272c54a4437808a01042b142278d360332087c10f013616dc1138437123a155c6bc4d8b94c22da46bdccbd179535e68118bcb126a210c5b485a91b1534ae95f8a2896d34f2c5134557844e10dc03287110c3a15ac58e443780ca043c04d85d90b6e089c3888b690f0a155c3a687491b262e5c0c48591095e007400f84371a552da65b48bdf24ce491400290ab1cf627da5efc61d1ae52da68118df5179624ec3d585a91af5155e9b68226849f00148a3410f844e186c032856b021e1c446e1873b049e0c6402d83650e1a2da422e845b053a30bca1686130bfe16dc2ee801703de155c1d090ed0a1e3cfc21d8bdf14d229522abc31926fa057c68a429d86321c346e3804502ce1dc42ee8557002a02f41a08d14849f089c6e1810f053a184c12792a69a9712bc2c54d15a86a0e72112ca17044a281214ec0650ad61c44113861b0e76043c1b48dc30d9a371c14e85b71af2392c19081670216158405e844f017e34545038d4b14313456a0983db0c4a34542d4875b13f2427c5054d798bf612ac7c186b921490a766eb855f053a36ea68aca3512e2285c50289d724760c1c11484411cfe21045cc8b9d19ba3b2476e8ef8849f16a49bd410f844e01940878a371af21e147bb410f821e019438882270c3a15ac58e8d731af250b43c28c2f0b6e17642ee8c93063e005c118870d05f207bc12d8047049d31e63308a10849f34545e5410f80ca1c44113861d0ad62c7411c8d731b8e35e43c2810f049e16dc2ee8c9328260f6c3ad85a918f1324e72581111b71093e1278aa71bdd043e3668a3512e227c450b89d7134e0c1c1f487011e7222fc49a83a107660ed408785b7213a1d7c3578c92821f157c1278def021e504c53b82db0f712f7e5ef8deb8e8a19849b948c593e223145294dcb874240b26e3c31f1f59345649a87ed07d231e42d489f1142e0744067812498f3279451a8a0b076e046a121c21f03f6096a113c2271a2a090c63c8a292066296c503928513e531e668a8243009e0194113809b0bba17642db871122fa4c0449a8843197e1a6c6d983e3069e347c981844f0ad61584267811122b22fd400d870d12e632b439787cc899f122424384cf0a21090e68a822700ca1c442b78c791452491452d8a0727322c3c1b28b3105e208a41d085eb0e7621044228b9916aa2abc9f0861504860a7422781fb1cf2480263cc0650ade3454113809b0b6e1c448be893510864c041b2873b18f232fe8a18a2298f30c948be893311c224d465c884311961a6c6d98dad07c62ecc893803d197e426c32c8ad318f2181489a826720f23aca65fc5eb197d36b66d6905d224d32fe65f8bb29b6724244fb4db186ca36ca6c5cdad05493456113809b0b6e0194388856b16ea042498a8d1522fa24d44218cb91fde2ecc227856101e645aa6bdcdad13ca282c7da8a1a9ae70d9c6d94d578c0a181c32b843b1b6134fe470865915a618141339079120533fe60a8a0a997f113c2b0810b00824f8449e4bcd87da3432124c8a1238d089e032856b044e09241698bcd0b52184a5e6c2270f1201943888ac4844f09240328711285a15ac12480650e22089c61785b70bba04442b0844f197e30dc5e64cbf847230dc51b897513b6296c4f992ff16ea183c50c88d511b62e745ca8f1c986f118c49a8cb9262e183a617cdc70abd2da6243843119fd0d7e65d8c6c844f09240328227146e042493f4227849201941af822716d22f3652d8a0714aa4bfc5e64b698b6e1c4465f8c3706320f1c6178b69068932fe1b28c37a62e118c4998bd70a5a24ec3d583e9280624dc68d8935106e232c3c38659265631dc3028603060e3b244c189d897af24244ff42278e22156c22d8e4b17ae089c617c3c71c412f5e3888365044f089c50c8a5b140e29545abd2ff23d5089e1f4855f01e62d5c60a822706b92d5e98b8d3e86bf042403241e58db21b5c17784d9092e2224412901d15b207941af4b53a66e284a462c3e927b12266219858a849f156c2af843312f2164a124c249049e0b4a124c5a904910b5e16b825e8de70adc1ec424980ca2d5c981871104921c2c44c81670baa2d4c1ce940d0de522662fe85fb134a226470688c496af0194388824f0f122c662b58ac58c421cd2555d0570e91093e0328711049e1c2c2fd85fd0ad6392c0b385d50f721bcc1cc82850bba)) (q (ReplayFast.packedGroup 6 0x34962c58087010635ac2774ceb969a23845fd929715a236425fdca5921e6294a5e0d08d13ee4084504499d94ba280c512899d14292c1632c8b04974732cc5134b5181c217fa59bc31f00852c5e9408d0127762b42580ca510cc229724ccca5d142a487c4cc49a59a023e341db8e6091673f4c4b148a3a23e162a3b8d1cd218a04ac8a345ff8632101c1e182a9073916d66c38a588863062c53141e5a07a133a065c5df0bc2006205dc0bb0f061dfc38780cb03ca10c42da85db0ace30bc7ce8d348b6b02ec3bf80cb03ca10c43c1870f0ae2290452c8a530d26275c4b8928d1a6a39347ce8a170a6a27c421d925d1ace231c467845308aa2b745418b950c2230ac59780c114dd10c63878d891b8e22cc2eb8d0083cb032c05d87830efe1c3c0f285db0ace2e4c8018d79086230bc372845b051a3b847348def07fa0a0418f83971c32352a218c70f1b12371c2eb8e68881716bc6328c0883cb15c406580bb0f061dfc38781e51b12371c459840b16020edc2eb8015184a00644c08307008a133c3108b16881702ec3bf80cb0e1e1e0c0f28dc7116636242b88319051a39343868e290b6a005461291cd218a4fe44d2888b10ae03f411488d316a20d7434f835b07ce1c0c1888313114507962b883710af64a34205828d1f3a10c40f289ff221628420f2c69311a627d40f283b7060e1dc2218ca1320422802205d42d0ae20dc42bd84310a6a111c9468535087617fc30188cf172a07944f58a3b09e63e8c68441e58c062e6447b8aa51252231c54188df15ba1a4c9d28a6919e62a4471f86d91e462b4c76f8a0d12a2102c2298455156a07922ffc9cf12d227b451e8a130042074407e83b7060e07648098a7113320f941f389270182210c5ae8f3f113644e428e903b14dd10c69468571063239343868b370ae22e8c2ff84310a692e8e02781d903de2e8c4ef89fb13fe074407e89910fd6235447b811f19e634f405f844f0a06389c2034ba38452234c34f869312ca272c4f58a3b01fa2d441ad835d0e060c4c1f388a39136228a5a8c99110812cde94689cf12d227b451e8a4f140203f41148991108223541ad835d240e185418983e70622226a4c8cb99202d175e2ef86bf0952175c2c985fb13212c064598d89089a3e342fd85df0d7e175a4c0c015003200fa0c5c1d3031614e2459c0851fa91dc66758998889b362422688b31f1a059c5a8468d840a31922dac5df0ee20202065c68d01960c0c38785750e760d9c05d87830a4e1dfc08c828d25f216d48ed468d81961c3c3468567185d1a36065870f0ae21a3472687e092570f748a347e1a89a1632346c57101960c0c05d87830e1e013c727868c86474fe4752914685af007400f83231c5109261248bfb05ad032e05d87830efe1c3c06587e1051a15d450b8f9d23b522d613c82f505c91f8614685750232149c7ce92f90b6b3fbc7858bd107520f74752866b14e625344c188511a82249c05388cb10ca16d421286028b6b0ea403b899910a2249c0b98d9a81971c3c05d877f0f0616dc2ed85df0bc21da45e085270af6032c51389f114820f740e8873d166e30d40958847064a147c4618f5f030216d406b87e11169032e6c38d25125625544c589bb143a278c8a381d1130228242d68a73124e24b45808ba311962d743d580cb01821e7410286031e062a2a4c0c5710bd62602495c571075224ac75289df1c9a3ec2692c66b1b0d2f0638780bb0efe1e0c2db85db1cae15c46928239251a2f04802ca2707ba2cda5e0cd871fde3ec44aa898b143a28844f18a090d2607441db8999274a51440608bc1124d3ec684689271602232c05f8ec59f7a14ea72bcd251c9b15c45ba4d8793da28f45118c6198c22ff2692d28d1a4a34d6946896a9a4b349494f869311a627dc4ef892b92564232692c9ed144632fc5c48bfc97473fbc493892d106e1eac8028eb681771c3c56280ba966f289c4f88a17208a2902580cfef124e24b441b87ab0c9334d475b40bb8f2a02ec3878b0117462aac6c48dc7166e19240308d01002a4fe400c8f8d22160082324cb3701762c04555870f0f2a34943ba86bf0c9134962ef8648966f1c3c05d8b011b8e36245558ba30f2a0c6471491b5166e1ddc03086911c992cde6c48ba31a4a2cdc3ba4d258d221afc72b4b3787b6176c2ef90c5239a00549fc81d101fa008417882291a4a106a580cd870f2a02ec3878b0120d60c0c2f08ec50bbe1ddc9c68b369d8b1c3c58087951b0e4be48ed8fef0a4e15ec1ed85710e723ec47858369023219ac96f809527aa05cc050819d1d8941ae39a873720bb15d41b44b019b0e1e5405d870f0bd62c0459bc7790eee01842f086c11a0200549fc8019166e451a580c0bb0e1e17ac6c387950ae21cd418185e10ee610044c0c5350a722604964493d927a2c0282bc1d101fa414e1839012a09f15d4840503986c65062809c35917124762482caa317123e4205dc7950e1e02ec2ba8905001f003c29a49058aea241205dc70f017632b42b88905920a1cd2802c3b7065d3ffe85f839a995b07cc3a6800f217e14f205dc70f195a1c3405a80bb1fb92b162b88ac49fbb4d7429e4b518bbe2d427edce7314452c860b28b2087e30fc40e94fad9582443a7c1c08300fa0c8466d4f7780ba285a7b6ca3d24aa152a66dccdb073d3d565218a19225627ca7a7d3491479) (ReplayFast.packedGroup 6 0xad405f848d0e420a3c1cb91891222245c48c83fd047223845ca92530d96299461e81d9041e201c406881b0f6a012c5638a3d024227b2563c693039a09bc3194a65985a162c46684cd282d13560c280bb09aa294452b865914ca2974349858b0b1a2a9c246815f15a2238c4658fbd2151299605d8a1514a2295c32c89d312da16348e4858b154e35e40af843b088e35ac5639193166e135c3728397147e0f6c18386030d26231c6b38a8308a6483a3b9c3ff02ca40a2376c78d0ef513560c2858d02be2a9c854843b251e2a9c2c6815f215210ec6bc91931d5a1d3a19ed1cd067a4312090c0fd02410ec65df86ec830b135478a844b088e10ec0c280bb0762294452b86590bc2480c3b98a25272a20ec5328a5c90774fec5c8868b1a6e203a26ac185189e0ec405d89ef0a7a02fc26a80bb144a176c0958a3e89ab02ec5288a570d2614f405f8c4f119a27bc9d386591ae2274c2bd83fd063220ec52e8687072623dc36b8503162e0e7c1cb858909aa43b258bc277050201b471888e8907702ec6b883fd0bb628fc87a826303a234249d487ea830b061478a844b088e10ec05d83b1142a294452b86590bb628fc4d1896d0af61dcc51283090c0640343498d67118e2e6428f851d08aa237c47b8e3f0c5e3c8c74684968ee717842ef910f11d2352c1d091932785061605d83b1142a294452b8659030a02ec5288a25061216dc99e853d0ae602fc59a89ef091a0e8c0e88331107220ec5ce88e51186216c31685f90da610720c2c0bb076229440c280bb14ae35c41fe86930176295c32c8a5d0ee6487c87082630dd91dce5df910f0642059c131848d073218d41d088e5125230fa0c2c0bb1ae20ff450a85db147e14d429e91c90ae602fc2c8818513de4fac0e8874f07420c1c5d38d08876317842ef80bb0a4e15ec1d886910ed21a343b980cb002a005c01088bb160a2c5c9968ad78a0e20fe4da8ad71f551dce1d8876d0bc2177c41f8773088e112c78a8591188a01fc18d870d03de06b454fd0ed1a951dce41f85db0b6e0ec43b4868d0e3224644618eab1222313c3b986910af614f405f8a9f166a12346754a9f863240ea41fc3b105ba1da434687730d22149c2bd883f177e2a7a41fc3b10ed21a3441f8d0588764a3a41fc3b10ed21a3434885270af620fc54fc719251e244448b84c3155e183c210844310da220454f8bfb89c23eaa54fc8e1169a4a3431692fd17f520fe1d882dd0ee61bb629a853d0ae63d647ff468d83e61d243a68fd3056e1a2a1d8c5e10bbe1bb41d880cb002a005c01088bb0cb21c644888b9911c2180c21d853d1a0a2cd21dec68d1ecd0ec61d883bd063a2334070843b0896480c0ae806d251e203e9fd840d22e10ef6376880f251a0ec42f083bd088e4e54901807f21160c6c54f480f87621bb42f081f30eca0ef46a09202877b0ec437685db0a7a2cd4a0e848d017e0c942db85270e42244448c88e1172a1b2c8b392630d860ef2374c4331c911b0e32c812b13d90ef6390890f168a24445cc86031e06130c40743b18dda20fc87183b10876112c9ca92030a72057423b847900da4a3c2ed80bb0e3a0db49098911121e4a645cc8a832376180c32b874f0e920e8415882b305561dac79082e504c2087c36189de8763027400e85df0b6e14f459a84af096a13346c985271fde1c649478911123200ac5a6890311861094755844310da21c437492970b5e1ef41d883bd14111ba637489a723c6285a6dbcb4d1781364e6c9874e907f1bb42f0883f0876480c71e908b17221d3c947483f8dda14f48548b35031e2e44246874f251a1c64488883f1b6d361e31190dc9af301a422590a88ddb17842ef85db1b0e032c00a8017239a008445d865922621c64488891917322e54301843b0dda507429e8c6921891bb621d8b990bc2177c00b8015019622ec4458f8d15121bb46808b370a7a42a40348d789b0f17842ef83fd1b0e0c647cf90ed1a960e5c13b8d269f3f176ca0e83191f3e0ff42db857b089614f405f903d8e3224644618eab20771c6448c8b9512222cbc1c986caa027036c29bc5730a6d361e05d8f9f251a0ff43c687770e12404c81d8d87206140ee0b3815f215210ec601501380d2112c818816721513e7e7cf8749185a1d3c3b291930796112ca1690a89f3f0ff42ed85270cae1a1c5c88f9f064a507487a8b5f04ee0a040b3806d00fe12d420f916f017e1c8448c8b95101e1b2a7eec2392311203e3908919172a245c5578d1b12222e643018c3d088621d44078fd5147a3f5463389ec9fab1a4c54886d905323eea7cfc5e10bbe3e7c7e984af2326443c6a5807e9fa7112c2668fb1a39216427cfc01d088e42a27cec66b10a13e4e2eb8ff725013cfe33e88209dd330442c5858d0946056470181aa978703f47fc8bc282c7058c2c94ad590163eea2ebc6bf09522b542eb4ee198ca240a730c681276d395e173841c94ef1d943b4876b0bc2362453b8dc70196010c38690e705a219fc3288591071a1d3a727ca3d0e7a27b2713c3e714dd37be96c8f931905366e20092e89747285c51383dd1f3e2e8a66acc3f0cc22b4431a818319a9269600b89a4958f0e34563874e9b231c641c989109b0f3f746bcc5df02be063c2c88d15019612ba6a5c31f002e0a0494183969a833114845924b1c7934f638c8ee91221167650b859d1409))) (q (q (ReplayFast.packedGroup 6 0x2ec214843b030a06ac090816d1c8a07c422586c11abe1c1c75681c39c1e16320c2c1ab02da006c214843b024202ec2c6906d1c8a438c47780b30a72159423c8184835710a421d81210bbe05b42f080151b1206ac05d85db038607c42da8c030cd640120e1d0e302d906ae09085df02da178400a8d890bb616dc00d84290176438c0d58fef08761c7460189110cae2e743a780ef074206140e184791edd070e48d87ab1232230c50988ed13c106161b68185035728545128a3f13de0f7482241859806195c3a783a122e608cc85d87e123e905b609081851c2a02ec21481850896111c21d812102da06ac7fb807d0d0e019c0f8824901d60eac0e14249824210a422381ab00fa05b47fb8185017615cc4ce824883e3295c52e866b14ed070e2258687051e0c0c0c9843b0e32244448b890f17322d345ce8d1b155e2a0c5a281f10d22184410f803b03861b0c4a384790a711b0e01d8fef17a24d3411489fb1366277c3618a00928f084412ec36d04b91a1e9a8858c84930c0c225843b0ae6255c0f2806d009a251c38d8911173207c43488249017e2712124c71b122e2abc4888b991fde4e5c30388031e8a0ebc99741f199923caa0d5c16d017610a4223843b024206ac9cf85fd002e0a0c3608aa30c9d06ae6c48c5904924a020b6c0bb0852061422584470876048456d858d0d0e05940ac807d03660c0c0368a7b0bfa1d3c0d58fef07420ac415987630e1a07c40b68f5906da14e412c85651e1642ec8fa93570fc31c64488890f173a2a0c6ae934b04161cf44ef416d860616342b989c502da157c05f81e5100601349aa4687830a1634214844b0876048405d832302be255c0c487e10e9e195c2b28c03142a28941ee8ba6864701b47308168830b02ec09084290876111c0c283230bc2177c34386c100fe314c551c657180629de50a8a2526422972191c5e10bbe362462c8d71049334048888020830b02ec2ed8121085217842ef843b030a29dc58b836d158e14e423c8aa30ed21b04124874d1e160e841914ac7817e42fc3a78657158d2a8e223843b1546285451288e918a60f7432b8ba7a112485a551cfef0e32243c5418ba7239a43144958aa2974f01fc7568c52962f02ec2ed842914ee04840c2843b01de11dc32b8539017e2b1e601812a94ef048422385e10bbe176c2b9895714f61d24077876903ca314c01f45d78bae3fdc00a41c39fde29644b889d7144e29044f88a1717863c8c0e1499d8e2637424a3c99d14ad20ee1b68258885310a409080bb14f230442c5858d0946378441d941d274e2334792853d00da02fc4a3898509de01f42fe831b042a09f41818461246207e4242821f04a243ac934869114fe04aa4c2c0bb02ca0cf619e9280928f020c6c48168907710a412646c39786353a343c5e10bbe35c468091471f1a3094708442988521a1c2ed81210d8650749d388cd0a7a2cd425584a31bc21ba403685e10bbe048405d8d870dda35c4680871912222d3476846ed80fe09e42fe831b1f951b0e2ed84290a7a02fc29a857301760c0210dcfef0436459c8328b2e885317842ef85db0b6e048405d8d8918b235c40658015239a222c42b81211b12071e38c8919172a243c5a28a830a6a14f42b980bf218a321c72e8d090a3e10a44c28455038e29ba343c5db024202ec29a853d0ae6061459a84a308f64e9c53d93fa88f702fc180c3010257289451f812b13dd0c0638c8919172a459c4a3821b93c2319c506418594ee2aaa090c0bb030a048423d821b14a2295c343843b08960c0432c8a5d0d2638ec46393c70b151a1e05d821b024211ec51280bb189e27bc792853d147e135605f812a8437086c0c2812108f6112c6828301a72a16342c593251075086e05d830102420614277821b09a90f0e5298e3f14b10c0623d8c4f064a04840c280bb0b1a13bc792853d0b1623346928193017e12341e187070e121c844888917123223845578b9522ce1b2c93186c30d0e30f431a81fb04c61bb411c923123120c0420646ed8c6a0b240ee8293041e4f9471f86a7100e273c3e24687922224644708b950c5a1b2a23dc0bb02421a1c5128a1508f64e540c2858d138a05044f783a307ba37ba343c6871a0a11ea343c47b02424e5421d81850176163429c858b1a4a271423c84771ad64fc4042806702d2006c38c890f06da08dc5419299238e32fc857909a89ab47e4376447b830a09321e1d1f9036a1df2180c069093e01f40b4424da89e3f02090c4d5030a0484180824d089610ec05d8a5114ae196418c858b283a4efc6b589ef101e1b9405f8a3f18ce42243f54301824213540c280bb189e27bc5288a570cb23c9429e858b147e02fc2468c6708f61faa090c4d5030a04841e1824d8d0e112c8768447063202ec2c592e5277e299425784f904f608546af82b921de1c1c126830087871354090843b1d5a30b2196c3fd2861048609086870176061426a8c4f0632162c2c688cd1bc2059438c891111c20cb403583c314ca494ca0b922b095e09ec10a8d5f09ea43bc15c87071b0e0936126933494cb375c831432d8b1a05942c58de1091a14f479288cd251a313c18c80bb0d8a126c9ac8d87065a4a0c00b82310426375c0fc878d0e0e1de2196d2a9065a38fc01041218176061426a8c4f06320c941b8858d078e30b4792853d0b16059432b93eb055a) (ReplayFast.packedGroup 6 0x1dac2ed80bb00621ad4129816900fe17f40c242538226045c0958501035a0f4c21d940b1c0601b413c82b903f61e9a10dd0e312ae50e403f41d3a8161bbc17b941500da01fc4ab81d502d106b60958447087617842ef85db0b6e02ec08981170c4a14042bd82531b1231642eb844d1a02473442b803511161c7418383b7121e2464601880316722d14339867503023e041028c0911022a3c63284530ffd06161b683d30e32244448c8b4d173a2e5410d80bf0322162432a914905b2195c0c28bc1265105a60ae8f988257513c09585db017611ec29e412b8bc2177c2db80bb022600c408b82531b1231642eb80cb1302011438e8485090e246428185731186307c862412181760c6487684070bfe1dcc1a38217042a059c0e9836f007e01045724117822e048405d81130062162c2c6941d025635ac042808706024e5429c84791b364e546b580850896044c05d870902d20dbc1a6897b211505a66b58087010a05a40ae92cb042606b20b4c06d02d2085c17d801b22190c0605d8117283a04842c5812b1ad61b94089850d0a02489c225848d064a00c41b8831925ca4efc87681d9042a0a3c1a59189017e14cc11c82fb0df6195c19e8a3f13de319c4c887ea8257045ca0e81210b1a02ec08985010a7a3c9405f83010d7a1aec4c2812a8603045c29e80bf1e4a507405d81130a0204ac090811706e214f405f8f25274e2334a0e858b091a0c9405d811300621404180850d1d2a126c27a8081090a01b487681d9042a09ec027828f05f60ae411c8657067a25b44e98a5114ba28fc4f78c670fd62d3447085ad19a90cf638e891112322e644708b95165e1b2c95286350d5209bc7ad8daf103d0c062c681650a7a02fc792941d01760c041fe833c860316340b283190a7a02fc79288cd283a162c08980bb067a299412890ed009e143c9ac848484a30c646eb8a6505f222dc9e890ec838f01345724117817604840e3858d0282045c21d81130a020c0208bc1c7088e048408985010176045c91386bd0d76164c55381651349045e09081c7087602ec08985010062162c2c68d6b09ea05940af850d0dca045c1d88f5904a20f6c1ec8a1514ba28fc82b89ee87b31c74488890f12322e645418b95261238ec3d38a110d960cac5654251a77e4b9413d831f02260e5c15b82b104a10ec62b981ab091202fc026923b07622854580830713310ec638d89111732491a125d21f1bde27ba0d5c1d30ae606aa119c5731fe5071e1268121822604842ef85e1002a092c35e8f15038e112c901910f24ca057403682f70466398a1c9c04d04b50dae50a8a251e82280a0e3c1130bbe178409080150496112c901815d00da0bdc0e38f150d7a4994238847726361bfa140c71d0b3a36dc488424b824223341254115822a02f2125c5df0242178400a81c70176176c09090130226140429e80bf0255071e00e81130a02059c887832107fa0e6470c84ae824317842ef81130a0202ec0e3843b1e2e071c09085df0bc2112c223807f153e4e5418d80bb24065074845824b0359071e2f085df0502032c00b88571116177c2f085db239a02ec6b885b7038d0a06090853d017e313c2ed80bb0b6e044c280857b050204ae095871d122224645a68b950d962cbc8a29166850302fc1fe8319207a274c5288a5d147e27bc63383930fd507c67558392824317842ef81130a0202ec090843b03e23c5a09ec3fd027907c609092030282111c03f8113087602ec28081f105020c061808a2514ba2c0442843019fde2e8c38e8911173221346018e3b0e86399a140d2031eb2044c35e85e10bbe14046a5815f0de60f6417b82519cc614e20f8c1212406111c03f8f150ae649942b981130d7a17842ef85db0a0202ec1fe8d4b02be0a0437983d92096392c07782f704621bec1b5847514c504862f085df0226140405d81211ae2032c680801711763e340e1c661082506ae998836b0271061612c890705c905b65ff89b68243176c05d8535215214f42b980bf217e061c1808591091a14f405f85350ae6044c05d850107fa34541d8830504c60484580899882431c74488891911c22e5459786cb0cc218d2089c121030a044c0b690db25d905b6214844b02da044c09081850356094405d86c103e2070a128c2330d1d06ae00d906d0355044e05d8429030a05b422584470242385436186ed04a21a443a88ff700fa1a1c2fe85eb0636019c13e82150e261dbc0fc9231043e01e408985b5028229fc5128f9d14b91d46214816d030a1bb405d8121088e112c3618e1508761f82128c42902da06143768121088e112c3618e15087602ec3f08ff700fa1a1c3a883030bfa0c6c033827d042a2a5c1a2834b03f248c4299825103c91f869408b071a151bb6090844708961b0c70a80831b121b0403f8c5306361a3c15a81ad0b191b0e05d93fb081a507453d833b01d20c6c1a5824b868e0926109836e830b05b4214844b0242176c2ef85e1030a0c7407080150d82438c08a80bd0b1205740368e7104670adc15a8ce4835703849fd840d21c6075475a8a7a830b17842ef816d0852112c223843b024202ec0c281ab049635c20d5c1210852111c225816d030a17842ef80bb0d8201fc629831b0d1e0adc15a90eb0dda461a0c2d3fb0f9a0cec3b285ea82db06140d5816d02424bb40d590db02d907c63838d5e830b)) (q (ReplayFast.packedGroup 6 0x2a4c4488a6b0a1623ea0fec959137e263c5178a0b146a0edc38e89231222243c48d86690cce2e745a287ab0b5e1e7c3e08c090fbe20c40fe89010a960c34185824b88a62a3a0fec7030a3e3194197833103fa0354124c1d11399070e4878b45243105765198a2f1cbe28d2098ca33145e282c0e18a34825b01c404d812d02ba16dc03885db147e28cc2898a5714a21a4c688844f018e06145cc86590b52180c3028a5d087607ec098421b8a3e1c0c713920e825b176c03885b70e32244448b89191732346c55788c31d5604b44ae8a2b147628f48c291bb0b5633cc5828f230cb210fc28386d908ae0bbc8ee412d80e216dc38c891911863aac4878b45122e2abc4888b1f02ba0c9415d81ad0a262d647898f331f2a04b452785ab15e6169c101c453020a040ca20889b0cde074e1018c3c825b01c42ed8719121e2d142db815d064a06b4789844f1222074c2d48a59025a080609f8a22825b17842ef83fd06320f1c5af8c2d1a960cb43a681670cae349c3b28021187a11140fd812c83a701c438c890f168a16dc0ae8325035a3ccc7898911163e2d64289891911863aac48b8aaf03572bcc0d54131878e04b43b2874c825b0ff418c85df00e20f1c5af8171285a0d143a7815f01da04c409692e1090506b638c8917155e346c4888b99145e28c432c913118621a4c5488efd18ee1b6489a887505de33da0d5c4531bbd057603885db02ba294450a80c706e2295c3498071146616dc2ed8a3f0b56144c15d857b1a2202ec0c2c6930a263444229845513a625b473b40bb94ae196434989d312da2e644708d951512311c00380590f822224411826f017505a60b4889b14d60994787416988aa30ac081889b14d6079c1008f0e82bb01c42db85db0af6044a0a1cab50a99044e15d8719121e04ac08992ab1445044e38c891911863aac48b8aaf1a3624445cc890f0226282c508898712a2396c99b8a09141a44cc3088f23180e16ac17791352465044e38c891911863aac4878b45122e2abc4888b9d1732044c5178965133628ec51092770b560e8c18481431005044e38c891911863aac4878a83122e2abc68d81130e3224445ce8b99121e44c4618815d132628745f483091dc505765a285131f2a3ccc2d5810313b104ae38c891911863aac4878b451506245c557891117320aec0908a31133e25a492a8a3d149e284c2d585a715e62a243e88c0882431c6448c88c31d56243c5a28917155e346c4888b990242282c508898712a2396c99b8a0d226618447918c0721ca16ac22a8f3305de1eec89a8c0902022a3a090c7191232230c755890f168a24445cc8121145e25944cd8a3b0b56144c7898f33208211542d384531812155c08087f1151d048638c891911863aac4878a83122e2abc68d8113022f1c6448b8aaf12222e6432c8c311512311c864843f022a46146798b050b56141c604887708ad045689882050e3224445cc86592192311c5448c3106e2243c5a288e10a263e547898f330b5627646048101103622047a5826f0d2e02ea089c98f145642bc3498f42817718cc5fd860280e3045c08a81130d6a3ba40958a7900e2507486292ed002e304405d92811cd2011458191cd0a023404445803510ae00c40b481d10e3a244448d8b4d0f5604848a3908d0b5e3e442d68ecd15260f7c650412180e2507408b811502261ad4774812b25da29e400b8c111cd20114581858d281620840af8985017e0482038c11714f204ac08a81130d6a3ba47c685011a0202ec940858d02821c74488884d00e2451c495925e80e3045c53c80bb0256045408986b51dd24a042808d011f1a0edc9768c11002e0c1c734871d12222e7419880bf065e07ec01f88a10062163479f815f0e0e06ac3be825d00e104ae08a8113022e1ad46c48083281602ec608858d256204aca0e84ef0a7206140ae818900fe17ac18d834d04920d2a095c12b022a16340a081171822044c6c480830a0202ec5128a5d07ba086c125412b8256044c08a858d022e304435a8d890876020c958940b0a721c740c2891102ba2e6403f8cc9282904ae08b8d89010613bc08ac5e10bbe176c2db80bb022600c408b86b50a0204ac08a8d71019639a46808017130239240b490c501ce15cc0c5813682d3005c4c081d10e3a244448c891b1732230c3d585f90a06121487d843b0c06195c3a18e571cc5045608b8d89025602ec089803128161ad4280941d022a074c03380e9274e14e423886f70dfe35f432b82e706de387c99483a11246289448f8a02822b04aca0e85db022e044ca0586b50eca17ac0b4844700fe0c740708539030a057408a41859c0601b417b8e6282d317ac6c485db0a7a24f43748b34825705a40958447087602ec08985010bc2177c2ed8d711f1a00546808017239a0c1c42b803511161c7460187a7122219cc33a82050816240a0b4c113017600c408b940b0d6a06140e989570226045c35a940b017600c40c281d30a0206b41e9812b088e17840ea836d02d201fca0a865704a635f417c823108ea097a129c28106d5074e701806d05ee1be20c2c76b022614040d683d30256111c2f085df0bb6045c35a80bb03a6086c0ea8185144a28fc129816911d2505414188b70cae0daa129c113088e086c05d89ef0d6a380c73184d50a7106162f08113022e04ac223821b03aa14040d683d303a6) (ReplayFast.packedGroup 6 0x244458f8b59121e2d1454181428227150438c89171a361a4c76f8aaf0a26243c5a28af31f2a244458f8b590576044c2e287a114d6222417b8fcf141102ee0d582bb006215ec6c4812b14a20b9450a8a570d26274c4d1896d0cb202ec2e285c114d63f3c47b86d70db20bbc82840bb94ae1a4c1b885131a2202ec0c242e586320f1c53240bb8b5602ea16ec5c514d617c49a98f0e825706ac1fe8d890a2601c415d857b0e32244448b890f17322c7c5578b4516b23e54172869105ba43d40958af306d6272c5278a110b8a4d3c535436b8e32245c557891117322c7c5ac8513121e2d147ca8c0715e62e742e28377139e284c3e490c706d50dde2e285130e32243c5a28f95122e346c76f807514d6203438c89171a363b7c5578911163e2d6463a8dc1069b1c6448d87ab122e346c4888b9922624d3c593820e85cb144c38c890f168a3e544888b1f16b2246c3d58917155e346c5ce8b991b120ff401880710af61df43848aa714ca0e841e383cb079216346eb91610282136c03f81d9025617141a682e514260c1c1b5c5ab287d0d367a98a1085cb0aec6798a910a92226c10f8bab05ca0b9c899412b8a8204aa0d5c031166606aa19ec721122e243c5578a83180e406217bc6930e32244448b88e1155e33cc6038543097a240c1369404835701c451982f7143600c418181ab0b8226fc4c789590a82021c38c890f150650041ee9019054a107c230804d0b160c066f091f085ef0aec03880311b120ff417b81d3945e28c43498a33131e26fc38c81ad0cb2245c4878c031a362abc5418f4283570c040388a330a820aec0d5807123de26240e9430180e228cc01883fd05ee28c46c48a2f0d262c2c1fe82f7146226fc4ac8a330e32245c4878aaf15062d14548814388a6115410d814285ef1af43c0877a85b3246c3d585a7050313c414042738b821714289871d1222243c48d8b1f109a2d143d58b591f2a13c4a0187bf14d61f143fd815304e60c3c74782b9874a105414883768503500c3dd8a93074a1052139c71d12361eac48b8d1b1446169c5498b270cde30f2101c3a51525032e9d19164806301c404d85e10bbe00c400b80cb002a01c495c80311ae2177c2f085db239a005c0658015040600840388a9d23de42b47c64203819617842ef8015002e01c454e87191116215c2ed91cd0b6e243c5a28f331e2600d42d5810308aa114c0828a6f0e32245c55785a70406097634f861083e31c644878b451e26144c48b8aaf15e6080c799403180e216dc2ed80311b12031c0f8857b0c4a097413241c383861c62132ca2b146a286c1d483dd0e3a0c3c9f48911121e246c5a6884d15062d143d5829706f20dec73981e11eea2b8a12ec7191222243c48c81c3163e2a0c461803d270211542298b591d56406496741f18062262401881f1050217f42fd807f00e216dc2ed82bb006236240638719121e2d1448c88c31d56090c48d87ab1506245c68d8911163e2e6404e8265007a09cc4ae8a3d0b560f741878b311b1a08b43068f23288a474c12e84210cde2a2a139c0710b6e176c15d80311b12031c755827304850a060f8826500e216dc2ed82bb006236240638719121e2d1448c88c31d56090c48d87ab150624445cc86c1050225742d583dd166239cc1169445141a46a432b825c850301c42db85db057600c46c480c70e32243c5a2891911863aac1218a8312222c7c139cb59007a424a132c0710b6e176c15d80311b12031c38c890f168a24644618eab0486246c3d58a83122e2abc4888b9d17323db4789895d13260f745988e730b5608b4129860f0ba6097630286031a92130c7154253861e0f743e58f5d1e961a743074243a4a2255450e854b0a9a040c082889b062232420f8c0311b12176c03880c7057616dc0d5ca2b1462286c0b4c98f137e25641ee830f0e42243c5418b451ce60d641168103020a226c872854b0d3a147480c412d963e2d6428981aa806301c404d812d0bb601c40188169018e07c49c08071145628748f78a0d1fde0e8c38e83dd1fc624444878a8713ce2e745419179009a303486082f9048507c62ed807102d2031c2db857b03e2094c38c890f0b521bc2129c959137e263c5178a1b146a1c74125c3a91222243c5a6884d168a16bc84686690cce302412489030a960c5c18a824a84931fd4381851f18ca09b49ad41f18bb601c40b480c7025a0aec2db91ef03a6144c38e890f03e22d144b289cb1442284479983dd020609ca0f8c0710b6e04b42ed8169018e47bc0e986cd1222243c48c88c31d562d14789845308aa144c7ca8b1f16b22a0c5cc82bb03e2406450441f18b56094a0e9c6cd12b2263c5178a1b14161c74184891112060c241d1871d12222e741988c0d12361eac5cc890f12c62a241de87d9105609220b4c12d00e2462c9508071025a462c2ed938100e204b48c585b70af605a438c83fd063207f42898911121e24645cc8b1f168a230c5ac8f131e663e5475581d303e24dca0e9c2bb14a616ac623845502060414535889b152619940e941fd937e28bc6c88a3482d31c7403885b7025a1b348c581fd0b5204b48c580710b6e1b340fe8911163e2d644878b451e26144c7ca891911863aac7998a830576294c50b845508a609740818105156a05a212ec45308aa0c34185889b151e072444685a71f1d094e6238a8900b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce00e911c825b01c40858a3300620b9450a80bb195628fc5998307025a1fbc41c8ec900e228cc52b8d8914a21a4c0438aa713a6268c4b680830cb247ac78e911d22c627bc2c6807f089e15b40a08d4b19e6359c2af83a111ba03cc6778bab13b104b608580bb147e2abc096410b8e3224445a680310266042c03881c30d8207f405d938108fa0c0c16a87130106092c129908d0cae505437d82511a762fca129c90f150624445cc86c108fa0c0c16a82df07b61c4c994830f06b203cc581855f08da119c12d91c503f6302a125c071259d07f601881c30d82042c09980bb1abe1c4c4ae89c31482469450e41c3838604cc35e80710176042c9c0847d07b61c64038803103fa15ec0f687131222245c4878b4d155e2a0c88989d712e2294c187890321960d640798b030abe113c2b6860f13e21a9c07c917683fb289c5fb911283db25644df8a35143628bc1d4871d061e244448793e91246213454186670cd23e141bd410b826600c459981c30d820c0c0fe871308fa0f6c16f82d50502042c0f68719061e2a1c488890f14022e64541835901e62c0c2af846d08ce15b412d824b24ad07b6085803102662ccc0e186c103fa11f41ed82df05aa0a0438981ed04a2032c45c92eb094600c41818719121e2a0c4888b9d0e260c3c598835901e62c0c2af825f0ada43e49fd89f483db00c4360847d05aa0b7c1ed8713060617f438685eb060a07b438d8911173a4d3448d87ab121e2a0c48b8aaf28061c4c15d8b311ce60d6401d80f31606157c227825308da096c4fa410b806204cc59981c30d820c0c0fe847d05be0b5438980710e32245c48c8aaf172a096412880cb11724bac6f084a307aa042c69d8b0282170c0c2278615045227dc12f855f091603cc08580471832278a12fc56d08da097c9fd836c84b3020c04385fd18a6195c61e870d0bd607ec7a291c304b201341b642818e2601c41818a1b061e1c745438911121e27e45cc8a8306b203cc581855f0ada119c236825f04b60db4125c1fb1aad07f601881331666070c05d86c100e20c0c5158a1d0e3224445cc891b0f560f74187890f15060d5c125825103fa087c54389fb05020a0c45c92eb05730f546f0830122021202141c0cb0ece2b6a140c6c10b1622d425193b881971b043be82db01950946608807e84970f744e1895d0106021c2fe828318a6459432b816f0c0630f42208d49288a2b543de41fd810e226423041c3806204cc0e18713057601c40fe8a31133e25a451183dd061e1c645438911121e246c426890315061eac7ed8359045a03cc782855f105616340a0856d057227b41798fc683fb04cc0e1803106061c4c03881fd145e2884187871907ba2a1c487891b13fe2a0c3d5835706b2087c0798b030abe22642c6856d08da27ac2798e9708362844173825b04264b120fec719038600c448b8aaf0e26020c679844f160634ec8b141c3826602ec50e8a3b00e228ac38c8917155e24444708b99230a264c4ae857b061e370429689030a2e1e5c4428a3d230a498c58284d91d4d04ce05d807107fa04cc0e186bd08fa4e020e1c13307fa02ec018807121ee4e02099c71d122e2abc099812d87fa11f43488031154e1c4c096413380620b9409980bb1666362415d857b138628ec5068a3d230a045e58285f1022d04ce03880311666362405d8a2b145e28c43898aa70d261c7448b8aaf025b183c227808322c502ee03880bb254201c405d857b025a04cc2d485130a820aec4eb8971134e289c18783dd0e3a2444487891b109a2a0c5a287ab1b1a0d6409584f1045a040c44d81c30b8206ae3e287bf0b4e1fec6048f79057104ce2a08959137e263c51a8a1b07ba1c741d490cf04960992096c0bb026604b46c4807126e616a42898719121e2d1448b8aaf15e64f944888b1f16b22e641fe80310d7a2a9c15d89d7025629ac31f8a171e1e162c74d8251140904b605d80711b1204cc01883fd05761e343bd869126e61c6448b8aaf121e2d142898af30c1e4dfc2898719121e2d147ca8911163e2d6448b8aaf1a363b7c16e812d0a9904ce05d83fd1b1201c42bd811282630d4c30a412b8b8a3cc2089c1fd063204c205dc031166606ac2a080710176031c28982bb0af61c64488890f163e2a0c5a28b591f2a044c4e78a23061e363413981430a95044e03885410176031c38c891b0f56245c68d81130126024476f89bb0dba0f742e941138af60aec0388541035602ec06381130c4a144c38c890f168a3e544888b1f16b22a0c48c812b0b8a17043d087c9111209cc121412f80e21df42c587091bc20f5425584a308c2103418084810af204bc099834684e717041ee9019001209ca121cb1f16b2144c2a085a7227e14b40f8c311218e226c21f87fe82570aec03885410356031c2898719121e2d147ca8911163e2d64541812a830b2d641408a6a8257152c8498242822701c42a080bb018e1c64488820100e215040d585130176031c38c890f168a3e5448b8aaf05762bcc08989cb1442169c09585c514d6244458f8b5907ba0b62095c9cb0a26243c5a28f9512222c7c5ac82bb0b5607c2089c1ab0a2601c42a080bb018e1c6448b8aaf121e2d142bd8af31f2a244458f8b591a360aec3498edf02260c9409585c500ea1e84406888905ee11fc32c8fd482571c6448b8d1b0d263b7c5578cf31522) (ReplayFast.packedGroup 6 0x4be4c4858b095611841818071025e0ae40b4cf4520f505561ee83e514d61f2443582428263286c1ee812d8e42243c54182b9054904868a38a9d002a005c289802110ae00d444587191222243c48d8b1f15062d143d58133025604b2030c073017601847c9411594f24a2a030c07314f204541ff807100c202ec86a411580e629e40308031154e01cc6dc807101761e8a089c7090e0e4ad46ce41118efa2b7c3bc406180e602ec0188a79022647341ff812100c21df48e6811102ca33d455f807d0c8e2efa089c073022a1afc348811301761c644888917121e2abc5a2813107fe0552098c03101760554088816519ea04c403e4155980e2c7c5ac8513002a006400b81330256222c5bb8610826320842ea8ec0822b00c4039811502431c2455588210ece37fa08ac03123fa01cc0898719121e1df453c803122be144c05d8901060e3e348a5874e822700c405d807123fa29e454e407380e2044c519807325b5044e03880730af6044c9c081210b520452090ca1b07ba07b208aca3513a2289a089c07100e64e0403981130b521c744878b45030a244458f8b59122e2abc289803113ae294c099812b1ee229ac08a89d71e1e16342c5828f02be0e1a08ac0bb16423402089c03100e21c744878b45122223845cc857b02260574793818309ae01c45178a35131e26fc4ac857b02ba198430183b90b5a2a9c2528a9300b230240ec888918ca3eac0958ad11fbe18d2085c9450d8d030e0bd8ea280e701c403980c70186462c52b40c3806202ec0398071018e4a2c26b8a3f1466144c52889d3134625b406188411152235447b812b18ea280c0858a15078e0c643498cf31ee237046038115113605bc04e83132446483c70e91ec821729440388a330a2604ac01880bb2516135c4e989a312da0c1c08588a5107a3b2408ac693035a3dc46868a6b0dae1974549410b89ae144c2d5830702561a4c0e181208187135c03880c7147e2e6458f810b026222b44588b5d155e1eac45f837100e228cc4d1896d0e82030c7b885c503920f9c2d58114826301c451985130256030e50a8071018628ca090c693241e0d5c603822f1e9632e447c81ac81870f1c18c869313a6268c4b6865911a6181450181fb068a0d844f785ab03a2030c47c81208217135c3498a3f00e228cc4e989a312da042c45688b11a362abc42481ad1ee230ac7a5410b947e01c451985130b56031c1b8857b02560c1c5cc86cd0a26274c4b68d952082311c08180c90f3e0554057407380e6042c51d8a4f23de28441838071192228ba085c07300e2042c4ae89c3132628ac51e91ef141a1c741838911121e246c5cc8b9d15061eac764918b143a0f746c68f671eba08b46238c56821701cc098810b00e21c74488820123de3fbc648413180e6042c38e8917155e3dc48c585130e3a243c5a2812b12222c7c5ac8917155e273c64883130622226c098854e821701c42bd8959131e28c48f78a0b0e3a0c1c488890f12362e744268a830f56462c50d83dd1ce62cc47b383a317063d74a12822f05e60924415407380e201cc5178a3b0e3a243c5a28133021504b619e85a7025904ce22a8132821701c4517871d122e2abc0858dc1180e49d4289890f168a04ac48889cb13362594535852d0f25042e0388a2f0a261c744878b450256244448c89cb133615ec34f8a6b0f9221ac28989cb13362594481852d0b4e07c2039c6cd00e2042c0398993145628748c29445061e0f7438c8a871222245c5cc8aaf1b8234fa039c0730196045e38c89171a361a4c76f8513121e2d145578af3180e2a444888b1f16b208bc55a82dd1e6501ce4ac89bf131e286c349833d00e617040b4410b80e202ec018810b14561c6448889171732346c5578a91045e074c26b811719e61b348dd8659226210fc7ea845710fa203208bc6cd230a01c451589c30af6045a0e9d1fd239906b6177865f0db104567af841b05de3cba085c115064a1b3403881ad019601c419286cd035a1c644888b1f16b2243c5a28a83122e2abc68d85130af61d043498cf315222bcc76f814318e63704117810b194220241a641c39dbe2d64289812b07ca29ac090865d1d71048676f8b590db21b5c26087ba822b01c438e8917155e070c038857b0d261c7448b8d1b0d9a196436c82eb06d60482085c71d12361eaca01891109e22e641b89131188e042c6a4806f0b8a045479741c38d9a074c3499274830b00f401c8913132504ce2e08f12825b0c3c1ee85131bf22e1c0c2410b8e3a246c3d591311a9224445cc86592192311ca01890f168a245c68d851309e2042c5498699170e29aa085c659160a254c36c40cb807a00e46528992817701c404d810b00e24a8405d810b147e04cc018812d144a0f740388a331956020c0e1858b0ab6458c251856d019627bc45c8e9727f628520e1c0311666042c05d8a3f195604b4512830f07ba0c0c038844f0386157c079858b1bc20f54245804709ca280c02689ef03a231320e1c12d0062042c05d8a3f19562ccc52b8a2507ba04cc18186c108fa304416d82d505be01c4519856d13de3a5c50a85eb11d2032c45c86510946097c9428a028267042c0968031166602ec51f8cab144a29441ee830f14ae01c451989a30106021c32c869311a604cc4518b030abe113c2b68cf313de235446e8e97173221241ab822d1a7d)) (q (ReplayFast.packedGroup 6 0x3d5c01881fc86ef0e741cb81b5214507f61bb81fd14550f3e1f49032879339cc978835c877b390c53043b1949619845224387935a28e21bbc1fd1b450db64758e7286d7187458e40eb860e03aa1afd0291aaa0e6216fd0ed089641ca16ccbcb07d24a4449a40f19fde0b7c2db8b9301e635d405f828101e22d1c16c42df8ace3e8c16f434d94c227c450b8a2705023eda172ca19205e298216fcfef05022f2c49a883705b24ccc98c42d99fde1922140c859161a21744218bcb1dfe45aa08ecc1d1712315202fc05f21b103ae1d18f371839017e3108d730e22159c58e82df0efe0b6402f8ae71726113c2db80eb186e10ec52d8a5525fe386a075c71115ce11743bf8b93089e03ac2f681b7080a112c22385670a7202fc08e8273a32609cc1cc411d972616dc3888ae7089e0bfc7f78b93036e1c4452d8a19145240cc08e83a30502425c3d2885c81d716dc225877f0ace1c4429c82e50bba02fc7ac8f1501d63fbc17f8a5b143228a481983a31e6e0a0217fd17d126a32e419e88eb05fe347c509433d9766288a17fd17d126a20dc7f78ee281e33fbc8b540eb81e2464c1518d150811017e3108d730e22159c58e844705b20cf4801846501d6019c6ba805f217e4b548ac808305fe470c3a7870d0bfa2e42075c33d00be159c0758538867b159c0dd82dc8603296c50c8a29206631545c4828085ef10d44b342e59f4e14e216fc71115890b768ac853885b318743c28ef285ab15d429f42cb8cda314215cc59501362932147ccc90e910a0e3c48ef2823b111c38691c114320c14514843b0a4e15c41418621140e082c11486071ada047477588d10092210441e87b122720cbc19987db013e0eb406a42838ae2111c38691c114320c145148dbf0f0a40cc52d83a30502217441b8f6e85030e8c7da8ee51f8a27ca139c321166d09161d9879d19dd047618388c711a22a0c40c883d2272091408e833284cb108422b425f8c0a1b6489a8299047638aa12ccf871dad094e2ca8a34840f0edc1034251a2563124633424ba04e039c206844b0a7d09260dd820084871c2c21c42018bd200c42f741fd8a2a144c51c41f18482290a0f6c0e90a71074e1148ac318e5070e28a8a4c8357026c74141978b2a28da096c70306260c442a7812b113501960328a5f0f161d04555812c80cb074407e854100ca15c429a85390876112c05f9193023e1d3c3f586572111058e5148a190a820e8c1ee8162830b0c641a390ef01d20ad403641639eaa27cc421885d190505161f48c17108605f205cc51b0d41025651280951429010668c85610bc6179405c80411cd21b044d4412d825a00c45308a5914a61a5494689a70af61c641658b051222243c26c8b9911c22c3492e862f193e1d647d582c718c504b608a8adb00621e2a08bc199032e0d6208ac5b7006215ec08a896d1346274c5288a5f14ae4c34349865908c60d7c8a78b5b1e2224cc49b822f05de1384213884d11c2346c56986d7096e125c44488250f42016480e8145074e365a08ac5b700621b9c08a812d0b6e00c408b8541079e00c451b897513b62954943871925fe2c2c5828441087e245c2838d1b08ae06b42d591dc822f1c644878b0d08c628dc4d58a55022e290a096c0310f161a3208aca6114ba3004529406180c228c2065c019245d02ee4f1872d141101ce00c8015002e22ea038c81f110a50aa018c071013600c2030c8af146900c6065807114664b6c01880731c2a01cc08a80cb00c202ec0189281144a01c4519871302c62c0c8db810d037212ac4f7847d025a34e450a4163944a1c4c1ee928100e228cc0b1810b08b627bc096925882c74a04892847c80e70454030803102c6032c0308713017600c49408d8300e504560658061017600c408a8713030a47f4908418588ba4a2a0b1d15d181d032e0658a790196018401880850176058c8ae84c482c7032c04280610e2600c4921415589ea162a096d2f70bd619140b184368217043483840cb80c200c405d8713018e032c8308b3c819700c403080bb0e26031c6c1847d0d22113c58540c7802a3ac2039c10b08f901860388061018e01c4065806100e618942bd812c82631a7c93a412d825a4e02097c30f14cd04b609692cf0a261c74488890f12362c7c4268a83168a1eac5ac8185026604ac18783dd1b1a500c2788359045e06aa096ca3504ca286c1ee83a9219d032e01880731c2a032a090ca0b1f6a2792065c0cb006201cc030807113121c644878a83060628741ee889d1822118415c858a819701cc4c4812100e2018409680cb0d2218942bd871912222c7c5ac812f0a26243c5a2812b12361eac0e9412f8a261c644878b4502562a0c48b8aaf123224444dd8133180e18440aa8a6f0626344a096c0710e32245c557869112b226fc4c78a1b0c1e115419e412180e600c40908c11025a11842bd807100c201cc01889890176100438c8911163e2d6448d87ab121e2d1448b8b5501960c0c937819307b6189427894030386288c09985a70f760ae418089f7008e3e82096c03100e6048405d8061080249bc60883db131201c41818461025904862bd807100c201cc01889890b160c0c2558461017604840c981310e32032c48b891b0f562d54312812f03a7070c1ee940283871c644878b450266244458f8b59150624640aa8e73067a08bc30682731e25) (ReplayFast.packedGroup 6 0x1f9c083856511fa3f1c1768f0e80872eec35784e70c2d00fe3818c730eaa2a1a011ce690062272409d92810032005c00a871f1222008c28d91cd0a2a23f4389804515cd008e00c8017002a00c424d84c502764a0401093f90e3e245c68d80230cae452c0398eef23de032a011c13b25021c7c4878a8300424fe400a8019002e2cc461688968043008c8eb8031139200842cc8d00804304ec940801700320054063802323ae00c44e4888b10ae1c644878a83168a008401f85b912ee050c860403f802e006400a811311fa008c8eb80451cd247343898ae6804304ec9408017002a006438c891b0f56044c47e8043007e39a47c6802107420c8c862836101ce0fc409a4323818e320a010c3231f1a0cec09d9281002e005400c80210046475c38c891b0f56243c54189111732044c47e8043018e00c411c888b10ae1d3c32b914b00e637ec5c8868b2262466c25a81fb112e01e486281d11a9239cc20b9135074e38aa19dc13b2502005c00a80190046475c38c89111732044c47e8043006201ac0338217079a203c9fd816b00f202fc32b914b0c06406c21d8f250ee10c8e01191d70032005c00a81130f0246ac7c6830702764a043a683a1018e00c44e48857006a462c44b871d1222246c5ce884d12063b9c3d58331065e0dec2918c83040a3afa063c02323ae031c8e68713002e006400a80451cd2044c57388fc8227008c27740c787b6008c8eb80310032005c00a80c711e20c8c4958f8d0032005c00a8113067630b2191c02323ae0c1c09d928100622724144c51b14cd031e1f283e7018d044e00c8017002a3e3489d8cdb02d6019c1e28dcc818f04ec940802323ae1c644878b450062272400b8019002a222c42b803515da1f1406383b90776168c60440c7802a005c00c813b2502008c8eb80311392222c42b89230b4a168c5b6402382764a0438c890f161a2f2c21b8113121e2c34348813b0ea6006400b8015007e22842db85c30b7a1d548e688950646008c20480c718521c1c34d8073019619e4326864f0946439c14489b1054e096a089c90f161a1a4409d92810ea6006400b80151a021eb42db85c30b7a1d548e688950812031c61490cf00e60ea40898896886f0fa409d8b1125010c8e3848019002e00545d7875b239a16dc21b424f92be1734578413b8276005c00c8015008a00fc12784cf064600c44e48017003200542b884a4849f006400b80150c424fe4191870f0062093c100813b184623c43bf8d4d0ef21b1c1ed8017002a006409d80210e921d343e68657074220d47c6449b93423402191c017002a006409d802123ae1a6c12791cd23ae170c3ab89351196126c65c83228937093c8e6813b002e006400a8045007e144c28d88fd112a15c426793e10a690c8e12791cd180e170c00b80150032222c42b875716f624d45ae8be30a99093e00b8019002a1354257413b8032005c00a813b09aa13ca09dc01700320054022803f0c36080425b85710f2a121c8eb8409089604ec44a92e30032005c00a888b10ae00d42c68539030e02fc95883231df6126c680413b8032005c00a84b7007e1e548eb91cd09b2446c49a8b5d0172166486288f102761e14869824e89b3186c00b8019002a011401f88a109b213cc8e684f1218a15dc6ec8c050dea1222279c61b002e006400a80451cd215ac04d855d1ab217b2278c0170032005426c88fd09ca13be8eb803121fd139607e91211e75136600b8019002a011401f861b0ae21e5426a848923ae473428183e90b860b5445e90c489ab1c449664145860e0512209c5c30825131648183071f1912de00c8017002a12be257809b112912be00c8017002a12962ca88fc89373e34103c3e9060e081a242c84310ba106a226cc27198a348420e442d885a1ce2112c225069b026c12c4225889a10a4388822506c60dac94e4225869a1c44112434d869a0d9c840842d96561cea1a6ca17060e29841f489f1085207441a68485043e08b4252849b14a62314a1688ab167e0e8429a893b1732120c21693e10f5623c420d831f08ca0b9c38681ef04b512961838a6107d2275c4d389711496446c59f890302363bdc1d983b50b2e1ef224dca17060e0fa4252849b0742105c42e88371efa0cc2252c4050bba36e224dc48308ba371c68082850f72324a242c429069a27c453083e91eee210c42e89351906446c45583a11496294c6e3848308b623c43dc9413050a101420444838ab615842ee85d912f239a45fa8d14889b10a42b3871114c20fa422683691c5e186c39d444d88521c443098483063238a42264483940a08a46c58b690b6e21148018aaf201d11362b387111b8e1134478434d942e0c1c1a64225885215d45208a610b86089216ac62103d315d40268dd906ce07a2112c2d5044a01343108dd906ce1e240f4c431010a020c87d86f5222a07a4130422594c224bc11242d581ce0b54871836501ce111c22588f10636409c1a490ed0426362a214c429148111fe865830f144d11f63888cd688f71c2c87684070d8a0e7468a864123c111de4f98c35145111c624986a70c59119e4e3803113b51116514830f08891136070853884070e9c1014429885227c2222c3cf14c2290c4f98905145110e672c8a608853298491c8413979624d44218b5d0817376c60b440193ca28dc50d91a714590f66586911a87ab))) (q (q (ReplayFast.packedGroup 6 0x13cc1e790b923563fbc1d0810f017615f450789e91e7228b205dc78521a646ac61c8b970e9a42e427983cf09ea043c0e18fef074205bc38b850106b22a6c28180ab0072070c7f78935126620dc42680bb1b2e10042ca85a7033a145c50789c7086a054a281c75b038514061e78843249102f605e807c89eb1e143a690d309e642e439a91ab074215ac2b8806509ea216441980bb190a3acc2e189e689eb3fbc48044f38f0a42e48d590d30e9a0e843ca87531b020f540188fef0e0a20f442480bb28020f747f78705109216545078387182902ee05d8a1a89e31ddc0de877489df15dc1b444e594520c2450c41c3838628da271c70f0e2239d43b086a52236291226cc3f325a1135650d8c35145512e6271826f1046221c03a85d10971133633089fe898b283474485c30062286225bc6fd1881005e00b855a895f24d493c42fd85fa1bea18ec31b063a01f206ec0dd00f9129627f8200893732c405c4321864201f223dc73b0e72186c3c444798246049404f80d688db1adc35c8014887b1a749f686d685c71c449f942b98f2610f454941358c3e04d214ec319073909ce12d846d08f2090a127c30f195d086613987110632021c1428d15072e0b8c4bc82b906960d1c6e3870d053a086412785fb0ace01ac738809b09590c063278655099a12b214ec0870632371c38685610432093c2fd829d00d612b473842b986323454142839712f20ff438880b326de159c7148b931b8e1b22139c31905720d141a38cd3072e0e740da827300290ae638883190602334c143834b0e1a17ec03e92d501660e6415c8015037a4fca15cc711010a0ae420443018e220e5c1ce8437036a25e400a82b98bc6348c398855e84e71c44059818726de05ac2b385d922b509467068bca848b2dac5d6907e8397152c2a785b91359058e1a0853880cb188423d8a19057228dc02f85711b7e1e140e58065009a10c404281e50a69019615c8a370ae2188423d8a191b7e1e1452d805f148627cc122806502c5072e23d8a19057228dc31085711b7e1e1402f8a4306ce072c4f980fd060214d429c844b088e02fc7ac825107b609ca122c1d1148603f418389ab12ea293473a80b9115222c45ae859b173a21243d588bf1ff230ac122927088f718841b180191b5228a4521847b1bb21cfc4f9857107aa026c73a8c3488f70d8c6d48785057228dc72684618ae21c240108b8b08190ae629382b884bf4104337825e886f0e741cb81b5081110d63fc87fb0f2e41343cf43f590d224fa1f8c84111524ce490743cd87fe0ff400a43938d8203621bbc7111631037e06f807c86773044553807c8647281c5988a2885ef0a1ca1b42ed8d620fd43ac42e1888e1202154c1b90ef9093e15a821883df06f46b740818d2a295a03fca452262291a03ec07d010201fc00a41ed899219320bfc1590b21050e0188a38826b0e4c41d4113961a2a0c71b85451d8503b610280071a5e0cbc0bf8eae81b317942f18014818f00e401d9138816f27b46ec8a0080b7258c4fe404599c628c2010cc89004100d692d877709fe1de2010c0190a72008404292b1016d008629c80e9008a01ac07090270a22031c0108035068a46fc15a804f0e9643ec17b8e24806b14e407080e9008a01ac28880c70042016c01a90fb086a1ca438640c7a04e007c8d6821508c2013c1a284890e5e1d3205bc53901d201140709027003202c401091ad009e08541a2874d0e9e416c39786570d0239d48dc8c371b9e45f498b8935126e36cc4218d1b0dae450a022c06d008a1d3a058c4470a6900d6223801906c6016c2438e250e5e140c3a58e010cae354497f8b0f19f62f9a00cc3c70632306c3bf87850032006c01a80b101c202dc1a3905f00b61cbc398806b0a762d440b0919f03c902c601a83db183601cc00c87850efe008c18c83c701b24dbc0588d1501da031c2048e0527e503b638880c7818e3a8206cc01900360c641e3905f019701ac40740b7806a0064388807318361dfc18c83c719ca159c02f840519a610241ce8087016e43f2039c019003a006c60d877f01362a9c88788cd05c23c5201ac01900360c641e38b5f0166156482f401998361e143bf802306320f1c6168657006a00641a2834701da4dbc5c8839d1a2a2dbc32083db0136102470281b900e61c94386407383f601cc0638a39148631ec88d40c79cea3a0c0638a2d1462372434d824e818f13944f489ed224e3bb434d8353049d01ce388855e8033306c01a809b185a1e143bf8319078e0d8c393801926fa01a4033847b0e19006618c83c7056a334c10c90f5073a0ddc00c801f03de06d40348b910812195404384ac806b00d42b88c1b185a1e14021868b008b134c29a404383da29ea01acc2d0cae306c3c2877f00460c641e3806b00ce1a041569039030a43d41ce8019009e1cbc398816512f214d4204808703ca133c5c9844f0b6e30dc4dc4023878e1d3418c83c706ca0d1c07190d70136036400c834503d60aa43bf802301060a2c53d80210bf601b404287850942332a011c31902d634542048b6e8043020403f807d0275006618c83c7234243d200bce6d099d005609d928100424fe401191d70e42246c3d5890f15062c3448b8aaf002e006400a80451116215c01a8e6904520fa41ae8e7f06262f2c02187590c2a16dc2a481a50d62473453587bf0aba) (ReplayFast.packedGroup 6 0x2abc42489370c8f0d7477f8bca8817159c38880bb144e28a432380f186d603c20f2ca29144649ac34d8a2703ca287c2998db30c8e017c4f184131439079651485bd14461a6c3ab893516ba210c9358a270a6607944f186c300be102c50e41e5944649ac5138a290d3607946d946ed94421a4c32c88d313ed14ce04d8e84890f15d439d433d8b32289a0f2ca290c8e287c05d86ed126a32e4511833d1762113c10f81e500be14ca0f2c367009a15dc310848703ca021c8e346478062026c011857501de28245138a2912aa26ec4c583d19f46081a077c57526ca0d9c03986470a6a14e453d81b107a203bc158804d04c11bb62de917c8dd3245451346b7840a1adc3f846e789d60b0c3e246c98efe289c01889148d8f354c80891b08d87288c34d89f705e225544c58757126a24dc49d8cb91a361eac9fa927b0db6166c8d7866f17991af69f3939c8d6f1c0c78342b98c0a180c10282b88d5319bc33686d1184e05ec54a40c385e2309c0bd80c30f8a0b2c6a946a18efe381a17fd3e52881097e3a982fe80af015c12f44018ea6100210dc51d0435010601880408d1b1d4c9b1416b88263962070c1611f0501f6070807c82b7056c03e416182c201f206dc0db00f9059e0b3807c816b02d403e40b3816601f204ec09d00f9007600e816a8037006c0b54061943601140304687a4da197c3ac458f8b9e163a334ca4b0b722902333c00313d9089e11389fc8cbf0fa4530465d8e1e03643c8813a8c9307444f8463f8ae20962319cded1469178668b8e2900f9175e530926d16210c8618f832088fb14a430143038a8216e491b8031148d09061838ef0801f08a49044003800637640078741027e1e22001c00f000604fe0188599148d000e8b6800f0e82296c50082290006273c4cf896912121ac40448a1306ca008c523813f04820b7c2cf922485bf0c6416f8e9e827f252c776893506220c4c4218cb906ba4d1430a4089860e18fa001c00314b600c45238599001d000e5118003147a32fc65e8bec8047507404d4003801e288c0018a1306ca1d4c3a085770e2211ea007ca59001e28f40848a010112284c23e8db100461dfc5118a5b061e175c2db85bd0606291a044ca59001e28f4084832501121dfc961830714b202243bf8a5b027e291c2de800f147a042450085d794b645b49b18cbd154104fe2bb809b0a6a191c2259192811329640078a3d0212280419287110aee1ce478583070452082c8aa85e10876291c09f85d70a2a28c4775808911aa04a430a844f17e104fe5558a58816f3b745ea896e801f296405b8a13001e18ca089c0b71426003c2a092550efe296c91b8e0d26c502de2a08577004602dc511877f14b648dc71b89351266210c089824b027d044e3848fc5228502de0118a230aee376465f8841179e04fa007c3250aee04640898dd9016e003c7858a470a362aac52785d71a861c3c52d4113860e15042bb877f14b645b491b8eed148e14e429a8647017e112c1d091930662288c4198113272103b60768c648c8f15d4039853901ca490231fc20b0c7d19161838fc88c7f05f41db8e088c6728c404d8f188507017c141463190ea166c02c46178a6a14e4901844b0d89184e2b8847a8c1b1c442b3836a88c7188403980310c1a0d8c2b183670b6a026c9468527050610a40f880fd08c50f0e039928d0785118e1db901508c5183604d860d0ae21cfa306c03100e61e222ffc3e9187517be3c4904e88c71d1449488e5124e232c018857b14aa296c72086930c062b5c6cf43c380e600c453085270af60f0c2319238878729645298b651f9a24d449989371972238468d843d0785118e0398a59006229847d48a530a4e15ec2db84dd2006113c5d98d6711aa23841e1c83f07850d0e1f48a1880e701cc04d406980d22e449fd407380e64a8a0d8c18f05660d0c1e8407380e64e5458d407380e600c40d88a1114aa17bc2ba8539017e118c388805f13fe082c1f4830716522cfa231c073036217bc2ba85350a72036c21d803114aa02ec51d85c308c624d446586030cae35e48ca45ef80e617ba0d8c073036217be2b88ae8836317bc05d8073142606c402f8a010aea14d421d9154836315d429c80db0bde02ec0188a5b00e6284c91b8463262e24d449988cb11c235e48c9874f0cae33743168a01091a06c42c545ef8ae217bc05d8535087619641f48603177a4d022f7c073006228640328b57140d17a68928cda8bc3026c007874d0aea464c7d68cac893728ec4f5849b1595177e2fc8d03190d176e3bf86308baf02ec5098a01149e0c1c48182291a86210446a8a5b154218443bf8ce88bab283c70589fc8ba727d450c8f6b121116d66dd89f28b13178c35d87c68afb1afc36080148af31654518456d803e0074388856b08b6156c2b081bb192515661bb877f00c9150e2ca8a448a67165450d450389264642280c00513ed13d640c870489e70f7412740bb8c3602ea277c5bd1459138e4fe851513f110d6521851b149910061e78a1d13ce283498e8bca821f283c28a8a0a817702ec3c291ab021e1cdc2778734821f02ec61c87850e9a35948d590d30cf22c6c7f7870f079e1c4404d81fd10ca1c1449a884909c60c8a05dcc390f0a1d346b291ab21a619e47f780bb0e1e1c441e78b1b013607f4432893509c6019205dc785158a13d43c2874d21a6)) (q (ReplayFast.packedGroup 6 0xe8c19880bf173214f421d828e82ff28a41d18a5f0e3a24445ce8331019228a452f871d12361eac3e58911173a3bd46068b990746296c4ed89751356410410285a71e1e3024547871d12361eac48b8aaf10021b0c30784511e95058e3c5837114be296c4ed897513562aac3a4874d14aa195c15b83a123260f1c9f584b509a6286461e871b215e08341028911173a23840b18a371fce0c340bf859b1f6229320bfc7c10f7a208c3cb842321e618d434c826e82c716ac2978ff513b105560c7817f095602f209fc1670b225124398412d8d72193c13c920c82274fd435883eb11ad00862de8a46801f008450c81ab0ae2044c05d861b14c20edc503820b047a40b441c843b16aa2abc007902b1c69044e0d58571140e008450c8a5b05e21dca024c3210e19008650389db12ea26ac010870906320c8c1e78229108a210c68d8b55155e21744b7861518e613a40248a43022627cc0aa8444822715dc1b28be508f633f4089813101850126227831d083e1c242a0856b0582158422b81bb10fe2fd43db811906ca012467e8ca714b500865038229004204b44f9813f064634ac1e7884314c221740aac0bb235e296a09fc1ab140e08a4010812d0ad61c4400c8a6108f605542668557087223546ba8615068204fa0aac163043104b62b5871106ca008c23d824b0032070c0964021940e08a40108023086a10e400c812d89e605a2010ca43140e08a44ed89751356013c4f980fd08ee026c2b8802114c211140968a5b02aa143c28690ed048a0f6c1ae8847172a3e8c633424585460e5c1cc861704ee059400a41558c36026c2b890fb02aa1222096c0fd04520bc4335812d048a234c47a885904121a7c36340218ae202ec00c802107424e6223bc9f3148639d421a816b08ee0064530412d95ba2a0c5a2813102591dce114820b04823d8a354c24111a9191606d8538836b06d400d45e1863217f40b1807d0695126e18c85e1050e2a5c17b402f949627f4335802e89070e8476d40d781fa1ef460487dd0f8a33e40e2831301ae342209fc44f0905011609f869325fe00c452286450eea1c3c24d877f0e6a15c42ca80448c8b1e1409fc49b262e296c3488645027e2962322c031148e1c3c3bf8d4d09e21cdc322801906c605a401a8a0104023bcc3dc8a308c8b1a841ed803114261e9435083db0efe000c3928ef3264d150e7dc8c7e89374c5c3b986910e1e1dec3bf84f11a9a1eb410086a107b601cc92d80191cb61e943498a45060e126c3228aa113fe413c2a146458ef61a443b986a10e1e1dfc2788d4d0f5a080492d80191cb601cc1ed87a50d2628ec522851b139625944cd869f09ae210c42e862113fe1aa432247a58cce291c3d28a3c8f5b1dcc3bd86910efe1c940b480730c421eb43a4917f0e991eb6022874d07421eb45008a470f7314549bc47ad8d26407a3d2cced017104de2ba818b01b604da3d1ca0f0cc227822a1c77b00e61a4c2a180448f0b4bfc01886931c8d1dee98b87750ef604fc52d477b8eea4c5c3498a550062391a3baca590d26294a3b9d2ff14b51dc6393893107b62f1419d476f8ace026c7c34751887e181a06ec0dd01791cc63988d150b1a164427b80148e63059455446958d2a43ca396cf5906bd173e06a80072851172e2e585cf0f911ca64ad8d608e4f3bec49884a30cf6164407b81668e4b1c4c3e3877707fa036237fc599142d174e3a985d28dfb4ef42ab89328de7063c1cd46ed8cbe38ba361c69f288d11ce28d84728d132af450246618a363e6a067c9e9019e28b22abcb991d9e180a266c7410aae2c047a486f3077a1b0c34486611396266c5f58e3907d21bb463c8089099a0b565ef82d48ddb3d24361941d0d111b260798af88d871d042ab8b011c721bb43618795077a04640e886c90dfa16f41d885b70ae21c4461746fd8e82155c5808e390f2a0ef43a183e910c22f2a364c7410aae2c0471c86ed0d861e541de84130d911bb63a085570dda2c0237cc51b0b9e03ec2a646f58e260364372810b0029155e3a086f50e32243c5868ce70ce644bc6fb855685c3116c17045578b5e155a379c7410de50b3630a82cd0c1d1bd61de86f3806216641d8465d8f062ee42c4865c8467116c223823289f70bcc20d415589f60552378c5dd0bb20052376c5270136167c1d846e98622240a2abc6610cea155a364c66114751b0e3308a2e8d1319844f5401d803a06cc00d401da6d606cc00e453393ee289c8108bcf1411102e0528f7a867b2eec35790768443174470941e58aea44a20b4c1e50062287c205853303ca1c3c56281e50062287c0b480bb067905a60f2870f006214cc2b8822113c61a245f28a091e8a05a437488130e9a2e748cb46898d920792110c1e50062287c110840b8efe0cf2110c53303ca288c38785710e721bb408c8031143e0da43e6833c83cb102c0f28a290a661bc44fb86890452287451485c312aa26ec4218cb927ea1b0c11081050206226c30a412d825a0d6a378c61b143a07a420989e28d1328a420586891439102e0f280bb144e28a429980f1081627da078c5670e2202ec5ef80f08817102c50f8a290b7a08a429985670e2228a436180f30ac2113c30a8aaf126e2f2a361c22914520f3c378440b8a660794514840b13ee08a42b38711079e1b0c30a844f200615842db80f30de349845e546c391ba) (ReplayFast.packedGroup 6 0x1542049c3ff0732055c9204091948e02ec5244025811a00947c5804a811f02340128037152902360478467011a09c420989c2811f023413889c3011e024c28d82d10bbd02364d782e5011a275c2cc809113a6271c01189b70aea3e8c04689d7076e136c5d2902e811b09c44e1809113a6023416884670176273c0b68eaa811b0b9404889d3011a26cc14189db0e1e0a3e3bf8ac4850702444e980bb051e273a138c09113a602344d9827113ae017c14b4271811a26cc04889d305060d8c4db830706ce26bc1db827110ba20dc1988bf9017e35d44df42838122274c388808d13660b9402f856713ae0a0c21642e581220a5c4e940918e3a0bec172846713b60c54048808f1232246c46187ab08360f6c75585990b6e25144eb42e587d20b9218ac9cf0122024c172871b07b60fa448b891913b6346c46186db0d221df42db8eaa85f70b945d088c307d2276c2338713138616e475542e596f2500a168c5b90b86119a0b6c8c11a3602440498dfc811b02440468fa102da2bdc4e94297937e026c2ca89c6851f1a6c76f88f5161a088e2de875682db05b44eb828f13b6088c34886a107b602ec022877f01222aac3e6874d137626dc1d0830926bd088e0b689d70176088c4e7428f82da275c05d89cf0d36088e76f8ca911f105b6111816c85071d4c18b416d82da273c048809311f21b6c34d831684e30edc26d416d82da26dc13884db28060e841d483db13760c641f489db0e1e19743c187790eee3814252427190ba088e40a93ee82db08e419283b709b6217440a816c8357111c29d419f9f86088c30a84e908ad053e2d285a30f81036e0af873080cb231c49086050e8a07ec1d0923c801f003c03280db14b62984335814f0356067c00785350876180c4678b95278a06ac0cf8539017e290c63389f2829f06ac06d800f01d7188414140db8176408c0cf80bb14c2036c52a80eb179e28641db8535087629a2075c0db001e067c05d8a6113e6053c1b1860d01d6290c6308617283228a20a7c19f01b62ba405d843881b702ec06d843881d7003c306847681b7003c0cf8539017e053c5149265094612ac06d89f303a203ac50c80e900da0d8c14740db81760a349b280db07a6380c03682fb27ad053e0cf8539001e02ec13889f306ce4d942168e030e0e1c2407b814f176a036c09d828702ca44941cf4271833e14e405f800f0176298413887070e22290c63387eb173a40bc50c80e920721c9c41091d5241909c6007819f023202fc05d8a6106d6371c50c8f5906760edc2c882e509562e74024885b1a5a0b420cfc571035502b6255832080ef09c41918029062a21345a683af0612166403b82a1098e1e7c3fd8903033e02b400381dd06fd09c65ce8df2833f0c8c426938724be07742c180ad86462d3403b82a1075e131c18a80290f82208c3cf87fb109a0c2461f8271015a054c037819f052d0c8e1d7872a852f3f849c34177934625b453640c78062016c18a884d173a2d341d783090b3229244b0897d0b5e01dc8048c3f098e16a454987c10f7a20b441187dd0662173c38d8b8123c9016e02d80c702ee00c43b78a43013615d463089f282ef1664063874104b2159c2ba919918c227a2063cb9d075e1d041848331017e14e41a6405b909a0c241f1925f0b52016c04d83231459016e5ce89630ea60c941b8850107c621345a68a7100b60c247a8925f0282416c2bd834102ee131c14b831517320dc4078820103262edc4818c09015a4f7a02dc84d07c6497c0638b9d06120c8c02d40c786820dc407887530e8239d48cc8e37126a210c5a6884d07c6497c0bb8a71098e4e1c1848297062a2e7457d8ae1018e30240ee8ee086832d341848b9d075e0d045398a3117f2199a1a0cb4d14e2131c42683e324be05dc1848297062a0ebc5ce93870662009c60480bf1aea2b840ee866b133e3b8451e4315862a0c5e2cc8466862b0c544df831713a6024404783af07c6106442c8b0d068202fc07543419aea2ebc4e14317973a0ebc1848ddd062d0c8e2c18902862f0c5c2cc89c6862f0c544df857b08ce14e438e891911863aac2b285c313850c565ce83af06123a442958330854710944814293888e44a429d428f806202ec007857105f6298430e873b198e1c1c52181e913e603f463081d1145240e450c905307b640c47ac853b088e059c108944304c2087c0238c4b227109e60b3839c84ef1a9c639423da5ca3c542c841f388963f9a0bfcf090402162a0b1ca5b02c605fc52f823d0e3224645ca890f168a245c68d8911169a298481181f30b5a16bc2d4843b13b625d462789f31e4a14f40e88a43017e44dc09287bd0f6621c402584431aa617c4781423d9806297a0f9d1fb143105fe0b18a5b0cd629820b1c16302fe1e2c52f81f30f9a2c1c9598a5f149a1c64488891711c2346c52a8a5b0cb2276c4ba92ff1c823c8c0d68631136907ce0b18e8083870c54480416382fe058c514878b14be296c4ed8975135615ec3e681f314aa28dc32c8719187a244448b8b9911c22abc95981c314ce092c11e81db152108f628c843f12ea26ac00688890479092e28382458d2e2c1211eca5514b619642bd8fab1c81070e21f8719122e346c48888e10cb230f418a8317001a16ac4449067052606b431a86971f5505fe3c581631432297c272817f146e28a438d8911173a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153e212860e8863243c5a28917155e05ae6a3854e829f008c2188259086205ac2a880230e1e003c5e989350e02053a0b5c6e70b321c040b585750e1e008c0078961141e1c467d182068e030a340b546e78862008c12c416b8e1e1c44218842902d61c3c38884310852008c2cc89e882d71544387802302d5154621880230e224662276c24110811186172829688631184187816900320c1c0118a0f1b0a1184187816900320c1c3878711004639d4506800f01763dac5098757126a2d742e98621141e02e44f0804d06ce15dc21880830e52087c8e3446181761c3c38880231cea003c346893508c213b22a3c00f1cea1a3449a84ed83fa2192230c4ed01761c4423044ed81761c3c38880231cea003c346893510ca1a3449d87ab127224d4421883712661b9c380851b0a3e14744b083e9148e017460a85510d3608b42a38f5d0672141c16880ed097613b2380c95d14723b9c29183e900ba08b47ae82d10672165c0764339876a0ce2373ca0d0a36283a363cadd18e51b0e16880ec8b970a0c07644739f76181a0a7ca4b08e6285a046c08d029d05de0468176806f00dc04685ca81af023401b80d68d7b00dc04686c28c6302343184503811a00dc28142b9811a00dc15c4699811a00dc37340c3811a00dc0614697811a00dc35e4089811a00dc04444b9806e023425c4057811a015a101c08d04050b2e04682ca87e302341f8444d806e113230cc037011a419a103c037011a081a0a2c08d006e051230bc08d1c55086e046821a8c1b023490745ff806e31922e7c08d1ac5169601b8cf085ff023417f42af811a00dc15745a3811a3be22a8c08d104d14ce04687008a5f00dc04687ba8a5700dc8fb450f811a00dc7b2450d811a3c72280c08d2301136e01b808d129d134e01b9078894b023401b93f687df023401b83ee829300dc046814882fb023401b817c891300dc0469090890302348bb4477811a2152233c0371ded116601b90cc888b00dc04689dc8873023401b9048886f023401b8cf8886b02344de442d811a353a212c08d1135108e01b8f6887af00dc78243d3811a3c3a1e8c037011a3d2a1e1c0371a190dfe01b808d1d310dde01b808d19410d0601b879a801b00dc0064323806e1e6218bc0370f250c5601b808d1db10b9601b879685a300dc54742b5806e02345354297806e02343e44283811a00dc3e2427b806e02343d0425f806e02343df4075806e023403a41e9811a1e7a0d5c08d0f810166046805882ff02343de412d811a2a4a076c08d1811036e04689d48087023453740238e22026c387800f0e121c1c2b8817f1716036c011804301da06ac29a8539088e03a403e806d1c0609f410a812d246106ae14b81f081db026c2b8862101b60d8c39f870f02fe2e2c0218789001e1c2438385350a72111c074807d00da380c13e89311e564cd40b483cf0d22087c18780cc8087010c9fd40db811a1c4404d8571171605fc387800f035603b405d853901b602fc7f783cf166a03bc93c84a91eb224d42c68837108616dc100835906ae100412f8193269a2b32076c1ab0e221c3c00780ed0f1207c46ec829681db1c44387809b035609ec31081e90852023401b870f001e15c4293871101da25741e840ed811a00dc1db83e9060e2f4c2e18413126a37144a488370ce619d45be85af01da302213dc621001e28342b181e9046b104c4f041ab8e22026c2b88b8b02fe1c3c00787170a7202fc0d5823501b60f3c93c85d30e1e24cc120850081b7036c1414235811a00dc0f885631c66170c16c8a9b040d06ae04d85710a7205fc3878709017600140b482e508da0594892835e82ff05fc04d85710c2e01ac29a85392406111c9ca80b321da09ec10a81aa82ff1c4404d8317099a0c5430d85710c2e01cc38782d103d20014299823502fe14d211ac61b013615c438787090e0e021c2869229046a37d481482b50902111c0b3827b206e510a15ac50d08b213f40b386fb056a510a168c09b062e13342b8870f001e0b44493892111962c345e585b71e8e3b12168c7090e8a0e849bb82d10a710c5e18a861b00e61c4404d85710e1e003c91c8fa90eae24cc18b8a17048228140f48428862f008c214431581360f0c387800f0e2201cc0f885c3251a0c542ff8562862b1c3c007871100e607c4011829682ff35ac0bf42fb800a05a2172c09b0e121c1c33e920d02be1cc40c78b1a85a33d643984297882616d206dc3cb0e12036a141ce6100d906ae38787090e0e10dc94a8db482eb0c3c512416d8ad61ce20abc65509ee0c0200ec01d0ac100f60468037061e29d471b83f31d86423c2758e990156240a01dc379070205d47bc4039863a15cc07381aa806f055c4c9816d007a0ddc9f288dd1306055c4c9816d1092206401d803700720d6c1ae830f02d2329c1f4899f0cba26aa01ec03d02db268c38d8917155e4f9201ec28302da26ac01d803d258e1852141c16d135600ec01e89870506267c14b86a5133618544d5803b007223745578849126e0b4485a898a85a31dc488d8996852f02ec4d3803b007a186446a8aaf126e29d43ac875702d20f6c2db85bd132e4a94393899a850705b44d5803b069e1a6c5d889a7155e006449b8a75131509c654b828707ad05b6018877f132e16644d3415782ae265c28d8ba882af00c44d59121006226ac2e18039007a) (ReplayFast.packedGroup 6 0x1884502861b14b20bc4114814f0e5e13d43b791b513e219243b886910d821b1c06c86e48ee31ddc39283db090a11fa3b7ca0514b20bc450b932f23b6074c348872489eb1884502861b04522964018802d1482146c3988365142e4cbc18384f520fd1cc6520851b0cd22814114897113e20da432480b9064a177c2ca859b098222b4458850716aa2abc3f9884912de04c406b46f180620962318c7131ca107c60f8802d0b7207c48c6433b8192034436141f183e21d0401887890c62187419d816901361de437884c500b6216c3058f288de318c404d814f1c9918c619d8169061e00c400786851662210442683e30b6e3d4219dc031001e0fa40a7833b0c6216dc35288ab254a24ca19dc5b706751b961ed8e9c8d0b182c4fd45f1806246620f8c1f10be10cee6e3833a8be317c404d814f15e918c651d860b8b8616e40078031005907c6305861b001e170c3a081f08c1700c42f8c599005917867b8842480431a6c01040ada482057c81280ad0e61176e22f8da48bab1c6c55c860a8a6706ac4184143948207c42cc814289370edc19b80bf19be181a157c20504e326d40068874844f1a4c71f8f230c6226d20dac3b91d9a248a0a2c02d1d7502461ee8a1e805b02240168a4b0efe1d341d08091148e05144fe82f1005a292c0da8a0f0032247c0b441b5805a292c1d08091148e05144fe820b05e20c1c0e991b307b61a12016c741005a0962017c5fd04e100b60a289fd0122291c8858a0f051a149c0a289fd0122291c8858a0f05e200bc335814f0e2e25844f482af0d22089c6a985090a0e35a401683a107520ee41dd8169043206d451c88c7119e23445418b950f563f1c16780d6805b00b43a241b5863238a41d0860503f60d141a585e101d201f424d81b51b79089e178866b029e23dc47f8b4d0f563fb43a28fc702d20e841ed83191cd60e5c714807d044d0abe178814f239e31dc6d0816911fe0e8418c87ab1c523f1c1ed8399072e36f4059822784fe417a017c091148e19ac0a289fd148a01140178a0f05e2473c63b8da102d223e447b83a10632232c3f688e71eb63e1c1b281fb0aae27a41a58c69147100be0488045148e1d040a2802e8123186c05d8a4b01121e0c0a787170e6a16a43724089828a02240b48005044e28b42ea800f0e2e0abc0488a4b011205a40a289fd12c24a6c5cd81130a1b171c2e485ad0b5e172a044c00f0e2e0abc0488a4b0a1a283c0a289fd12c20222286c00f044e28b42998a450a1a175614689e88a6705147fd89fc8a1b0c640078227145a053c71485eb00fa104c6ba8a38855f003c0a2876e844f003c38b86f1012205141578019044e05a2157c00f0e2e1bc404885d5028b18843b88145145a053c7e289e9055e1d4c3bf8559193228e42ed8a0e855f1dc40a78fc513d21c5c0488145145a08e44b0800f0d360abc46388cf11a22c345ca883d14ea14340b48019141d0abe38b87710122003c0a28a2d029e3f144f4823912c20abc50783631b52104c51c42af8d36169c2d58533208224d415780ed0a0e17c43c2c75b213a0fb4141477184b205160a289e906ce1dc23bdc7b3052d081e4659016828b053c562814f028a39345074145840e28e40a28a470826003c3bf8a4b0b5a16bc1db81d1147204644b0838720a60f941f3877b10ba23e420e82ef0a5e0f0c34e8fd88ef7232c3f68b5d2082048c5c7808e828b081c51c896101761e0c5258145001d081e4b0805f21b235d4525843b017e44645238783040e003a3bcc14f06ce121a3b9c43d05691dc60a787171ad2369a3b7c69b121227f2387d14d0eb102261f480888de316a452546c7a35e1b1c42c46e59ad228b2113c30f07e6089a121c243064105ae3818add168a05aa351c26b04ce140a350c88101d91a16348869b0d42003a2aac5550bd9178e2f186e48d0701f429c45e9a6ca29ea2bfd0b301790c0e1818a3c846b08d450644dd829e080400a927d1d39127e50983dd0f490b1e3419408857f16dc2de858b14910a56a0f8a18851703940c841bb83762fd211ec41b053611da0fbc1c90a5d040608082d082ab283c87a8a1e8003000408ac69b09ba1d5c49a89331972238430784e11c7d00065968c9f2776045458981a704f6222415a869b1c7e18bc5fb874503060a5425d857f025a000424b41158d36045449b8f1f0d460b1c3879370822b1a6c68d8aaf0db20afc3c74081808a0202070c9750d4a2592011c08302ca008c00f815501c20c642f440e182aa008c00f816501c21d040398f090b1a08f424f81150516464c342874e81c30554011801f02ca038411e853481c347f407085751e12055401180851ad614f41458067225103860aa816501060384378858c82ab008c2558f0881c300c40b28fa501c207dc266815483ef197c5b18a6082ab03845968bcb25cd038652f872714ba2c04986921f1b89008e0b2858d00460c840de81bb02aa3c22011c32102ca47f40de839f01c207dc3b780230e191dbe19091fd037a05941cf80e103ee1c3401885dd0e2902060408a5082ab05941cc9029094633d40aa806c8517007c041828b1e1214f42aa849f2326355239fc41f00f91ce634f8bc88857087c021809d050e10aa395c1670b211ca60ba89008e4f28fc9b485b900622922387d3a911ed1c062c384670b3605fa373c1cf03924f7c07645519b82)) (q (ReplayFast.packedGroup 6 0x243c5ce884d15063b2462a8d8f0662004c1bd80c9033a054c48187f90a2e0b92058c0b1027d121e0588682890b2d3c0a24483805a2d8c5244475941e028450f44698a3e240a226cec320b203d402144298d42125a0f6c4d103d90f1651c89e9070e37c464343498ce604b2122c3f704770cf434b41a1820610920cac3e7056905e689a831106ad023e0168a49187a07ec1db8a0f0752287c1dc83bb005a29241d087191222245c48c8b991a362abc0e68b95087a3dcc18c834b017e039c4f481d1024a047c07c8b49011d02861ee83a3005a29240a2891b0f56105c1848911173a0cc40bc823b082a3d74606884d12c20de465981dd032a028415e8ae302a61fec0f4825f0a0a0912023c3a30612217442d8837109a0cc41bc8cb3059206840508173008d08ee11d8a4685cf20ac179423b805a29241d1832507ba1c74488890f12362e7454187ab181a363c20a81fb043e08ec173813513f90be60e889e8839700b45248607084228e428e85730e3e243c5a281ca85c7243c5a28917155e2bcc22984990ff9034e298899501a509362db824d1ce904fe29a85390896037c03640f7804603dc1908167073e416c1428014815b2aac0568321027d02b6056874701ed0b761ff83fd002a1aec33c82e3157613dc16e865085c719e4383864f05bb0e143a542798e2616246bf801501b21e42138c9fd0062281a08bc91b0f56243c54183e7022e105a0ccc4150332107201fc90f161a0fa458a8bcb122e2abc673825b150e00fc14b83130fca351c2a4810684b708a459d4253860e24445ce833112361eac4878a831eba3054641817f013e3af210cc3e9165a433c5e5415180ea20c2078cde51a9230f203dc30d02a1016e00783b70b52016c04d89e509de01ea02dc00f01e207c402d8169064a1d0429c8535017e111c190872d07b61d6c49a8837205d03c63a0814f0c421cd43c4800f076e0c940788225001e1d040a786210e6a1e24078856d064208641ed9229080a094c61785b7099a3712129c5ed05ba157a112c56d0642053c31087350f12371c10c92732452101400a846d05f20a141128621029e45cc8bf825b0df611a423a8e790a75089613c8d150aaa4dac2af42198e5a14e202dc00f00b6074e4998bca824707141f689c081af0b944424089813e0d62017c6af005d011e0a987f7056900be110909d0569005e00b802f0136094c044402f805e011c2b38017044900be023802e816f1aa46394047808e005c3bc861d029e17ba023c047051a005c30d86ec808f053c2438365142e0c1c2ba80170cbe28142768aa0805f10a400bc031002e1e5412c4017806218fc05b8a59008e1a7434880d7005e00c40168971029e192400b8b1d142e1bc418381d3024605a460e885d10b6210c4268ee70a0211fa0e9c64913e225c43348a410a3602e42cd85df11621b4c3d5844c8247053c2b685e3155a0c846e380150246428200bc14f005e1cec05b89f114b2035c018802d140a013c39883690452005c0e9844f043218541d08d0f11b902de017814f016d011e017814f008e27c405bc5771f8a1cec1b280b6824702cc6ba404794b20d2408c80d70c92120c0178cc706c6285c3788239006200b44b88047089e183c46a88db11ba32e45cc8b9511861eac47c9041198a048c79185b70b7616fc17182b501e6304c0964123806200b44b8859b0bf20f0c07c8f5f04e1011e2b58119029e156c57380170bca0364079897917ea011c850812302d21fa45418940869300c40168a41017203f445488ad11622e6468d8aaf0fe63c8c639859b04b209c65028119029e393450b86492082009409140d7806218fc529802f006200b44b8814f1ab21cec52c8045251a035c1b18a170de20c1c29382df0a42148c138851b148109c6293830714b24a3452989710a820bfc5cc88e11dd6497471f8ad303ba09c217fc8d511ee183c6e0843d062e3cd216fc9031052403447b88e5029706b411340d7805e356469a402f8c3600bc946862112d500be3108a050452186c52c8031005a25c401786691482146c0a589f10c9202e407e85df0b2a166c26088ad1162141c5aa8aaf0fe621244b781312272035a0a5c031005a00bc520851b0cd213d43108a050c362964178822912e202dc0e9831905be1a7434f83c50c2a114c17f885d10b220545ae907f121a07ec0ff87af0f620d2418b8283017e03fc189814b0f850bfe30d8a590c42281401880b705fe074c18c84f522a20f6c735897301ce3b5a1e2c8db11ba21a440c87ab121a309c3bd42df85e231cc46d88dd197221a440c87ab11f224348a88c2705bd0bfe018802d005e290428d86690c42281430d8a5905e21a4436086bf18e6005446d88dd1972064c43488190f5623e4486915105bf1b6c3d783e50a0e0a0a017c4f50c42281430d8a59006200bc05b81d305be09620e9c22902d248fc23f40b7940a2964178822912e2285c997830703a641fc05b869d102620445aa923b17322e7456e8a8310be337467783330c2a44e4613866d076a108404f82fe805f15ac27a8621140a186c52c82f1045200c4016864909061a441e2802f142e4cbc83f85951026090451a43c582d211fc1ee8484805f053c10c8319155a0e841e2841d005e21744b98cb922b22c9430a448393e228141788c730d12074c46e8a27265e1eac241821889eb) (ReplayFast.packedGroup 6 0xf7448d87ab1232230c488884d0a4e07ec0ed80c5083e0b4405282cb0142073c66240c5863a01f41a58f4d017902960068804814302ac28e85ff020a151418b82cb056a141c7d7408f805a29245268009141e47bc523871b1222240c4878a83122e346c5cc852712c2425461e860303f60a8c0478a1f07ba25040bc80ab013b0b4443680998986110a047c02d149247bc523871b12322e5448b8aaf1a36149c0b880bf01ce27a40e880f918ce047c05585250ee500260638a4b149a023c00480990cb2291a04cc0a12316287a004c307005a29240508a1f12c2462c523871b14ce1a4c04c809d1222245c2848507001202944708d1b100638fc0d683b50851027638d86930132244448b85090a0e23845578e3f0c5e33cc5488427092e078406b408f805a29244b081610e362444487891b173a2a0c3d5808f07b60ce41838c151eba02745cc86030546032204ec71b121e02ac480408f949a00b452480a1143e031c5258a4502c21c6c4888b9912c2033c6de808f018a0ecc1da8c9b0cfe1a04301860508760c9c48182a30192147c28c809d147228b42fd85db155a272429e82850d8a0e6a064c605040a180c16884c301d90316183802d14921c6c4888b99100603140e28a2d0192143a0e2c02d14923ef47f340c582de4902047c02d1492028450f81c5148e1c6c48b8d1b0e722abc4b086910d7e15f436b86d9011e064c04985090a0e14bc20f82b5060a0ed440180c51b820c5a067ca4d005a29240508a1f018e292c52281c5148e058438d89171a361ce44888b9d173225848c984b5019e1a442be86d70db2064c283852f056a21bc1838ec90c060a8c22140cf805a29240508a1f1cd60f2c8c98a9907421c6c4888b99019e17ec04e86030876072c3758a2c839716ac28740cf8142287c73583a1152e19341428389071a127425084cb002a00b4524830710063f9c05f857f019d071635a87810cf207120b0c0c702c1071663882dd0eee464c1e587071582394a0b0c161005a292438d8a4b18be0c1c0168a490142287c5259193096a24445ce8961065e07140f98a2c838b0a844888b9d121e3b24076820507ae24020b0c3a10cae1d3c525415380b2103a063c0c7005a29247c38a45028a24445a685af12c216b48048059111206ac418817f10e203b48fd8a4714e2246c3d58b9d1732007c0a989fd23ca187c4f48573093608143008161147208cc32241618bfe0b8c5338157861a0b920a9c5270416181c24d84430aca072a063c3b7090a30fa047cdbd06420e641cb8161050a2722031c75900421d6a00fc15300c6023c2fe801f02ae287c0508a0f018e1f320abc0490ece2aaa063c7670bd5018e0168a490e3a292c4878a831222054c04783db0bfa055c50f80c7141e0c6c0318a39061e0efc1ac89fd070e084c03c4157805a292448d87ab12222d340a9808f07b617f40ec8961063e0a1c94186bf0c9e4fa407886570e8a30f453885ad074207ec30b8fdd141d054e04783db0bfa00b45248961149a054c143815714962c4c52381451222245c4878b4d155e2c343ac8d33162a1a442e48e550c9e05bc32b87450d2e0a7c61e41b7805a29245b38a3882af00b400f81530bfa01245558287149a1c540f6878a82a7100c047c02d149225840ab8a4b0e36244448b890f169a2abc586808f149a44bc0a98a1f200e0fdc0d1c5af0d2d054e5268d451cd5023e0478709005a29240ab8a4b0e36245c55789111732007c4b087131472054c73586910afa1ad4308860f180e064c5238455192a10aa0a9c08f005a29243898a390e121c6c4878a83143e02841df8a0f13fa084c03c873d13d1023e0168a4902ae292c38d8911169a054c0d1877d0d6a291c335808f0e89068e0ab8a4b149a068c0168a490e36243c586912f122e2abc4888b4d12c2402403b85af143e1a5c2e48d3282af055c0f58e75028a243c58681b7149a07b45238f0d038a287a0f6c5fd005a292433c83e90ca6193c3a784f9214e0e8429a85691ab627a20f5c145121e2c340db8157149a17f40f58a470cf2334432741eb96ca29320e2ce6b1b7a33d48c783cb003506de0ab8263050e287c526802d0142283c3e6878b0cf21d3c1d083e3005a292438d8911109a468a0abc5fd005a29240db8a0f0636018c51c8719121e2a0c0f68a1f02ae07ac598873d0389055e0db8a0f03da287c2fe831b00c628e40ab802d14921c644878a830bfa007c4b085eb0ec60c0426b830f1b1e086c48041ed850e43d20dbc1570bfa028450f831f1cd61d8c386415795561f3423a415382a636f467a81b70312006a0a9c15703da287c2f5815283db287c3b684830bcd055e2fe81d9003e39ac0ab8a1f04c612642688a4b0906179c3b281ed0859120e2db8713149a0fcc24141ed805a292450f8a390e3a13044888917121e19345578a8309ee12b418781ed0dee187c4c689fc885b00b45248a1f0b6e2584523871b1222243c5a68077161a2d142168a0f09da28e42ff854d283a0e1a276c71322fa2932268ca1f0b6e134452685e70aa614d418783f31c6e10ec49a8933119621341bc83a119921d3a268c7650f9a054a260c657143e00b45249105149512662fe801f02ae07d438641c593d201e44fe41a38bd6283a07cc1c501f2047a0cec1a3034e3cca0a9c0a1141d04fe5bf8bee80270f741d183071222))) (q (q (ReplayFast.packedGroup 6 0x6640c283a1017605848c9800f0996035c93c853d126a02fc11a8837191d0666190814f0092037c325839d030a464c26590d881bf02b406f814502c31dfc55540df82c2053c0248321245206140cc80150372425c06f8a7b24820e14328419985b6345454c8650830b02b40a24161815a03e41ff918f02ab02ec0a2c017024b1664003411f815a001c00c81178b32005a07cc57d214502b60188023081202b416d829d21da128c2c840ad829e371c01892290b1a164425580d7029e371c0568023006208042b3822506d2184a06bc5750c89034e8768184819f1a6c78d40c98bf619040ad839c818f0c240a6886525e503160e483ed082d02ae0138029066d02960b48a248147003c52f4091892a123c361402f8e3a00a4366820d040a082c487890112361eac4878b0d12222e7428a84670a42148c417831706461f7c0178a290746273419881d1039e0352017c5bd005e1d5a025cfaf009500fe0969122805b1a7488140258bfa31ba004c425061a11a2003c009028a243c5868bcb001200945078145121e2c346fb8ce7225e0ad448885c3005a001c00587f10d6e1492016c009005a29240128a0f028a243c5868df719ce44bc15a828312361eac48b8aaf12222e745cc8961012200fc19c804a812345d4078820d061a1d543d383170842183a012c02d1492009453e4079850614342d78f5f01d900965868025007f0fa40044025801237dc01f89e9004a1d6c3ac809100f2292a048c1d1005a292400489610e3a433c48d83b90f56106c161850c80f307440168a49064a1d0438e891b0f56106c20b86990536214c0c183c0807f009450f8319064a00240168a4902320fa40488741078e028c03c89fd0e3e243c5868df7007d028e0168a49004a00244b08a2d0e3a243c48d8b0d0f562f2c2d585f30b4e08f410c408981460222048c25900120fa48f981b680ff0f8c22c84110fee04b41488f96804b00b4524800907c62d8c0168a49004a0e9c1d283e312c217242f9871d1222243c48d8b99161a1eac53a841b0d32012e5a480ec804b0f8c59690cf1c6d007e18783dd1222243c48d884d15061eac4a0837906f6105c20a8291014e1b9a004c009003e0962004c02d149200944f4871f12361eac0e88009141e1d0403f8319143e0f7420b83a5009501fe0168a49004a27a438f891b0f5607440048a0f00fe0e841e38091082d01fe62f801f145a00b4524802513d21c7c48d87ab12322e544888b9903a20024507896100fe07ec3ce834b017e047c3018441087e14a448181df015216ac222861680ff00b461e8a48804b00b4524801f145a00245078a4d004a029438c85a91222245c48d8a4b1a361eac0558a1f06320f1c03f836113fa03148f78a46818b25841788c771aa63b2c20e8199059e0f6c0e781550786098c10487d680ff00b45248347068a038c0fd874d0f02490403f40ab804a007c516802d1492029438c891b0f56243c5418911109a2e644b0830f07ba250420b841506f60de40bc81cf014e0a445718c470dcd02965268009141e029432b84b50ce619b45258a47081a31c2052ca4d003e28b4012802d14921c6448d87ab015616ac28b85130a321c0c4878a83023200245078961014a105c6f281c902fe1f947eb40a5921e2a0c08c8961022e0f7450f80a502fe1f941728107045a0d6a055c01f005a2924516871912222c7c08c8009141e29344b085a712060c3c2968311143e02942d580a0814b195c33a866f1496291c1e38c70814305fc30c87dd01a5023e0e4819d082d0096004801f1f0e292c50783a1005a2924526871d12222e643a7874d0cae1e0402583a5053e009497a807e809700b45248a4b00120e843a78657003e28b42d385ab0e3a24445cc890f12c211dc076804b08fa070a025c02d14921c74487891117322584301843f0a5500965078a1f0632493448589fc803f0024507941d005a29240258a4b004a27f438d891b0f5624645ca890f168a2a0c00f8009141e149c4b089e903a206d40478925082e16bc2d682e902fe04b43ee8479047e121c2b28a3906ee0f12047c04b149600b4524871b12361eac0e881b512222e6400f8009141e149c4b083a107520eec50f83190b5a1d0c0bf8c3d0c0621c40fd834b0e7e110a03cc0e7249900960048a0f0096292c0168a49028a246c3d58919172a08e42d785ad00f210ec29e80bf01ce27a40e88125036a009203cc14512222e64301866b0cea25842d785ad025a20b40478a1f0632051448d87ab12222e6411c86030c0e1d0c0fd89cd00f20be2047c14512361eac4888b4d047225847f685af211a0ea42d68675025a20b44e681d1283a27a200fc04b003e0ec45228009141e0c6c0ec8a4b005a25840a285ad122216bc5cc8b4d11ce180c7ad874508760a7c29e861701ce08e41b7404b805a29240048a0f0e3624645ca808f060a0c441878a1f00960d44050817103f6091a050c0bf01ce310c4f4404b941e0f1c0168a490e36246c3d58919172a066c61e81fb1a9205c48c480bf01ce08e44f4820f03a2049440687b50095023e0168a49149a002450791ef148e258404786570cb2291400f80a1185a287a050c6570e362444481891b0f56243c541884d17320f746c789410156028430382a3216e19b433781cf0dce0b2c1c081e105a1028638d890f1506250405580f31b1e) (ReplayFast.packedGroup 6 0x53c7e28065051a0d32032c01900ca003c05d828d0006026c0038e7501e9019600c800f06ca0194001828d0136001c2de80f58b2a36b205bc5970e01022e31786a30c59021600b85a90c6501960a780bb0ad611ea02fce3700ee24ca010c01902d20c3c5508ec31e5a4d2a00cc08500ca026c003805f03fa00844ac8a2f011602ec00c80451462282c6ea80d6811701941a6408580c6019602f80210e2e021405d80f500ca4e3c2f880a280cb03d402f808505aa02ec00b81f10042133405b800f07d2022c5b0831900c903d604280bb002e008426680cf001e2f4c49a8571040d033e05d8049002d021601080cf08c6001c08b80cf029e3f1400c805f029e021456240cf8042011402f80f5251a01cc00c80071e9e2d4c28d83071686033c50040f58042011402f80f5147a0c0c50086670f0e31cc07e8031000e0fd446d40f591a603d400b834f0b3209c207ac02100be234c4fd894d13fe149c0398019000e27d428d80d7860e0b7a05bc0bb0be2017e02f8021016e197400780f5191a035c05d8017099a08a41f48557108224cc32340f5816e02ec00b80d70ace0084266865d001e017c1f4890917ae1d640df894d126a24cc25d90d90e22232c5a688e108761d1489b862f0c12060c0ee861681af008405b80bb002e16a432e800f00be4dea05bc02100be03d400b801900e6001c06b814f016e003c2de85d3186e1b2416c40b78042011402f80f5002e0064039800701ae159c2a0877f16960da40018527016e25344ff89f50cb20c1c16f85210a460bfc5cc88e11dd6180c15790f2816f234c05b8b5281eb012401084cd01ae1bf400740d78042011402f814f01ea03dc2d4801700320da40b6877f01ad03de51889f91baa234a07ac09b000e045c0018021008a017c00c872300be008400c809b000e1454001804501ae1dfc3a683a1232612d407a89f516a6234a07ac307168620a4382894d13fe2a9455788e5107a366432c90410662370471f84270675035e04d80070a2a017c00c800f0ba616f4128405f81ae017c07a802108c6051207ac0f501ae008402f8017099a159c0a782d506d619745089001001e0d0c2cc81bf000e12347d9859081eb035c02f80170ace03d416a865d00b503d60108463000e035c02f811681af018c0108a2f12b2026c0038541029e035c0228a311baa15ac5ba8a0b060e0b7c290852305fe2e6447086030c0a0abc8ff40d78176045a067c65913fd02b64ef80b913f5022e506808b13cd02163bf800f004202ec022807317ce24d44218235060e39fc49d87ab1266238441b8007010a146c4324085860e2bec51d8a3d13ce2b4c34a83e91eba0ce482c82c50a05018e04d8595000d008e8a0810680430084011834c804302142a08021003202ec011809b000e1d3c55583a123261dfc25a800f07d2018c49d87ab126a210c41b83e90b3616544ac8a0b19fe0c1c7ae811b0662031409687e31d8d021600c80bb0046026c555877f01f1008655580d7153229ec064816f0cae006405d80230136001c0a7877f001e04ec1828321004203dc07c80cf08be17441fd868d0ad624d42b0884301e6049467f402182760c14011809b000e1dfc0078a7b02de2a6432b801901761a4431e80850aaa03d48c78021015a17442278757126a32e45d98f1a81eb008c04d80bb0efe04ec1828546810b0c1404284ff09fa03d209dc0d7153229ec064814f0e19032638580c881ef29ec0b78657004603dc142813b0326033e3bf80190176026c0a7870d060a0086003800f019e0084277851507d23f42067c68d126a24dc46588431a363c6c09289591416415482080cf07861b5a092c0070a2a219207cc0070a8e0c1c6c240f78046026c003877f001e2a6405d814f0602155432a848d08661c3407b839b02824b740fe8e750b0e218c0e940f7860a026c0a780f703de151a07bc30501eb151c056c14f0ab648542b78bf48047053c6e380ad01ea008a056c14f1c520c6401184470a7a14d40c381e4809300c40924023829e371c07c80ad009238a418c80230c7a18ec1cd82b7153203dc224806d0d1e08740c786b90dc21b8c36f8539046e1cdc139905c81ef14f429a818f03c9008e0a780ad01f20124714802301ee14f4224816100d903de0a780ad01f201240118e29063244a42ba80f704fe01b4224853481ef17ec329842f0a69008e0a780ad1b8e008c0c780f70e9e0512011c14f015a03e40248023085e14f2011c14f015a03e402485fb1b8e194c01180071c520e243a7811680930c8466c804882c31c2c190842f2621007613f839707361c2c1909311151a10cc00e40f9815a39ac07c827f0ae202c208fc51b207e1532011c28504fe008c410801509ee416c39583951c5103e60568e6b029e2c6c07c8e2901660e7a07ccb1b015a1c2c18c83210caa10bc29a857522523d6437940ad829e02b41c88e2901ae03d60598b1a81bf429c29e40d7829e371a056c14f1b8e02b40a780d71c5217ec1c780f5080a03e432a8433094e400c06f85ec81eb053c06b8e290706047c056800707b606140b08e750332053c0b0800f0eb624d442188371c520c1420f80f5248106660d7818b0aea075207ac16f03220a2c05f934d06b208d42cb83311a5e0ccc14f817f05ca040c07a89e681bf0ffc1fe813a81af047c1ed814f0642012406f864b073a)) (q (ReplayFast.packedGroup 6 0x20e024898900d6011c3668031000e1c644888b99176e246c3d5890f150608e45138fe9061e0d5c4819055045a14542338a35105e47cc04286491bca13ea035c07313121ad4018806b010e020c62980ad050a193c328870b0bf6428405980df04b102b64c48031000e000c2cc932880d71c4c35a80d90efa02b422e8015037211ac38986b501b21df4056845d002a06e403980310192051c03584c905f9032638986b50efa0f340398651227a0a9c5f986fa815b262406c80311a32159412c407380e626240188007015a02ec2cc8a271482146c09740bb80060112056c00300e6380c32b8989006202b4022811902de00c4003859912e2289c05d812f0e32300c29385230a42244421d830f173a41cc50b83a30b4902ee5138a350a2a04ba056c0730cae2624042c031000e02142cc8fe8810b019438e8911121e246448d8a83172a1eac2cc87cf144e192423f80f1045a0c3c60e80ab18790196001806480e700c4003859900e6380c023816f0cae262404289710062001c04d8631142d02ae4818ee71542148c168906881371c6c4888b990c0a0c1c102820d1206119c2cb817e810b000c03982790dde380c023867b0cae262438585fd0bf61904064815b073e43b48b99273026a1672039c0471c0605bc32b89890062001c2cc89711482300c28d8719086230f4533890f1236114c0ef8313168a1eac168893f09860d4407880ec808f000c4c4804680cb166452e406381b21dac6f14061860e299a02fc2cd0d65011e01880459cde297201ac003275d00661868090802f04c42a8400f8e36028a006c00302c500161879046800700d400181190089000e01a800d000600640b48717000a028c02383a307ba003c0a789e72646320c42d8077051e005a01ac019006a1c5c00280a30062001c28d800d287900d638b80050146006402381690062001c00680030b32005c3bf814f006a1374278869107ba21747da80450a36182c7f78d111206047c22a8a9b07e1011600189e7001e053c7e24005803205a41ee8003008a12bc023801902d20e8c1ee800300be01842de85c700c6279c641811b0009018e001800f00c207c400b87531cea17242e385bd00be00640b483dd1086011c0068fef074620dc19880891d860464077837f1d8e28ac78087e31d924e82030c00300be003400c800f029e3f14200405f808e00640b483a3106e357410283dd108600347f78331011202ac001860b00be2fb4499893b0f560ce403180610a4e169428e8e9080c7011c00c8169008a0e8c5f6893b0f5630740e08837108600347f78ec301e60cc405f8753001e000c1b381390aea026c07c406197da24d41ee80630a26173a023c00d0006283400c816907ba003c7f7814f0e2e011c05180311f8a1e8a023c00d0006003c0a78fc50469003e0308031000e045c00c81690062001c022800d0006127c00785271fde053c3bf80350e9a13741d0819309e242ec34883dd1d4a27ec342894d0a36229c056890309e6040c46a822d045e153a007c06500c100160238a7480070114006800f010a001400c8031000e166400b800316e242ea001c0730ad60014006800f010a2d2c1b486f50106062c15d804500060464779801902d20f742938031000e3fbc0a783a31d4a253405680f317e2113c237845b15ca04dc05f81d9066220e44198aaf10962404307837b0d3a0c52056c3a307ba305408e8841039e2e744818ee70a461692042c0050062001c3bf811680e7003c00280658062001c2cc8017001a1dfc3a48657003205a47f780451e1601944fa810f26f101961d18ea5129a27e4271900d10ca240c279843f109e23e442088d5087a1402007c0050062001c3a98559022d0016006801902d20014007804501d5003e00c800d02d2001408480450032003498a800f02d20f3c7f7809b000e16f48be893b0f56048434d85152085018e7698a2a80bf0f8c76a405b829202da022c0190176005c0068045019e003c03182d51fde017c2b3828100b63ada02fc00d003205a40f8805f0469018e0678061801a006417d404f8a364d2a022c0bb0699003600680bb009e0d32006c00d051a053c00691b5003205a404d8007008a16a428a80170efe003c2de8eb2808b026c003814f001a3f148da8063008a000c00c816900c237544fc877f001e16f43ae404f851a0032010c031000d00360318021000e00342d480170176011428a801902d2053c1878865126a013c542877f14ea003a027c021000e003428a8063003205a418787051092219c4348829155e2404463886511f216a400b80bb008a013c032909b197e366405686590dae180c227856b1b550086031801902d2053c018809b00e6003c7268571002e13341e78021061e3ff459f400d8af600640a7800d06c639346d489e503fa3a1c26a400d803205a4187857b00c602144a689df13fe0f740aa804514021964559822d0cc20b7c2908523001a0bfc43a8b9911c2180c4da90f2810b00640b483dd003205a4187806315422114557811700cb02ec0228c7280c700640b4814f00ca049404d8007061e021405d806313ca28c41ee8661145615ac5ba89f925f60a92031c12500c5008600b804903e2008209dc31d0582116c0dd8ae6824b15c40a780f78bd6121a010c00f00320f3c6bd802080cb0a3403289430de103d60e781f680cb) (ReplayFast.packedGroup 6 0x21a037c5731715016e09b81d101d627040514019827202b407581a90cca198c32b805b029a06ec05185bd07d61d7c49988e110c624d405280eb01f2166c61681e902fe021c3fd859b00de1604805801910c901be037863704d2119c05b807b10c906ee0a68139015a016c05281a9014616f407586650cc603e432b81bb09261d5c49a8933106e238431b859b0e9e30b40d583a1010e208c137830b03ba0cba0ddc1a9014616f409c80eb0cca198c32b8c8b12761eac0dd41d3839e07242e541bb81f2166c3a7812d0742031415a414d8352000c051405b8352028c0e981a901460f8c09c80eb0cae213402d862b0b0a1d3c1d0837c80b706a405183e30b7a03e407586630cca07ac470886306e204e407f86570c6e09ac136859b00b602dc3a7812d083e05341ba82b503c6135c20681bb058d07ae431884d0b7a1aac35686290c4e166c09682b5029a161c381838083cb106413582f283c7028c05283e3010e0c240f1884d06f232cc31485832085078e05180a503a724cc63f41a981fe2bfc09c41018b2a008207fc0eb0cb2037a07ac6591475014649f89e6806f146c403880b050600dc2a68f03020100b60438951004201440188a130e36244448b88631a362abc07f80f5005a1a742dd866d0cde29fc30781e303521384228805b141103d607f80510062284c043871b12361eac48b8d1b12222e640e9874112a2008407a81eb187a180c36e84bf0bee106c20e879d03c907ae07a80510062284c043871b122e346c4a8866d0cde07ac0e7812d03921af42fb86da83d701440188a130cde19b407f80870e36246c3d581d30e822544010841b083a07961b9859b08ed03d607f80510062284c043871b122e2abc4888b9912a2008417782eb03ca19b436886d501ea29fc30781eb052e202c1898043084211ca0f5c0870e36246446180210b7e17e20f2c2f105de021c38d8911173230f430181df0986166c01441cd8d3e1a7435e828310de0264301866f0d9e012a0d4c0510062284c043871b122e346c0e98021005a115432b8a0d1b0a3fc48ca40ff80a200c450980870e36245c5578d1b1222254401089031dce145428d85231416283438980ff039a113c0d485e30aca156c06c85e50726076c016869d0a0e195c53f8d1d18a6087c4fa80b1116a0f6c05541db88ae21e443f8317045609ea0d4c0210a36283438981d30a2a282c02880870e36246c0e485bf035228247f8856503c90736010851b141a1c4c0e985151416148c02880311426021c38d8917155e246c4a88ff10aca07340ed85bf035228240f2cdc7232639ec05841db80a200c450980870e36245c557860f0d3a18544a88042839b183c34e86150392010a07fc021010e01440188a130e362444481851b141a1c4c28a8a0b122e2abc4a880f315ce113c30a80af86aa02ae38d89111206148c773891b0f56243c5418b9906ae08b416880ab0c0a166c16540ab86ae08b46a480aa80a3008437f802100a21e043668a11010e254438d8911122e243c48d884d155e2a0c3d580af0e06462c3a68a09074207641ee8b311b1e08b41bc841508ce099c41782f2815f021c38d89110042240c02880af23162822057c3711fdd0146508808712a2284c72d8b530e3629fc61e8911122e243c0ed8b9911c2346c0e68a8300a243cc569847118ee083c24a880710360a0c168826f029a0f842918313011203fc05741d9802248120e9c6ff0041072e6798d6711aa32e447088f902950146029805080831c4c020413b8aca04ea000c65b0001006e2bd801a838b15ec25841c18af612b20ddc57b0965001e2c88006836f1634003416782ce001a0acc159000d057e0af800682cb059400341af8bba001a0d0c4a9000d067e2ec8006833b12ac00340578946001a028c05100ad066e005819e8333175c067412f825e033a0c9d0c90571062e3a08dea830f2c24052413b807204ea082c1050341061638e80ac804f009c19d402b80561862014c0290c2d05de2b282e082eb162c003416d8b26001a0b4d31701be03ac64593c115a5029e7f780a5010e38dc1d182d9198224cc49d884d0f5604841bc8339082a029c14893b282c70e8c8bd400380063dfa0b0c0030e4d057600182be82ab000c394414f80064c7a0a4c00302e9051e0018176812b000c04a414580060572088c003022104e60018b00826f000c98641358006487a092c003222d048600192d8823f000c994411d80064a6208dc0032311045e0018ce0821f000c1b741098006280a07cc00312d903be001878a81d7000c52840df8006295a067c00314b90326001878c8177000c51f40ad800628ca043c0031429020e00189ee80d7000c38a40478006188a022c003254100c6018898904b2000c0188989008a01ac01880071312011c8cc851b00c21bfa035d41d0062001c4c48047017646642cc806a80e7109402183e506b901ae01880070a3619a431c89f080bf114c02f8c06808f011c4c486f0808f020c02386b500e600942b28486808f011c0358239131200c400386250d9a01244b88a17060e1c6c488891b17322e744818ee70f5645d404283b50136165c2d140858a4614541838b39040a119c41789cd039e07442d24083808e262401880070c4a020c7f7804912e2289c7f48a1707461c6c59c8911121e081442689031506119c1bc9055256d)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba01bc021017e195c5cc90c9168a1b2c3018a8311be0c940a783db079a05e426b8d49041e203443989b524c618d431682c9006d053e46f8657017e0c9487a8b6f04c60ab436284b50d9618d42c086e90b3600a414c879d0bee074436e89ec827b0f6c87a83ce80d750740354117863a045a035c13d075604f429e8447063a0d2c1a3810f042601ac63e414d800e3c540db4139829a04e209ec0690e3a243c58680e9023a0f3c09e814d972e1d3a09ec1f30019047608e8c2c827706ec0c48534815f02bc4a041178696085408b404380862c2208bc34b042e053a07bc5b90b7a290a06cce4f1445034e073811680d3507406c80690f9a03bc01080d3014a04a4389856501ed04a604180bb0a36058461a40d3878e0c646168093248219fc06981d501d2043c0c884070426056c223853c81b301a433c813b23de04dc05180690cf2020c61693fb0e9e052405283a1190a216c42c884d161a0dec88d814100ae001a062cd0719863462045c5e3065a0f3406c919c80d3022c05191ef00d203140738039022e032c03640c58116028c8f780690042020c06280bb02c202e428d88b1186a1fcc0528c67063202fc065806d089614f2062c0c51fe21032062c08b0146006e3a687130aca121c00d810f1c41006e8f7801a811704a404080df01d60fa478f893311c224ec3d581d7091a00443a980ef0e9a0fa407c83a1078e105c06280a5039e022c0a64129825202ec5e989351196104c04180e7002246ac09e8747007215cc635853f03f6501a09ec1290176104c041813b81ce045c9fd412987d203ac455893b0f5624d4465801123e6020c0e8841707421d3c5cb80e918b5049e70b89f2823b1d345cb80ee822f112c29b410d877a40d205ac1a71ec1022604480d4812f0f940ca407d92361eac19c8252808f0c3c06f80eb07ba1a4c559401b8e2615947f8813b009a103410b834b008e006a026c68b031d011e2f18ff10a2215943898067009a011c08b817700fa02d404b82b70401025e0168047017e17942f185650e26008429380971a963c2c086844f023a1c6c1038911048227da08ec0f901d6004434981ca821b15945738127099d01f603e840d1c4101367f885650e2601340fe840d042e04ec0bb845b1c4a09541a2401b9fe2178c3c085110aca1c4c2af801b009a50748ad91f90551006e3c0801b01be03ac0088b230211006e3c085650e26157c2ad845b25aa3fc42f1851100360b0420682150235006e02385650e26157c2ad845b25aa019c05f8021005a3fac103810d024e1bd400d848b027a10ec08e404d80ce1c4c10481fd0abe3fac96a804d0dea04a4108823105ea095a104c45b052601347124207861219c20fec0d90e260bd40fe8275016908067f8818f0bc6008429a8c810a721d3c9fd843b088e02fc1d09193005a07041038201156e0472100cff1031e14e429a84470042178c0e082070e9e0ac415982ab23264fec640874900ce037c10080a4840f1c4c46c81f725aa157a100c02d088e1c4c07588b3021207f42af855b102e3fac232812904c107f638980d90ed61da445b80b5816a31f20c7c06d0a72063c3a741f78bca03642f18565267e0e4c62980b083e72d043a980ef178a1d243a682b702ea06dc56091de83e306840ba41ef987a02b20f6c0570ca5059e0af81eb1caa059a0f5c19d0bf619320f2c3f90d6208bc38741e380ee42f20eecdd3000d074e326867d00ae01b20d7c15f036d06a602b8174834740240d1419f8d22459209cc0ef0e9902f61af80bc81a3059c0db40718032008202dc1090ea604dc71640278b5202b200cc59501590046038870300b6006407581a90146199433180f9026e04e4185830d115624d4499893b113e32e447087ab033e0ca40688027018a105420b81ab01da12244118ad90c6e124421381d300222e320cfc5ab005614c209cc6570272016c0528c2d010d03fe6fb8b15056901c60d48137003203fc0d480a30006016c075866500e2171c3b08935126632e4470914f0146145c28c800301d603e411682e5103e407431b84e118d901c628b851920de199407c819f0b921d8449988e1035e08b41728070835f17248a7419f81f2120465d878e81ff06a4051805b003203ac3328865126a22ac05180eb00062bbc2e385c91206235443288e320de0fac15a881d01fe09bc0f0878e81ff0ad44358637097a109c636405b803203ac0d486650cc6016c07f414781f20ad40a3812d040a0cd202dc0a30b8e17242de805b01d603e41f18003115624d449988651e7a21344708519033e09ac1368146833f0de425e83a70d41058e0d7819f002905761f98163179503fe07586590cc619940d4801900b6028c07c800309b20fcc49a89331276410c65c884d0f560574192890903ba03fc21183d7105a03b41d381cf03ca0de207fc26d01fd07766e084d282bb136449a8f3d106e0fcc821893b0cca198c07c808702ba0f5c01380ed075a01ea0aec26d040a03fe11687d480b70dc40a44019827202b40d480a301fe195c00c874f0742016c05283e303ba14f429c815d0299077605283a10376062429a80a307c603ac455893b0f5615cc6428082837705d499d800683133c546b59393036d057678a84cb244e06dc9fd8e63031235da0a6c00702ba05048c1875a80b71d3c1d0919300b601bc041407b991e) (ReplayFast.packedGroup 6 0x328c32a4017803a006c7f78009005a299c38d8911173a2bf45ce80210a42148c293891b0f56005c1d18c0d0662081419187df183a073c205401792361eac48b8d1b173a41f44708b990042149c51080171862196411340178042148451187810e9a0e8459c820b0109003e00e801b1fde002401680210e3a2f644888917121e24645cc8b9d109a2abc5418b451186005c312803100ba003c1d18c0d14ce0814233881f009a0f747f2400f968a2a0c0108527143a16e44bb800f127d017651e80ab15da3b9c306401780360024016801d1fde1c744888b9d20fa246c3d5890f15062f64010801712061b343c0851b0a421d349a583a10472021201cc3a30e3a165c03e402f8a42148c89890af040a027200bc2890e3a246c3d58a1d147a28ec12587cb002d003e229800e803b002401787131fe215942f1803923260f346e380b100ce1a0400e404d82622ac482a40399fe2464c2f185650e26462c010804d038a022c190844708b6090a011c5bf0b76008a017c02f02c200248c580bb003600b4010852700720c1c02e851b1152152c2298aed1cfa210407c852707e2415405c8105012e020c102886f0ae617a404c8dcb0e9d0176293801b001200b48c5802f017600e40b0801b005a462c06f8b9920820c1c010851b01f201744bb8d1111621a7c34e884918560ad42cb80d880bb006c016918b01be2e6482080f90042115402e80690105017628d8c8701fa165c2cd88b101da212421b40398042146c06f80f9002203ac34980d6805f002400d802d005e00e48c58a3d12ba0084293804a809f08143d3404b8e3a24445cc904110c60c1c4818ee70b2e166c2c0858302fe02dc438820501321e9a021c71d121e2d142a5845312361eac48c88c312222e640e680b503922f1a01cc00900361c7448880210a36240c183802c805f006c004918b005a008418185b90b7e16ec4ae802100471c7448b8aaf12220c1c7738a670a46076c0214017860e257438e890f1506245c68d8911147603d453391311dce4254291820508c1003e6158103039a005a004c0390012006c2728a1914520e8c0078911173a0cc405f83ab0036139450c8a290746003c4888b9d066202fc051907d181a246c3d589191186003436692450472290c01787cb074625d429387410a7215cc4f981d11f6a308406989cd07be17040a840098072006c293800900961504011804b0aca006c0048087007202941d183e30a7202fc02785b70eb624d441b807a809f3c9422385650a72013c7f881b702824ac405986c502b23c042fe827d033d012e00d8009010e00e405283a307c6058405d8e371daa24d404188370ae6006c04380a5074614e405f807a80132cb488d8cb700123c9422385650a7200e40278ff1003606dc0a092b11eb202cc36281590366042c2fe827d027215747f783cf0e1245941d081b1089e1a440fc821f26ea061a004c01b00721c74488890f173a2c345a2804b00d62d041118afd059e1d5471b8221143a25dc28d80088097006c38e89110072243c586884d179616dc2629361036e0f8ca1140398072028c0258ff123263c943a7843b1d59012e00d8039001e24644618b95121e2d144888b9d001a28642938a4300ba03dc0258a5501ee290c28d8bdd00d315cc034404b814625dc28d8b990d9a25d43f88903061a2bb42298a89062e0b44447886d009602642858663180501765218975003628642938741013e01bc4f981d1060e03f483e8c1301a500e60738ff1232600e455593fd01dd00e607380cb003603ac01c85bd191624d449d883710861eac2de80eb0022021c07c813706720c1c02e82511eba148c001822d012206fa01cc565003601bc01c40e7819602ec03780e58826020a065cb2d2236032a004c7f10011032e00d80cb00de03942b280399e4a00e429c40e5813e32d2037c57300de14e48c980e50271032e55580ef0cf21d3c0579192813f006c2db81b702be04e48c9844b0499008e2de80a507c6021c1d18bcb0196150c49a893b05b2210c2cd87ab013e02243e5802281b3166c09640d39ebe054a065c07b07b220ca057c057000e01fe0b3816508d901ae50685cd052901a603785e9232900e67ac814c8037006c20680d300710146488890f1232246c4268b0d172a1eac3e78415082e25fc01981d1039e01fc4f14039803610341e383a100d201ac0108ff100a200e438e40518e3a243c48d8a83168a1eac20b81d113ce01441e4851b06a6299a01cc90f168a0f7401c40ab87ba288a035c01b078e0f3c1d0806900d602ac1e78e1680d701ac00d840d078e0f3c1d0806900ae05d42db8b63015501ae00d83c7079e0e84034806b1ab6049a035c06900360f1c20684b507421c7448c8b950f9e246c3d5890f161a244442683cf00d602ae6ad89f280d72f2c3ac85c9279e105420b81cf00fd013e09d85388073278c05c8a1c806f0c3c1ee80aa8037006c92080e90e9e195c034853d0876111c18e834b03f6175200dc06b23de006c01c80e701a61d3c065868a8037006c03591ef0e9e14f42258447022e1a2a00dc06b00361d3c0358657004201a453e8a83006e043c3908911187a07ec1a283050632013c481403780d601a48f78527047202fc53e8a8315ba195c01083250e42244448b891912362e6468d8b950f56432461e86cb006e03648b38a91061e)) (q (ReplayFast.packedGroup 6 0xde420a8a7505920a4434c82e6809b19e403f81b6808f004c09b80a30072007433c8047014a013402b874f0742016c3ad81dd1265016e2db81a8809b19e49fd403f90862194240836c804b1c744878b0d122e2abc4888b99067a016c14b83d1001208343a84013803a189401c86cd000a1d040128975146e1c74487891b15061eac01f83cf145203c41b68b31045a01a400985a7009901a60e783a7082d013601485a3187900fe4ba86250d9a1d040238a19060e1c744888b99173a45d42d5852d0a1e131c2d1402580721b34002804d004a0f3c01f8fef0e3a243c5418b0d12222f6c6fb8b15120612041ab405b8e3a243c5868911225e1adc53384230569009600e80390e3a243c58683e90cf21d643ad86910b6e07ac01280d0809b1c644878b0d179600e400e86790b6e06a49fd403f830a0fa4488890f12362c3454187ab14364f3471b8b3117da0bb41fb84eb007a0a0c01f40478cf230b201fc1d11056010200ec03f000a02b42ca803f0146000c0758011008e001405685190a261c0c05180f900721b3409b801d00b6242449a89331276232c42188e10f5618bc026811900d2021c60a90c120aa08b421187e3105a041c0e4804080d30c9404080a504ce09b42698604809b1c0c07c808303a2033482a8041045a108c4164047807e028c0018047010e028c706801c808f00fc051801101d6000c051801d126a24cc43288e1060a052431783c704c60e740af806a807f1c64002806f146e1654488800500de28dc52a89750b5600fc50c8b99008e2a2458f86b7011500fe002806f146e01342d5891b0f56243c5418911173229544ba8039188e01f401f8a291d160f3c1b680f1045a01a201fc3710a8224445cc8a37188e16ac48b8aaf11c225d4366803f039207444f98081140e3a6c90380ed0506206c43b86a703362c2c13784e10c6d00fe1b88911173228dc62383251232230c2d5891b0f56245c55789750e8217e4048808f04ee00fa03ec9111732001451b8c47064a16ac58f890f12ea0f545218903150202a403e8a29010a070c0e480fb0122028203ec005146e2f842298a810152243c5a2813312222e6462383250b56246c3d58917155e2d544ba80390e820dc404c89f30102281c74d807d087102664878b45000a325c51b404d80de244458f8b99000a28dc52a8975009a286435b85ab1512011c045c3d712060c34015853106561e9a026c06f14aa022c2a089111732001451b8c47121e2a0c4ba8039009a146404c8a29013a250400f81a5020e080c3f1409d80de29540458005007201342a08911173228dc623897503a2024404e8a070b56245c55780ed10ee066c1eb409d800a01bc52a81d10072013404c8911173228dc62386cd047228a448d87ab122e2abc4ba83cf1ee2007c0208203105902663818917155e24440028a3712ea00e4366809913e6020471a8a0709ce2a1c1148097027a108c13181ff03cd02661b88325146e1d040e8809112222e64623891b0f56245c55789751ee216ac047812d04722a1c21a8e348123246c3d5891117320242047c4770356479a026ca3714aa24444818b990a5a1ba41878a29011e27cc0408a071d360132047c91b0f5624445cc81d1011e0246332879d0c09023e5cc804d809a30b2045c005146e25d41ea8a430b8a02164888903122e2abc487816b0a5a1ba42f0408186c246f2037c06f196901f623b808e80df00140378d3101c21d542e485c70e3a1ac448d82b50f5603c41e9406f98ba34c2023cc47008d00e60378005015a165403e806f00721894077800d0f9a020405283e3014d020601c80ef155501f6037807d000a02b406f803901de00342db85bd0b8e17243e68087010202940d481af232600e40778e0081030f8c53a8309074624d4499893710ca232c41b8cb9109a346c28b851920822ec41bc8f23058a051a03ec06f01be1a6c006406f801a34c4006869b001a00146f480390e3624445cc8bb712361eac4878b0d01de01bc71b8aab144501be35886af0b921d5407883d0807301bc075800d0102004400280ad01be03e408a807d0a8200e449a8937119632e468d860319e606b413283d310f100e6006806f007101f6075801101be02ec0b08c9d199e05a45ad8fcd1266078417780ad0176144c25b85ab120602a4015406fa5260032035c3c7023901a61eb80ec80cf0c34015941b0c0d013632b8b970c0605bc0154047951203b2020c41b1c46105a01cd3170039006e1e3831902e20d141b0801a803b04dc3ac401ba85e4dbc80d401787ba00e2007c81b01d900261858156800b003c00d8009005a007405280210a4e2b24084804701be005c00280bb19560b5c02688d50081013605283dd07460c2442689030b060482002c0a5061201341ee83a301f2146c7cd8155049e240c00280c710b220cc11688d5020a040c19c83310c1e03543ed86bc808f029401087810e9a32045cb8d65031a0eac05d81290a36071c0798004802f03ac00883dd07460c2407c80df008e0134349822d002e216c46a88f70f96105419c843d1e4614ba00bc84d11c2240c238801680bb0c2442689030b0632ca00bc3151cc9003e00e801b0012003c389801705ae1c6c48b8aaf008300847f885650bc601040e080b10d0207dc99f8d0721860052020c5e300423fc40e085650e2617f438681f50082) (ReplayFast.packedGroup 6 0x1c4c6918725079a0e4c03e4007800e014c024800700c6001c02981350146021c00b852700120dc4032801101d6000c01a8a7118661ea456790e1124e24841028cb9161a44b425c8c8a80cb014c09a808701f2149c0328935126624ec41b8843169a1eac80485ad0b5e07a43ef813700f6320c04440658d9a028c029912f1bee01948108a711866249c496820d19721eac896828310560bcc09b909880cb028c02980f900ca16dc2de809f804606da032c6730cea44bc3c285af01d900260438053014a002435281e2800b0014032409d800a370a022c0050089026e0028fe8813300140974035800a00d204ac0050ee9024e00285b4811700140cc4085800a1922040c0050cbd01fe002902280fb00140884077800a1cca038c00505a501be002937280d7001491c4067800a3ea2031c00502490186002925c80bb0014946405b800a047a02cc0052665015e002897080ab00145294053800a033a027c0050191013600289f08097001451a4047800a2962021c00514c100b60028a4080570014502401d800a289a00acc8b199e24cc80e93a88013001404380cf01f202941848077075e2354499833d225a0fdc14b8075056a1f74411801500121d1404a8c33124e24847f08865109641d40b98de6801316bc0044015800a033c04380a5075e03e42d780090e8a02546198927018208344658192801319d41a44007800a001c0168021002e149c004871b1222245c4878b991a362d145db801514b2410400e80c9008e050c2cd89770a3616e4229890300860c34791802a808f001401087130aca03141c98725144e3fa402e401d800a1c6c4888b9914b241045db89171a362384946925d044e294a00ac049000d0026002800700621b3401680210e36244448b891b17322e7455787ab176e166452993ad15121c0c00483b5039e0764197841d0416081400e82f280130014010871b00624eb438189111732294c5448917155e243c04d866302fe119c102822d1b8218a43e94007800a001c38d891117322edc4878b0d122e2abc2b1800d067a37dc3438b4d0345001e00280170a4e1c6c4888b99169a2edc0048a61143201dc2d785ad021a28a42cc8023000e06dc0ce81a10642011c0b18015049206f467a80bc808f00144888a6100ee28a41db8285073e0f6c1294009800a1c6c4878b0d122e2abc4888b4d1732002450b8025007f37dc00dc5af04750026366801b007e1c6c4878b0d122e2abc896833d1bee0a0c41582b511060a5c48d87ab12222e745cc805300aa0ed40e789cd04163374303832f0cee00242108c6c807f1c6c4878b0d122e2abc896833d1bee0ad43ed891b0f5624445ce8b990a4e00fc106917515d623241868f7b1d9900fe38d890f161a245c557912d067a37dc15a891117322d24096401b8d9a00fc38d8911173a00bc105801a807f1c6c4888b4d173200944878b0d122e2abc5c2823b07da05f2019c67b015d00be38d890f161a245c557912d12224f9c5cc8b4d004a246c3d5802f00660fb49f480398a660102017c33d225a08ec03a83bb10623332012c6750e8a0a7c302401d88ce20ba00dc18127b5005e0028017003601c4092401b800a005c00d8a0b146a47ec518401b802e0074010802d0b3e001438d89111732008428a8a592082006a00ec0050ac61c6c4888917121e2e145cc8aaf161a2edc00c91fb169a402400e8a5a803300148744017800a01140028019146a282c4ac871d002e24444878b8500622d345868a37201216b42d7812d1bee05f41f584a517760ad200cc0390e3a244400c80210a2a3aa200cc71d12222e7401c8019000a1c744878b0d12e229846738df700490066017934d003100be38e89110e0600ba01cc00522a500be5cc8b1f169a1adc48190090b66019a015c05901da21d41688443009d008e0af8e0300fd00769f3833d09b5006638f89110d6e1c644888b4d20122e642d993d301da0f5c533830d0056509c3d34017800a28d41db81448027058c0f881b702ca0052002c01700260084002801880371c7448885a117321fc4533830d005604fa00bc01b0026001400b8031005a00845ed85950e3a244451883071206012c28d8022802f004c01080050ea6006c016801d0b2a005a00ec3d500c1005e00d8013005a00840028959145e018400b8a1b003a00bc518401b80260084002801b003100763c08278803700e4009801b004200142ca8031064a00844ac801d146100e601c8101002500e6002801300361c644878b450ea600fc1ea8038807f30b432b83c700361f3400280130042165c2cd80310e32246c3d5890f1506245c5578d1b12222e6451889590632024c2be83250e26018c8ab877d002a0f6c26b817903de04c407880c3005100e66168657078e49040028013004228ac2dc8c8713ca038c0b881fb03dd006e00d91ef0025006e00980210b2a00140098021064a15e438c8917155e2564517913103f6006c00ec0371435006e6168005145e2e4400d93468027004c0028019002600140cb8d290027004c00280ad014600743128137008e021c183803f007202941d1875b02ba24d4499893b106e21343d58cef1d923d746cb852d1d2500e601c801d0cf202bc00e93ff007100fe0098047010e0c1c09b8005015a028c07c801d00721b342db85c70b9201340528ac9074600fc427885d126a))) (q (q (ReplayFast.packedGroup 6 0x2e00080450002028c01f8001000e002404180a507c605245fe916910ba216426386750b5e210c586812d20aa03fa004c00101f1001e02980018002001c025810100020024040808a80131b340008043000e012c00e871f1232230c4878b0d010a2e7c6fb891b0f56245c55789111732015c89682831056002401585ab0b4e03b4766890a801308e40408040800f000400380190e36243c5a280090002001c00c8021008e1c6c48b8d1b122223845cc852700ae015402e809502960182004c021003a013400b8009017200b2003c001000e015400e800b010a1c640068091122e00ac5578c730d4e0074000804d0b2e015c00b83710b3604b403580971ab500360008017000e002c02a801d0e36246c3d582390d9a015c1b880850b2e02442cd80348017000400380210076010a003c0010e36243c586803100b6005c00f80068003012400b800b099a000400e8059021e00f2005c00b0e322444487891912362e6458688c30f562edc00e8093001a07446fb81b5173e339c03c400b801601fc00580010035002e00b80010b32001e02c8033004601a40038cd300dd0006024800b047200e426680250d9a000438d8d3d187a0eec1dc8911121e16c40148b9903be11f448040258072133400582390e3a24445cc8b4d176e1d14017818308fa16c40128c3d010e299a01cc039001601c201cc00b04721b3401c871d12222e645db859f005f00bc51b4039802e002c028803900fd002e02782390e3a24445cc8bb7169a16b43a281830a4e0094301860502fe00a4438800b0885013e33584cd0c4a00740278753004200c44f689690cea019451e87190a36244448b890f12062abc5418b4515da1be404688f300be03f4188831300e605aa032c017001300c4004404f8b32133411c801f123a25a4017401f802e007402c80750066008c034806d0732019c9b3401380b200cc01180691a2a004a00ec07d003e1c6c4888b99121e2c3448d87ab00ca00ac03d8047122e346c6a980770d22137c027802d15062abc02b82290c0a02244c6861503fe0f9c189801c809f01f400f804705e2005c047805b009e1c92044c90b0c0612fc044408f8042010c0408bcb0bea106a044c07d003e011c1788057002e0dc4765817b00d50196047807b011208e400f807d0e36246c3d58917155e346c4878911008e015c01b804b0a2a2e6421e86050c062404296843f06220d0418b880d012e3524032407b80f6023e044807d005a146c00f871b121e2d1448b8aaf008e015c098890106220c4c01f804b0b1e10940b5407b803e01f438d8089006e012c28a80470cde19b44888b1f121e015c08c852d12020c442d0807a8113007c03e80470042010c0408b12800328dc0008a2e810f077c014407d8b3201f400f8021001a1c744878b0d071501f62cc8037003e0084038c5a900e100d601a808e80f700d40504007853a001a014c035005101d643d800680df046c003406b806a11da034d0ed000d019e074800680cb00d410740598632001a00fc05900620084032805700aa007c016871d0a36244448b890f12061ba45578b45062625dc09585e0803f019402c8021006e007a032c04900b300d402c806500961c6c48d87ab0086015c00b8371010216ac10c85a701e211da032c00700b21c6c4878b0d008602045d791f30059016e02180811681016602c803f00fd016602c803f003716a438c891117322edc4878b0d122e2abc4fc8df71736006a02cc05b008601640408e1680b7166402cc0590086005c040871d121e2c345e587590b6e027c03340598472016c7df8059006a133438c89231222243c5cc8a8307760ee403783e902f23d6c5a4802880b3005c01c8051800e008c02c4039800e1c644878b0d002e008c18c8051053a34545b783db16e610243ac816d03721a4401c405b800e0d8400b83191d3e0e848768033099a248a01cc64b033a190c01c81d280b30a1c17b85fd21da19ec0f64051800e1c644888b4d002e0e848768033031500f60038923112630f201cc0dd000d00de8f98006803b114c21280db04b9005e01a803d002e00e400e804700ae00dc010403fa83a001a01cc039007a016a01cc03d007e021411c80170062015436680210e3a245c48d859701222abc3d5801d00ae026c7b88069007100fe01e8017003a0084003941d0096145404c403d8092005a01dc0671a61007e2ca804a802f00ec00b801d00861c6c4878b0d00d638da00bc01714521c6c4888b9916920ea44ba8599003d00ee01d83cf007a00fc51b8a2907520c3c2cf871b1222243c48d93e917322d34426852d15061eac0128c3f06f20dec9d98e72807f00ec00bc017079e2554032871b1736096c4888917121e4fa45578b0d210e08ea01dc541007500f62a0803b00a21c6c4888b99176e243c5418917155e00f400b8a071c6a0c3c2d685af1f1231cc550812d09d20fba00bc71b12222e645db890f161a245c5578b4d200e005a01ec71b12222e645db890f161a245c5578a2913ee3e2401f403b80ae00740218059061e079438d8911121e21345868a8316822c5445583f7067e3b0c03a825f007a113441187fb054600ec7f087a680a308e40328599000e0ea41e7871b12222d348f9908d098e0142032c09d12aa28a4366802e806b0c940034009809e002200bc5af0489001600280208013) (ReplayFast.packedGroup 2 0x440018019024617240c180150b5a003a00cc0010146000c00880eb000e00242d785ad035604b441182b50b8e005200bc0070b32000411c800d0106074400586cd026e004c00080070012028c0758011000627044558183077224cc49d85ad035623843d588310c5e106c15e8040801b00040038037004d)) (q (ReplayFast.packedGroup 1 0x1c024800300020112001c0010146000c05d803f01c9000e0038599000e00040068083002e042405181131736002c1b880130002001c00480a301d6) (ReplayFast.packedGroup 0 0x6000400280628007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464318 : (runProg 6 (evenMask 217) (s2464318,get4 s2464318 0) p2464318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h50 h51 h52 h58 h59 h61 h64 h91 h100 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2464318 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3477,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z850,Z4044,Z850,Z850⟩,(R (R Z1581 u91 91) u96 96),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1041,(R u100 Z1846 100),Z2788⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,(R Z1214 u96 96),Z2005,Z2911⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3944,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1454 u61 61),(R u46 Z2281 46),Z3292⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3522,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z4085,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1644 1),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z373 1),Z3712,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1076 6),Z1884,Z2814⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3873,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3972,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R u46 Z2336 46),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4130,Z963,Z963⟩,(R u50 Z1710 50),Z2733⟩,⟨⟨Z424,Z3761,Z424,Z424⟩,(R u7 Z1118 7),(R u46 (R u6 Z1920 6) 46),Z2847⟩,⟨⟨Z580,Z3898,Z580,Z580⟩,Z1307,Z2170,Z3158⟩,⟨⟨Z739,Z3994,Z739,Z739⟩,Z1506,(R u48 Z2387 48),Z3378⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3619,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4167,Z1003,Z1003⟩,(R Z1798 u115 115),(R u50 Z2758 50)⟩,⟨⟨Z457,Z3803,Z457,Z457⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2887⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,Z1415,(R Z2220 u105 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4016,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1537 32),Z2424,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z858 50),Z4049,(R u50 Z858 50),(R u50 Z858 50)⟩,(R (R Z1585 u91 91) u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1051 u69 69),(R u100 Z1850 100),(R Z2801 u114 114)⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,(R u57 Z1223 57),(R u48 Z2025 48),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,Z2317,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3531,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4089,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u1 Z1655 1),Z2704⟩,⟨⟨(R u1 Z382 1),Z3718,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1089 70),Z1892,(R u51 Z2819 51)⟩,⟨⟨Z556,Z3877,Z556,Z556⟩,Z1275,(R u46 Z2122 46),Z3087⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,(R u32 Z1485 32),(R u48 (R u46 Z2341 46) 48),Z3337⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3579,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z977 u28 28) u52 52),Z4137,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1724,Z2742⟩,⟨⟨Z431,Z3776,Z431,Z431⟩,(R u7 Z1126 7),(R u70 Z1935 70),(R Z2857 u115 115)⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,(R Z1319 u122 122),Z2188,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3998,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1516,(R u48 Z2392 48),Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3625,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1017,(R u100 Z1832 100),Z2762⟩,⟨⟨Z466,Z3811,Z466,Z466⟩,(R u32 Z1168 32),(R u7 Z1977 7),Z2896⟩,⟨⟨(R Z627 u69 69),Z3931,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1422 u91 91) u96 96),Z2253,Z3245⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2430 u112 112),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4058,Z872,Z872⟩,(R u32 Z1601 32),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1060 6),Z1864,Z2806⟩,⟨⟨(R Z521 u91 91),Z3859,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2061 u112 112),(R u121 Z3028 121)⟩,⟨⟨(R Z682 u110 110),Z3958,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1466,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3550,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4119,Z925,Z925⟩,(R u65 Z1676 65),(R Z2723 u49 49)⟩,⟨⟨(R u65 Z396 65),Z3724,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),(R Z1902 u69 69),(R u51 Z2824 51)⟩,⟨⟨Z569,Z3881,Z569,Z569⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3097⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R u46 Z2346 46),Z3352⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3596,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z985,Z4159,Z985,Z985⟩,(R u51 Z1758 51),(R Z2750 u125 125)⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2863⟩,⟨⟨(R Z601 u5 5),Z3907,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1334 27),(R (R Z2195 u44 44) u59 59),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4008,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1528 u96 96),Z2398,Z3401⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3635,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1027 u5 5),(R u100 Z1836 100),Z2768⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,(R u32 Z1181 32),(R u71 Z1991 71),Z2902⟩,⟨⟨(R u6 Z635 6),Z3935,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R u100 Z2263 100),Z3256⟩,⟨⟨(R u65 Z832 65),Z4030,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1546 27),(R u48 (R u46 Z2437 46) 48),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z894 u114 114),Z4062,(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R u32 Z1611 32) u64 64),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3706,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1069 6),(R Z1876 u5 5),Z2810⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,(R u121 Z1249 121),(R u57 Z2074 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R u48 (R u46 Z2332 46) 48),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4123,Z951,Z951⟩,(R Z1687 u105 105),Z2727⟩,⟨⟨(R u65 Z408 65),Z3754,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,(R u6 Z1912 6),Z2836⟩,⟨⟨Z576,Z3885,Z576,Z576⟩,Z1296,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z3101 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),(R u48 Z2383 48),Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3614,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4163,Z999,Z999⟩,(R u100 Z1773 100),(R u50 Z2754 50)⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,(R u71 Z1148 71),(R u7 Z1962 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2215,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z4012,Z792,Z792⟩,(R Z1533 u96 96),Z2419,Z3412⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3644,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1034,(R u100 Z1840 100),Z2781⟩,⟨⟨(R u27 Z480 27),Z3828,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1196,(R u71 Z2000 71),Z2907⟩,⟨⟨(R u6 Z644 6),Z3940,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R Z2272 u112 112),(R Z3260 u125 125)⟩,⟨⟨Z840,Z4037,Z840,Z840⟩,(R u27 Z1552 27),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3479,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z852 50),Z4045,(R u50 Z852 50),(R u50 Z852 50)⟩,(R (R Z1582 u91 91) u96 96),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1043,(R u100 Z1847 100),Z2793⟩,⟨⟨(R u27 Z490 27),Z3835,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1215 u96 96),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3945,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1455,(R u46 Z2283 46),Z3295⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R u51 Z902 51),Z4086,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1647 1),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u1 Z376 1),Z3713,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1077 6),Z1886,Z2815⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3874,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1263 u91 91),(R u57 Z2083 57),Z3083⟩,⟨⟨(R u7 Z703 7),Z3973,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),(R u46 Z2337 46),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z4131,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1715 u36 36),Z2736⟩,⟨⟨Z425,Z3762,Z425,Z425⟩,(R u7 Z1120 7),(R u46 (R u6 Z1923 6) 46),(R Z2853 u115 115)⟩,⟨⟨Z581,Z3900,Z581,Z581⟩,Z1312,Z2181,(R u46 Z3178 46)⟩,⟨⟨(R u48 Z743 48),Z3995,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1512,(R u48 Z2388 48),Z3380⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3620,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1004,(R u100 Z1828 100),(R u50 Z2759 50)⟩,⟨⟨Z459,Z3805,Z459,Z459⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2889⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,Z1416,(R Z2222 u105 105),Z3242⟩,⟨⟨(R u1 Z806 1),Z4018,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1538 32),Z2425,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z860 50),Z4052,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1589 32),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z315,Z3686,Z315,Z315⟩,(R Z1053 u69 69),(R u100 Z1851 100),(R Z2802 u114 114)⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,(R u57 Z1225 57),(R Z2034 u36 36),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z670 70),Z3951,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z911 51),Z4113,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1661 u49 49),Z2710⟩,⟨⟨(R u1 Z383 1),Z3719,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1091 70),Z1895,Z2820⟩,⟨⟨Z561,Z3878,Z561,Z561⟩,Z1277,(R u46 Z2124 46),Z3088⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R u48 (R u46 Z2342 46) 48),Z3339⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3589,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z981,Z4138,Z981,Z981⟩,(R u100 Z1730 100),Z2745⟩,⟨⟨Z433,Z3778,Z433,Z433⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R Z2858 u115 115)⟩,⟨⟨Z593,Z3904,Z593,Z593⟩,(R Z1320 u122 122),(R (R Z2191 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4005,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1517,Z2393,Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3629,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1019,(R u100 Z1833 100),(R u50 Z2764 50)⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,(R u32 Z1172 32),(R u7 Z1978 7),Z2897⟩,⟨⟨(R Z628 u69 69),Z3932,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R u100 Z2257 100),Z3247⟩,⟨⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),(R Z2431 u112 112),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z4059,Z873,Z873⟩,(R u32 (R Z1608 u28 28) 32),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3697,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1063 6),Z1866,(R u51 Z2807 51)⟩,⟨⟨(R Z524 u91 91),Z3860,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,Z1468,(R (R Z2328 u105 105) u125 125),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3563,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z948 u91 91) u115 115),Z4120,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u65 Z1679 65),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3735,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R Z1904 u69 69),Z2830⟩,⟨⟨Z573,Z3882,Z573,Z573⟩,(R (R Z1293 u28 28) u58 58),Z2158,Z3098⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),(R u46 Z2348 46),Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3598,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4160,Z986,Z986⟩,(R u51 Z1760 51),(R Z2751 u125 125)⟩,⟨⟨Z442,Z3784,Z442,Z442⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2869⟩,⟨⟨(R Z602 u5 5),Z3908,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1336 27),Z2202,Z3211⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4009,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1529 u96 96),Z2399,Z3403⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3639,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1028 u5 5),(R u100 Z1837 100),(R u50 Z2770 50)⟩,⟨⟨Z474,Z3824,Z474,Z474⟩,Z1186,(R u71 Z1993 71),Z2903⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1429,(R u100 Z2264 100),Z3257⟩,⟨⟨(R u65 Z834 65),Z4031,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1547 27),(R u48 (R u46 Z2439 46) 48),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u114 114),Z4079,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u100 Z2690 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1071 6),Z1880,(R u51 Z2811 51)⟩,⟨⟨Z528,Z3864,Z528,Z528⟩,(R u121 Z1251 121),(R u57 Z2076 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3969,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R u48 (R u46 Z2333 46) 48),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4127,Z952,Z952⟩,Z1693,Z2729⟩,⟨⟨(R u65 Z411 65),Z3756,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,(R u46 (R u6 Z1914 6) 46),Z2840⟩,⟨⟨Z577,Z3886,Z577,Z577⟩,Z1298,(R (R Z2167 u105 105) u122 122),(R Z3102 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),(R u48 Z2384 48),Z3373⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3615,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4164,Z1000,Z1000⟩,(R u100 Z1774 100),Z2755⟩,⟨⟨Z451,Z3791,Z451,Z451⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2217 u105 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4013,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2420,Z3413⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3645,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1035,(R u100 Z1841 100),Z2782⟩,⟨⟨Z481,Z3829,Z481,Z481⟩,Z1202,(R u71 Z2002 71),Z2908⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),Z2276,(R Z3261 u125 125)⟩,⟨⟨Z845,Z4038,Z845,Z845⟩,(R u27 Z1553 27),(R u121 Z2531 121),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3486,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u50 Z854 50),Z4046,(R u50 Z854 50),(R u50 Z854 50)⟩,(R (R Z1583 u91 91) u96 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1045,(R u100 Z1848 100),Z2794⟩,⟨⟨(R u27 Z493 27),Z3837,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1216,Z2014,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z3946,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R u46 Z2285 46),Z3301⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3525,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z903 27),Z4087,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),Z2700⟩,⟨⟨(R u1 Z377 1),Z3715,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1079,Z1889,(R u51 Z2817 51)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3875,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1269,Z2086,Z3084⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),(R u46 Z2339 46),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3577,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4135,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u100 Z1720 100),Z2738⟩,⟨⟨Z427,Z3763,Z427,Z427⟩,(R u7 Z1122 7),(R u6 Z1924 6),(R Z2854 u115 115)⟩,⟨⟨Z583,Z3901,Z583,Z583⟩,(R Z1317 u122 122),Z2183,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3996,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1513,(R u48 Z2389 48),Z3382⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3621,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1011,(R u100 Z1829 100),(R u50 Z2760 50)⟩,⟨⟨Z460,Z3806,Z460,Z460⟩,Z1158,(R u7 Z1974 7),Z2890⟩,⟨⟨Z622,Z3929,Z622,Z622⟩,Z1417,(R u100 Z2251 100),Z3243⟩,⟨⟨(R u1 Z809 1),Z4021,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2427,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z863 50),Z4053,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u32 Z1590 32),(R u51 Z2613 51)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1055 u69 69),Z1852,(R Z2804 u114 114)⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,(R u57 Z1226 57),(R u100 Z2043 100),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3952,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4114,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u65 Z1670 65),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z386 1),Z3721,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),(R Z1900 u69 69),Z2821⟩,⟨⟨Z567,Z3879,Z567,Z567⟩,Z1286,Z2126,Z3095⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R u48 (R u46 Z2343 46) 48),Z3341⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3591,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z982,Z4139,Z982,Z982⟩,(R Z1744 u114 114),(R Z2747 u125 125)⟩,⟨⟨Z434,Z3780,Z434,Z434⟩,(R u7 Z1129 7),(R u70 Z1941 70),Z2859⟩,⟨⟨Z596,Z3905,Z596,Z596⟩,(R Z1321 u122 122),(R (R Z2193 u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4006,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1525,Z2394,Z3388⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1022,(R u100 Z1834 100),(R u50 Z2765 50)⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,(R u32 Z1174 32),Z1979,Z2899⟩,⟨⟨(R Z631 u69 69),Z3933,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R u100 Z2258 100),Z3254⟩,⟨⟨(R u65 Z826 65),Z4028,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1544 32),(R Z2432 u112 112),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4060,Z876,Z876⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3699,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1065 6),Z1869,Z2808⟩,⟨⟨(R Z525 u91 91),Z3861,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 Z1234 57),(R u57 Z2070 57),(R (R Z3050 u91 91) u115 115)⟩,⟨⟨(R u7 Z688 7),Z3960,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,(R u48 (R u46 Z2330 46) 48),Z3320⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨(R (R Z949 u91 91) u115 115),Z4121,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u65 Z1682 65),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u65 Z402 65),Z3749,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),Z1905,Z2834⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,(R Z1294 u58 58),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z3099 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),(R u46 Z2354 46),Z3357⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3602,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z997,Z4161,Z997,Z997⟩,(R u51 Z1763 51),(R Z2752 u125 125)⟩,⟨⟨Z443,Z3786,Z443,Z443⟩,(R u71 Z1144 71),(R Z1952 u110 110),Z2875⟩,⟨⟨(R Z604 u5 5),Z3911,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1339 27),Z2203,Z3231⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4010,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1530 u96 96),Z2401,Z3408⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1031,(R u100 Z1838 100),(R u50 Z2771 50)⟩,⟨⟨(R u27 Z477 27),Z3826,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1190,(R u71 Z1997 71),Z2905⟩,⟨⟨(R u6 Z641 6),Z3937,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1436,Z2265,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z835 65),Z4032,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1549,(R u48 Z2444 48),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z896 u114 114),Z4080,(R Z896 u114 114),(R Z896 u114 114)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2691⟩,⟨⟨Z368,Z3708,Z368,Z368⟩,(R u6 Z1073 6),Z1881,(R u51 Z2812 51)⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,(R u121 Z1252 121),(R u57 Z2078 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3970,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R u46 Z2334 46),Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z4128,Z954,Z954⟩,(R u50 Z1699 50),Z2730⟩,⟨⟨(R Z417 u105 105),Z3758,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2841⟩,⟨⟨Z578,Z3896,Z578,Z578⟩,Z1301,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3103⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u48 Z2385 48),Z3375⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3616,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4165,Z1001,Z1001⟩,(R u100 Z1777 100),Z2756⟩,⟨⟨Z453,Z3792,Z453,Z453⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2218 u105 105),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4014,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2421,Z3415⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3649,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1037,(R u100 Z1842 100),Z2783⟩,⟨⟨(R u27 Z484 27),Z3830,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1210 u96 96),(R u71 Z2003 71),Z2909⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3942,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1452 u61 61),(R u46 Z2277 46),(R Z3263 u125 125)⟩,⟨⟨Z847,Z4039,Z847,Z847⟩,Z1575,(R u121 Z2532 121),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z4047,Z856,Z856⟩,(R Z1584 u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1048,(R u100 Z1849 100),(R Z2800 u114 114)⟩,⟨⟨Z496,Z3839,Z496,Z496⟩,(R u57 (R u27 Z1220 27) 57),(R u48 Z2019 48),(R u121 Z2936 121)⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2302 u61 61),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3528,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z905 51),Z4088,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1653 1),Z2703⟩,⟨⟨(R u1 Z379 1),Z3716,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),Z1890,(R u51 Z2818 51)⟩,⟨⟨Z555,Z3876,Z555,Z555⟩,Z1274,Z2117,Z3085⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2340 46) 48),Z3335⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨(R (R Z976 u28 28) u52 52),Z4136,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u100 Z1721 100),Z2739⟩,⟨⟨Z428,Z3775,Z428,Z428⟩,(R u7 Z1124 7),(R u46 (R u6 Z1925 6) 46),(R Z2855 u115 115)⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,(R Z1318 u122 122),Z2185,Z3199⟩,⟨⟨(R u48 Z746 48),Z3997,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1514,(R u48 Z2390 48),Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3623,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1013,(R u100 Z1830 100),Z2761⟩,⟨⟨Z463,Z3810,Z463,Z463⟩,Z1163,(R u7 Z1976 7),Z2892⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,Z1421,Z2252,Z3244⟩,⟨⟨(R Z814 u49 49),Z4022,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2429 u112 112),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z4054,Z866,Z866⟩,(R u32 Z1595 32),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1057,Z1860,(R Z2805 u114 114)⟩,⟨⟨Z513,Z3858,Z513,Z513⟩,(R u57 (R u27 Z1229 27) 57),(R u100 Z2049 100),(R u121 Z3026 121)⟩,⟨⟨(R u70 Z676 70),Z3957,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R (R Z2326 u110 110) u125 125),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3547,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4118,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u65 Z1673 65),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z391,Z3722,Z391,Z391⟩,(R u70 Z1095 70),(R Z1901 u69 69),(R u51 Z2823 51)⟩,⟨⟨Z568,Z3880,Z568,Z568⟩,(R (R Z1291 u28 28) u58 58),(R u46 Z2135 46),Z3096⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R u48 (R u46 Z2345 46) 48),Z3351⟩⟩,⟨⟨⟨Z188,Z3593,Z188,Z188⟩,⟨Z984,Z4158,Z984,Z984⟩,Z1746,(R Z2748 u125 125)⟩,⟨⟨Z437,Z3782,Z437,Z437⟩,(R u7 Z1130 7),(R u70 Z1944 70),Z2862⟩,⟨⟨Z599,Z3906,Z599,Z599⟩,(R u27 Z1333 27),(R (R Z2194 u44 44) u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4007,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1526,Z2395,Z3390⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3633,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1025 u5 5),(R u100 Z1835 100),(R u50 Z2766 50)⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,(R u32 Z1178 32),(R u71 Z1988 71),Z2900⟩,⟨⟨Z633,Z3934,Z633,Z633⟩,(R (R Z1426 u91 91) u96 96),Z2259,Z3255⟩,⟨⟨(R u65 Z828 65),Z4029,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1545 27),(R Z2433 u112 112),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z4061,Z882,Z882⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3701,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1067 6),(R Z1874 u5 5),Z2809⟩,⟨⟨(R Z526 u91 91),Z3862,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z3052⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),(R u48 (R u46 Z2331 46) 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z950 u91 91) u115 115),Z4122,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1685 65),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3752,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),(R u6 Z1909 6),Z2835⟩,⟨⟨Z575,Z3884,Z575,Z575⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2165 u105 105) u110 110),(R Z3100 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),Z2382,Z3359⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3613,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4162,Z998,Z998⟩,(R Z1768 u36 36),Z2753⟩,⟨⟨Z446,Z3787,Z446,Z446⟩,(R u71 Z1146 71),Z1958,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z609,Z3912,Z609,Z609⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2214,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4011,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1531 u96 96),Z2408,Z3410⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3642,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1032,(R u100 Z1839 100),Z2777⟩,⟨⟨Z478,Z3827,Z478,Z478⟩,Z1193,(R u71 Z1999 71),Z2906⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3938,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1449,(R u100 Z2269 100),(R Z3259 u125 125)⟩,⟨⟨(R u65 Z837 65),Z4034,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1550,(R u48 (R u46 Z2450 46) 48),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4081,Z898,Z898⟩,Z1640,(R u100 Z2692 100)⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1074 6),Z1883,(R u51 Z2813 51)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3868,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1260 121),(R u57 Z2080 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3971,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),(R u46 Z2335 46),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z4129,Z957,Z957⟩,(R u50 Z1701 50),Z2732⟩,⟨⟨Z421,Z3760,Z421,Z421⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2846⟩,⟨⟨Z579,Z3897,Z579,Z579⟩,Z1303,(R (R Z2169 u110 110) u122 122),(R Z3104 u122 122)⟩,⟨⟨Z735,Z3993,Z735,Z735⟩,Z1500,(R u48 Z2386 48),Z3376⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3617,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4166,Z1002,Z1002⟩,Z1783,Z2757⟩,⟨⟨Z454,Z3801,Z454,Z454⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2886⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,(R (R u27 Z1348 27) u59 59),(R Z2219 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4015,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1536 32),Z2422,Z3417⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1039,(R u100 Z1845 100),Z2787⟩,⟨⟨(R u27 Z486 27),Z3832,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1213 u96 96),(R u71 Z2004 71),Z2910⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u46 Z2278 46),Z3291⟩,⟨⟨(R u50 Z849 50),Z4043,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1576,(R (R Z2537 u114 114) u115 115),Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464318 ok2464318)
