import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1657386792527724592) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 12685107357) (lf 53332555816989)) (node (node (lf 647199) (lf 210014103650366) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 123709890896033)) (node (node (lf 2080563219) (lf 3178789) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3293515) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820838) (lf 128657893703776) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5704933397) (lf 68727060930637))) (node (node (node (lf 1597587) (lf 141303419314353) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 3391869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 516155) (lf 121510733455565)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 15301640199) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 88520954929289) (lf 3309867) (lf 88520954929289) (lf 88520954929289)) (node (lf 11879702697) (lf 138549740404776) (lf 11879702697) (lf 11879702697)) (lf 1695823) (lf 136905372803241)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (node (lf 11511308765289616048152) (lf 136355548954736) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14966907031) (lf 139104396091621))) (node (node (node (lf 581639) (lf 16712130791) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 1089553) (lf 127005338427555) (lf 127005338427555)) (lf 17248542897) (lf 9298154428528259072156)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 12080021521) (lf 7315267629) (lf 7315267629)) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 10404368998033204142098) (lf 3473719) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 13893198023) (lf 58830516477995)) (node (node (lf 15100813471) (lf 3408225) (lf 15100813471) (lf 15100813471)) (lf 33539064487963) (lf 8120967193) (lf 7584211047))) (node (node (node (lf 630829) (lf 208915598770236) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 15033171973) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 1008928926708908190)) (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 15704342545) (lf 1433647) (lf 1433647)) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (node (lf 11363446580124630417428) (lf 123159530176596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 123709085573325) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 3391851) (lf 11476967587) (lf 11476967587)) (lf 855787295844221082) (lf 12765561280206010400794) (lf 132507192058031)))) (node (node (node (node (lf 548871) (lf 132507192107185) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 3539315) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 68725718605901)) (node (node (lf 1433745) (lf 17249050873) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 12080021511) (lf 58827831877675) (lf 58827831877675)) (lf 55530505183301) (lf 1153045214564941984)) (node (node (lf 10671562903) (lf 3211559) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 9076843046387410583718)) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (node (lf 1396149972701069334) (lf 126459138850916) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6241820741) (lf 110016382146554406048989228))) (node (node (node (lf 73733) (lf 8892402629997261095088) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 3506557) (lf 2751782947) (lf 2751782947)) (lf 516127) (lf 139103053766813)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 15704342535) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 720660063086346376) (lf 3244337) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (lf 7449747535) (lf 1117020816129425576)) (node (node (lf 14966579355) (lf 3391835) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 16510599318) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 25233924152) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 11274616837) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 17248526521) (lf 6510338127)) (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 589841) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 50032947060803) (lf 1603340847750348836)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 15100813465) (lf 3375461) (lf 15100813465) (lf 15100813465)) (lf 11584825526706189451290) (lf 1794139) (lf 7584210991))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 15435874309) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 53332690051105)) (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 129207314800843) (lf 56631493189671)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 131955623329876) (lf 103916265447573) (lf 103916265447573)) (lf 1008921229322190992) (lf 62129722712165)) (node (node (lf 12013854883) (lf 3309933) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 121510733373595) (lf 1080995317913796782)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 3424633) (lf 125905692565667) (lf 125905692565667)) (lf 12685058205) (lf 68725987057693)) (node (node (lf 1695879) (lf 141303956250849) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 589831) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 1859683)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (lf 15906480331) (lf 136904835916005)) (node (node (lf 2080595991) (lf 3162451) (lf 2080595991) (lf 2080595991)) (node (lf 8120639541) (lf 138553766936676) (lf 8120639541) (lf 8120639541)) (lf 121510330671253) (lf 139104396091627))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 3408255) (lf 6912548903) (lf 6912548903)) (lf 12819341497) (lf 139103322218701)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 16643981319) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503777987) (lf 15504007363)) (node (node (lf 828750302635262088) (lf 3391797) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16711622825) (lf 6510256201) (lf 9298240007368016167084))) (node (node (node (lf 6198790635083801870468) (lf 140754200477928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 17248493745) (lf 12913153249393756454942)) (node (node (lf 29139004465171) (lf 3260687) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 15033172040) (lf 1482805) (lf 1482805)) (lf 62127843434569) (lf 131407546245291)) (node (node (lf 2885984291) (lf 3506533) (lf 2885984291) (lf 2885984291)) (lf 103916399648939) (lf 51133398278219) (lf 7449960495))) (node (node (node (lf 1679533) (lf 140754468700348) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 6510321697)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 1053962173398221003) (lf 1612349146650951718)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 125358956118106) (lf 828761849185206420) (lf 828761849185206420)) (lf 5704933443) (lf 68726792478821)) (node (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 122060556427418) (lf 1076488969238724782)))) (node (node (node (node (lf 1204359) (lf 132507057856689) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 123709890978005)) (node (node (lf 927837191354318982) (lf 1157563659344281824) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 3825410069) (lf 3162411) (lf 3825410069) (lf 3825410069)) (node (lf 11216124826914660876304) (lf 126455112319016) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3342675) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 138553901154406) (lf 31339638497305) (lf 31339638497305)) (lf 14295793812) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 2023651) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 3539327) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819308721) (lf 9298167940976811344076)) (node (node (lf 3422773267) (lf 3178761) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 10200743953) (lf 4094009387) (lf 4094009387)) (lf 4899528773) (lf 8634112179769926238370)) (node (node (lf 32437673615379) (lf 3522869) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187603) (lf 12482838586) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 10805829789) (lf 3277151) (lf 10805829789) (lf 10805829789)) (lf 1531963) (lf 5704851481) (lf 9298240007367613317292))) (node (node (node (lf 368657) (lf 140754200363192) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 14227767301) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970829459616) (lf 15101321423)) (node (node (lf 46732801155093) (lf 3473683) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3309885) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538930286613) (lf 16107044936) (lf 33538930286613) (lf 33538930286613)) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 6644097059) (lf 3424615) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 50033349713947) (lf 132507192090855))) (node (node (node (lf 647185) (lf 7449862207) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 16912449541) (lf 128104984289417) (lf 128104984289417)) (lf 15235326147) (lf 123710025212065)) (node (node (lf 7822230220957683957892) (lf 3391779) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 116558433779736) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 4228325415) (lf 136354072559706) (lf 4228325415) (lf 4228325415)) (lf 12470404363979179180050) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (lf 11658617006051033448476) (lf 1810525) (lf 1657386792662171696))))) (node (node (node (node (node (lf 548869) (lf 132507192107241) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091067) (lf 51133398294605)) (node (node (lf 647215) (lf 210014103650366) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530236715075) (lf 141302345474209)) (node (node (lf 10256524826167014998022) (lf 3195173) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 14832345237) (lf 3342667) (lf 14832345237) (lf 14832345237)) (node (lf 1396149973103820822) (lf 131956428636256) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 51132995625029) (lf 68727060930605))) (node (node (node (lf 1597603) (lf 132506789224625) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341807) (lf 139103053766869)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 15301927012) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964839556) (lf 7181459491)) (node (node (lf 88520954912905) (lf 3522861) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 102266661453876) (lf 132503030849705) (lf 132503030849705)) (lf 5436465227) (lf 1117024664621465828)) (node (node (lf 14966595743) (lf 3178841) (lf 14966595743) (lf 14966595743)) (node (lf 12416622761) (lf 138554572243056) (lf 12416622761) (lf 12416622761)) (lf 16577716375) (lf 132507057823949))) (node (node (node (lf 1122439) (lf 2040055) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 1187973) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248542881) (lf 9298167940976408625308)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 4899512329) (lf 1603340847750594628)) (node (node (lf 102815008792731) (lf 3522871) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 10805813401) (lf 3490145) (lf 10805813401) (lf 10805813401)) (lf 34638576115755) (lf 8120770585) (lf 62129856897103))) (node (node (node (lf 9887797121271134814212) (lf 208915598639164) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 15033475168) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 1843297)) (node (node (lf 99516071190675) (lf 3211543) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 15704662122) (lf 3288719403) (lf 3288719403)) (lf 129207314784459) (lf 1062975421309026468)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 11363464594523139899412) (lf 125358553464916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132505178595533) (lf 1062978719843958954)) (node (node (lf 12013838499) (lf 3441003) (lf 12013838499) (lf 12013838499)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 131407411994831)))) (node (node (node (node (lf 286739) (lf 141303419363561) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3252619) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 68725718605853)) (node (node (lf 1695889) (lf 141304224686305) (lf 1695889) (lf 1695889)) (node (lf 58827026554915) (lf 12080701492) (lf 58827026554915) (lf 58827026554915)) (lf 55531042054213) (lf 9445746397716005126304)) (node (node (lf 10671546515) (lf 3227943) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 98967321215016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 9076870068535266164902)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 128658162139236) (lf 1515577) (lf 1515577)) (lf 6241820693) (lf 110016824881924623630434348))) (node (node (node (lf 172037) (lf 9445818464107209818288) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3539325) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 123709890928845)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 15704580202) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027628456416746422278) (lf 15369789635)) (node (node (lf 828750302635278484) (lf 3309873) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16174686381) (lf 123157382692916) (lf 16174686381) (lf 16174686381)) (lf 5302214727) (lf 1117024664621465768)) (node (node (lf 12819095703) (lf 3440987) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 16510402710) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 141303956300009) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 11275378728) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12685025441) (lf 6510338079)) (node (node (lf 801725406134829203) (lf 3162383) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686315) (lf 1187912) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 130307766132963)) (node (node (lf 120409073885339) (lf 3440955) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 8264866511433774596240) (lf 3391845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584834533905444192282) (lf 52233044189267) (lf 7449960551))) (node (node (node (lf 1417349) (lf 139104127525053) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 15436128358) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 6510338129)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 129207314768067) (lf 1612349146651181126)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 1080978823360118928) (lf 68727060930667)) (node (node (lf 15235080355) (lf 3342701) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 122610245001371) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204357) (lf 132507191877809) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (lf 16980091061) (lf 68725718556749)) (node (node (lf 1433759) (lf 17249018097) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 1105992) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 6913040483)) (node (node (lf 1677910037) (lf 3424553) (lf 1677910037) (lf 1677910037)) (node (lf 62125695672361) (lf 119858042454056) (lf 62125695672361) (lf 62125695672361)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 4228112411) (lf 3195219) (lf 4228112411) (lf 4228112411)) (node (lf 3825541145) (lf 128658296356966) (lf 3825541145) (lf 3825541145)) (lf 14765695172) (lf 132507057873101))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 3441023) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 139103322218653)) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 16644104312) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 15504007331)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 131953475846196) (lf 434227) (lf 434227)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (lf 16711622809) (lf 8120967253) (lf 8855504637150434525356))) (node (node (node (lf 684626317392527492) (lf 1153058410315186360) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061863) (lf 12483338298) (lf 31339370061863) (lf 31339370061863)) (lf 17248428193) (lf 15101321435)) (node (node (lf 46731190509587) (lf 3293455) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 120409073868947) (lf 3195197) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 15301640264) (lf 33538661834789) (lf 33538661834789)) (lf 62128917192783) (lf 130307900334251)) (node (node (lf 3422855203) (lf 3539301) (lf 3422855203) (lf 3422855203)) (lf 103916399648923) (lf 51133398278171) (lf 7449927759))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 16107217008) (lf 128105521160357) (lf 128105521160357)) (lf 97322144410151951708749891) (lf 12986944728738600452128)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 98966247473176) (lf 7449468967) (lf 7449468967)) (lf 1053962173263995074) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3375433) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 126458467762266) (lf 846776247694688404) (lf 846776247694688404)) (lf 5704933395) (lf 59930565189709)) (node (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 999920078253801626) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 141303419347153) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 123709890977997)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 954875284410613892) (lf 7181492323)) (node (node (lf 88520954929301) (lf 3195179) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 128654135607336) (lf 97318524526761) (lf 97318524526761)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 6375858207) (lf 3391829) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 131957099724906) (lf 66524279119913) (lf 66524279119913)) (lf 120960574849172) (lf 130307900350637))) (node (node (node (lf 73735) (lf 2023603) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 1105925) (lf 96218610196643) (lf 96218610196643)) (lf 12819308705) (lf 8265136760400524181660)) (node (node (lf 5570256915) (lf 3211529) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 10201735192) (lf 7315234859) (lf 7315234859)) (lf 5436416071) (lf 1876069)) (node (node (lf 50031738740763) (lf 3359031) (lf 50031738740763) (lf 50031738740763)) (node (lf 483379) (lf 116560715481146) (lf 483379) (lf 483379)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 123705863954589) (lf 3318163) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399019) (lf 8120868889) (lf 1957999))) (node (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 14228168788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829394080) (lf 15101321375)) (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638464533) (lf 16643981384) (lf 31339638464533) (lf 31339638464533)) (lf 101553310987325458780586000) (lf 129207851638955)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 12765570287955625001034) (lf 132507192090831))) (node (node (node (lf 253959) (lf 25636487262) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 1237015) (lf 3424547) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 4228325399) (lf 138553095848026) (lf 4228325399) (lf 4228325399)) (lf 1744981) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734477227884572) (lf 53332555817045) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 155655) (lf 141303419363565) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3424627) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 68725718605909)) (node (node (lf 9961593105864873607174) (lf 141304224751857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 1153045214564942032)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 9076870068535266394278)) (node (node (lf 14832607389) (lf 3359055) (lf 14832607389) (lf 14832607389)) (node (lf 1396146674166186006) (lf 136354475212896) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 51132995624981) (lf 68726792429645))) (node (node (node (lf 873787397950718084) (lf 9445818464107210014928) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 3441021) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341791) (lf 121510733455517)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 15435874311) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 106993846205060452603936802)) (node (node (lf 101715631349909) (lf 3178801) (lf 101715631349909) (lf 101715631349909)) (node (lf 16174686383) (lf 12080185396) (lf 16174686383) (lf 16174686383)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 10671579287) (lf 3342681) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 138555109113976) (lf 12416622745) (lf 12416622745)) (lf 16510599366) (lf 132507057823917))) (node (node (node (lf 1237127) (lf 2023655) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 10200743941) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685090993) (lf 1826911)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 12482723857) (lf 7315234853) (lf 7315234853)) (lf 12101424440460528091144) (lf 1603340847750594596)) (node (node (lf 120407194837147) (lf 3211577) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 123705863938201) (lf 3514795) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051498) (lf 1549304248956256280) (lf 62129856897071))) (node (node (node (lf 1286289) (lf 1711436585126035516) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 15301640197) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 6510338141)) (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 16107044881) (lf 3288719399) (lf 3288719399)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608667668) (lf 126458065109076) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353743) (lf 1071985919098699946)) (node (node (lf 15235063971) (lf 3457387) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 122610379350219) (lf 131407411994799)))) (node (node (node (node (lf 548883) (lf 132507192074449) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 3375481) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 68725987057749)) (node (node (lf 1302663) (lf 17249050865) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 12482723847) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 1153045214564843680)) (node (node (lf 711652314142883974) (lf 3309863) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 9076870067985174806694)) (node (node (lf 4228128799) (lf 3244369) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 131956697071716) (lf 3825639465) (lf 3825639465)) (lf 5704818709) (lf 110016824881924623227781164))) (node (node (node (lf 303109) (lf 9445818464106941382832) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 3359103) (lf 3154452519) (lf 3154452519)) (lf 12819325087) (lf 139103322218709)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 16107044871) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13893165251) (lf 15369789603)) (node (node (lf 828746454143238280) (lf 3326257) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16174686377) (lf 125356405981236) (lf 16174686377) (lf 16174686377)) (lf 6375989323) (lf 1117024664621449384)) (node (node (lf 14966579351) (lf 3490139) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 135254830006422) (lf 139104127590573))) (node (node (node (lf 79790579942186610048679940) (lf 136905775456441) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 12080021509) (lf 1384489) (lf 1384489)) (lf 17248526513) (lf 6376087631)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 58829174300739) (lf 128108474425541)) (node (node (lf 102815008776339) (lf 3506491) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824083) (lf 14227767368) (lf 12550824083) (lf 12550824083)) (lf 8781650092566125297862) (lf 131407546245347)) (node (node (lf 1335331) (lf 3424613) (lf 1335331) (lf 1335331)) (lf 105016045559987) (lf 52233044189259) (lf 61030076833839))) (node (node (node (lf 1417373) (lf 140754468831452) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 15704342533) (lf 128104447402121) (lf 128104447402121)) (lf 5570617411) (lf 6510338081)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 1612349146651181094)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 1080987069898653840) (lf 62129722712141)) (node (node (lf 12013887651) (lf 3162479) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 122060556427466) (lf 1080995317913600174)))) (node (node (node (node (lf 1335429) (lf 141303419347177) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (lf 16980091053) (lf 68725718556701)) (node (node (lf 1695903) (lf 17249018081) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 14227767303) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 1677910025) (lf 3457321) (lf 1677910025) (lf 1677910025)) (node (lf 11215841098488869093392) (lf 123156577386536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3227987) (lf 6375596059) (lf 6375596059)) (node (lf 8120639529) (lf 131956831289446) (lf 8120639529) (lf 8120639529)) (lf 120960574849172) (lf 132507057873069))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 3473791) (lf 6912532515) (lf 6912532515)) (lf 12819341473) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 16912449543) (lf 3288703019) (lf 3288703019)) (lf 1035941177349128326) (lf 15772442819)) (node (node (lf 32437673631771) (lf 3473717) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 53328528777241) (lf 3162463) (lf 53328528777241) (lf 53328528777241)) (lf 136901614182553) (lf 6510256153) (lf 9298240007368015970476))) (node (node (node (lf 756683911430455428) (lf 140754200477880) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 589829) (lf 26940786647049) (lf 26940786647049)) (lf 855787295642878112) (lf 123710025195727)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 15033171985) (lf 12685025453) (lf 12685025453)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3244349) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834773) (lf 15435874376) (lf 33538661834773) (lf 33538661834773)) (lf 62127843418185) (lf 130307900137643)) (node (node (lf 6644080675) (lf 3359079) (lf 6644080675) (lf 6644080675)) (lf 103916399583387) (lf 52232909905995) (lf 7449927727))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 16643981317) (lf 128104447385737) (lf 128104447385737)) (lf 13356277955) (lf 123710025212113)) (node (node (lf 6641530511650192507012) (lf 3277089) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 128108608643271)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 128657491050586) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586627) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 120960977551514) (lf 62129856946225)))) (node (node (node (node (lf 1597575) (lf 132507057660081) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 139103322218715)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 15033171975) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 84122774184073) (lf 3244331) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702701) (lf 131952670539816) (lf 11879702701) (lf 11879702701)) (lf 15906611405) (lf 132506789388457)) (node (node (lf 10805829787) (lf 3424597) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 136355146301546) (lf 66524279119897) (lf 66524279119897)) (lf 120960574849172) (lf 139104127639757))) (node (node (node (lf 188423) (lf 1859763) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (lf 17248542905) (lf 9298167940976811344028)) (node (node (lf 82814444134824463330082835) (lf 3227913) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 11274616849) (lf 3288703013) (lf 3288703013)) (lf 4899528713) (lf 59930162520133)) (node (node (lf 50031738707987) (lf 3408183) (lf 50031738707987) (lf 50031738707987)) (node (lf 417827) (lf 119859250413626) (lf 417827) (lf 417827)) (lf 14966989007) (lf 61030076801099)) (node (node (lf 10805829785) (lf 3342687) (lf 10805829785) (lf 10805829785)) (lf 34638710399003) (lf 8120967241) (lf 62129856929895))) (node (node (node (lf 368669) (lf 68726792364093) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 14630469637) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970560958624) (lf 14967070927)) (node (node (lf 83418980732527781374738436) (lf 3195157) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 129206509478091) (lf 1062977070778040516)) (node (node (lf 981886983952621714) (lf 3547567) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363464596172608782372) (lf 16912449608) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 101553901283135817486237712) (lf 1071986469458690250)) (node (node (lf 87650737709102135901454371) (lf 3539303) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 102816351084699) (lf 12765570287955625000986) (lf 132507192090799))) (node (node (node (lf 647175) (lf 25636487230) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 1105937) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235342531) (lf 141302345490593)) (node (node (lf 1677910035) (lf 3457315) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 135805324288167)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (node (lf 4228276263) (lf 125359358771296) (lf 4228276263) (lf 4228276263)) (lf 6241820755) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (lf 12685107381) (lf 53332555817037) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286727) (lf 132507192107217) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 3473779) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665309) (lf 51133398294557)) (node (node (lf 1302673) (lf 141304224751841) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 1013431976714698912)) (node (node (lf 10268893331) (lf 3309861) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 8781695141208057757862)) (node (node (lf 8117414157133615939732) (lf 3457359) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149973103722518) (lf 138553498501216) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 46734814781461) (lf 68726792429613))) (node (node (node (lf 1089541) (lf 9445818464107210014896) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (lf 516143) (lf 139103053766861)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 15436144742) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879686313) (lf 116560312827956) (lf 11879686313) (lf 11879686313)) (lf 6376005711) (lf 1080992019110461608)) (node (node (lf 12819095707) (lf 3359067) (lf 12819095707) (lf 12819095707)) (lf 16711622837) (lf 14899789974) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 2039929) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 10201636888) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12685090977) (lf 6510338139)) (node (node (lf 12013723795) (lf 3293453) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 12483436602) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 15100813469) (lf 3309923) (lf 15100813469) (lf 15100813469)) (lf 11584834534455804051482) (lf 1549304248150851608) (lf 7584211023))) (node (node (node (lf 1417361) (lf 141304224653533) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 15301910628) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 53332690051153)) (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 16107315312) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 1892455)) (node (node (lf 6241361947) (lf 3293509) (lf 6241361947) (lf 6241361947)) (node (lf 99517816152213) (lf 128657088397396) (lf 99517816152213) (lf 99517816152213)) (lf 132506252353741) (lf 1941613)) (node (node (lf 11476983971) (lf 3539307) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 122610379350171) (lf 1080995317913796814)))) (node (node (node (node (lf 548899) (lf 132507192074417) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 3408249) (lf 99517413499043) (lf 99517413499043)) (lf 12685058221) (lf 68725987057741)) (node (node (lf 1433735) (lf 17249050849) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 12483354682) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 1153045214430625952)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 11274879016) (lf 26941189365801) (lf 26941189365801)) (lf 14832738507) (lf 132506789404901)) (node (node (lf 6375612447) (lf 3342673) (lf 6375612447) (lf 6375612447)) (node (lf 3825639449) (lf 136354743648356) (lf 3825639449) (lf 3825639449)) (lf 12544200348022960848916) (lf 132507057873125))) (node (node (node (lf 565253) (lf 9445818463007429755056) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 3383707) (lf 56628003282983) (lf 56628003282983)) (lf 105015844126878) (lf 123709890928797)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 16107233392) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 828750302635278472) (lf 3375413) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855234388183685070992) (lf 126455917625396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731147) (lf 1925227)) (node (node (lf 14966841503) (lf 3195229) (lf 14966841503) (lf 14966841503)) (lf 12416524441) (lf 135254830006422) (lf 9298240007368016167116))) (node (node (node (lf 79791760533807327459983364) (lf 141303956185273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 12080685108) (lf 26940786663461) (lf 26940786663461)) (lf 17248526497) (lf 6376087583)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 58829979639883) (lf 128108474425509)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 837768498751226002) (lf 14630469704) (lf 837768498751226002) (lf 837768498751226002)) (lf 1712209) (lf 131407546245323)) (node (node (lf 2617548835) (lf 3457381) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 52233044189211) (lf 7449960527))) (node (node (node (lf 1679517) (lf 140754468831420) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 15704563818) (lf 97318121808009) (lf 97318121808009)) (lf 5570650179) (lf 6510321745)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 16912621692) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 1612345298024710182)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 123159932829786) (lf 846777897163571348) (lf 846777897163571348)) (lf 6107603027) (lf 62129722712109)) (node (node (lf 15235113123) (lf 3211631) (lf 15235113123) (lf 15235113123)) (lf 68723570860085) (lf 999920078253801626) (lf 1080995317645164718)))) (node (node (node (node (lf 1597573) (lf 132507057856721) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (lf 16980091037) (lf 105180088500219139439820828)) (node (node (lf 1695919) (lf 17248952545) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 14228185172) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 3825410071) (lf 3522857) (lf 3825410071) (lf 3825410071)) (node (lf 11216124826914795126800) (lf 125355600674856) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 4228112407) (lf 3277139) (lf 4228112407) (lf 4228112407)) (node (lf 8120639513) (lf 136354877866086) (lf 8120639513) (lf 8120639513)) (lf 14765695124) (lf 139104127639781))) (node (node (node (lf 1613957) (lf 203416228479026) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 3506559) (lf 6912598055) (lf 6912598055)) (lf 17248542909) (lf 139103053717661)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 16912539772) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 10625473221738958618640) (lf 3211615) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1116994424494424216) (lf 8120868937) (lf 9298226494919463764140))) (node (node (node (lf 237585) (lf 136905708339384) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 1089608) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153025970829459632) (lf 123710025195679)) (node (node (lf 29139004497941) (lf 3391763) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 15033573472) (lf 15906250925) (lf 15906250925)) (lf 12175328519692063703115) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 15704342600) (lf 33538930286629) (lf 33538930286629)) (lf 62128917192781) (lf 131407411962027)) (node (node (lf 2886000675) (lf 3408231) (lf 2886000675) (lf 2886000675)) (lf 105015911276715) (lf 52232909905947) (lf 110620845065368920025317422))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 16644087928) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 141302345490653)) (node (node (lf 7822122132367603810436) (lf 3359011) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 10201137176) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 135805726957799)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 4228325427) (lf 131956025983066) (lf 4228325427) (lf 4228325427)) (lf 6107586579) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 3375473) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 122060489179290) (lf 1657386792662171728)))) (node (node (node (node (lf 1335443) (lf 141303419314385) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 123709890977949)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 15033491552) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276495052932) (lf 6913024035)) (node (node (lf 101715094462613) (lf 3260715) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 136350717116456) (lf 132503030849709) (lf 132503030849709)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 10805829783) (lf 3473749) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 138554169589866) (lf 66524279021593) (lf 66524279021593)) (lf 16577716423) (lf 139104127639725))) (node (node (node (lf 319495) (lf 16510632114) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 1187845) (lf 127005338443943) (lf 127005338443943)) (lf 12819243169) (lf 9298167940976811278492)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 11275477032) (lf 4094042157) (lf 4094042157)) (lf 5436416069) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3424567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417811) (lf 123157785346106) (lf 417811) (lf 417811)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 123705863954585) (lf 3375457) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487979) (lf 6510157849) (lf 7584211051))) (node (node (node (lf 630813) (lf 208915598770268) (lf 630813) (lf 630813)) (node (lf 10920724719606218129416) (lf 14630821978) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153024871049330848) (lf 14967070879)) (node (node (lf 83418980840616371656237060) (lf 3227925) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8707709976289488486564) (lf 15436226662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 1286173) (lf 3391811) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782356) (lf 119860995244116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 101553901350691461298487312) (lf 1071986469458690218)) (node (node (lf 11208532131) (lf 3359083) (lf 11208532131) (lf 11208532131)) (lf 855787295844221098) (lf 12765570287955624935450) (lf 132507192058063))) (node (node (node (lf 385055) (lf 25636356158) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1017924579749298371) (lf 141302345474257)) (node (node (lf 2080579607) (lf 3522851) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3260747) (lf 14832378013) (lf 14832378013)) (node (lf 4228177943) (lf 126458870415456) (lf 4228177943) (lf 4228177943)) (lf 5704933445) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 12685107373) (lf 68725987057755) (lf 1657386792661942320))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x336a6a7c02d005633426a6c327050925de4ff89769a970e2c62a8a4501f635260e4812e9a8f1f7c3814d45941a212269dcd3b06fd350e1bf802d0056212450788ad126233426a0c2270e1934fe536877114c934f616c80729a7729842de8a549a7321c4437836f03062f1a69bc3ad10a934d61d68852939f1abc381437f94ea0dfc4e78d339086324a698c8b7145a220a649c38b10a9273e1bf8a75139e210c6494d2585fe092a649cd25112629c41c68c93149134be43f8d279a46217a692c38b10ad348e6368a1e939f29d44218a7506fe0e2c5268857112629c444a8a610716315452280fb147e28ec0138c9314aa015409680f11a4d0dfe53a837f1a46293462a8a45005a00ac1d98d2f108229a41998361126224d445688b11222273c42c8cff14ca1c7c6928a489a5f31545228d2b876621521bfc0fb14ea210c2d486451a56348c5268857005a00ac014833306c224bc4988893116e22b45388c93145a2444524887f06fe096a696ca2f139134ae62a83b31489349601680290462096a691c84318aa29141d68855112629c444a8a6110ae324c6918a590b622952691cc55148a0eb407d8a3f1476009c0788d2499271c7c38c8d2314ca29a41bf86930f82324c67f4d2998722722693c5b114b134866908a689a4b01540964d238e3e1c645328a6919fe1f044e7887d116228d2690ccff14c9347e41c8d1d84321c7436f4953943a254a68dc6a9107d14a629385289a330e8c6614a198746322a45ac8b5143126d650d89b49a2f0d141fe836c91ab0e8c19684549157021445588d49a2b0fbc1e34d139a0a21ea688c83d0ebd343e42188549a1b0ccc5264d0b88ea12d2668c33306c1332e0a983e698ab31546654cc58f4601ca65fc41310e1245e45a891698ab045c4218cd119ca29341998cc506fe32fc48888ad12623152662c84301f6045c6688ce5149a0ccc6624d098fa621ea489ca131225341e43f8d0598da2722681ccf910c53406209836c99ff00bc0168c5e99fb1e8c4174cfb8f4e336a67ccbb5126533de3e08cf58d261baa679c6930ddd33c634987c10dd933be66e891099db21ec63689be99d70c1404c4ce98e2a2142294c52910f5339e4a883fa997f210c016802910aa0ec465f4ce5874e2152671ca2312613386666887a99bf194c2d44c55805a00ac62a8854998b332c421802d005616a43228855074e33145264cdd9446272a66dc7a900e533665e5890e99af210c2d44cd199a2295266ac8490f823122669cc5110f933462df85c314c2225453a4ccb999629d2379c7cb0de5333e4578a10999b31bc42448e9943623a2665c5c314a9332643f853510f9331e0428141119a23ae50e88ea998b0d84622cc45125d330e196845c998310241f04cbf84b6292265eca1517fe1bb265dc49900e532e649a825b196f22c448a4cb5906e24bc5178a009967197427485f69963194c2f84caf8926164a656c7ad00e532ae38c8ca98762214a653c8eb143a238a652c64510f5328e31a886c9943283c64fca23144132764218c9b912a214264cc3a710a5325e5e5892e992b1f04649c9cb0dda324645689d6991f191c43f4c8d8c8a16a262ecc5d1229322e196845e99131eec3824c8789d617da642c6190be1320e45a893899030ec4196828298ff19144414c7d882a01ca4d0ca0f144624c41b048b39166268263dc88910a9266e511899a98f30eac42b4c7797e224d263ac69b18e71f2c3754c718c5a164a637ca0d18db28bc5164c6b8ef62992634cc391419319e3ff8c659422284c4fd4c638bfe218a630c4a90dd5317e34986c698bb27fc50a490b9416242a62dc3c5128f22dc4a34c59866a315e016802b06c131561d383611499314e3cb886e98a3284c5194c4f874e224c429496f941625ba626c69b106d312e6228a0c98932834623c8b7145a21f2602cc051261311645b8a2d10fd310e2b78a589883104c22f4c3f9122214248fc9f1123d30f619a83ef06b930ee4978c39945e275261bc51900e530d624586c698671a4c3624c318f021e0c0314c2f881e01ca616c56f106d302e2878c0a98570b8c148496192f2286c4b04c298dc21b7c28d87a500e5309e37086df0a36126a60ac54918293096154876498471a543b4874498431f7c04c4c1f8fb21d9260ec841107d306e34a87710e85306650f8c17945e277a60ac3090131304e3598024982314441688072981f14442fa4c0d945e243a605c51110d930261e985f0980f272c602ca23141d300e1c086ed180325045ffc9ff13b52ff611a8237177b2ef40084bfb86ba2fe60f986e297ef03341b04bf587c206bc2f84bf382a617c25f8c8b1139d2fbe118838097db1abc41f4beb913e00425f4c6e30dba1c7c10e4bd1802208045e84be78c4e01ca5f2c40d178d2f8e1a5834d00492f863af876505ba14440394bdf919a2f760318bdb914223025ecc7bd0dd92f5e44e80d51137226c0084bd58d6a13ac3b14bd380222f46031889b143622fa5e7c381179b28345e5ca2f12752f264bc8a1b13112f1e3cf879d00e52f161a283fd07c12f0e210887c9783122c5a84bbf89ca11fa5dec085113e28744664bbb91422ee64668084976f217c5dac8af14492ece23c84770eb92ec60758598975f084c1a48367004a2eb624b85989757082c1b84ba981e216625d3c033018205d40aa808700e5) (ReplayFast.packedGroup 6 0x1c4436e86df10a239b4443863b092e13b441f87631cf32f8c1554e778112022c3f64e758112022c3cb87ec8fd7022404586a90d4e1faa739cde31ce318b47144e6f869220fa736c08b00d2008c0f084ed0ec539ae45b80a9014a39a45758e2911161a32734c7a10152029c442871b105d399e35382190e261b82732ce170dc5398e3b48e609883029c05283a71881398634a86c49cbf1c4c36e48cf919e021272ec70f0db9396e3dd882a9cb3108419d887f1caf37cc1c149c3938a270a72ac08714fe03c4075810c9ca71dac42f4dc78042054c6e34c1998321d12728c0fb0705393e2758bd507ba17da710c0a501460eb471a4e1d8ece1b7a6f4cabb01e20e940984ddf87de218a6a2c2310709303641b825b181a280245bcddf1a8a22dc6878aea916f377c7108aef1bd219142fc8e37116d35166ef8e2115de37a432285f90716387445b8aea976f21243bd8bb6916f029c0528d45116e28b443f841f08b60fa4726c863115b28844568e3b941e212270ec84310a238742d584a51c762b6c38d87110e3e2b9c56f8abf0f8208c4724c87b1bde1bc271dc8af1c760e9c56148af945a28cc45b88af143e276442f877b15ce1c8438a8abf15be1a4c6d84e1d908621441c580fb1c920ecc70e4e4b9872287a724c71b0e221c7c5738adf157e1f04118887b146622bc49f89d9070a20cc3764e47810e29fc08f80bf021938ee199838b014e029443f841f08b60ec41f48abf10c607fc5158c8306b9377e71086450bf2022c04386770cc217942f38e3b15d6210c6ef4e4590f6390e3fb8e41945a389e51789f69bbf2bbc4498ae71c4e213c1d883a7087a11245618e41145a22dc50f886310be0fbc3b3877b0ed62b1c56d8ae307c21aa46ef86de9c83022453f887b10fe374c3dd87c108422b8c56f8ac70d5e1c1461282429c4f2b9c57788571c82217c50f88b7145a21fc713841f08422f145634e4195ce022c04487670ef61dac56d8ae30e221aa471fc7ef0eb938f61a283e09c7719dc7144e39883e0fa422a4e37814a028c1c58391072e2b0c55d8e3581e204c2719cd2310c538c642f8e2f9a4621ea716c5c1157538ae5db88489c532b5c2de8aca9c4f029c052806700ca21ec43f8dd30f761f0420f8ae315be11543578765083a38961e8883e9c47327c4e04e219bd2022c04386230c5a198270fc7bd0d361baa70ec08714fe01a4521810d004202fc24e85989baf12946eb4e15819a385270dc0fb0b55386607583729c2f08643954e1589021662709cddd107d38460ff8c329c1f11f425a4d2d9a5a24ea6fdcdfb15ad38360ff86c69c171d5c1f34e098152029c44287151059381e42188509bd337a47008ad69c0b2b7c3e0887a9c0727644578a3310f538066fd8ace9bff1c443f74dfd8ece1b0a6fdc5b1159537e606c83609bef08c43764de9959e19dc6f18de915d5324611888370dda32445014df5870237ce5198df1942624fa6f7ca331bdb284c4ec4de9908621546f48aca9bd707fc1ae8c77186937a61d985b91575379e41b8a01116e24bc4e483610b1a1b1a6f2c6af0eb9378e5678de18b6e2b2a6efc0671486078c10e4ddd803e008435c4ddb84622afa609ca7f14861ac46094dd987d2218a6ebc7bb0dd5325e64b83829bab2b9c6e9c7bf10f5374631185ec9a271a543b487bf1a261b126e7cd050d8937361d588529b97301c3624dc98c3a21c26e3c4ef0bed37165da8daa9b2b1efc6ca4dc3849e1fe25dacbb5139937062ac87f69b7f15644004dbd883e108422d8403158d36ee2fc859a9b7312243614db78ee221926dac60d10bd36ce44588769b6308c43774daf868e0d240124dad8d2a1dcc24686c29b571dc44304da98702334c49f4da7946621f26d2c6951b471da4361489f943a227a5f5c5590f7e1fda450c8a1090e2faa5efcbdf0109368619983829b3f1d2c3a284fd09a5367606b835e9b371f2c5714d998f961bb26cbc6450be122fe45f80629b2b107c43e4bb7976e28426c9c48b0d852eee5dd88c0913b21f420f83de9137227444d4d9181b20d7a6c7c48b1b1b1b0c5db89cc9b1702143eb88d3137627ca6c4c6090c16018a6c3c289051e17742ed8137027a13442658bd29b0b31dc3624979943625e26c1c4770a1a1282651c88d1b0231f43d38ca29b0321c4437863719f535fe4318a1f1afb22dc5168bc299fb159c67e4d7b818e043263ec41718f935e628b85130db935de3f082410e0935c66b88d758c621eac4364d71995a35c26b9c1c70c661a226b8c86d10de18cc63e4d6f981613b26a3c4b31a8d35b628e80730c661eda6b5c519093535a601184b10e061c243f082429acf14642504d658fc220b26afcd5b0f561eb46af4d638d4e1b826b0cd5b0f521e9c6afcbe700e6357620b88709ab721b4437841517cd35663238b789aaf067c0d5845a97cf18a45f34d4b895a11fa6a4c5450a7220b24efc865143e22dc4ef8a010e86175441b4d3b875e352251fc41306dd24e669d837f18aa291407d8a3f1476009c52a80550b7a29840e48d4b025e0e9449c4d558cb21a12610c7e1184122c648a88b11aa728544244c8b8392322a6a8c7bb10f5350e078812a9a770dfc69d8a4d072234ec49ccd43149922d649c88b5109134ee52a837f1a7616dc52c4d3b98aa29141d48d3b01f603c409585970cf216a266dc17f0a3a)) (q (ReplayFast.packedGroup 6 0x7cc1ae4f0f9086215a786c2191a2d3c2e3bd87f910c20c341f484569d17067c2278e8a9d030d347404f098c8a1692783c7c10d2628cc51a8a1313fe27344ec89fd0d8633dc3fb84ff08c6123a782c19d02e6072a781c1c102a206c2780c5f91ca53bfe68b8b269dfb1c844294e278e3e214a4eace2713a93bee2df8b4c9df3139c23f4ef78ff23bd64308ef3993e27e2778c3e707be05dc5f04eef87160e4459383fd08a933163b3875e8f631e9466247af8f5e01c43d8496b943625aa776c6c50d921a5c2474eeb867610841e34ee980de01b43d94ee78c4621c4772c5f10bda0b740bb8c0b00e53b8e0d581af0b51390e7218bc299a7334c4ec4c05980a0d72770c6370c6a01ca76fc6310c6601ca76ec5590f7a3b6e3b587f69db3212463486ee9daf0dc41b6818101ed309e6138ed5806e1b82769c5170ad13b463908dcc9d9f280c41b4ecd8462300e34d8c029d97083436f4ceb808e33aa6c0cd811d9300cc01b85989d8f2cec762cb391d8716c459f4ec18e361b92616c48b185a1b0c5f88a069d7f14544154ebd83fe3adc7084ebb8d261a545c94eb982ee17d2465ca1b11953ade63b835c9d6b11dc2774d298dd634a43614eb38066060467d4ea5806600dc2cd49ed943627b2751c33506b93a3e3b8885e9b5f290c53f8dae933b284c4ce4e7f87ba20fa73bc7f71cee27e2707cd271ba5304e42f8943976a1b1249fca13139922be7528a3484c7098c4578623159e18746fd48af95de378c5758843116e019c03285f90b5203ec73f88af1586250c609841d158e377c5128a13127e0ccc05380a50112021c210842f07060e2c22a4c1384c6378c57588b7108616a42d280a7014a290c53f8be308f611d42fb859907a60f647238454928717e41318de315d62bbc45b88430b5222bc2d28a7f0116250c083883f1826383a73cc89319d1250e5618333108616a407d8089010e019c5218a7f011601a455d810d071e03147478383127a250c511895d144228e46ef885f10c621f4563876707d21eec6e38ea31cf13a3e04580691d1d22be1318e7f1bc62bac45b88430b52021c53f85f91c4239540868d7b0b32210c2d480c5011601a44578e8f883e10847478ac6915f210c2d288af1d63224c6724e8f9b8e0f9c41f875b0bed22be57784a510863a3c43e83a710ae0dc445786d915b539fe45b8de315d602a4052806500d239fc3214e8f95ce1f0474f8adf09623a3a706c6931c193abe3bd8cf71c96217a4baca1312e9378e6f182630c3238a2756c69b0f9637da755cdf107053aa6075836e9d4f25744a14e79907e1d743af84eb03da39e2752cbff0dd53a8e2fb875b07c93a863ad83e69d3f1f043df8adf0d5e2b8a74ec21904f53a6e21083829d33021c0328e978192055274ac845004212c408685ae9d271a4c3bd8d929d231dec42f4e8f948629fc6d7883e9d1b0ebc22a4e77944639da745c10d1af63a0606283e084c722dc05480a500ca01a4131863b0c82223c3464e71908a39a2620c5910251098e6208aeb1ce2098a722c1ff06c138262ac8e449883098c3168ad71d0222dc6204ce9908233a26cdc0a9014e1eec4158e090f22366c56f4c4195a6191c6208ac3108621541c583331b7a21fc5198a13127e0e0c744c0fb0b5136f605380a51b793a1e41b887b18a331445024e819112098e45b80a9014a0194034863f0d1a3a0471b82629d0b2aec2e18aca9d0702a405387670ee220a43ec8ae284c722dc05480a500ca01a431f868d04c63a0644a8aea9cfb08f43824263916e0194034863f04c62b6c57785f9015202943468bb7112e2b9a48ac84517d9098e131806500d218fc3208aef116e02a4052868d014e0224521808b0bf23a045758e8515be245471b8849141e28445118a13144228cc42f88630ece0fa444b8ae70fde1f04729887d15c6107c354875d08aa13b4010847708f616642d3811f01e9245657585f9116e3a145778e83107220ec71b8849141e285451189ff1442245442f88630ece0fa45658adf116e39f4743859101e21b8c55d81f304322afc118804b04b53a1e2cc86d906e539f656f8a4314fe39f436e86df0b4e125c0f9821904262afc0128231020e096c0258aba9d073a145758a7f0116169425a84750b322b2c0788e829d0b2bac57788450b522b2c7438e8515853a1e42285a5096202a4052868d1d0e28945098a111c6e2122743ca4314fe377c563889717c62b9c68d8e5315c53a165758e85014a028c72a81311d053a161d28e838b862aea740c0a9014a39fe44a868c9cfb29fc0458d0b0db939ee38887049cef288442f4e758d9e20fa131c263159539ae666887c84c7098c5758baf15ae18b42db8ace9cd312c42d24ddb818a16a25d7c5bd15d51fae3df8e431ba5098e3f58ad3116e02a40528e6915ce39ac57182630e222b7c34d87bd175e2b5c3888adf0c8e21ec5198a1313b2376a739ca350ffe39b64ff89fc975f221c346426390861fac45b806700ca290c53f806910ae214443388870c7639b473986a70e0a1b7c41f826303d22ebc10e4e7394fe022c68585a49cdb29fc04586dd0d4e1aac25a85a49bb71c7c6ed86ec9cd702240338a43011601a43cb86a90ebe1d74276802308ee0aac36e8be9068a102441f884b10dd1fae044806700ca290c53f808b00d239ac3f58e7315d639d473b87ef1082) (ReplayFast.packedGroup 6 0xfa420181c916da014c7858f1110c22d8c46387131e362d92712cf7916c226e45678a5b0f7e2d9c71283271ec62db42018edf08b221cc0e38bc69ec73de45b08f65164e389419383210f822d947a38b6b072221245078a23144226e47bd877b16c61c4c7b14f7b8f822a5c5678a5b10c20fa422c81c7038201cc7bd80989c4b1f045b287bf16ce1abc3dd89b908ae21147124f659ef22d847a38b6b13722d341fe8f6508b13dee5b285610f761efc5b384dd0cb212cc2a64f799e8e3dde5b58f758b7a2d32465c8cb01093bbe7af8f711ddd3dce26e875c9d170b4415649b99e8e2dac5a689b916d2225c7454f718c223dbe1fb88629ecf218442f83f707ea183c0314f6185ea0bcc1c04f5f88523d56325887e93733d1c5b58b4d13723c4e1d78f609ddf2eec6184d8981ae0fdc1af4d25884e2f7a5f1c3f710c6272e0b7835e93733d1c5b58b4d1eaa2f8c7a38b6b0fe609345668a59152a296c42d88991ec626e441c883b108a2d944e5830d08a611341f08a2d0ff21d9c3bd8b631e1a1b7c5938f2f04de3c4c0988af8945b27ec4fb8a13145e27645088a2d109221f41c88379164e33c47868b6293972f8c3f98f4710b622647b18b6b049a272c1f483fd089e2c9c7778333109228445078a13144628945198931140621847b7887a939726e44228b6510761fcc7a3885b11322f8c5b58a97159e296c22a83df0392014c14282831396083469249b997c61fcc7a3885b11323d8c3318b6b169a093454b8acd14b22a547b3877b0f062d8c7868b2706660e444248a0f142a284451189ff142628844988a0313fa28cc43e887b084e10a47b78f5f061a1ffc2a88085119a234450e89f1118226e4618865107ee36244314f6f8c8a1dec5b18767159a29645678a5b07d210041ff8863118e0d7403985f903aa07cc41b86e50b9614342f68b5e9ecf2f8c3f98f4710b622647b18b6b152e2b3c7b3830d06421fe44fd89f7142628bc4ec8a11145a212443e887b07220e5c1bc8645164e2be47868b6319e22d947b6c5a50b5212cc08480989ecf2a5c7b38f5e9ec72a5c5678a5b0f761f043df8b6516ce211435787030e0a12cc258823f047a0264012865b0382053408581b097c73d1c5b58b4d17c63d565b6888f1d1716f45b04be397c620ec41c87f31e8e216c44c8b6b169a093454b8acd14b22b3c4228b650e461f0435d8f0d164e0ccc1c88849141e28545088a2313fe284c510893113fa276c5198f1b10fa21ec21386451eaa1d9c3b58b67118e0fa4745830d08a609e47b148c78f06218c1ae835f040a05bc48388c718613a2e22a83df039207041538e8b0132169c2a485410eb93d5643087f71eaa0fdc1fa855517b53dae03188c79376231a7b4ca13072228444244f6787d2113c4308eef11593d960e48f618b862be25f1cf4710b61fcc44c8be316d62a5c5678a5b1ec20c34190832708a6113413c8f630e262d8c3bd87f913f627e44fb8a13144628bc5088a21145a212442f887b07220e5c2fc8645164e2be469d81310d0e03b408480730ac202627b1cf4716d61fcc1268acd14b22a5452d8b650e461aec7868b2707223c4c4248af9142a28444ff8a131a7604c44fe8a331d021ffc43d80f90a9e19140c186869ec33d1c42d87f311322f8c5b5824d152e2b3452c8f5f07d20ff42278b271dde0ccc4248a0f142a288c4ff8a211262276c430886306ba0d7c3bd878302de2d8c618871311862d945058f1b120a08125f1ca97159e296c3dd87c10f7e2d945b386af1c4a3d7c19082690e1a12cc258809917c63bc41f082a9029a0092712cacf14b610047128be09ebf115433e81c91d1616a27aec76b10c13d6e2ff8b5e9eb3209c28b882c9eaf3c345934f558ff221841fa83149e8f3d1c7a64f53942627344ec86c3096e33da7a6c3b11a1d3bd677a87f69e8f3d341d88b4d1126222444a8b6916da2d842ac8f471e1e1c645b24f519ba6348c7294f4790863d1c5b18f4f8e3e3c3a7a3c77b0fee27ec4fb8a13145e27645168f469e9b0ec45678a5b0f763d347a78b690e420cb44138457105a10041ff851700e53d3e42187c119562d927a6c7bb10862a5c52d889316d21f043df8b6516ce1c64357870309622f8c41f4f4b838e116a7a4c69316c53d1e67b84a51e8b3c2443d4f438ca616924b3c46312cd227e44f801092cf1fe43fb831509fe24ac24789bb12cd3d0618a8bdb80c62f6c4934d119a220f7a79fc063091e230c79eca0b12c93cee17382e507013ce615383de9e23115c788828492c728744b14f378ece1dec5b68f35880621ba799c4031dbe21ca798c76916cd3cbe060817501f13cb60f082229e5707a40f383de9e5320f435486ad055a0f7a793ce410ff13c962ff885e9e47348c4304f2187d2288c51088609e3f0b341ef49cf8f761efc4e78b669e3b19f422a4f138722212450a89ff13b61f0478d8a11142628cc4fe8a0f144624c4199887d0852109c7894f1b846a1a7c3764f198c8e3c563e5887a93972be41cb8849142a27fc4ed89fd141e288c4e58b630d261f0467882271e2a0c343fc877b16da223c2e08b609e2b2d8c5678a5b04fa07cc36287690ef62d9c5b68403111e3c5422a834506963c1411182a107c53c5e15483de9e2b0f8478284549e271f043fc87ff0f0614a404288cd143a23044818c31040a035c1b04f1187d2))) (q (q (ReplayFast.packedGroup 6 0x27c18a4207805a081a101c02d040508160168204847300fc11c44ab808212aa248c02f0921123e017848e8ab702842ad404f8052013a026c0290099037e01580de8abf02842af455d814215726bdc2cd1e5935ae4218ee29acf222479a4d39874e345a685c3a31e1932ae0548ed298a301246854c4d806e35aa615c0371acd30860228d7a896b012425a449f806e127a02ac04300a915b6054856c8ad302a42b4456b815215aa07ac03301e903de01980f681f300cc07c432f814e0cba028c04300a1014e0218052982b0ad461541cb814a072a516c04918290436022810c8493011c1244243808e090a24dc0370935089601a8224848f011c123424b808e092a122c0470489128601b84a0893b00dc24e44a3806e128a111c0350445087e01a821e844300d4110421d806a0872510c0a51e0927f60198f2e92cf143475a4965806e360a49dcc4d18a2220a463c8c712ce2dac49d83af15f210ec21e8965152e2b3c215842d013217045b089cd8aca3e2a49dc93b139a21145b249cd92ce2dac4b289cd1f1223324e6c96716d63c2c4b2c96716d624ec463841f12ca0e2c4228a2c92cb24ec422896512ce27345b54965927621144b249d989d217b24b2c9fd16c2223c5b68b6912ce2dac5b28f0716c625943bd89d893fb259c7bb49cf91261c8442c4967908624ee4638a97159e10ac216809912ce369c49d832d18421c5c4168565169a2d8465585bd16d524ee5b48da712ce231c54b8acf085610b404c841f12760e2c1d883af08762dac57c85c116c239ac3dd87bf16ce1abc4e7826b0e1a14ec2a3868c92772da46d38967118e2a5c567842b085a026420f8a5b1f022dac7c68b6113fa34e45938333072239ac20f87bb0f7e2d9c3578849141a28bc49d8381044e2846259870c93fb2dac4b388c7083e2db4784887d146628c451a8a13144627fc5088a2113fa3e3c5b18f5710913e3e3bd884910be1fdc1cb85f90a9e2be47b6c1c90d1d3c264638b6d16d6369c4b38a97159e10ac2168099083e3db45938391139e1c4c4248b6314222edc50985f914663c2443f4f6d9b4e231c5b68b6b12ce2a5c567842b085a026420f8f0d16c61dec7b68a0f1422288c5098a211466217c43f85f91e131914784853b0d093e367c08f769a73100c7868d3910de21c468b8ee90a3a08540394d39868a34e27c0cda712ce32aa713ce4110f9280e5118a031899369e7138b6512ce231c54b8acf085610b404c8da716c215947c08b6b1f1210ec7c5c6590d193e267c68a97159e231c215842d01321594196841f1f123e2c7354f8d87220e5c5938af907fa072450c4f8b959e296c3dd87cb10562eec5b34f898802071c22f4f8187623bf26d3cf8107620ebc6d38b6a9f0f1e444374f8588062f8c22f4f819f023dda7c1c1c308bd3e0671389671df93cde2a5853d10593bfe413853f105d389e5b288c716d21f044b3841f1c4e2dac4e6838b1cd527365b288c716d21f044e64da78b822be24e6c41f1e0e2d8c3498f371b4e284c4e68a110d8a21240f983911dfd3c1e463841f1eae28b2713cb4d12ce0ec47138b631e6e276634988c70f82107c43e8a33146a284c4ff89cd13b227f43618cf7096f12dc3fb49cf8966273a4b3cf8116c2231c54b8acf085610b404c89671e0e2dac7b68a1114263e0a7b6ca97159e21241cb8af90cb23db27c1c967118e2a5c567842b085a026420f8a3310fe12cc7844f819e0e3dda7a9c4e90d5e1f8c3ae4f0792ce231c21e898d8e32215a4b3c8c7083e259c5b5898d16c63d5c7858a2d96ca33545b4498d92ce2dac7858b650d26259c5b588c7087a107c5b487c1169a16f45b0888f16da1dec43e8a2d14663d4c3fb4965918e2da43e0869316d610f454b8acf085610b404c8521083e2b3452c885b0ef6226443e8a2d0fee3c1c3318a33146225945098a2314162734510898d0d86217c282855a92cf2d94463843d083e09345668a591126222444a8b6916da2d843e0887d146628c451a8a13144627fc4e689d9144227f44b38b631eff1c7c42b49678f8233c4349877b186633dc11b87f70d862184161855912cd27964ff89e49efb19143434f7b884e21f27bcc7510dbd351e4228d469ecf28346368dd29ecb1d542fa4f5787160e447ab4933942624ca7b1c845107d3d1e10b86de93c3288c4f04f3382e61162789c84119553c4657c85c316993c2e44b88cd9eea2d82460cf710f9e02144668a1d11823d9c3bc877700c53bbe3cc875d0a1a1b72712c84110ad336e0d483e09863159c3454be390de336c4384bbb8f261e5403948c79e8e2dac5a68f13118d276e5e3886e93730a841ef49318f8e1f247778f5f17763d9a463c9b91e8e2dac54b8acf14b63de45b088c716d20cb422b845d07d20ff4201840107fe07245938b6d00e6014c19983911092159c5078a15144627fc510893113b621841ae8f110ece07cc38e8717105609ec5b18b650f76089c35f86ec918f3de45b08f4716d626e45a68acd14b22a545678a5b1eca2c9c1c88849141e28545088a2313fe284c510893113fa28cc71288c7061a0c9c3ff87f90aa21d9c5f18f3316d92f8e1c8833310fa109c2148085119a28744608be31861231e7128f4716d63d945938391109228544ff89db13fa283c511893114420ccc7bc8b611372093454b8acd14b22b3c52d845708ba) (ReplayFast.packedGroup 6 0x21448109008a04715dc2ba813b177940868078b0f1a5616fc57850098e2240242df83b31601407e58a900f16fd40765cd855916ad35be3d686a910de0b6416786e30ebe1d8c24b85451add406e4bc88bea0331c4438d90090ab22e5280bc5970b26033436a835f07d221da7ffc87b1ffe374c3e58b94a0231aa43cb875d10da21bc6059010a02b10847e350138d521e5c436886f0dba1464808c1850c75403e7c48421071a08c46f9cdf31f8d403638d86dea01710845f750098e222d52803c3b310b140161c68bee9d0f1a6c3e58e86a00728c443d500196ae295c5658fe09fff3ff43e08b9b15ce29cc7f04ffd94d62b7c7f08b929ff71a9c38888410e053fe6077859c9fef125c23f4ff58d4e1b727f9c53b0ad13fc643f887b0f9e1dcc3ba83ed1fdf10942118bde9fdb29dc5758fe117392f6e12d825f05ca2f6c18b4feb8e2a214a7f4c87b1ba61f2c5998715165d3f9e09e8bd29fcb237c4614fe3816a178a7f0cfd70c6e18d47efcbc71fbb31f44374fdb95a6007400c801b13313f6619a89929f973f2c09f4fd790da21c420b8bc69fab23944674fd39f123f464c98a309f9f06dc45488f49f9b228c4be4fcb91d62ee27e4c39507222c2a7e3c33b07013f1614d87609f87166423a85aa9f832e142ff8b789f7f3e6c23e85aa9f7b0aa477845538aae154c5ef4fbb81e610441b74fb9872e0e545784fb7962a16f45874fb58352055a7d9c39f0096097a7d8cf8916713ebe0d181ca9f5b1ec403984990dc53eae181830703e13ea6120870c9f4f3e245a44fa585522eec3af4fa397761d727d0c0970a863e7e3b28a2f05553e762a3854308fd3e6e02480450b553e667c48af49b331a6c6cc4f97970217fc5ba4f958f7a1d0a7c9c1a902a93e4675d8f8f8ee21b0a7c6c9f1135a3e2e34a86c29dc73b8c5cd877117193b5601a8ed49f13108443f4f85967e2ce42df8af49f03152c3308093035a1fbc37c85aa9eaf1adc797c347107d3cb640588150eb93c3635a883e9e133c24785cf0b0b7a170c57e4f0b96a2170457b4f09970a2c1c2df8b5a9e0f1ac43814f05868e20fc0f2836c9ddf0dbc1ba8347043d015605180549dc71dac3bd8b8a9db329dc57580729da72df42e08afe9ad32a9c6b4877b16fa17fc5b84ecf804607b42768764956f1ad435b8024943b287455b885e9af735c431f85929ae316640c1859294ff22dc3108a7e9ad32a9c55bc86107de2cac2ff8b2895670cbc16b8aaf85961d7a555c47709262a3a53ec01f069229f2553cddf10be1dec5964aa387de1dec5418a9f99f2218254dc5f5151e2a5e037815495270124023870c951f1d7451787b895171b8c511c1e114452a1e354875f0dbe07b45114a8383fe30f253fc5e50c4a28bc0394a7d81d629ee1b8836f05b2087a529c4eb09c61794521c49d0b25287650e885e947713ac23f4a2f8eba0b443b24a23859a087250ecb3f0bfe2cf250dc1fd1865284e4468f849417223c6b84a098d6235a2012ca730049281e52d8a08940b29ec5034a0194c628124ffca77140127c653789fe938f295c4f849c5949e271a4ddca47138926be53589ba935b299c4d749a9949626b24d3ca531351266652f89a6932f290c4cc40439482265a018c031008500e651e803892b7009c4ad4099806a35ea02ac03100a90146018805080a700c4029404f8136013a026c09b0099013e01d804e809b00ec026401d803a026200dc01b0131006600c8098804b2abc0124a09952e0092503cab70049281654f802494032acc01249ff955600924f8ca930049271e5458024938b2a0c01249bb954e00924d7caa3004926b6543802493532a3c01249a7953600924ccca7f0049265e53e8024811f023c012408d811a0092024c0490049011e02380248087010c0124039807200924adca3b004902460488024808b0114012406392b6018a008c95b002124b64ad892c810b26ec04248a79376229a4c0c9bb130123164f888c4915327c445448a593e222924bfc9f112fd23e650588f89147282c451490594162412472ca0b11c9237e50588de917b282c45e48ff943a23fa4caca1d135d25ee50e897a9237287448d4903943a240a46eca1d11b923f650d88fc9233286c48c49859426261246bca1311ad264e5118ece88e7288c23948d99446236205eca230179264651189a89293288c4a4495f945e257a47bca2f11ed234651788d092bb28bc4d342c992ba0b22469c95d11a5253e4ae894e930f27144d6453793fe14da0eec9ff03b920de5048836930b281441b495f940220da491ca07106d1a964e386a48af3265c2bc48ff932615e247ec9910af123ee4cc857891f326542bc4537930e14da47bc9850a6d11ce4af84728593248c16441dd91fa077246cc8f903b9235e47d81dc91a723fc0ee48d191ee077205ec8d70179232646c80bc810b234c04248c591a20212031c8c900c5230e461806291532314031401191520042453c8a70021229645280109147228c0084c258d6e309275ac6951859304e3bd8c129a531a4c6944d69803a35a25fec03f17f92f8e0528be29c2703247094e95803a3a526b0c88d1ac1369e3498ed89b071aa477746f38d361bca654c71f195133061a28cc09aef1acc6bb4d73911e35ca081c03d02050c5e04f8316983f1abc60f4319813e0c620dbc09d036d037601580dc862b)) (q (ReplayFast.packedGroup 6 0x17ec2b78a79156a0cd45198a31146e26144c889c30b6a176c2ee8137027a04ec82b904a861f0c3c7c4864716be40445bc505b90862144388871b16e62ddc809c7c117854046421864720253ff663b8360861f28dc4e18a31132228cc19a83b91ffa2dac53a8ab115d22de42b785fb0c8e26142da85dd0bb61a4409b813d0276131c82b8b8f061e2e74808879710de21b43b18185059e0c0c31d82ab0a320784371430f88e228c44c88a391b0e1a8c26584cf0e6e227c44d88bf17720fac0fd830f0591415e23886950d32227c00888f3130606dc33984f70a4613527fecffd0c8e2d7c42190129ffb3ff48288b5ea0ab15c42b9889aa0a316c45a750138b6a34ac57d4ffd90863ff482890130b6a412e428885507662bfc388900f1601404e5b18b672096404a828c843066a214442a904b0ade3a1c2da83b315fe1c44580504b96c61c448078b649ffb210c64981ff108628cc499833506c221547fe80d9076640b62d88af69ffb0ecc77dcefb15f12f6e49989131d460fb41f58bda9c2b2c4470a8fe98b662c7a70acb11108621541d985b515e10ef606c8af083bb07741de8b8714c62b5c58a8b7d165607fc19a8e15170a0e6c4248a0f1fc22e0434a8d6e9c2b2b5c531884310aa38547f08b809c2b0e2c19a8b1503fe1a546b7893d14623e242108a4f870614de32280fb19ad0ef60ee83bd165a293c5618b37165214dc7f08b308a6f2c2c29b902c98e740e44c98ad38aee228a29bc64715822a24526884310aa381c7f4838b146628c451a893f1be237b456981f71a562bcc19d842107063f1c81c80fb01fe03f4118822d114616ac59788cf094a33a426787cf0a6e2c942ac8b3295a7381c34a8d130d8e2ccc38a8b2f164a12e463943bd83ba38548258ffd20a22b4c0ff839b066a21245078ce306ba2834636887f077a415482b8b7aa0b31b1c5dc850717b9415e6718361019a26442cb8d6f0bf220c42ee505583fe0e6c671835d07d2338c1b080cd19ba166424086c90ece21ba829c78b00c627aa7fecffd20a32e44827cadb14ce3f845c54ffd9ffa2b4e3238a5f15a62dec7f08b749ffb403c7fe8ba5209b210c6958b5d208716fc5844ffd9fda3ff442281ff066a381c674885520860e2c4228ce31ade0d8434880cd0b2e166431a849d004611d47e185a5035a3e04330870d012e090a825ce1516422afc5258fe1163538560ee8e15162e2c4c3238fb7163e210c42a904b163233a45878b1d0fd71da42ac87eaa0970e2c4218695066a1f2c43d8a331be237b437584a50b5603ec74d5049851e2362823cfc9208b21247f8cc6f1f1138560ee8e1516f62e4432381ff14f22bb455a8d1317463fc45d28ce91fff403c5cc4ff183fe1a541cd8849141e283466e8ce318da1b147f88ea29c2b0cd470a8fff0c8a191c5b88b790d2a07fc42185a510aa12941c58d6f13ae27e46398b7319d22d3c5bb876917d53ffe7ff904394623e2281fcadd154a2f7a7ffce151ffe0e340ff8695066a35ba7ffcb8f10862d4c69585bf15fd385619a857b073638543238b7114ba2b4434a81ff1092283c66e8ce313261b14363835d06c202cc3b9877508ce0fb447e88be9dab07fc6b74e1587360cd42bd8849141e283466e8ce318da21fc43d842508461f3c70a8b7115322b445a7869503fe23144af86c706c202cc24185789c2b0e6c4248a0f19c6264466e8e150b7a2d4a70ac39b066a1a540ff86c506ba1d9c39983e9077a21dc2fc85de9adf337467186c71c2a0d825fbc0cd0b3107767ff8bf7207e2e1c5318ad7162a2dbc5958d6f0c9a193c5c08b8507362b5c56a8a61153a21245078a15141a07746368b7f20822e0c3878ed4a0831efc5e1503f97ee3ffc323903d96f240ee2de8b4ea0731a8481bc575132507765ff83350d36264c2bb85751ece1bb43e688cf11460a3c0fa81dc9ecf08bc1158bbc97ef3ffc5fb8b8714c62b5c58a8b85165635bc1cd8b811ece2dfc81ac7cb19c13d9e7b38ccd15ae374c76a8b829ecf1c3c4248f6717052fde7ff8bf720672e942de8b5c97ef2fdc816cb35200316f45924bf797ee40045198ccf205a403c58f5001877221ec3e58fa70b7a4002818c1f30dbd2fde5fb83b9206240cc5198a35146e333c73689c30d4e3b2402a8f09205a2bac5ad8fed1daa2e843df85590fee1d9c36e86df092e126463e88770bf23b842c88673042206cc4ff8107025140ce7d385bd1596400476a8dd316b140c65cb85bd16a93b563538ed50f42351c36e9025093220bc63e832b1dc221da817c6e10dba40a616d821ca04b35e42b44bf797ee40042de8fec97ef0cd48128a33146a28dc4998df1199e39b44e190290e1e0154784902d163e2d6c5d085590f7e1ffc1c6830d15d63b2480b85f90c6a19cc63e81b308b6107c1c1838101f6093c5fb8128a05b2124815c39b1f6d40a65cb8b19204f0e6c424502587723e9c6e985bd16aa1c3c5ac50218b2621dc24c8c7ca03f0fac0fd835c9fff210c42887111ffe2dec5c38b3716422e64323900e9fff210c42887110e363b247ff86450b4a1294810864715ae2e0c5bf8d6f0f82407c5c0502195a62ddc5b987c11ade2dd480fc69b0dd640265ff8a35178535be3cb8d6f1dc221b27ffc84310a21c4438d8ec920122c2c5618b2f1ffe28cc6f68fe11d5a2cc2804c84310a21c4480f884310aa) (q (ReplayFast.packedGroup 6 0x1ae1dc81dd00d62b0c59b90db188a2c9a86dd06316554366420870ca1af1a5459850d596661f0459750d396621efc59950d19dfe15a2867c87110de1eb45f350cd92f62ee2450d06712be1b1c1a088a0a0cf1a6434b889e80d707741dc806b170e2b5c8338c4516c1419e8338b14a1970364864d06915f9431e35386a9216f2dfc3e58b80937b22ac4de8650a0cf2b5c5318d5f16fa07fc85b8d5b1fbe1d9c5c086950d8a274c6419066a16f2e141cd8849141a31b421090b710f943167608199070542de56b8a631ac23f7c187cb830f7e2e02035c30f00d642dc2da8b08a18715c42b9889ea1831aa436f50bf8e361c445d18b991be71f041188df310f942f60f382aaa177338c85cc843216942de2d99069174942d649e8a31070621fc646c0fb191901ae187806b03b942ae4af89c90d8901ae035909f8b66404284ac09b013e097a808c5b116b53f5617482f304ad11a6234899290e742dc4394ec187063d847ea81029b7b12043714d9ba1320a4a035d08f071a01aa2c6d069160501ae84783b91b7a3b042c686450c96192443c901100d6098c6cd8ae710863a7c2f88e99107d01ae19a83b900d621c41f48ea3125e251c85a406b80d641a42da8a4680d742bc6b085b517ce189c3dd806b0f7e189c5f38bc7212a2c0a808c33510de21b485583e9082a098c4978be71796251c51e8a41078e0f1417788c511ce0e0c05a85b502051636808909f20223e243b38335146624fc499858ca02321bc1f48ea3202224ba85bc3e9216b0f1c859c1330be142c6357875ea15b122c3644ec183e607fc84f886f10da10541318be7006e299c3728ec10e2229cc3e08a6a80d701ac84a8b04a13f42b484f8adb1b361e5c57387bf15c542b653387970f4229bc3df8a72a13f42bc6af8d61178e42765c687bf171536f6847909f0c9636f45e18335146628d44998e6d18ae2e9c80f8ea307d221c443782630c5242c4856909ca16328cc4998ea307d221bc3b3893f066a16362c683609b7b2f0c84781fb03fe00b484f864b0c8a0cd45198a31146a24cc4a48e6d174e42ac85690af213a098c43883e90be204cc6de83c6a15f18a46ae50ad8ece28f45208a670f42154c53950ab90de21b41f4841504c60d7c5f390a381b242868348a46a13f423c19a887b146624fc499901f2142427c751836107d2036443787670b1a428a853d06915fd427e212887b14660cd451889491be2427c8538870a13f07fc13190a9213e357a854c5b116a5429e1f483c7214b06441c150a1a11e21ec5198933066a42841f48ea306be07fc06c90a39086412a850d08f10f628cc4998ba7066a315c438886f04c618a485183610ece28cc49f90a10b1b163436450a3946624cc5d3833518ae07fc850ca351cda427484fc5b114ad42763b38cfb1abe2a8456c8b8d0aa71fe43fb83110aa5426e38d8852a13315c484bc6a11309425642185a90b4a042408381550bee150423d84ef1f362f1c849c6b7053e1d7a848c84110a5423e2d88b0e974f0cd41f680db06bd0c3e0ee830f174e40ca846c1a308b5422e00e8019008d42261af8163078d421642285a8a0ff012c12e50298dc21b740ef9028a0eb02bc0a04dd58d4e1e3c6ea50598d521e6c3714ee78d4e375638786de974f2e9c6ea8b6a9d7307fc3498e110faa41626eacb110736296c56790750c8a21247728a0f17ce337420a8d5f10de2d8c3b3879f03fe41e25d3c6231d4a3ae45d3839b15d63fb47728d5f1ac219145c78ba103fe344a5d3ceb90c4621c443682dd07d23a941dc907f1baa191477385f10bda01a40458aeb174e421c2cd8adb0f2e259a6eaceb90c4621c41f4886d1d4a421484390891abe1e5c3d08dd515c542263118ea515b63f846b08b8b1ba62e32843c1ff116a3a8a842c6231d4a2bac7f68d611ba62e82841c1810b2d42060ff86c8a0ff188c43883e9066a41f683e8a329d73188c438886d1d4a0ee455f8ee5082e31f4605851b0bea3ae42cd507d92660d7c826c0cd0b2d0c3e0ee830f209941de5d187c117313ffe70387111ffd3f762df8b5c861f0c3c5678a5b162234cc7ee9076a0f70bbc6634fdd959e296c83a86451dca18a4313907b14663f745e38cfb16ce41045b44fdd94b62b3c7ee4ee590e23b94436507b83fe296c567893f12663a8c1f4886f10e21d9c3148bc720f339845b3507594b62b3c83a90779abe2d8a83aca5b159e07fc6b08b691a262d9c7efcfd70c4e18a47ef430f866a0ee4311887110da0b7462280690b2e0c3c5d38d96988b188c438886d05ba3a947738c450f2e1eac0398177030217d42cd90738a86259a838d065078d3116311887110da0b747528ee7188a06040398c0b0bea3ae60608f92988b0b743118ea50b36146c24e807308ee3ae2187c2dd07d23a9442185970b26215406681810a360e2c039835f1b7a31120eec1dd061e2cac59390638b622c92187c1dd061e418c837cb8516c241b62db8b50a0d71f64381506383ba0c3c8318b60a0d3210c6955065929e28e2831c84320c64192833c1ff1a66210c19a836101b241966958afca0c716e45a850618e221c6c82bcb7f0f822e0a70ac30d0ffd0c3e0ee8e15061e415c32385b316bd417e1cd901f866a407a82ec3610b0f20c42c386c6a0af3854822c39b208940466368f88861f0c3c5b68b7b174a191c7c488430c8e) (ReplayFast.packedGroup 6 0xe4c1c18fc701fe03f40c88229045a0f1c1e5889b1772217414986a10f9e13343a1513da0d22bca89dc3f110c20aec1e25139884a108c5dc5137993e210c7038855071610847e38231165e33a43888aa71665325e004806b22662cac64b86651f1144d63c38a1a9d370cec74d4c9788423e245e18c97193e210c649912aa2670024898cb35225f4004595512d84622f3e5e78848992f218c42f83f107e6325a895c843067642d2880cac30032007400d89c4992f2cac42186490c961d9c5608a89149a1eec64b8bb917ba1e143c08777165a2ccc598871b0d522a1e543883e992f1eec3ea87d10f922cbc5988b330d5e1c543ae88251a8e4402004c00900d644ac1c68c969eb718347ad4c97801201ac64b912b962a2c4c865c4212245325e004833500d60fbc64b8b6f0842432c4978c83128e31b451583c710fe173c6ef50cb8842416c8658b61066a0fbc1af8a83019a2df48928a1f18da21f48308e06a1972dbc19a83ef0c0a377c8658a24a0b72dbc19a83ef170a41bc4568ddf225224bc4a3905aa2530fbc19a912786be0334892cddf0bf2165a885ca0f141a252482dcc6d078e173c43f4e1d970a22d45c288ad07de3a8c0fa833506be407c5c2908716de108c2128ad514c22a741dc8a1d1bbe14243058bdd1ed62ee449089e90c9a38ec70e90f520721e243e38ce09c3b252470e4c97801201ac21090892246297454c8ad120762de464b892f190631b4515910b10fd325e891912515062dc48918c97143e31b482d5125866a0fbc210912314ba2a645688b5f0c1a377c50f894718da0f1443e887f19920bbc32590e8a24717fc3238ddf2243348c43f4d598c1a377c50f8c6d0b66356443f511f96ca1f045b44191832202d40a0511d84621bc2864c19321c9387605780b30792264c1769102801343242e4806b00122c54210838d198f2b545308a9d066a0fbc83d8b852236289450f8933128e31b41af83c710fa21fc6648163015e38740ca8cc6a2370cd41f78ddf10c2142462d911702ce05bc1e3911986be24cc4a551178c2e22a44d8507b915a0fbc56a8a61066a377c430907b222b05bc886c8b506bd41ee28486171366018c45a901e801343242e4806b08420024886907aa223006c4d4510d87163f246878b1ea0f7292455e833507de422483d887f146628c44998c9f12923a8c1af8ddf078e0f1415b81d1015e183c4618f6b1152241449088ef040a05046d5807f052541ee8448a85157a0cd41f7864b0c92444c5128a1f1266251c636835f078e0f1443e80af20f500261c68008a1f7006c4ff4009a222172419a83ef2112429464b8a25143e24cc4a38c6d18ae3a8c80f835f15060f1c1e2887d10fe07d405782ef0c96050447688ef11be247c06e82930f961cfc4c288f90012443456c8add20fb1c447034c97866a0fbc6ef85f9222641f443f437f86fe325c62b5089866a0fbc84450a58b920cd41f791150b920cd41f78ddf0c1e43ec889887f146628c44998df11292315c1e390a521c944565128a1f1266251c6368c571d46407c1af83c7078a21f443f81f5015e0bbc325814111da23bc46f891f01ba0a4c39f898511f2002488685c115d1444e3328ddea2233ddc85cc38d066a0fbc85c90899ee2289450f8933128e422285ccacd14b2172419a83ef217221fc5198a31126637c464f89490706377c1e381910c1e439285cca95159a29642e483352216327c85c510f9ee233e46c4510d8c92192c19a83ef2216289450f8933128e31b41af83c7078a21f4067907aa2171924325833507de377c430860f18b62f747b58bb913d2442c43e8a33146224cc4a490e5078d442e19a83ef0fa20bbc3e483c50f12252c4998a8298b70cd462d4fe59fca0372884c0cd06c5441e271849ca20b1f2c5cb51038e720a4a880c4e30ad143fe2858568a1fb165c5b550fb95d243e62de8ac8a1ef043c78450f59d46407c879c1f517a543c624b8592a1cb0cd480f835f115202bc4778140a1bf002c0078578a19301ac21090e5162a431c86f90c9066a0fbc878887f146628c44998c9f06be162c6ef50f1866a0fbc0ca83c71296432e49990cb06bd437e8638b150b9243c48648ad514c20cd41f78e1d21be21f270ec33507de1f243e887d505de2e0c5c08b7f078a1abc38a894b129e24cc5158ea3150621840f98e1d16f943c68638b1515aa298454e85c921d643261cc90c8a1df0cd45128a1f126626144a383c7078a076c39f829300ba07ec0a090ed81aa0d8a875c33507de43a466490df946628c44998c9f12922e9c80f8ddf078e184c86f88e9117d43a619a83ef118a232c47790e91bbe21843098615117e316e80f82bb18b624ba874c335144a287c499894721be0f1a863cb15066a0fbc5c2839b210e2df48738a0f141a327c4a48c6d10c20f1443e87670e6a0a1c3dd90c70ebe2e02873c8491709439619a83ef0c1a377c50f894718da0f1c1e2887d10fe192c2d88b0f144a17241f7838d05de24cc19a8ea3203e0d7c86f81f50b0223bc4c2891f21c71cfc14950e181b60d8a7f4c6490c963fa43068ddf144a24cc2e483ef0b662ac45748bb911d60e3486fc335174e0d7c06a8140a1bb2ffc49150db87360cd41f78a0f141a327c67189491bbe218482f8ea3174e0d7c28481f501aa161445f88c31146257c47489190d4205040eec2930791))))) (q (q (q (ReplayFast.packedGroup 6 0x224c4988009049e22245c383ef162a2b545308a9d066a2e0c2108cc716c2444c43f8cc910fa1f2488c8afd07663a945128a1f1266251c1e38195177243242b7898521722df48308f0e9d4b1efc5c087c116fe1abc3dd83ef10c21d9c3bd8b7d0ebe4184752511987de0cd41cc8d91125e320c4a38a2b078e377c0ca860521d1444e5b083ef15aa298419a8a33146224cc64f89491bbe21841e383c52276181430986150ece1dac3bd828716de22a47b58b8116fa442647789210d522f543b184e3218e07cc1b180d50b0a05044c2807f21db076c8814cc7871a43b42bd83ef066a331c42190ef2282377a877c3350bf2173c2cb83c7019a4462876c57b07de2b545308a9d066a21fc5198a311266327c4a48ddf10c244ec1e383c50ece1e043b5877b02ce445c4618f6b00c62e045be88bf027a174c46f892113061aa44c281db0526226c041869d16fe1c4436f81f3187a0e648ab50b983fe43b4833508f9ed624841f78335211d39163c087f6994f2ee43df913e9263329c83d8ca71c8a093c00484211262224c58e4931a2462a145248abd066a42e443f8cc910fa191432587c90f7e1f0442185a519ae233c58d8b19096203ec48586af107e031c4d481cd04720e244988c9f127942e65248abd07de0cd45198a311266327c4a48ddf1ee221841e383c5227617e4307876b0ef6230c4548f6b120a23bc49090b90282002c057820506c542e603f82930b2e07448844ca79c8a093c6538421066a42e43068ddf193e210c1c690b4a1930cd450f8947078a0bbc1e38a251266439c04288c51772248447790ef0ae6430c0a081f521c142e689190b916bd431e24d86e299f333e46ef4d918732364285dccf906bd423e61e90c9217522be3e984a9115e3422653c24f1c8a002465390c6a113338c85a4ca78c96191c1f78335211e10841c691132112289450f89331be2251c1af8383078e02bc0818ca70321450664f90b4a21f0c4c3c187f8a1cf00ac0168362a11f192c323889307de0cd41cc910f211e10848898a25143e24cc4a3835f187a407c1e383c5019e07d40a088ef123e31b443e87c90f7e0a4a86dc5bf1521431e72283ef1f1228cc5188933193e377c2fc90c6a1630a1c3dd87c9052624847b58ae121622b72863c3350b2e033485fc38d06bd42ee1e481f50525429641886c6a13f1c44787508f8b7e2d6283dd08f162139167228009049e22245904e45849e0024722888920562db282dc22719e140ee2ac87c10fed40ae2d88b5c9c8b093c19a8009084240ac81d8a33126637c47ee8b0907660e341c1838101f608c45cc884110ae015485f812d1c8a2e4281dca7915da2ad419a887f10fa332432588431fba2c241c690b52176252480f889307662e8c42b87c90f7e42fc5dc8b91123607fc6b783610d32419c14980af079540ae127888900113fa62a084ee95372a6c70ed1530bd935665b5909f1709093e70e8b1f049e0e346ac4f778f1e1b726accb8507de0cd47bb842116d635643068ddf143e251c63683c7078a21f47f4887e9eef2e1458f90a521962de270ec24f1eee2a745308ad5162a0e6c70e85c920562d8487390c7084a108c86d4e1d9c3a416a815c57b0736172483d4fe985de3fa27bbd02b1f6e16cc7bb824f228228c464f8ddf0bfe40ea8a0cfb70b663ddc127914f0c8e40ee81d90a5884242242bd84212149093e8a08a33199e093c58a9027170944ce37190f794461d8a752ca230dbd093e8a0824f1d4a40445b54ea59466333c8139132849f0cd41dc8ea5228245848a28b1f174a093c8078b96849f0024446824e84a31c3c35387a10dbd093e87b8b07163e28d47368a3312ea37c44998335174221148b3805516b615642108381070603ec2d485ab094a151c2588661034604a406680e506c227fc0f981ff049e09443598b8f100213143b38dbca2cf0e3458f51598c0245628b2cb9d0d2a2e3a722c0cd1c8945167db9145228145868a08a33199e45845909163a04e2e928b0d141146625d46f88933066a00243119161163e22345d08421071a403c1c18381172e03ec5ad8559108a16ac2cb8593094a033424084c504a20d828b0cfb7228b28cc6679026a2830cd48a08b15170a0e6c7c486450842451442285a901f60e0c5e6cbcd1091457e2aa876d0fed45168a28b7ea2bb1adc41f515ba292165a8acc1370bb945462ee84fb0bc545068a0915122a9455e19a8ce313220d8c06e800d027a13542f1515587723e9a8a9c1a90be945468a0914f8b7a45361dc8fb0a29706dc46288f4a29305d406080f4a28301ac19a83b91d4b450458f8ba50842191c5bc8645071a3a944978ce3179642d41c0884504622e5a8a0c06b0b7a45045ae5147884245161188849179a3f1a8a0c5bd0c8e3edc1cd88490c8a0cd41dc8a0f19c62d3c752c6231d4a164c2cb85f10bda03340ba80c102aa11dc286835f012a021c1f484ef178e21d2837c335228101ae035906ea2871e5c43a514187da272a89fc91b052544f614983caa26f1e5c3714d9d866a0fb46ce51338b662c42266ca1517fe1bc2035d09f1eed0026035800916162cac2668b290bfe44c48998a33146237c489b513396562ca464bc6471f111336004806b15822a245268b2b161617248998c97146628c46f88c9f1292278489b860f0c220cec210913b17ba22fc4748919227a) (ReplayFast.packedGroup 6 0x458461a838d17ad1d0644a8f89116e28d47368a331266225419a83b9174e172430e8d5f188a1d04438886d14b61efc1f487671b221fdc523854f1ed92e9e5198df1126628e451a8a3117b61aec44a8ed91cda2e9c164900f0f7e0cd45aa8add14d22a945b9915f108640e4210838d07063f1c82580fd045236745e94ed9912a41f25edc895006b00d43cb826310d92e9e8078b9294ef21ec6e987c1172529ce44a8ba314e22b945738a7316b221cc5cd8c9d20d22c141cc804b1f1228cc807893f172a1c445c681ff0d2a2f6c24486c685e70bcc58f8a4b157e2c84004888f161e29dc3228ed90b6e2c4253bd047163d21ce7eb863322f51fd632d8659211516b66d283eb9a0a374a179c2f3066a00248c383eb174a458c5ae8ff1073628343228bcb0b862c240e486890d1a145421083831f8e15ac07d82310a762e6442285ac87d70cd400483eb0c8a21cc53b8aeb16b60e3476c8b6b227a2e3c39681ff0fea2e743df8695186a37ac4e48c1718da308c1dd887c8feb2d6c245833515d22ac45758a7714ea19148bc8b790c9e15bc3fa864d174e24d44978bf1128e31b44af91612102411443e86990efe2ee47f7891b07da04dc88183c8974f07fc5748ab114ea0cd41b08ba701b22ee489c8b071ce607242a7868c8feb07fc5748ab114ea1eec29a87c10f922e5c35788450e0a089c5dc8ba7126a2fc465b90810fea095a5d3c1ff066a407c5d3836117ba03548b09067232b2fc449151798c3a3f5a89ec38d15d22ac45758a7714ea0cd489e8d5f173a2de43df864d0c9e15bc8208a33146228d451c8933213226144a48e6d05922e9c351915f1fde2f7446188a3177204f414683ca9db318b476c8d730d121a148bb8593039203d428980210939413e73687f690e70e6c4248a0d18da41044394ee596a629be2db8b6290e70e6c4248a15196e29bc6898a0d18da283c671904f232a2f0c1cd8849141e338c8278a0d18da41144a48cdd10f214d4439864f0b6e45e2439d04f0c8a0cd47728a6714b6297c245861d10e61d9c8405199807600fc550919783fe096a8bcc39b1092285465b8d13141e338c82f833518ae33745b18a95210e2ee41f68bdd0efa12248404ee5a09e19142db91791dca2d7a8cac33519c6315c66e8a9116a62d340ff916106c2161c5eb8992a09f0e6c19a862d209e464e0ff904d06c129be3229179073621245068c6d208229ba8c8c0a1013e1ffa8c7c5b716bd29be3228a6f006a462e5ab85b716cd29be3168a6f014a02a43454a6f806a29bc76c5045884640863e4887c9db340846b98cad8f5632b2689d09503fe2b623a0c03516ea29bc6af43eb801241145ad83eb171e07fc6898009208a0e345ad83eb171e07fc5748ab114ea3fb45b59155146624fc499916117ae30d21f5caeb14ee44f45ce8dd314720b245758a77227a2e743df8dd3146a39b48af8d5f16f20cd45189039132225245198ae9156229d48c78ed916d615bc4c286a323160fac45f8fef0e82226c09e83ca9db32bac53b862d22ee40843b387ab0f5a1fdc76c854f02f61a3a8c7caeb14ee357c5bc913d173a2ba45588a750aa2133c3fb876720422dac2b783eb0d462612810c62d2041463649f86c4a3170cd41f6813707921d042f140378b6e2d4a01ad13d0d521e5c01a80370dc546262e18b02916f22dc8bc4033806600dc52d862d0b3922de05280a9116e1a3a8c3cba117462d641cd8849141e338c8c09183171a0e6c19a81ff06c203348bb91858b6e2da25ebc6970d322f5a8c1cae714e619146b98a0aa30341145d0517f8b862c128bec9f90fed3b9630e8ee4a2f73f5c4ed84151dbd45e605280a90d1945de3168596a2eb1efc43e460384be096c172831687d7178c2ed813d026e180c5e942c987d607ec18982890ede0b22870c33507da43825ebc335203e2e9c1b08bd7117d4586246877d210144f66298417141544ae2408da4a193070422d42f380120cd44478ab515da2e945d1916316ba0e6c5078a0d19c625245e58c6d203e3fc42e1842107063f1c5e182291992066417987bf010a3b0449080b522793fc67f8916295371ffc1f4830d08a9002600490c911262a6a662c8410e2a215a54dd0c922c2093c5608a89149a2cac5858b3315361914325864910862c942ac84211ce6232c8b98a25144e287c64f8df11cda31b443e87bb0f7e1f045988b2f0d5e16fc579912b0b4a16a419d84b1096603ec0848107071244044e28253054a33144004e738f920c447395173a2de441c45f91718c1e1e0442f51078c2235a61f98862953745841278b3321922cac5858b250ab2108443f8a33146a37c46f68e6d15361fdc3bd8b2d0b7e2bcc1d9884310ae1c4459782310de21bb425288330b5603ec1c44a9b966621fc5188c9f16562c9442d83b90f761efc3e08b31165e210435785bf15e60ecc2d88b2710ae1c445538d690bf2165c2c980e51556441c54d516f87e245b63c188609b8733c43bd8dc3186545ae1628860a2d3097412d82bd062d459e3bc8860a2c3093c0048b3711124322739ce7310f9455e38886dea2a716cc593514f84623f1a8a2c69f04561bb2864c24f166a2cac2de90c8a27f164c88cc4772227143424e50c9849e2c9285cc96317ba07f47764e239c4619ca6dec1f31b793a96066859a998f02b408149318c46165a127c009049e)) (q (ReplayFast.packedGroup 6 0x1dec0b388a91ed6445c47089070ba626140ed820506ba0d8c1ce88ac83ab075410241dd804e00240ee8a6b13d210841bf4ba7988e287a1bfc38d06fd28e61f78335193e25246ef886122de28e41e3878102ce445a1bfcdf31b360dfc1f783351ce6398c6cd837f188a24bc5d34c459bbe18548b786131ed624841f788610ed6181419a894718da31141e29045000e0a4a5d3cd9b174e377a739c08100fa020c32690ea9b370dfc6f98d9a86ff211c19a837e9be72a8c56c8df31db22b726f9c7c11c4e46426cdc3ef066a198c6cd8df31cc7289450f89331be2251c6368c3d203e0f141e3904510fa07d40ca87bf05262484042803d070537ce1f78ddf223628e48778a949b3719346648d23223535ce44a906898b7225469549e994d610845728a71155a35cc1c683ef066a27a45128a1f1266251c6368c3d06be407c1e283c710fa33240fa80d5032a0bbc4678085114624846cd49e987de0cd46ef88610c26185462d8f6b17ba27a46f98789150624bc4a38c6d078a0f1c43e8cc9032a0bbc5dc4df3866a2f5c499909906be035487a4bd7929628cc5eb4d73871a2da45728a71155a0fbc19a86631ae6289450f8933128e31b461e835f203e0f141e3887d199207d406680af032a0bbc4678085114622844908b770526175c84b4d7396d22b9453883ef1bbe43bc88d4a6b87de0cd4535842110fe28cc5188933193e25248738ddf10c245bc1e283c70f021dec3b581671be60e346b94df380ea01dc03c8ad9112a403c83e903e9ae724cc19a83ef187a07d40b390e71be23dac490829305d63f1a653c77b100129ae1f783350cc62ab45388ae5084221fc5198a31193e25246ef886122760f141e3838d02ce14247b589e9118624cc1f78335150630f41af878903ea02bc39c88a318e6426488b42f385aa0cba0eec027001229ac1c6842105e607745748ab114ea0fbc19a8d730c9a193c51c8a25143e24cc4a38c6d187a407c1e2904510fa07d46534a398c9e19341f783351bbe45bc2e786090c160f1c5ee894f177228e48224d7385e607745748ab114ea0fbc19a8b791ae6289450f8933188a0d7c5b580cd114135ce17981dd15d22ac453a83ef066a198c6ef886122361e0430a8c45125e35cc0ca8199078e3aac4a54d7387de0cd487590e520e24112622c3ef066a251c63683c7208a33240ca90e897b71dec3fb41dd87de0cd41cd8849141e28545068c9f19c625247368c6d1bbe21848b790e706ba411483787670f021dac0fa81dd078a21f43e090b083bb41bc19a83ef21ce21e48c888bf211e24642e781dc97af0f1439a887c85e72e841cd8ae514e22ab41f783350cc61084179892f1906251c6368a2b078a0f1c43e8ddf05de06542e790eb22350bce5d0842107360fbc5728aad066a0d7c06682f316d20e6c66683ef07360cd41af80d51b2221f46648bd71bbe28946f890c497af0e6c5d3c33507de162e2c5835e85e70e6c1794a738b862d62535c02707de0cd400486632302108443f8a331462244c4998ccf193e25246ef886122de0f141e387810ed60e340b3833507de439c61e835f109207d45748bdd117e22a44c5891911c20a4c03f8083062239cc17590e50ab60974302804b1159299e304860b1fdd297e50f895d0bb5295e4a78a2a9497212462e825c915b04f409b80dc85e7165c2fc8033915a377a013c00905e6009c5908b1d0066221c5258abf066a21cc58d87bf084221f45198df10a6e34cc1c1458d83921a22019c03316390b26443862d0b3a1a3c344853d0a2615aa019c88714962afc4398b1b1ba628cc6f88933127e0cd42108843193a21541c5838301f6337c5898033162215bc743898516321a543888b168067221c4218855071618b4164859322562c5a013c2f3001200cc01342c9910e0b247034033912a00cc5d1858d172207fc42188950c8a0cd4834885516120e2c2108a5721120d8252bc843019a03645b685a5149f165c2cc862b148f11d424e48a18c32165a2c6d07d173210841c68df28067291c1c68335084200cc5198df1149d00ce19a8895108e295c210837f116e19148228bc319921efc3e08a6703fe297c327858d126a24bc5f88cb7179642548cc8383177203ec0198873172621042d44033912a00cc850856f01fa22822c6c895116e299c0ff858d06c221cc851803294bf299c0ff83350cc6297c49a892f196e2f2c84a9199070606644de4a5f94ce297c0ff83e91d45297e52f8dc916e9297e43988710c3a297a533ca6710e62e2a52bc8951a66225483e86451ae622dc52b8a331be210847e3823114d6282a52bcbdb20822f0c64e87c10e222e4a523c38d23062e340ff8843112a108419a885507662c14844833506c2033406c917716d1290631988708e831a24347853d0ad50b263169016804f0bcc0048a73004e0b245c881ff112a0cd4210838d1f12403c5198b99126637c442083610706215406680fb07662c2406c8b6d0b2e16647e1862b09390b2644a8ffe804f1d047c48a33146228d451c893f126637c47368027112a0cd42c687bf059228f48c88a6516a62a84853915f10860e646ce842107063f1c45f80fb01fa08a444d8cdf20722dc22c6c895171616340ff838d06c2033406c917716cd28f60ff8e62804f22547c48a33004e22dc439402794ae299c0ff8a41147a009c499893f0066) (q (ReplayFast.packedGroup 6 0x182c431523b8c9e21fa91cc3f701ae0d9291bc45908aa208444c5235883e48ce3e5887ca463120c34b86c6a45f1594412455f8a52157a916c7bb0ebd48ae4448852a45317b4913c54b0eb9063e0c6818f10fd48966f68d989e431a4437683df1e42275a122c3070489488e0e48454a44317e442f521f8f821bc290ec1c10d0d44de3549136a4370cfc2b98992a43305442f8521788120dca90ac60510c5484e4488ce8a42315643ff520f8c1a377a906c9050409482e29886eaa413242c11c5207854e1d92879c1fb21e5481643f8cc9137936166c28360a40720e442852018a8216ba8ffc7bf184547f6121870ca3f71f3c46551f98a5e178a8fbc88d10dd06662148383033221fa8fac785210247ce282885ea3e302bc09f516d87ea45b28f7c42901fe0e0a8f6c6a90dc547ae323887f0bba107c09983e0a3d30fec4548956a3cf03ec09451e58c26217a218c37108620dca8f1c46509a547867538384a3bf22a44ab83f8a3bb12d42d74cbd84620e5465e8848a3b70e9c1b851d98fee12ec37551d787fa0f7a8eac38b04f5474e3de869b1921474617e832e9eab10947aa4f3b9e761ffa8e7c83b0b5147363e3864910f5472e11f91c986420c2a764c88f10e131ce2de89c694b7109c7b0887c802f0a9c3af401598e6134a009c017002a004c7648017002a004c52d89ff238f16dc4e351c583fe372e6e58848a38706bc0d483e2a38306ac0934ec99d92281a8dfc7030e121f8412151bd8d2e1a6444d4eab83fe3aaa850ce6d0ff1298e1da885494b7005c00a8013138e3b2452d90a1112a298a850cec914b616e48504eb79d6e42028ddc7c11ded46e634b869917a546de1d9885694c716c45314a9f953e0d7a8dac0950ad546ce44a8ce4a36304cc77551af907621528d6c463004946ae3bd8024a353122c4e351a7891a121c5e951a592be287a8d1c7e31f3d46862a185f4a33f0804730519d8f361e64039519b81e20dba8c3c06f00da1eda8c1c419083601ca61bc86f10da106420d8c369a7b21bc43686df030a34f28c0c40b081a3b84039851b10d945ee0a585f4a2f328944305163932624f28b0c3e1059e0f9a64ac6931c2208c464a513d8fee319442442eb85d6075c148512b9c7a0f941808e8aa253086436f511b99ba27e2884c695232a28f285cc55b2172262a881c93f126643d636290ef90660d72164c62d10da21c416e82c900e6145c223868e859305f40c082c8a1d713e424750e9a32a1b0a872c2190f361e641b68371030201ca835cad7003600645004eaf8d320cdc4c24bd183f22f426e1c6af20d527561fa896d8f0e218225bc699066e264a231c77b0d261f046e1887b08c61bac6948eaf13ae37b4017850519ba327c4fd8c3310c246443fb81710586018c2948667131e12fc2ad44638f82370c43d86930ef612dc29889d513f627e449f8c9f0d86217c23190e512da12aa872c50512c616242474e93808243924eac7c11b8621ec29884b7008221f44ea819b0d261dec8c887f7119622ac4c489711d261b0c5f88a2710be439e28086670ab53a4e29884630955370e3e086930ef628cc5188a35127e37b464f8e6d18661b0c67f8cf11b86217c43091910ff20b0c28282e502e23d0225bc7c10d261dec749887b146628d449f8e6d096e1b0a749c7c11d261f043bd90e709761fda873c0410f821a4c3bd89fb13f227dc49f8c9f18da30cc3618cff10be218443e82c3091205c44ea90e597ba425a749c6930ef646444fd89f9127e327c3618e9310be120456690c58bf2164a4eac7c10ef60bc41738cf113aa1fe2858c3a51a2d429e0d2810ca1471ac435989f0a12f14c4847c19b177142261c182f10709421e067833906bd32ee2cb8599030a32ea617cfbb185d2f6634d8bd89f3f20f47cf5079803600740225071839204c2825c64d1a11411e2dc8b5aa03f0e6c84350178fb21c12807c5c316a53ffe64f8ce3225135562b28d549fe316ac2a38c509faf16942a48c509f8712042c94eab86c231dc62f4e7389323972731c64d10f537ce3b3879120f1366e2b3868e988f112c3474a6b8656116a51cc56f0bb9162e05f80f486ff2c242e18b5c83b70cac41540278012009c0ee8b1d08422a145248abd07de0cd40ed837f163e162c43f904510fa33243dd87bf0f822c6c58c8a6b144a287c4998947078a0f1c0ca88c5010a2ee44778921150e30f41b190e1071603540a0856f130a419c84f8b168b1715ec5248abd07de0cd45198a311266327c4a48ddf10c245bc1e283c70c0a184c30a87670ef61dac1438b1311523dac58b910916350dfe0ed8a390b160dfc512458b950a292455e83ef066a377c8b786130c2a2f7462389331f92162a623c94b14660f1c8228cc9032a2ee251cc87f14660dfe66789e883b72a145248abd07de0cd4331837f163e076c51c8a31208a21f466487bb0f7e1f0458d8b19108229ac5128a1f1266251c1e283c7032a02144908a87187a0e2c622c89510a92a1e0e882b7052529ae42086af07de21843b3877b162e1c4454341db94922af41f7833510fe28cc5188933193e25246ef886122de0f141e381670f021dec88b88a91ed6174c4708907130a076c1028c3d06c60464456437f950a292455e866306fe21fc51c8a0f13d33f24424437f87de0cd45198a311266327c4a48ddf10c245bc1e283c70f02) (ReplayFast.packedGroup 6 0x1a1a7a2c47d09691b2e3658aeb1bc63d12961c15307c94b063b886c4a57b1e1442f4f4595961b2c57580690b6e170c5678abb0b26165c0728479256e1ab44cb4e9f931615726c6c77b1b193806302885e8d97098c03486cb159e164c23c849d04c61b2c567859308f2165c41c808b0d4e1ab425a89971bf702fc2d546cb8d96380457388911bf538067008adb0d223d1456592bd15ae3a7c95c52bd9c022b6c7a28acb0d22122c36189c918da098c05480a50d0e191474f887a9e8b380456d86cb0ef64af2700c6a915c61a9c56f86ab0d9620e405480a70112022c7008ae7110a1c6c4488aef0fe220a456b87cb0ece183442f84b5143e31b47a24e019c021b2a95fc1530be9380670092bd91122bba700cacb0d4e2b7c3548ae32576225456b46cb84c620e442888b715ae380435386a90e361b2c3668adf15c62b9c4368acb0b262bbc56792bb9dba18344fc8c9f1ca54ae62ac848b0fee446c3614e01916e2b5c1318069256e164c7004d8f8c1a363a95bc47909394ad623c9260a5673cac121470b90721c2a958c5f11fb54abe0788596a55b1b1c4198360a5572bbc2318ae6a5531e6424a875d0a9211fa953c32d104d49a63899268a54b105c5e352a388120d141ef52a18ed21d0a889cbb322254a7e7568b44a53b060c626929b804203da94cc2a90ec54a4e1b8836d03024a4a94bc34506da101e202840700e54a561a386ad06e20db436f86e10302146c949c2dd00e540861739020a5231c6463c528f90be218c3c083f3117d4a3641d83e107ce06141678072a5170c2421780950fd94a263b48d92a50f1ab437152858a3a06140394ad38aea2b4a941c7df0cb21532940d27d0c663b7c67d927f881621ba7e5c5e30bb6064c0b38fcaa4fb21c4436840d19f549ee5e3841b10e149e62cd86db06e549de38b9275847e1c126dcc7851b7149ce42191b2a4e32234196882e93cf253c4f3526f868e49b61a4924ea4d70d24357883b068e2a4c1a28f9f0a2211dc23d87030e1a090c73392698e2e1ee2933c02f005a1b223c4c06313d61e226d2c6bf21dd301e4248c071b4935062108bc307021eec6a051a1a34217c261bcabb0036007400c89ba8027004c61b518180264602617c013185d460e00991828feb004c3fa5079802641e2656c01319594676009919c93b7004c4ed4fe180263f82872c01321c934f60098d3c9977004c65d42c980260b22867c013219d3f7e0098fde9ab7004c6ad508b8026422a7d6c0131f593e960098fa49f7b004c7de408f8026023a7d1c0131f4529fe0098a7e811b004c046404580260112048c0130121011e00980468093004c0244a9380262a4a7dfc0131f7d2f8e0098be29427004c5094ee180263b823d8c0130f613b7e0098ede9de3004c7784bbb80262eea76bc0131dad35b60098d6c99f7004c67d4ca38026328a6afc0131abd282e0098a0a98fb004c63e4d61802635825f3c01317cd30460098c109853004c6144be980262fa2039c01300e52f860098be0978f004c5e34be580262f92932c18502f20f8a79fcc9f1326217c7b884670c1e183479f52638b26498628d849ca4bf12742cd525d8a1a13b292cc17702a9494e316888b10d9005600a888913fe223c639cc73140146a616682aa9333004c92c401580262664209808f002a46a41d1832f05ae21ba8d4c013002a2664209808f132e32fc43791a905ae147419780730f66060c10c8374802b104c4388013082600544cb925d13b626644378cad0a3a1ecc16d925306d9005620983a7002a27fa92ec41323aa117c1d389ff197e005600a886ea3ab104c0bf88709333104c4468999211f1ea44374999911a104c4cc8870980b05ec22d4999802626641d389ff074a26ec4cb8c049d3b05fc0e54e8782f2055a602cedf0b8228024ccc013132e2234209808d011e2664196832b10de004c67d87a11dde060c4384999802622342098a13085e115a44ec3910666301442444ff87463a721e1c527211d005600991a913e2011c024808f0122147400a883d066220ec1a289a708420f0c31b86330c52281c50089990ade191c74389af0e1a1c2440187ec8787004c4f88047011e00c40488997195a33ec03989ad004a1fb416d82d70d2a1efc549887d135e28cc65e8ccf135247544244015802621ac28e91a913e21d9c4cb80390086256c92e8cad19f601cc4d6802505b61a543df836d0716212489e8a0f141a33744f08c6d1f1a1b1461187431ba621f444e852909fe074417684650336269c45588cf0786260c00a525d8c6e18cc92dca070b66280292cc7bb0f822a4c4d7525786de0dcc1d5821ea353004c4cb8bc70f2200943cf87970ece46a292ac5591c85493e41d8f9b80263e6a8d4c0130836023404791a913fe0e9c444887102fe060c22c836f068a10ba8d4c99710e646a40098a01249e494e41d8f9aa353004c0238049141e283466e8c6d2352269c5e187bb0f8226bc3579251908a1c328d4c41b068a46a41d1821f06e6060c0ba8871198310f466051a9868a26b468b8fbb03e6281c8d486c8a49f21242d9838b1f76281a439c01310e52276009808f1d162272926c1d704712f46246848717a1492e1178fd50dd921ce4478872a49307f40fb8bd2a48f07e419b836099f333e461e52458d5e1f9400b5243900e1a2a920c65f0b5148fe3e087fea47b)))) (q (q (ReplayFast.packedGroup 6 0x429e34986c2a14716d45804f5b9eb62d843028b6ea12f25942fb85ed02f21464321508b821216a270fd0dd1c3d40fe1d984589fef019400d801d003228127dfc307014701940514fa99eb6217a6a0c33b1a8132563bd8c9483bb09340ee424f86a2093a26cc6b509b13e463978f908fd31dd48cf47e790723efa385c06502ea01ca383c70b0e0d18f63f380970fd118e631c806f0c793e8605090b89ecf00b49244bd1805a2f42013c351004d3b5e01f8f6689b313649544e858736471204ec09d22952aae23c8aaa9d0729a481f4e738d2a4a8272ac7a31ce536be2a58fa0941321145044ceb8d2a4a225d7c7e124ed0f0e05083c295df010484b4aeb8d663ea2573c6b725312b8e23290ea95b70aec8764ad78d563fda565c2ff2179290e2a092ea8da31b4495a499783c246a245bc0c5214d1b2e35790a284c7019400d8019003a26ba054c0650032007400d8a92814f039406540a580ca33aa051c01b2115022e201887080cb01945654069803e084c76b4067869620fa032ce5514862b6c033806915d601947428baf0daa1ed4044c8891c0d01965758a4315b602a405380650e36224c417406595d6098c573806515c602240438aee81131dac0514065916e1b2c0448067011601943f780a50ebe07b44cb834d05550296575884325f1019645b8a4315b62bac365871110821b7c97c826300ca021e444886c80cb029c0528089010e019c0328daf03c608744cb83b1069a107474148b7916e2b5c5218adb1caa125c97152b1a20e3fba6a2d02125892ebe5218adb0ece1e5c5d74aeb9a8a2baa7edc01f01e93a165218adb0ece1e845d74cb9809632e46fc4e55916e2b5c131859325c52ebe0518aee95bf00840aa4acf8e36313a051c0a325fa2b3a55fc3ef153d2aee06c838f06bd028e45b8ad701462bac5658abf1576290c56d871f260d028e45b80a31ca92b1e3248d0881472afc1d78a4315b62ebc55f80a3041a265c0728fda8147022c04480871d0a44045638adf116e2b5c55f8a4315b6029c05183af050a1c745738acb0ab20e443e0913c9fb7029405181309d0b2ebc55f8a4315b608646d78e851d3303c4723c3a906e12ebe5218adb092e098c2c94ac7957e0224043808b26124c448808ac70042008c1a78a4315b64c240458089010e2afc9889101158e125c010883b116e2b5c56587131d320f4c1ec92b11fb6391c5d752b1957e029c052806510be17e422a859b075e03d274cca4315b64c240458089010e2afc9889101158e125c41d8e991fb6448e862885e9fb7290c56d87130d96287c636887b0f7612c43814e99916e2b5c044808701161914323826325612b1e74c8fdb158e0d349674fdb916e2b5c044808701164c3c2108a1f224631b47ed887f04c6365a988ca4315b636bc24b8e66a61f0fbc430530d84324c2e1d1836ca6131b2c7b15307876a3c3a723c2630c8a165c7878e4719ad4c1616182bf04ad38a60f48242957f2afc7144d45916e16f456b4abf957e22dc56b8acb1a8a2aea981c227191147868f089dc9a8b290c56d8d4515ce4aae38d8e219126401a6a2c08b0112021c710910114862b6c56588b715ae02940518559076604bc42180fb10ae1c4456f87c10fee27ec6f88333071a35126c7c6931b1d464e0f0821ea1eb102443a4e3985521d7a6a9cbf11aa538de00f80f89c5b337467190f49bd30ccc1c24de3891618346c64ac38d32073c3624a4394862bac45b8ad7158638b26f0c7d510fa0bc497b4ac39bd228345e58a0f19c6022c04480871bc244045218aeb116e2b5c2d98de3159e38dc1998ac3075e464c55f4ac3814e0294051812f026203ec5618e39070537a65218aeb116e2b5c2d988491c6e2b3a6f0ca4315d637846f48ace92db0fc44b64de9916e2b5c05280a30b8237a26f0ca431bc13a0e21784549cab38b456b4a43a5fa2b3c13186bb00ca01a495588411486165c982888926062bbc741808b0112021c88086bb04c6165c2c980cd090239541998abf03fe42041c68ffca6072b2c45b8ad725fa2b3c7108abb8b7e2aea66cc38519b2096a955d2fd159e1aec56f92ab26054c166958ce501e9290e0108a42a607098c03280691086165c2c9906919ca1274980c02101e94aae444889325554bfe834810ca5fb2b2c45b85b115ad4bee719887ca5f31b2c41f52f78d261bb2741c77b15ce1c5474152f58ee21a546d586c525e70fa40f9836ca5e317fc74752ef8efe22fa976c843107d4bae23d84b4a5d31e4443652e38b622b3a714caeb116e38a2962c7c90ffd395613180a70146022403380690b26165c24e802308ea16ac7238e5510ae088c38c8ecf849609ea561c0cd06be03c45614e05868a20fa45bc8b704c64b8c56786cb0152029444a889715d62b9c34392c50c8a38dc4248a0d18da21ec6e98e051f121eec5718ac71d9e20fa964c60b0c122f72767c26325c62b3c96486cb011601a4767834d0b26265c555c49715554b9e3f7875ea5cb007c0aa52e3916e22546f052e18c2a218a6f0cde115d5479e06691e6a5bf1b7437182730e554b762ed885f098e1d9c3ae52db8e22214a96cc7c91ef54b5e3c18861057e1fe296ac21306e54b4e3ea887ca5a307cc12d4e05908a381274cc0c91d324b3e1a58996a59b03dc1b952cb8a4e14d43fb52c9911e22da963c4eb0bd94b1605480a50ca6) (ReplayFast.packedGroup 6 0x14643474e1f8d36387a847c419211d485e1a29216a82346844b385f4a81f46842fa89670b3550363ed87dd20f14e9e03993a1274d0d0e1a1895ea81712048625409907e0d1c1a48048a80f20f41b854058d4e1c0c38687130485500e3538713041a309aa00c349068e4f8a9ffcba901e2165c28c8ee123064ff610a8374a7f7042483c53f98e1a1c1c353872ca7ef041c2d753f58d4e1c4c3824fe7826e3f9a9f9c30504854fc608380caa7df0fbc9878a57078d4fb61f78f5ca7d716646b880f4a7d319dc2c953e7864209ea9f2c4eb0eb94f8e2588048a7c316ec2db8af6a7bf3efc38453dd8d661c343ef87e100354f6e258870ca7b315ac34753d785f620aa9eac7e50fc641e29e9c7df0fc241e29e8c90511854f3e65b825ca79b13ac99e53cba5520f7a9e4c4b10966006402453c78a3a01ca9e2c073278712642c953c180de05ec2b58686a77f1acc3588044a77b49842cd53bba686165a9dcc21306e14ede02a812ca663195c99853b5875e4ece0e4812a99db33b433953b183d2078c13f53af85f20cba9d6c51d11124eb422d845702fe0ecc03982d107c60f7c510819d069a18740ab53ad8a3a0b5c039817924ca0f8417b834b065e1e4415653ab8762115c22c832702fe01ca9d4c7610eba07bc15551fb8fa247ea938c71724e14e9e076836ea74b18142f053a39042205416f53a18822103c039539f8b2e164c0c0939d8a3601ca9cdc5f10bda052c2718072a7330e441ca8b2f163208648584d358e4e34d29cbc8430b4926e620589b89cc73604731886f10da18d48c15395882620ec1b6886f197e0b6c28e87b29c071f2c7018d98a72722247f0539184160db2964c87110da398e3d39182877f28cc51889e1130a0efc3a24a67941e283464f8c6d208a4b2453387c71cc5299e212916f14ce232c94752c9941a31b48228a0f193e45bc43f8cc90c9e232c5dc92c9251d4e3e152801aa71b1a1c40f8688a7170f940d38156a71310041ff8072a70f21d49c2c40d081601ca9c1c87110da1034656538189962f7a940c88b2501306634a8dab0ee230629bfc87d1992362a9bec15700e6069c205937b853a0f7a9bcc3db266d4dde1c583711f914dd63ed87dd00314a9695286b50d6e26a2952c75d0ec60c0c3ed911080cb0194952528580ca4a12946c06525194a4e0329292a52f019494b528180ca4a0293ec06524f94a56032929490e70194439401380ca004a8c0c0652301460e03291828feb01943fa4cad80ca32b28cec0652339276e03289da9fc301947f050e580ca439269ec0651a7932ee0328cba8593019416450cf80ca433a6adc0651ab53eb60328fac9f4b01947d24fbd80ca3ef27d1c0651f45006e032801a8033019400c401d80ca0072509c06514253b860328ee08f6301943d84edf80ca3b7a778c0651de12eee0328bba9d6701947594d8180ca36026b6c0651ad933ee0328cfa994701946514d5f80ca357a505c065141531f60328c7c9ac301946b04be780ca2f9a608c065182130a60328c2880a30194028405380ca014a516c065145901ce032807297c301945f04bc780ca2f1a5f2c06517c94dce16391de9d0f0f941ef81a71d0d4dc62b8857317f94dbe1008c33058e0d729b6c0650146006400e801b00921c1a9b5c0650c4a1884039536981e205fc2cb5367918604d446752c18d2a4b029b2c2d904454d8e032805304f54d8635586ad13fd4d7e032918310de4d7616d8372a1f7019400e90faa6b7019477087b4a6b3146c28e859aa6af019410c91290dc2146c949535598722f2c6d8935390660e129a8c23116fd4d3e344868d0a2a15aa203c065080d30be0328c2f23354d3616e82db06e94d2e07683a51ddd4d260328bc70ebd4d1e26f85eca4872014921511180ca0074888524b82f24372673c0bf0219336e0d78cda8a670e34118869303fe1b1c4e489d318722f2c48b8c8325ee1bbc1c083852496095c1ae83610a66065c15f816d1196339a9a2c30704854d0e032862b0c5e01ca440c881268337bc97b533f8c4217d299ec7630eba0c0c155533b80ca006c00c801d134d4ce63ae87610d6e4cde18082aaa4f7019493d886c9fbf01944448fdea643210c1d8898d165e273c59988551efe2224990498d908226324e7c3b1139d4cd62a0847b09d94cce01184e705594cc603284e300e6187c0a285f0a65f0d341a589c4a65b15ac34550dd834a437240dc68910361a1a941c4b30aca4a0a995c76b16614ca6387870493631a546d587711d1e1f443628db902e20b0c4548bdd13622ee4325864f0c2d4c9e0a583e4a64b0a843af53238b862c92990cb2d08c62cda98fc897254d4c760e4868ca637246445f51f18bc2176c0ca91f0a633089c97b53178656117a98ac1af0d154c4e0328827104a0cac2b38edf18fa21da988c10b01194c260d580caa1ff14e487f52fd94622f0a97cc42106760e22082c10501194bae2b58684a5c7070434452cf80122c8a962c46316654ad6032867b038e2eec41540b9817204fa954c2870e894a862458d28a533264c944ca31110549de7178e8ea4931f2c59851c598da257443f887b0bb60bd42978d8a9f1f1a547c751a986762c8a8d2c50f09dd467e8d2885ea2972d040ff8b0ca1db01b432150eb968e1dec5a050dd818a055285ec5b116a942e659d80d915e941e6032801920f1)) (q (ReplayFast.packedGroup 6 0x2d1c3df8c48a95f2a5c27f8499092e522c36c9449083e1c74217808f29b61914a578e19a7420d2470c54dba91610bc04b94daa96f48cc5a1833507de2f5c98744ff952e1b6427f871b0e221c7c42194b72a2e194ca7a5517a91610bc04b8967074e543c21b8ce4aa2b2e7c5cc8ead1641544e431860d16ce3d745b454b7a91610bc04b95089bb70cd49f744ffa91610bc04b8967152e1b6420f84ff107617b42fa8645290e10c4a5b44ff952e512420f8ddb0c8a13fca5bd4b7292a194ca88d13110fe28cc667950d29ef2dac5ce94f7174954361c88848a92b19143899494a96f191438e94af8ca652ba27fd449152e376ca45842f012e259c18283092a1a52dc17d83050db21cac1d184ff2a1e014c9d08495011e0d240718430a96f522c217809712ce0c2454b86d9296e543ca348653299d543e1ba94870be9543636c86cd0e1a16849f18cdf069210c40718f08aa172e845c2876b17d5376ea45842f012e259c18283090bde376ca84cc510b494a7e5a1929f1619376e36692511bb64f8aa83c7ed0151541628684770935540e86e85eeaa032e0c5bf8b8128d62c52a7fd3a106e553f65a48b35066a0f1aa7dc2df00e553e65a58027166d53de5ad8b85172e4aec5d0548b812a259ca454fd18d363f4491954f5a90653d40138b3b168a2ce45a18b4725762cfaa7acb33165e2c945958b3125762c9a62ccc5914a12a5ea24841f090252a454b941102a60f3c43a94f10bda10aca25c6450cba512aa79c7cb1105512e00e944aa9e3259c23b8090a9df521c49854ed87621c9aa75c1230b2d53a6957859719ce03ac9f19430a297452c59154e78d9253965a98b8b16fa2fac5c65249a4922cbaa25cff7135a27c434a877128952a5e54b94a929b9538e5a994e18b7a2df2a6fd48728215376a6b9410a9b7259ca6cc5ef29af521c2cb54d5973e1f2c5cc54d3968a2d045a48c07168d53461d4836ea99f144c2b454c984420b7a8fec719108247f254bca9712ca522ca6489650bd951ae1188bd8952f10ac54b4d079a0e21fc5198ccf109251aaa60c84b107d2a5ea6081a7152d532e2d98b3ea98353044b294cb0bdd533632e801ca99706bca64c65d003a127aa63c88d1055531692c8874a98705dc86e54c18126259454b85f4a90f0304a434d159a2a253c41b54559d7621fc5198a31127e327c6d18ee328a9368e5c88b9f1b462e8aa5fcee310c152f60048b3b167e16d457a54bb972e118c5d054b996da16cc5c34a97893e128c0108a96a96f0bec18493a1086e5296289882aa89b1ab436c94a4a8935124a2694a9296b10ac00d54b3927e1b0aa58c20f05bd52ae4158513093952265c78b9d10fe34149605449a89a5124a54801b06020c24a4486ad0ebe52aaa57c87f18de526aa54c1af034e17c2a44d489295152b60e38072a957007ca5554a98126008c00f849d00de52a2821d043170d52ae2cb9487282152a60aa9410a9433b8ca508b90a4ab341c3648b41171a2e2c5be8b530f7e4952a53d4671e11522635b9496a8935134011948928921ab436c94a5003605440d785ef12ce138c24d54a586960c14a51c2a303e152865cf87691745527e919949d9bde3ab2a4dc00913d22d22a4ccb49167616ec57a549786120c043af549590fe28cc667949393d2524658f8b4903ba2cd2a47c9491a29523644b882aa913008c24d806f0a1a5224a45c1af034e17baa44c01f02aa17d2a43c17502a9513604a944d290b025c217548380122d2aa40c89310a951fe19a8d14a8fb1a6c376547b96ce1a6c5b254798f7a51de34d8cbca6a34d4458a547596ce380c5b2547398fa21d2a38c15500de126aa2ac6c310be510ea218b62a89f21d421b886ca89b025c1a5944f23420f6ca2686ad0db21c743879454a8df28cc43f546d9d761b1c7c88b3103fe2c6aa35cb9d171e3e3c5d25469887a10e44155467874a466aa32cb9d171e2e5c5d292331a0a3e42882d1051739518e5c587cb171151865ce8e03172d513e1a58097289e46841ed9459289a1ab436c945f8e3e5152a2ec2311c05516e1d593908a672e4455a8aed17322c8459b83330a6551663598c1ca8af2e547018b9a9d773aec5c5869b1711515612481f0a8a72e7c7018b98a89f0d2ca2686ad0db2513c8d0849907b60f3c0a5883f03e201cc37e82df28a30c9c395544f8cba008c2f684db09355136011944d09b61272a26c65d0bd9512e43f8d050d855126011849ea88f100c43a544588c62dfaa21c60d16f951061b68373075203daa1fc6fd107d50f65d18b9f0b5a2e42a1dcb6316ce16b45b45439947a2c42a1bc333225950d6289849a933326643e087bf0d9626baa19c049008a50c642285aaa85f1fe43fb886110be15540b882bf222d50b62809116a8570a1c2e4804312b602440478e8b055a27c41598071059e1efc27788750bda3fdc322876b10f628c464f89e10e8e218442f817109f6445aa14c14b03020f92a13c14b108617c4329865f003241ac87d80190b66281c2cb80ef0b8230da8d6d1ad1359509603984e31f454c9e2039326a84706ac0d283e6a84318942cb541f8ed21a54874541d973218145b9541b80de01c420e541982623dfc02a531d912e4c72a0bd2f718d22122520c21907460dd2505c88f1482282a7a2c6a70b5616a42a38f44a82b08bc3e686ec9b37225c6cd54138a26) (q (ReplayFast.packedGroup 6 0x4dac1598591086214642fc841f2a661b64387952107fe0cac16f82a12ace2e7458f949f172d559e7e489e9141e28545068c9f17fe31b4a8a887d10fe332442f886324920fdcab492332ace192c5bf5569972650dc58d5567a4661ddc3e88e828b3f290c2cf85f6aacb4dac1ff83452a42519c16683e50bce558e45b85a6aac30d2c1105521868a5482aacd49705421d7c3b184e90fdd536e0d590789bff2e7458f8b9729b62e8221bcbe70816433a1e6c3d7079a0b7a218c4ff086e1b3421894971bfe55646b5842e9bff008c6ff8daf035e0072aacc4ff086210dc36694972a7e1864aac955f835e10baaaec5e50eba152c3f75559886210dc366949709fe31342c89485085e06ac0d095590e26556e25a85a6aab301540948f08aaaf2d246ef8b34aa570db41ba834901ed547e1ca912c9cd720fc7ab8349011937fe01084eb2a5510c621b86d90d9a13fc28c8dff086211d424b951f1cd555464448d5eaa3f06bc329951f2aa155562df8af89d8b002476255538b622ce2aa8c71f0e221c6c3218183030a53d4aa7c3a706e9552e32a86770cea4f5c00e4e6b886e37fc0d784ff0db21464735954b17cd54462d88b849cd737fc329954f086e10c424b8645083e5544735871d2a21554627f84370862125c28c8dff0ca6190c0c28183035e197400e8309299e553c36c8375074651a4395554f886e10c423a8dff0d9a5252aa2c61f00e552560d788450cba029400e83090e1910c66ff84ff086e1b34a9f859108621c440d788430cba20fc25a85ab18420ecc8348443283110c6a4a84ff2a7e1864311936b0b2210dc6ff81af0c8a1b6428c85f9083e10c4395842f2a820c9c180954505be0fa443f8a31193e218caa6cb5d0b7a2e1a218c1af083e1c747358e1908620d1c047842ea92b10dc3878dff035e1b3420f88450cba0294a8383090e1a5024a4a554b885e357c63e844106020b7aaa4c65d003537fe27f8dff004211dca9555479666394c598552f814a1c32a8bc7bb24a1526e9248bc29f8b060c0c283729bff10dc27f953f0c4a37fc7e2871129353f163128fc52937521425a952ea90b0254a424fc58c32164436c86cd0a32107c389928b1f8a0024a8b949a9f8b3864218883b068e2a4a6ffc4ff2a7e164421b86190db2146420f871d0e1e1c6c7358e1908623f141a38dfe9cd700245a28b4316922c3459187cb073639aaaa2cb9d174a2e145ad8b9717424fb4aa1cef31db955069d08a40aa7f313427f553d887610f4346553983e2023aa9bcb3b004e2c9a6ffd4f10bed10de27f84371bfe06bc2f28a972a662ecc99cc54b003937fe6ff84fea29f37c4667884916922c7c8a78b969bff14642519119093a18942fb80211bfd10de21b9537035e13fca92936b0b221464523865d108602942d5907906124ce4a9c553ba7420dbaa9cc843148e4adc24e9251107e00840118727069e0ec4a9ac21527420dd299cd5370cba06bc27f8519148e549421b88430b5641e41848619299e54d49b54437aa6e191427f95250c4617e420f8481086e34bea508d2f287910de240841f09fe549431195370c8a186428c81af0cba02949e98d070716519475d94cf26d6164424e8729003a0c2418081db086e110c9d181f304ea04c499c53d3948e50c49e992b724a14f5e18493d6aa6f13fc28c8a472a4a1894a9755359126076aa99c4ff2a63146424e552faa5a169c4b381ab290954b62d390dd0bed444ea509112aa573f142fb5529812a069c4b385f6aa4f2e3c5d28d8d1741549627f85190945547e42185ab107e3084a54c88920d1512619594c69a6334c44e454278d1a10ec42a511399ba327c42f8da29f8b05e46ffc1a702a913fea2484ff1f8a547c36686d9292e37fc24b94a90932444c6258091138e522c38d87110fde1d7c15083d700e6509c68d5113a92e2fcc9cd85f101220a841e783d90ebe0b7c68d880f0dee1fba6ffd523035e3f1427f951f0d9a525c62594492a0a444c2a5801d138e37fca455523aa0a17b2a90c40706e5547e7e294bb2a3e13fca2494a91896446488985f50a960f6c00e876310723e6aa8fcfc509fe0c2488c91138ec20f6c2fa4fc59f8a52a427f86cd2225522e00c951ca227525c2174dff8e3637fa4ecc9d9003137eea828dfb09353f16a4584ff295252ec88980210032152c7e25113a89213fca5491190bea0554037806d256e4cf27e2d1131f8a1272a5dd1190bd9522e27f830922262a5aa37cb8f29762e9299cd46f127e333c363884924b70e5c57f4fc580e24ce26fdc07126792a5e1848fc5267113fea248a970db213fc6fd948b083e496c24b9411289e054c4e3951d0e361c4438f951aaa3b02444ff85bd0ca641aa92dd449152e1b6427f8dfb2916107c92d871b0e221c7ca8292bf2a36007432e944eaa3727c401289a9135e536ea3594af9bde48ca92dd449152e1b6427f8dfb2916513c329865d003a006492d89fea89f2fcca7885ec9bf7025c18082fb12ce4afc2fa808f079e052c24a94fa989700642a192be89ff513ca458a97289213fc24b8c4b0e2210bc04b808f096a165c4218dfa98972a5c27f8499092e522c36c9449083e52bc217830505f6023c70c94db0c8a312ca49887f1462327c9f688490716165c13d80e500a54fb65a48b9d174a2e849f68b34aa333c2c0728596a9b7536c27f5517968a) (ReplayFast.packedGroup 6 0x56ae41d8e191eae502457589a713fe26a43dd8395199a2f0aa6bcf53107e1bdc3af958329ae524c5068c6d2bca17c43228f892b564ceaaf2d5b900e65764a4a54d79c3253fc0798155011e271ca8e85f09567128436682ab19621c4c7a980a72ba21264a6b889915661bdc73595d2ab870024aba4ab381263794559908d0be1535e7a9856b2b8532c615584a10d9a029c39585f309325724658889929ae09daaf1c1731d2d535ea6b85f10b2e05ec0398faf064e0ebc22b4277a46e09dc22d4cb1ab92535c65855e180e6577e0778596abbb03bc9dd522989d248a2aedcfc92b99576614d95d7863a0b7aac2c33b072a5612acdd38f2a71489e2749226a987566ca4342ab89421b3415587131ea6530cae884992742574e004957529215746a828e1d2b6d530e7a994c309324e842b59493141a31b4ae885f10c8a574c2cb55d585aa1072ae8cf5302ee1074167875f0fca570ca4a54c3893656dc28995c28557128436c86cd014e1cac2f984992742530c44c95d11e12165cae4865d075e03940c084b50556107441d82d50b56046c22e55d3830210741678d510ebd57462f685f109d2566ca6b5065a0ca2f0aa61d5c5096a530aae7c3912219530e32994c28be7541424d8dfb0eba1d8cad6806f003e17cc04a87eeab9b1eec67055cb82ee3a5aa61c5f12986169aae4c0952b36571e32f85f0ab8b13a432a85ec855754e49c782cf055554e63af8fbf2a721fbaae1c657243957061e28193028156fe8e98af085831ffc16087f6ab7b0f241e382ed052556ee62b8a4c9e6705dc7994c0583023012adcc06d02920aae04782aaab6f54146fd95ad003556d622b845b075e2882ad9d3d104052bae0548aeb152556c605f8044ab5f18345bf45f382aa4e3c2a585f2ab1f2d8cac78b6caaff56b427195830ebe0a6cabf55ad8eba0c0c3b155ab8d5e1f94ac1875f05365656abf859694fb2f0c5a044a1ab2a29f42508722ab53569c3e08f89168d569e7c48b42a35b00647fb8263003646b2ad2c23b03e1568e59995a187220d7aacfc0191fee098c00d89ad004a1dec853559d841207c2acdc0930fde3792accc0930fdd565e5a38ddf166530ae3bd930e89433d4c35784a122321274a99875d267e01bc3f281a9292912863578f53185612844b280710ec638749c7933cab2b54c4a5d849eab2708541b64f8f9a0a3e3aac8d30f1655563e5b4846316c951165be9445170552eea5d94112a4a165aac6ca25127e3e3aac5d14f146556261f783c8ab0f16ac05f8f9aa28f165cabe84e92b0655fc14d82cb0032098c99d948d135227fc00492af1f72451aac2c4212259560e35b9581a71e1d7a53ed53114fa55c4286849f2af755f42cb4de5828a053cabd807294fb379453e557f80e60aac074808eaafb17b4a9285f49bcb446439487d91bc955ee849808ca3530ccc8d45577a82224c4a92c1a9290d29f653e95252976446424e849f0bea01bc7c980c1126129f6a99865314f954a63f08325291954665a48b8f173a2e943b88f891a0a3e2a683cd07109255bc5078cdd1f1d29f6a9984812232127424f806f0a324cfc7c98a7d0e2e5464a944a7d9e1255dc1d28a7caaf32e1458385b516d555de0048b492aeb2ce42de8b3eaadf10845a54f8f88423e3aab2cb4b17322e7cab0c7cb17853e3e5a08f8f1689552e5a08b4522961a543635533a232127428c85ecaa532d242109464aa4f07fc59b55258c4630aaa8dc3251055525600c8154a673288422d44ff96ce16cc5c0443188621f043df8b9288632e543e58b9a814f10c427f93392a5211d4053842b0b454f4e1d3836e9ed319542a644ff814e10c427f8519079e3da4a9986cd0db21c44863955926d53da627f8519014e0f3c218841f2a661b34388871f25da0d341a5951a8b474e5c421956f0b5511061a29560879f1c6c24e40a7886213fc0538477267254a49e986d9079e2f9c20590cf28a2007422082df07b619742fb43cf814e4f4c24b86d9086211e423b84ff0a32168c7b4861f079e01caa28c30105f60b7a1e7c6530bee0f6c1e783d905be20fc42294509ed3107c321814b030617dca9086452262356443f8f691465168e9e986d90862029c99c952908ea11dc27f8519292a187c039954b0bee0f6c1e782df1046168aa4ad3d309fe146421880a708ee4ce4a9484970c86052c2fb842b29994f4e053847908ea4f4ca4a8722a67311e423b8763292e2ecc1ed85f7035e4ce2a4ad495289554365c78b9d0d2a549aa25c8450b494f4e053847908ee10c427f952526d654fc053952509fe4dac2c8847508ee008c01084310a321204a9493d30e520ca49b583ff0856107c31194651d765594a2585f707b60b7c0f99573146621f4a3192490d8e2fc450a950caae724fc66786c71092559e1c88b2ca7a713fc21880a72a52008c28c87170856090c9e9553f85421d8a2d1d3a305be4f5c40783cd8a9a0072053c43109fe1464a9f86190b22188c9b595672ae22264a9986cd0db21c4caac85a3085a0ffc19382df079a0f6c14e824b014e0ebc784544d974e394a053c45f04f63a7409080a70061168e36c86cd086213fc28c809705f6513404783cd02a6032c6e385a3107d55c638e849caacf10c4ab395330d9a55b4395556f8cba41e2a94c1af2a5155b6422956b907e0d341a58f9aaacf13fca9f86230c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2594a1583450b2e4abc075884d28b2271c50085bf137521364b292af024250ac4269119093a54cc99f88430cba12d445b85aaac072594a1581212c0621361a286cd0db2126441f884d252d582e1a283fd28cd5826ae68760ac0f1264a90542b92ca4abc78480a7024250ac4b2560593e226b4a2780250c8a16b2a15c5972856580e88c950aac030d14105801b054608ec19183df06d209eaa15c66301d603cc2bd83450db2126494b840700e60e2c1ef8e3d05420a740a889ff13e2513c322942b19c200943e5870f135d25966268965093d57fe3068b669b8b37147c84fab8036528c7d582f9105557f66f08bdeabf71b34ab654a3a946006a4b2c6d90242029c4b292bf093601bc96655f997fe3ab2966c34507fa42c496655f79a161caaafacae70122539e3ae95ad0fdd25961a2850d12ca101c36c83df1c7a54840a9870b05420a74a7852f38eb228cc5188a35127e327c73694bf25e6539aaf7d1192af5048609080872bdd57ce08d8454abdf446424e85192af555de0478091011a46b2aa5c4631681530e3ac95ab146624fcaa58f8b217f009c596445387622152090c49f010f048422995770c46021a229c1210e3e0154388871b0db21b34abb90bf0bf216449b586192986210c6fa95ef076641a4098812d089e114c08382df1f360a7c00495ab2b8e4a7caf8ce4b1ca537d68d48b4b17322e8c5908b372ade08c43e08bc3071a37d2af7d1a91f0a57460138b33165e2c2c57982310f820e4cae4c4211bea2f0aa61d4c304ed562e5198df11d35530e41d884d06e142feabb849902421c7c388871b0d9a029cac590bf2b6e165a85fc5972452530c2f88645019a12d442195c91e8616acac385a319ce046cac182fd07661eec22a83e9235221ec519893300122c3485f8b22ab8737dc58555b7aafa50444b395af812a521aac5d5770932048436c83a7274249bc1b64e3fab5a48a471f557f94861692abbc1210db21b34abb90c6aa07540c2d45577aa0a3134366806f05564bb2aadcbb50d8553be5ab946b161d51c6a388b64a9332e8c3068b82a8e356bc5cc51b186e60db41d680f6855717d470e8e9682430aac09086231899128632295d082430aac28c84a10db204843898c4d0b2218648d884a102420aac62686190b221c4c28c86d92b863864a7f834718e54ede4228277a4de20fa090c2ab0a32128436c81210e3a31342c8861904ee46c65a480090b3f3864a7f834713fd09de30c95c324de53fa090c2ab014e0484626862526d6186444c872b172e2e843e08ba5169217e4193827707d235fa090c2ab0bf2128436c80a7189a1cac312936b0c322264193827707d25534395832710c6289450f8df1199e31b44a388491e120e2c22e9575024219145594121824216a42d391b10b3d048607d812104f6089c97c427784ee115c1d781cb1f5e02546ab955a8be70e6c67042ab89420aac43688750be6451ca82849b00de112422785f52afa43740958f088be717cc15593b7282255dc2f68967012a53ba9dbd5052a1517ce2f98f5309421c4c155886d10ea1b34a3894730826105420b84490a1a126499e95b70012007c6f280f9276e5262a38c88f10d944c63dd8bc28be7128415588750d9a44c438e85f3228f126463e513190da21d436c86cd0e56202c796875f2a0a0b3c7d6818112610aae25082ab228e44c4387871d2b1651c4af654dfaa2a37bcab25471a9be51c4004957f13d1562e25091310e3a1c3c155958b2bdb2d245ce8b1f172e1f2c804d0091d59562ea82950b2b1619142f6558babda2d0c58c95a708420e54ac555edab0a380c9a88f758b663dd2ac2cb452b0a2c6aaf5c7cb18ea366443d804105e214c40cd89bc89ff13fc3e594dd96ca16cc5bf5131a28e0aac25080a729ba44c2a91c5470969537ea6f88a0a8e34abc78451318db25414a3887132a1653dc2189523226217b432295e787223382a91d5050746548ca87864507d21d645188c9f2972462ca898f5d1705542e32985eca8e351c4a9186450eb228cc51a8ccf1cda579c5ce8b5b2a162e92af3c84929270e547db54718e56211424d807100de541432985ef290e4374a388e970b5e007c37f86f927920abc185830d2bce524ca7c8a151cda56acae387bf2bd31dac3fc55e786e211141b955e5a7424c2a3accf890eb22d126ffcb49084237faae8c43119c1571e5a38027166556ae5a28027166103160628044a6574cac599559580122cfaabfcc69253d535e5a58b3f0c1a2cea6f2c1ad1bc9451e155809512ce38726f2c1a50bdd35066368ab3ab5221ea3accdd3168d0aae25086d90d9a029c155870f0e3a2acc24c92290eb237943af95831a8217c4a6b94cf245237948a3875ea9af225ca6b4de58fba4dd400d826326764444ac289fe8eb312843668ab309320aac387871d0db2029c3ac8de52b8d1d6665880930492387491484b50f76203c40587592afe17c432281a308b611749d0838b001233845a4557f829e069404681f1107616aaa6bd59503b60b3c195867b08b5522e00c8dfba916271a6a0d5b91f5a0a6ca4a4cb18cae17c46f2819d101620343454ab389420aac36695051bf61d743b187db1c3a4e3a155c4a10db21b341558cb10e263d4cae884991566535c3898f53107656aca499491141a3f246368bcb1a8202a4abf85969a831f9437c8d412675) (ReplayFast.packedGroup 6 0x89432e88931f5620e469580f50b2d010e83986451aa2010a37bc4ff0072048405388750dee513cb16834b26f51bde8398e1d21063a84021d073257e191424085c913e2256c0218a05004a1efc3b586f72aee3e34b088bf119ba271c2bd8a2713f22faca1746f7a57e1c4438f86f6a10741cc70e86451aa23a861a595729aa31c5439092bf0e4b27c437bc9af28ba26a227fc03902421bdc27f8bf30bda17c49cd9617181205441ea82d90a1a0f3c27481210e4a1adcb0d959a8e4b14341e784e9011e3a843af86cd254913fe37b80390242029c6a884ff081a102c43680731096143495f8f9a89ff029c0908d5109fe1bdc05381211aa21c9484192bf29d64a963579576a1074464392c1210d9a53ac28693888def00e409080a71e2e1bdc43a872517e617b49cd808f01220a846888ea18fde1c4488c4e7f87ba1d8a392c6f7014e048478b80390e4a446495f85f52aee210435787579cfe1d8a392c6f7014e048478b80390d9a1c4471f85eb07c20d3492746f7814e048478b84ff80721c6c0909119257e26b439089a90e2a26bc240884d138a07fc62f89d3122e272463695330c8a21ec3dd8231071a224c12b830d295500e627f86f70242213405387251aa200e4750951d0eae4afc2fa808f01220f543f787609d431bdc8418039014e048427f87251aa23a843ab8875257e55da750c4ff24521bdc01c80a702421c946a8884d133100e6053812109fe1c946a88645109a00e495295710a1a4afc2fa89ff138a0f541c896089aa32b9c2f589648eaf20f42f58ea08073420c392864509fe1bdc090884d014e120478b92a52ae201bc03884f50a1a144c95f887513fe27144d789c7140a26b41c886931092283c50a8a0d19ba327c5ff8c6d17961b0c3c38d51107a0f7c3ab83330d26010c4ad8039115e37840cc88cb117e0cb47b8948d140135466a894249e2f0d2c78b52a58dee1ca4841c72509fe1bdc4268121014e1b3436c922921061c74952951da9d614348c0d4eb0bd62594914864525ce0f9c15082a700e60604a8e9181189554764ff89c5135e00941c8932f8f823382973c34d07a2023c97352a5aa3a266632294e70bd60f8441d834d265e27fc01283911331420e36c86cd0e4a13fc090884d014e420cacf92a52a3b0d2c1548f2b03e14a9632292a50bd60f841f1834d054e0234a8e89c6a54b4afc70e875d254a27fc4e287bb0be5567e27f90830d9a48a439286450dee048442680a729ce17ac1f089651076576a841c6cd0e4a13fc090884d014e53ac28685eb2a0a259432290832a730d341e889ff1f9257343af5083a9d617ac1f382a1210601caa75c5f507aa1d8a4b2c34b12c946060d680ca8e4b13fc37b8121109a029c2408bf30bda17c49cd96170a1a13a40a882a123021c94ab8953907be0d2c99789ff011e0e44a755539854205445f98c0905b254e435b9576a9d7354cacf4725a30213fc090939b05421bdc053872507fe0f7c6888441101e0b7a8c0c12109fe4e6c15086cd0ebe1b642f684e90dee460416f880f05fa1fba8c0c4ff02420ffc9cd44ffac42581427f8121014e58bc83985f51c3a53acb18849f10ea46041ea880b10425524b19c23b061553ae090962f20e63874b02834b014e53acab9c3df05465522a75d6212c6213fc24f884d024258bc83985f50296387432286f72c0a3aec053848107d20f5419693772a16197400d823b06161eec405887b19c228cc1c5845d039655cc0f994eb04f558c627f86f70e5158be27f9532ac431bdc27f8722a8c310c443d5377973a2e946e28b8e89ff1bdc36686d92c0a58bc38e812106962134053963120e617d470e9621029641cc7d6864506961974a51822728c227f4322834b26ee542c27f8ce0ac630d2c2f6962d12ce587404b8248ac5f0484b0286f7014e1b341a586d90e5658acb1690731c3a58bc32e94a2ac5f08ec32e80a2ac5b17b42f8850d029601cab15c34b2c430a741ff83deac0b1bdc090884d289e191483992bf13fe27144d789f1072240d237bc121014e58147a992450dee0d2c154801b02a20f9ab0bc1212736102c43a46f7ac0a1bdc09086af109a4464a9992bf0eba19144ff89c50f76579aaedd61728670d3441f46f7ac0a1abc09080a728660d2c7de86f71a3550ceb0281210d5e1c4c387884d014e50cc32295db0a1a17acb10883b2c530f841f382cf080201cab10cd1b069a585e4ff80251f9226664cc8ce0abb74afc3ae95db13fd50ce0908bf328655816b0b81212c0a54cc88c8e1d109a1c5c95f9621093a01c4112834b0cba586ab13c7712a4d58965ce8b8b16622c6c0ff889cac4312044ff89c5135a27c44d4869503fe0e6c6a986c6ac0b585c090941102a658144229620ac47374c3df8f26ac431acc033561f8a8e152c386560589025812b0dc6b32946090400d56178242213436686d90e1e1c4cb0d9411093205440a9814b00e6586441f86fd2c2e587614e81f0ac2f5864048944f0c8a585ab0dc1210d9a1c3ca8292bf1ec6586641d834b2c19585e41f86fd294627fc01289f11f921efc6705615886238bab09c33323a55846388849eac1f099c1855527aa4e2c82b06c08f01220234a8356038f7e2e8aa4cc8970d0950aea4c8b689e3f27843a2496585520f9a426c121014e0d144b2884d0a3216449b584071e3e5482426d6030242)) (q (ReplayFast.packedGroup 6 0x2e945ce8e53174109ae31e826b0e553e3e1f182f708b53a8601c85191a0e128c329831f0636517401c85191a0e190c0c2817f00da008c2f380a70e3a1c3c7c782af1d413e3e32283e305ee11541c58f930c8a462c67087cb1a5f2d542db8b649a0f0c7c18d80390c8a17e424084970c4618647c78d072a1a34bc21095749a0f3e3c01c86190c464dac2c8831b092e0c7c23c80230042191428c85f909024bcca8c8d0707164ddc38b9492a6ef54d439452f38c8a12041a79519107e341c42295672a9a0e449249277166148a659a8ba516920fbc9bb4f8f814e00e42f3936b0a320c6ca2e8299140b4e241f1431f863611e401c85e52b5a517218dc039014e048428c849b0a32179c946936b008645841a68f9a80870d2c14e83e6807300e4010847708f20c7c18d80430bd90c6e43a886d0bea3874a6083d324b1010e18d92290c8a00e423b847900860c7c053945d0126281432994ab0902128c03782ab25e61c646a894551f1e5182979cd512942517c1d392f29aa352846a88ba2a95711dc36c8495294a0e9c9d0950ea94b1c4438f94f4a9130e9c1b64a05a8ba191423a80230042120424b88430b2e16aca448719140a024c1d883212be60432a44c0930e4e53a4a2fd4a12985517632e865f003950fe32f85a2a84b152c3f64e0f8caa195c00e431b8ca600e423b85f502963874914864508f2010c18f84810636533497f94a1287e1c6475d942514ee354451994b31c1d50fe42192ff294211e4240883f068a5094a1f8d51973e2d745b68b911aa22e1aa1fce0f181227245f88c6d144e374c42f942fabfe2e02707cb8b2886383aa12cb5916d24ebe2d88b82863700e423b85f502963874914864508f2010c18f80a7063653329bdc34507fa0e9c9bd4c09a75e3e2c598431b88f211d42408497092601cca128719063618f46048a0587d22812a12c2990e4e210441f83d308820b7c17e82f921b14ebe7c5908116354dee1ef82f708ad4bfe36c849507ab4e241ea8072a5db0a6403952a5864a116a914c31f007211dc70e84750042224c42192ff0b55420e5a98b6320db16e457f4fab90760f7a18fc039063e11dc2f64f1d8ee22d1218fc03908ee008418f8f1d0bea3874a6248cd9f5623327c9cb9d172e517458f4f1d814e00e418f847708f2010c2fa80211f263c7403794bb09453e3622d832500393c76011802108ee17d47c9806d055e05cc70e925908f211d478e8f8d0e2617d40b9806d108a542c44c845b23a24ebc3864f8d8c7a1cac32e801d04d70c8422a826b06153c76011802108ee17d47c9806d055e05cc70e92590cba0074750c71d0e1e0c9422d880b048e0c2a6a8c6950f7e4ae2410cb2703fe2c4218fc31f080621d418fc03908ee11e402185f5029638743228481063e2084a508d5128763a84a858faa9aa3124c9c4814b092601cc410872d014e3542750cb9d171e2e841f58f8a9aa30c9c6a88655003a0f541398f1d08ad354644c95b490431b6424a8073299a1bde1ff83d58532575a18fc03908ee11e40218e1d0bea0c7c1ea86f708ee17d41e984791ec51bde1ea87170e1e2084405814b08f211d401180a71aa20d141ef86f700e20ab46f5c2ff24a11bde37b80729aa319142408d5109ea124c7508a7515622ba459a8ba5173a2e3c5ad8b6b163e07fc1998695071a4b04a448deb139210a41fa83f718da22fc8fd887a9d43194c4f48a0f19ba3a848c586951f16589c3634ea196a63e345b14d518046088403982df0def0a64a6643d582960f5437b83fd09024e242498d510e511bde24a938887ab029c37b834507be0a1c1ea8ebb09023a845d28b9d172e2e3c7c887710f96272460b87449d430d141ef83d51d42124c3948897118e3eae2d9906c9f1b16c45be4ea1868a01cc16695e50e511bde1ea88211016029c24086f70cba00746048073092635463228897118e35445d28b9d16b62e5c5c28b8f0ee2363a6a8cd512ace0e44598924916562cdc3b88e298c1a38c26a8c84919c2283ca318cdd29aa3e448c54c098532583c16f46f787aa1ca227fc1ff163d0f5636c84950cba01cc00e829927450c7e01c847708f2010c2fa814b1c3a029c6048717063e0d141fe847907be0f5417b86f687ab008c6a882ac863f302401c84771c3a197400e87e1063e144ca8d431f981200e423b8e1d0bea052c23c804309fe1c5c053831f0cba00743f083d507a601cc16a943f06150c7e011822108f211d418f80730a2638a43f0882b05ee0be41ef883b0e1938a6011801d055a090c1ef883b2c3d0c7e23c8d51063e1bdc16f4d51803a256c16583df107638a4b0f4c098ca600e423b85f51c3a11e402184ff0c8a12043948c0907d24ddc32e801d299e0c8c41587bb10f628c464f9389092652e48c588631b8a510a604c4ff0e52029c32e801d064656d24adc53d0a9620aa37bc2990606529403944ff82961b6424a80730cba007414c831f07fe0b7a021ce1d245256b400e40398072048427f86f7008617b42f8944f2c5a30244b383d528b20b6404b95330d9a517a021c0390242359c021484d8d9a20fa021c12100721bdc27f90730bea0f4c1f4804328b21914240884d12b6281675d843110f628cc518893f193e52fc6d1495b8d9a4bb2426c4ff0242213401c86f7008641cc2fa83d30296387495f871b0e420f3c24f80710a26) (ReplayFast.packedGroup 6 0x17cc32f90faa5ff288c97f821c8be74cc473a86a90e3a00e42f986e30426197c354801729ea0074a4553a7874a4e9a2f9c6a9002e53d4545864517aa1d7c3b187bb0bd617cc0d791c312ca54e41f345f38c8a006c00c91010be626a2998ce750d52005ca7a871d0072503487d81512a9e0d14371821b042617c42fb8d1b26624dac27184eb251a190c4ff951d83565472aa7c6a929ea005c87d86e302a21aa45118bd50ec6553c271939b1446553c10e8073069606141f2554f85b208441f2834d13fd43ee00c90faa81b39d43548039281a1b8c10d9545a73654f69b59535aa322332a8ec18301955036a068e74aa371eec849540d8d521c7401c8a8b29ea2f543af84b50b4a169c41d94232819005e3ee80169e73525c79c55198c365512a87c41f07c5543600e907923b953d627487db0eb94a9621592a4a2cf0fd48b34f9390f61f2c8c54e759cea191438e80390ca63e4ca788e7500d7194c0354f939f2653aca1e87cb1f923382a74c3f510c5530e3ea88ca9ceb530c73a803929d253c65d48f08a9d3530c38e94e915622ba45cb8b1f16b62e7459a8b850d360e3419982311d5a380c4eb89dd0c92192c4c98ea71bd20e0405b8427119e23942df8102a9d3530c38e94e929d72d542de8b7ea9d327a450a8bff1f6e3ab4a1e54e5a2c24daaa66c8cb124a0c5aa62c2d926d5530e73a94bb807252ae30c85929ceb39d4a558d589a4b0e3419982311d5a380c4eb89dd0c92192c64f8ea71ee236d41c087770ef23492a59c83b0b4952ae73a88cca8bf139400e50ed80e243b2a2acb151d5a2e02966c5f70a1e101c900ce3d07ca0c041564e75a4022fcc38e80392a1617c40a5947528be0d14a2a8e752599517ea858a4328be1692a52d5eb2465517e41c883b0dc607cca2f8b9716d62c7c5ad8b35160e32e61c68333046232e2a3ac1c92719517e2f881510296542c44b8fc913d22834636945f083e10ac43e87bb249255a43e582630aca136c0ed8072a8bf288ca8583df2712142c342545590721b8c10d8213286f01cc26f9254a6ef1594a9e52018c36187c039871d007250dc9bb8345043653fc96681531b8e02fc90085f6a6ef186c30f80730e3a169466f8a430bee054c8c2883f07b24ddaa1bc61b2712187c039883910761b8c108821b14464ddc1f2841f0856054c2f4943728aa11faa1bc9c5135e27fc4d48395286d515e40f8ba4a8ab12b409052ff85b20f8a8c2c6ab0d5a0112889cb9718ea2e72135ca25144e24fc7368c0929c9048600e81510bed00e61358087007214640908a47289504868898087092e57ec0905113810e09ac01c8519093611d4a254087a30a00e428c80870945029e42185ae810f029c043847704d600e423a85f702f243742d343cd96c215645a640a78db21b348c2826b0072146405390c708ea4e5a053c3cd0db21b348c2826b007214640538be70c5218741ea9505093615b4a9f84750c7a17dc2a681510039029e13580390a32029c88980730296061494683e106960d342fb94f109d63e6a889c0a7007209ac8c2851900da190ca82849b079a1cac366953f0c7a444c0a8847500da14649c492ff064e00742a6867f287f1a0422d53a396da207e2db8b5c879b1c6c36c918504d600e428c95050936008423a85f702f205440399455287e102c867881f10160f349d154558db2548494b80f7023e169aa1fd18500721464a82826b0bee05e432180730e3a029c9bb543b84622c429bbc89706564e24973c45b08ae07241db5185a30a00e4135851925ce461401c937726d609ac05386cd092e0484021911302a6210c92a834b10994dde8c2803904d6146438d92e7948e4e5a8c2d1850e46461401c936b04d6029c36684970242010cb15911302a64952021d53f054217a4274804322c24b9c1f15185807218649b5862504d614640539185148e169441d937708ee17dca96872902a250eaa1ecb570b7a2e02a1dc329271256d41ef881f10160f3614c83cca6ef09ac01c8519230a291c2d2883b26d6029c090928d02a6495414e92f3a7120f7a8c2c03926d609ac28c80a70db2125c09091850bee054c92a829d1d41495602480450b4d46162f48a43251a1692889c5f7008645841a694f09d430cac9c482de88831c44251431f859e1d8a135c4410cbe1974329826b063e00e42f28519014e128c24d86cd0db21c4400e94e71ab63a8277dcefb16c13e3e5888b65046251d2762cb1d172a08c4a2b4ea18c86060c0c28ea12a9e5292750c18502fe499417b8d06888300e4311936b04d6194c421831f0bce179428c85f9014e12047508a47093a4adca1f8021004620fcad684410636281418e831b1d8a4e841a74ec5a942191416f81f324aa55bcac6885e88833aec32284409d4300e49b5865d04d6210c2f380a70e22213424b8c51024250fc021834d011d356e4448d5a9bd73b14a9b4d0788b6213c22a4441a8c2444c518431f84d600e428c871b0e420f3c52392b70946008401186251086197c2d1883f063e3ac41a7431f88820f52135c03904d61874683806a86370c0c6f542afa30a2d62135cd07063e0c6c01c85e70c8a14642fc80a70902194c321806d030605fc0c28ea128ba09aca1d94a12a1a50f442f8a1f18da16cc187887a84d7226401186d91f1e0abc13587132ba60dd43ac838b146628c46678c9f1092))) (q (q (ReplayFast.packedGroup 6 0x6645e191fb117d37ee035871d0b9237ec5768b99174a2e7c5908b3729060e6c331904f109137ee6fd8f65172e2e7459a8b49084200241f792330ca628c42f88949026653f2827ca15141a2ffc63694a49ecb27a45078a15141a333c64f8bff18da4a7c7b28b31165e3ab45854f65a09e3d945c9504faac256127b2c421296d37ee2fc94df1bf627a45cb8b9d166a2d243e58e6587de35fa6fdca0f142a283464f8bff18da218c94f8bc307de4922625cf6507c901ae0218c4b233a1e6c3cc806b02961d9c6fd8b9717422e945ad87c11cca4e249cd85f50eaa13a450291c3085643ea732c5f92a32217c5c28a270ab2413a6fdc14b271254f49cd85f50eaa13a42758a0507ca18f48e1842b069637ea625cc4b00d657da6a5c43110f934961ff82d107bd312e0358c4b1a96010c36a87671a49352e3228ba1173a374c51a8e6d268d34963228d25166e10c4af34d259a9639942c94c4b80d6010c62587b50a2214742f64c4b80d61cac02186d50ece0ffc1688c4b172e2e845d28b9d16b62cd41998d250b2617e430c8e532a862e1287ace6d1db934965cb8b9d0d362e843de8ba515d229d446394f721ea17e4692841f2466542c51884c7230327843a14d258bda290c69250f58d361ef47298e31233e28945138a1f0ae215cc6f68e6d18da3664965887d08522ff2625c04300d61b543b38c4b0b2618642188e6516ba2cdc5d18b870722156489e4e65886217e430c885f144a287c6f68ccf18da212443e8f09287a4e641bc8d98989701ac39588c7103e010c16882d700d61d9c39588c707fe01b40388431189610c446385ed098e290c692841f10fa28c44f0918b0b6e1d0c34d8b549a4b52cc1ef4c4b8bf2190c42f8a25143e333c636884910fa4f841c5841f244501ae02186d70ece1e3c38e87a50f461ec440a881902964e24625806b068a2f149008cdb08565522035d389029639940d7842b00d64dac2fa91a1003a13ba625d3890296312c0a589af0be217e40bf951908be0e2c81a884914ea2ac45748b97174a2e7458f8b3516d634945c25035941e285464f8bff10be5452732c45708b6070c1db4c4b868a3f142f849afa6d617c22f9cb4d0c1a2d4227bc01d086f0f6427285f6808700e427b89af0d521b8c2f9843718963f340218be72286103403984e3257e57d2021c6a905b25564021914298971aa438e880b14461d7a21bc43710d927162058be6935f13dc62589af26c22714a2386231ab1271630e8e64935f13dc4d78999288d26be62584f70c3a43d473286ad0d5627141c889af0c8a5032625c4f700721b8c625821717ce511a732c65317e5312e625872a935f27c481a89ae9897358427b49998c46233231ec34d258517ce87a821b17cd13de01c85f309ee1aa431e8c4b1cca489ca7384e30bd613ac4ff834d2302266420383e0a303525c0d790fa8c7b1aa41a58ae7055218f427184e90ebe084403987ef0296525c4b24e659f9a4b344ff4c4b89ee1aa42f980391cca13dc35485f323da489ca7385e509d62664a4b81af1896006c6fd4999a44e539c27585eb0bca138c4b29181133147b691b85f309ee1aa401c8fcd259a47b492a820d13d148de01c85f309ee47b45068c6d0d523f3496695f5246e138c27482a904221d7c9cd80730fde525c93252cd869a054ca9c8bf30bee5564a4b84e309d201cca8e8018a46f00e47e68091011e57d44d780250fde138c3e0875f10fa0a84511841f273601cca8c8273030a05fc91b4fcd89d611fc3ae8e178a92539a31ecae7055207c4274875f060e1fba27bc5f30b9210c431e8e170d224b343229461146628c451a8ded13c239b4ab48a7515622e5c5d08ba5173a4d848898e030ed602ac3a187450fee148c27b846b09a6075c7e655698c8a1b3c35686ab10720d142188ce107160dc4a26d5b11e894b361a28431259a5132a45c5f91a4f349c43e52cd8d9e1ab41a2948b07164a5c03892cd2819522e2188849141a31b4a06887d083e54e270bc63d00721b8c2f98e16a86f4dac2cd52cd868a054c9668bf28c7b17cc01c863d10721aac35694370c8a518451a8e6d268e352c7a295b10b3151365d08ba5173a4d84a9c8bf3083e17e4a265437907250340a9957f0bed503635686ab1072461402485ae8c7b522c2f984310072503431e841f10fa28c464f89e1286e2e5c5d08ba5173a1a6c3b58e532a9e1d0aa1bd5690dc60834a9e8bf30be217b40a59436a81b1914a308a351cda4d1c6a585930dc6085c9b55347972e2d6c5d08ba5173a3b743298b849a97194c466463da91617cc01c934725be1b8c10b827104ce18f42f885f72a32143c44c8073030a115a31ec34d069620ec31e814b02a20f74039830b1a9655ca9a3d48b0be600e49a395710dc60834a068bf313fe54d62f885ed0296137c039540da6d65464a7b5347a91617cc31e80392ae250340f9820d04e2099c9a383e707be0c2c0a9814b02a20fa40398d4b113a27129a3c83f2a724d1c2f885f70a1e4a329a3c2ad011e052ca9a807326d64d1aab9c0912a19352e26f8d4b003954d60a58073055a023c26f95350bd955c6a4580392ad3085c371554f8bf2131c2f6553982a62fcc8b083e10bee4daca8c81850a1e190aa45c5f30e55503601c86e2a663327c7ae4f2b87fe3cacb0e4e758d0a113c34345f39cea1aa400b94f52662) (ReplayFast.packedGroup 6 0x1d2a6afc7d31d7134060ff92c09893278464f8e8f2a9e306a1dfca31077e4cc24ccd3e11e21114644b953d0d121a140e3856700e504e69b5859280d703ac2cd4043a3da01ac09c87970d521b8c0218451041a085c99e8be709c651ca3b7c6230b2512865cd8b81203a1fda228cecf0e5504e67678431008601ac8f68451172e2e845a48dff173a0cec210824d0d362f0c5ad8a33146228d46f6894913c239b488986ed1e36457c25384a9046e04e42508767195a390c3a186290ab2131ca858b84894308645d08ae9156229d42e486e3107a4d8405588a312fa134c3a1876f26ce0f1c1f4930a827308dc5a48ae9156229d459a8d5f111e2e142ac87ff05820c5449289271196226c5ee813907da53f2228c06b23da266422884a1195a1eb420d92bf219e223c46644a184321b8c41e83a31a0111464cc8ecf008601ac8f68451195a1b5c20d84a1086231249cc884889430e2c96f8fb888a31144209887488a3189c5f391830436433c371883d0d561ab4a7f836d002a0e2c22880c105be0ac404b84ef094217da4cccecf008601ac8f68999195a1eb43148d5f111e51dc3ac8645119a166c0ba89ae99832f0c5a3499980d62664436888f23da164c46649998c3a2662021c06b008632b43d586d7029610348678d9719824a5a6cbc06b008632b4206862902963b3c3cb876723da10c46cb8b9717422d6c5ce869b14162e142ac87f713f227dc4f08c6d0e8a21f4143950e9b2f365ca3bca33289b333c9a34d979b2e5182780c9e514693b7658d8df717253b3e6b0806a9517185430988be934f17dc0bc919c80d7269c5cb8a8b17421f040358b49174a2ba453a91ed08422f0c5198a31146a37b464f89491cda3c6ca26824d16b651dc10c8edd0d521b8c3b3919d1c861fe40af8555061a45bc4308f6b07d224ac1d18a41062a439407682e1068e014c7674edd96b62d245cb87c1178628d47368a3113c2327c5d28b9d1dba1a6c3b58b850e86131c780950aa8ef2d245d28ba115d229d49f68b352aae45bc39786a9261e51fc89685090ece059c143875f0ec63dac27489210fde0b8414950e584321aa487286e2a89b2a2c39552df81da0dd2913d2cb0a6227ec6f68c7498932d0c58694771689269e4d3806b151647b4395821918921aa482c86e3233a4afc91693a30432416435486e3233a4afc3cc876725be2124a9e838b072e489c5188c9f10c20fa41ba80ed27c22be296fc7990ece283c5068c9f18da217c2fc9227978656a432292272a8148b659c85b716753126624922d0ece1b8c35686ab107210c45e18a33199e21241c5944d280d48b66248431245a2e645cf8b5d174655947218a331bda12ec63a522d989210c49cc884907162f0c5188c9f10c2217c1f485f906ea0db42c9957d107623345218f4298932ce42db85c316762ea457a49a79516312403591ed134e46a4354934708422834636887d21aa41dc5078c9f199e0fbc98787672459269e03591a9151601ac59183911092283c6718b43168e1f0467086450e56312435491ed134e2cec96f86e320b21e649b589af286f1c2c2cd52df83e6085c1b0936b1d49269e0358b4315162d1c3e08b23072221245068c6d179606645a592d9142a39b45078c9f19c22b145468c490b92269c3b392cb1b6a26f24d3ca8b072221245078ce30e561aa403591ed1f9a4b7c37181f3041a09d41b08df9134e033457a8107025931260358a8b23da3122a06c4a918e931262e48c49268e4e662188d7d9afa28329a3c849206a16f42db8dfb0b261864966c391165540d61c88b249bf70e445934c4988622a345628b4b16722d1c5a28b230ed60e44424913d19c231242ac85510852109c4de4a8b9bf61e3c354871d00d647b454586e303e6086c109933d09c613ac0399035163e2d6c5a489ff0692052407380cb01f62e5c19d8231020e2c1c025839319b140d68f68a8b1bf61e3c35486e3043601ac109871d20694b0e19d951ea06b4cf42718073257e40d48a7cb110b6e2c3a81ac395267a138c03984eb03e640d4210914ea57f03cca1b5237829217c28a7d33d09c601cc275914f146621f443f87bb0c8a1d7cadc953d0be140d659c8b43161a269c81a83490292039c11888490196285465b810704b6012c57a4a8b80d637ec3c7871d15162e9459a8b49066a0fbc3548421245a2c7c1c6914ea45b252c51983c510fa0a1c9164a8b80d637ec3c7871d23da2a2a896c3ef066a0f127b2c39b073e2bca5fcc5c315e92a2e4f48a0d18da2a2c5fc8b4295171aa45458bc297f346a47e489e9141e338cadd8a0d179628545ff86a9151a2b145868b23046244b41c2842717f22a2e3dd8a8b0ebd2fe667086ed228a1bc4577869d113e02b45fc83609bf701ac38e94df1bf601ac38e87f30d763d92913c70b0be1488e27a8072a09f25ec89c4f65abda3d944248fb9072a2c3c7db85b7162218649575035872a2c327b2c351141e28545068ccf193e25245ff8c6d17964a7c827922315ba2a945aa8b9306760e54210819917860e0489d91fb045224041038f6517ae21827b2cb93141a31b45e18aa515ba0cec8278395179606648fd89250fa2283c4a48c9f084244ec5348a15196e0fcc18b8f65117e3ecc81a8613160217e49578b64a4473ab4ac251ed8daa021a827cb192ac22c6a7b2cadd154a29a45c987770676)) (q (ReplayFast.packedGroup 6 0x1b48c4808724c2291c6fe91190ece008c5f88a2710be17e4a27952ca3134d1c7bad4ab29e1165675d8645141e337464f8dfd1eea1d9c42f85f90b2a1edc28885ec8b2b283c64f876710c2337436281f3231226c42ca8b3107de2d128c4c071141e4d84a9080f11362433a7baca0f19ba37f48c48a0f1362283c64f8b4512da3dd29b0c2b3141e26c47baca0d18da28545ff8a0f193e2b845548a6d17262d148f98de129563dd4324864b220e2f7a8c4ca0d18da28545ff8a0f193e19144d88ae1155229b45c991f31bc246249b589af0bda052c039850b286e2cc44ea93610c8a5262a1bc59b01e2433a8c4ca0f13620ca48c485949363327c66e857b0c8a1dc462492670f961f3c56e8aa513622d522cac2b3141a31b450a8bff141e327c5708aa914da2e4c59891f31bc216549b0cf750c92192cab44595865201b4322861917e60ffc44b95eb01ea16528c4c071141e278464f8645080a0854a9082df01e20a1c86787711d1e553c3a450cfa3122d5a6d6c0431dca1914ac28dad102a206440b88cd0d0a546416e95f7119936b6021810b0c8a561401c8dad08a311444664f7596fe2e045308ad5219d36b67ba93a3119a3aec2e48663286e4d1c5078a1526c2337464f8bff2bf61b14933930f10c20d5c5a28b3b151a2b146d68b42a86f0ca40388999112e4e84af54f759eea4e8c1598ebb0b9257b49a38a0f19ba327ca1b93612bf6218436292670d8605c41a985051326160c5669116abf71dc48c55361941a31b45978b3115824d8491955ed80da19141a28405042a57b450794370bf22fcca2055ed80e221241c59296a86f327c747918a8217042c5dd8795102e20543228043286e4dac4d785ed02ea579e88c859aa86f1914466880baa321a12085c10b00721914405936b135e17b42719436abaf275445f4c738d6e53d4639801aa79b008c35a93cc9017042c46680390c8a51dca8c8073246e1914a8c92c7007251dc03995d70377202c35b94f52b0606ec9c64c738fba560a537c8971431042e63986450086042c5a994e116a605545374cb18746225c50c95eb06ea57b407b410b98e61914021810b02aa32c4aa653758d6a13ac23f8dd71f4532c608580390b26010c3228c730216055415985f919624b345078a15141a327c5ff8c6d10c6217c3c294950c92192c9ba8ddf07e62cbc5608a4d151257f29baca5126e9525659f8ddf16554dd65918a8d158a579c5a152cd9092471e81a90938b7a4b32658c043190b055401c94f082ab01c430c8c85258e32c4a43925e8217042c466414f842a376410491c68217042c639806d0c8a05542f885ed2b8a43740a7949514864dd414d875f107216ba0aac645258e01b444b81550d6e424ca7a880d0fba1a2c0e0801a82ab02340aa85f0aa8b2c94a26c5b7164d0826104829f05bd202e405880d0d09276610a832900da01c41d1889727425514af595d906ea276407b410b807256142fc810b274651342fc832910c6225c1f495f7abd62662af6c1c10d024dd4a4655eb875e072422f410b98e61914ac282150216287c636922d13322f0c3dd90932a72552635a84eb145d54e692a926f1c8f038c723410bab0a4e8c10a832900da19146ec810b05be1ad4275829b29ea3cb42fb8fa3003a20340ce868c8217085419486451bb20b7c14f829b238e54e42fb84e91486006408585a6aa8b225c0e08a18aa730d24aa451c78062011c1d1827a98e7191463987952a8931ce0219585238e54e43229573054201c463982091d4131ce32295730542576c63983ff0c79579e7b895fcaa731914aed8619190a2fcc9cd814b0c3256ec19482a1007251dc44b83ff1d4209cc22f81c901ea497a8e3d1c711994c261a6953926120062aedc6b509d653d400b8120ab3b052c2fb5327868a4c9c0395319a12656743dd9318a38f00e43229585238e5732aebc9c70b6e281a8e3d47705420ca45ea9389238e231aa26d44d1449471e16f863d0412471aa3bc56728ed56ee20283292b755736a8c939aab770a84adcc21505bd56d60c6867298970d142038c4aab532e5c5ce87cb15d229d480d887b1bde444a9f2cfbd13fe1ad49f2559f82a60d34a9c8cb307ce197c15380189f7b1adc1a58fbcab370d34a9c558d885610b487d558580861ca2ab9d36b273552c614f94b0aae34afc03955699ee22f7aa8ec345080e5472888c0192221149629286eaaacb460c43a55619a123fbc43f555993121572aa4c0c106e535a630a8d68aa872b342d98ad4a56b1f74192842b256a116aa8ec3e107be052ca52550f9faa21f417382f104ad53de3c9803928ed28ee35a8a3aa96f08bc3ea92f6a967142436154a5854201caa3bc79309c64e6630d851ea3e7327c66e878523e6429a9b3c041007e1bba9b0c693141a31b450a8bff1bc221e40cd92f70dd600fc29889bca5c30fdc97052bd8c1e4af26fec4811bfa021a8c9c2cd23254cc625280fb0b4d4c2e24687850d854bd629691e2a03721ec51889e1193e28cc49f927725823e446d58c1b0a0a0b0c0b8852b2036478a867ca0f142a283466e8c9f17fe31b49608f911d1e36ac63a8de124660b0c28281711d253c4666e8c9f25e93b3e298846d09553ae620188769b5b31d42988d991092283c5068cdd19c631b43f48dad2466066c1788e931772036c92390c31bff0ccc4c94d9785d6) (q (ReplayFast.packedGroup 6 0x2e5c5c78693146637b449f8dfd1eea3e9c4ff815319665632625c5f926d6218c3ca832907d232c2043c155026a042c021887b10fe1eec20f859502a60d348b080868b2b3ef49f289ff0f2a2eec275936b22f5135e0aa810b172e010c5c78693026a312c5a49155146624fc26b4155826a010c0aa8b531bb253820aac1350b2a05546398a33146224fc64f85bd1f322e1c5bf86931bfa26c486294949f33010c6ec4c7398e605540858f892ae931ce0aa810b0b2a04d430c8c729bb31864a859119295531ce2e1865328ea3e620aac595189605546ec8a33199e424c424480392ca200c0a88c729f4f1adc1548c2506963e943af84e900da1d9cab98c330cbe07cc05294a29eeb13ac9ba814b0c4a17d26eccc4b0b2a04d4085887b10fe1eec20f8fbd0b7a567c50086b509d61d9451782a728ba55ca0aac13502aa5612043d36b010d312e09a80430c32021e2c98087223245ec5dd4595826a042c2ca8c4b1bb23ec45198ccf259937665aa86930c323ec4519893f1bfa164a625cb3916aa1a4c4d88a33229926c649f8dfd1ee91656ac28b5d16aa04d40858155164a26c45a88c85141e283464f91f318da27547b88a55159222fc5488d0910f621fc3ea859493632d5434990351092283c66e84d79bfa52aa0aad18926d605543c984738072164a0aad36b2a3a4c9c03983db257e312c04341358e5e042c02195850b9204d453a8ab115d22e5c5c78b5b174a2dac34988af02aa2cd42398a3110f621fc3dd8fa716d62d6ca888b6b16b6107c2dc8b072b3e194c9f28817263911ce245869319ba327c61a930b13aa4b840fc88bf118625e482a84d713260ce445184a708e505565d2869316d605545a48b5b0b7216c45838b851f120cec5188993193e15f46ec81c914dd05568c48b5b0b622e1432995cc826b042c0219585026a34bc0aa8ee51a5e4e8c349872f136222bc2db8a95159a296459d8b27209e37ec424504f866a0fbc5078a0d193e338c4a491f318da377c4b6887f22723fbc48d816f02ce0d8c6d6c1f92b7926c652a8a9115922ce45a68b251362321681a88489363283c5068c9f23e631b44b692e12ac1055677293a3119a05542519347141e28545068bff18da3784684887f136230662db88c693632d345928ac91522295464f91f313aa4b8445f85958852232a09ac0431dca34bc09a88cc88a325b495841358216010cac2815509461144349813488a3194c228455f865a0e8c44b93a108ad05562b394f6826b0ca43ca806d026a28cc6f6899926ea194c10a9539081e082209ac32910fe107c1d1840f112e115a085c0432b0a17240858ab115d22e5c5c78b5b174a1a4c09a8b9d0ee21f2c0aa8b6b0abe2cd42ca8b4924524c3c2448483144a289c50f8ded13ca31b4889874310fa14c482784d28b2b2e744db8b970f961a4c5ad8ae9156229d41dc89b113ae28c48898d9910fa14c4178819b010a232c4908594936f1fa45da89d48b2b1dc41758c190e8a0fdc4f188bf127e36e22afcb970f962e94322855f1692312497e455f972e1f2c5d28645136228c443e841f2b3606ec9b589af2a6a58b42f6859b02a227fc5d4870b00a6136cb0041bb868a01c410a95e482ab2e5c5ce87cb171e2e943b88ae91562122c6c792a128ca3e44298819b139226f461c82f11b3104d60858ba50c8a561409a81bb166a16545a4833502aa4dac4d792c70bda04cc27184e900e605140a490fb13fe1f7419182a52c6631cc20f876727dd05565a48b3500862e3c5cb869316b62ba45588a750c8a0acc3ca8155170a192432589b7144a24fc6dc8c850c22157a642ca1f128e28944998b850c961924159872f172e2ba45588a750abe0cd41f784211afe3bac89687d502c602141b18921150d2e9e07293f0936f192459a8b49066a2ba45588a750c8a555c2fc860f0be24ac46d68133291e28c22cac6452ae61e5419495db246d06ee09a8645008606ec9b592c70bda54cc27195708377561432281350376010c3ca8c848abf22fc7f788cb0faa2e9a0ddd1892ae504d60858ba500862e3c5cb86932b0a2d6c12687f316d6122c9b081bb166a04d44ea87872ab504d653a8ab115d216c45a4833507de122c39786930b9216545128a1f127e25d44c28c6d128e36e461a85730ae207e444f88a7114622ec4c589b71242230c2af95bd026a16e4328804d095213122cacb49066a0fbc245869310c617e430985950d8e27244e9895f190616141b1459595d24b8453a88bf12320cd41f7872f0d262ac432281f920aa26144a590b32b7906ee0858b6b16b619142d88b85286e042c5ad8b6b26c216c45c286450b2a4f3401c9519037516560859361174a1914036859521da17c42f690dd13b3290c2d34595807256140218b8f16d62e5c34986450b2a289450f8ded18da08540368b4916b62e5c2dc8b0726ea54e4a8d8bc28b2b0854194806d0b2a27629b0c10b16d62d6c32285b1170a4d84a1bc815102e1e544055361ab9a576cac28329246f0ffc65851898f2a56ea6d6c6490c96441c95888bf298621f2658c2a10c7a08244ff41bba8ee01cc0dd923713fd16562fc8dd91961042e32280431b5a042c5a985bd0b862df42ca8afe821736b4322810b16ba16f42e18b871612165630c9474821736b408580432b0a16548c4936b0b26021c28d87b6a313010c75d864500e2) (ReplayFast.packedGroup 6 0x1ef45b353a58042008c1a7539f93ca248a3bfc77f040230ca79fc02d1e7d23063e888c0877f1dac1df528fa2de4a3a0adc01f02b50b2644382c8a6fb0d349e0486b90d6359a9a5c41126954b261d493fea11f15bc9d24d75a50a4e7a445c88b211e3b7c9644a0b911e282c6ba8c7c9e4320f47904fa1a4ce3e822a9d1910aa54c260a993089ddb499c776415ba6fa056aa36c6bb28d9321644b8c84a1674a1485954cd813e53329e0c83d2c3148061a292009e570d2c79551ad803a46b29d6c183278121ae43593aca6bf01c49af535584624d529a5c06d269544ae1a2912a83bb0d440ee42338d3e08ca8d5c01d23554dee215937a9d4301c475055b78b2256daa51c34b2945500e0119402a82b1a6ca0a5313912e4c4a55fc335157d135e19384d6a8931ea4a245589866a5622a2dc34728b54e7e16e939e9e8b20e47a2535b8a3a4d6a8eac44323a93e9635b8fa49893223462454f78d5a53da97ac4f925e94ee61a393b8a667025c99951e389f2478a94ec591253939563538e54806b223c01a43d387a6572aaf1c19d2bc5497623b925ca50b0b7494256478f2e4302119c7c504661bb2b22c7c317711f363e6823728f9590e05795bcac832e245b2963f96fe2e545c9963916a958f675d8992ac7714443d955a9ab522e52b1cc7692571585eb0b8b7ea1a343444175637a52a0864b1ac28505020c84125529584264a5287bc6a90f1e1b7436f950521ed58ce1da8858ac631d9c3fb562f8d521e3c36e86df2a0a086c109933cac5b084c613562baa0a589ead689970ec558862458dc4ac3b2254803561b905e20b43ca87f0a88b51145c34fa79f4e2d8a07bc0c102ea03dab0bcb7d16c22cac58a8ddd17015846b0796110c85583e28e960eac2306140bf845eac1f1454417560980122d0a9cac3ab2c12222465f906b272a34da69ad6091ab622241d390af082632fc9ca8be71a6a581616d934d2c0a0db2ad4c4312b515826442908f17ce4b22b02c0c301ed46e606a91b8ac03122c5ac4d8f9b1e50ac6a88463288555fe42190f5aafe17b26c7d4a11aa2217c6c78a27171a2d4c5be90f5171557fe182824aabf71f045d155f78f822e32accc0952b3157b652180a6abcb14743dc4f2f8d5a3cbaaddc5b9161156a65cd8b1d293a3302ac6c5392b0b142c2b54069868e01a29d1c6a90dc63f3410d8213267a13a49d18e6f011d4e8e3f793a2aae356c453d4d8f88c63e9c5ac8d8f17054d1e00c9346aa97552c5a355698086492e421924b0b5155860048ec6a247327c891555b8b622e1aaa7c9d71d5954ee010810caa73108459d524b8b4a290c92555338f962d5aa96c7cb16cd54ae16982d908b554761c68b34a49717b492585f6aa37085c16f4bd181b62f42a7bc7ad04221b8aa7ac21b0dc553c62a284eea9d705dc03954b38a0a52caa72cb2d0d262cbaa70c5490a8a11fc04854c38d3a12424d3c4eb258e269c9e65499842e4162a4ac4c71f29523e41e86cf06d94e8e35493a30ebd43961d190e49f2b1a6c7ca547789d228baa32c1a1035604ba8d5c019003646ac4d654378746082c1ba540f874654ea9f8c40f2b253a465ca8b8928e23a429f7c32708a94f9628785f6a67744041f7933aa747265c3715375977653d29b0c39b15054d1e00d801d13594c9e2f394e4a63350bc5cf530b838e1a2a974c3af08b94b3641d836ea57f20ec07694d0a5630ea4098827506e948de083804497a303545e85229aafa166a90ccbe510e145568a49410a29b17042dd8b60a2270a8431e50b397ce219c1938456a1270bfc0f3824aa0073f64801508d978e21d2835c3a30826188c5f38629042a54aa5d3c153069a2e9a79fcc9f10c20d4c79f505da69a4daa827c5f9146a1a1c736901b8a9e1fda7d8c23b27cd36861c88da080d70aa40f8404380d6010c3914fa796d2118c5b64f99816603727c9c88d10ee117c0e18cfa868741541a1889a9eeb0d2cb0e4eb386960f9270cc1af21193776199869303fe0e34756880313ad376618083e099630cd44af4c8587fe4e24a8c8c3098e70b3c41c8be09897188c6c092e910da33ec7598177281d31263d4841510ed27fe00e906a93634e24215845a90073374671905d1325165600f80f689af0e8c10a827a82ab3774a19414f92320baa09ac5b7159901ae6b0806a82172cfc19a8b2a810f1b1c283878a80d7010c2e4810b00d6021c5c795a91749021e035810b0086021c6ec94e300863764a7580431bb2553475d85c9026a28cc49f8ded199e26c467f8c85287a16f43e58c7515aa406a09ac87b0f9650f2043cee5274634bc7c98a31119a462c32987cb189101ae0aa80871692135c5c2958516b6042c5d28b9700862e3c34988af15d22ac453a81350af61cbc2e4814f22aa28cc518893f1bda327c4a485951bfa36e44b691071ed622a44908803166a166c03580f32afa4dd42718073177627fc14f86b7068e4c62401c8ef066a51fc8968985017605042bc807f001e0a4a2caccdd193e36e4228414f969217e49b586210c4a1e54194803922aa28cc5188ded193e4dd4aab82151c32053a043c13502aa2e5c0218b8f0d26021c5198ded127e37f47ba8c4b2b3e27fc401859498975614021813502aa2e940438a31193e2e5c5c78693146637b449f8dfd1eea312c63987db0fba43ec0d7921898e7010c09a8155010e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c847ef81552496191496294452b1e40ac3068d411d22377caa550a39a82217a7c6cf0d107e12d435b96849e4305544218f211dfa58bc38d90f69e43210c354883f02aa492c32f865d2d3a37ac1d38f5706923c848f693a3233a1b5c2088375030655f4275808f23593c860aa88432d3a37ac75fc3a710ad35066a08a1e99a713acaae964d05561d5e037806d0f711c9618387648d73585442f453397322c84118945283df11246ec41ebaa5a2d920aad0b30eae07bc3228d491126210c7908155068a0ff41d3937b107e3c1435c4155a166334c3ab81ef0c8a352444990690cbe210c7908155021a19741dc853303d6091c392945d08560c947c6830b21463a744d8851d1d7d428e42190a307ba17d452185aaa147210c0aa87e7107d3e3621587bb06063e341f4933907c507ae1a5801b107e10ac19282a303d60c2c1ef87bb07d23e36b48887a9e4342cc3ab81ef0c8a3524725c8931c7f210c38d88509a9351845198ded2a024aec7c744f79c9631d223eca6d15522b845ef43d394ca2a8456c8bde83df38fc4498cd32afe43b43ab90b3108641a46a4815507a60d2c41f81e503de34e423e841f085a04342d784a52cf2585c8519617295e59d223ec3b90a660f7c1f49397094a11f45b28b672a5a50ec5b187711e4111f623e8b89172658845aa447d9d765a045128ded0dde31d41188b1a87a7224c8348843137611f441f83d3085a10ac27b43d3908626ec449966d1d3a0434af685af0bee12b41e98f8c9a93224c834957f10861c6c4299697087210b4215960f2a1a190c6a4959c9c7f334cabf90ed0eae42cc4218d8f2d1e38a471f86ab1376054cacd85f70856143c15693890c7938fe421968f107e0d1410e86df23da2fa2714c51d0f6926ee02480450b5d1d5e6698757112638a49038e3f1086457483489ba9c7f197c32e959f085600624ddc9bb140d38a6421969b22ba44443c993972bb601223abccd30eae210cac78e3f0c8a197432f915d1c5138fe3ab8cd310864574b4c475799a6210c68d968f0eae57d41a691110cba197c71f842b235938fe66988432d1e1d5cafa8d1b069a444432f865d271246b4153808f07c613ac2f38e3ea35b00747cd5111ad2a55fa669c88920d242cc435842d108655447ef8155021a10ac69a8cd3094a16bc32e945d00364ffc88893472202098c6ee89f099a742cc435841f1fbe59e46b090b310d6107c6ad87672aa23f7c2188cd32c824a84a578b56a167210c859947107fa342ca2d8efd1b1e46b4b4c5471a1660ec442196111dfa46b47bf8d8e9bf30e3c6fc51ad90863bf432f865d0c8a42cc463915d2d3a38a277ec3b111263bf2714d445235a10ac153959f2aee1ad42758bd50eca1d9c3dd8e29173251c47184e299c522e445d18b5d0d264ae2b1ac3b11efd58461d890b32afe58d4b4e8d8f11260cb43909610ad3b0ec47a7569790865a3c876959b2cda0434af685af0bee01240a5847d08ea190c28e86dcacdb02540498151011a0484156850f140958d685983b12afe43b4421915d2cda5a5c02996990e4258d2b4cd097108655fcb2696992aee5a6eacf8153085a10ac659950cad3311f47e65697908645748598ca91a36224c1a6957f2bea5a56321814b0bee57b42758044acdb210c8ae90b307625a4c7bf85a9212e041c022957f08fa59347e650b3876222246ad8403011641a45f390b3064e59b2435c88910d6022ab49c721260d5a466919680ad1f1ab40334dd99bb20f92903c6b509d651743ee920688fb11f49cb568ba8aa2dfab44d68b2d115a36aaa8b7ead1755542dc8afcad1355545a85687910a271493e862919f526ee4dd85b514015a167cd81070b5514ce5b68b9116ba122c29956838ee22cc2b40c86310c24c643b89442ace70c8c141515d86964572b1ac2232c695556aaa8b4d0b6a2bdaaaac5b12aa9594e2d285a9148659ca3abc8430d52594c3c79505002e1d5c2fb85f528ba3132b3fc7b10db959f61d68f0eacf716041af4e919d222e62b3bcb7d17062d446758b80ac7f16c45ac54efacee2d9a95dd4ef1d8946962fb91a50be1363eac78ebb2576363c218963e8d73517435c56419d7659022a6c5ed0a9a189c2b6567996ca2d9ca57d4af18e959de5c096758b622d5a669cb891716334c63a54ef8b6253bc5aa5673916e17dab38c2d90449303e16e8c0eacdf146c251566790863e6a71fc6a91c7e599c2fa5657acae54fab36c45f085a3a7285dd0bb10c54eae9d5886aacd713a42fa5669a04a20bab33c14b23394aee95d8b8caccb0cfc45152bb97122df45c88b5325762e2ab31d193043e0b6431e566187562152607c7b92bca303aaaec4eb1c7e3f34ad6955d212d597e037806d0f695976036821b185157d6354879909c656b4a738e3f2aba13642fb81532be9596e1a28407252e0dbc10d80ed00e5596637180390dbd595e2f483e2acab458415648b9917222fc02781fb04bd594e38d8f76938b21b44e2886ea58b2cbc59692c5166d59462758120ac9f13ac3b2564da1da5792b25c87f10f6107c3dd8fbca72b1c7c8944fd386763f4a7bbc6a91eed34d6aa88fdf272a34d2b24c9d71b6158be38d962eac67225c192878f0fba209a92cc7212c6532ae4168cab104d384e2fa8e1324b158666918f88a7ff006400e93feab97006400e801b138d4ffe00d8a06a783) (ReplayFast.packedGroup 6 0x4c2400d40a9a8e2019c26f8fdf0ca63a443888c0f1082444c4ff80a927fe3fdc00e80192b961eec30691ab004a156473b51139fbe1c4460787191082425e121961e9d23210492591ad2ab9137e03394711082137caa889ad0856179ca839425212e151c8fe924a89bf51c474094712aee3a4438887af0072528438c80670c8a21044058d5109be4df4b0681530cba541c6ec83e92d02287c1358c6d29de17ae43d8dd3213a58044e344df80422efc00e93e30856444c23f85eb09be2812748d4711d0251c44208067249655fca8380a719963a42925c5470a961c0a220c51b088146b6258956c981f49143f282a70eca17ac2758c0f2745444e17f830321b13a469f1955c938b59541f3480b8ca6019a1edc2fd05f21c12053c2ff06061c12033d47100ce1abc42080a707b65382053ca0128e1019e0339471014e271438a88910fbe1594416882505ae202a4e2d3e513892a4e58285b916b128062599396938b51c40538067140227144208a930e221ebc01c8bbf26fa20fa575c1ff161d2a4ea3880a7108254cc2fb81532a69280627487e328ee54642f640a7a8e221040538715187e019a4ddc2a10f2a1d7a053d3e500ce2714053947113761c443d78719108255dc1ed82212c1a46b437b83ff2a0e054442083db2c1a1c643889577044227143d785f70be211eca8c8a01053251441f149bb814e51c442093df07b64f8a31ecb590f7e2d5a21bd109161d029ea388e8128e2029c3888067138a21049cd95cd2aee15ac0368437137603e431e87e527aa3a4492549bb97e6444c00c9285248918f654984eb151d10de4e28d4126f602340d0834d29821a32053c067138a51c4420939b2b9a029cabf959b15d658443cd84eb003a1f9454740a7a8e221046a094330119019ea38884100ce5a1c05386b30d5e53840a98bf307b617dc876809709b618f21edc15313762fca053d47100ce1c546a38067014e51c4420871507b5019ea388067012e10dc35886b30d5e02440a98bf30bee143ca2c90ed0c7b190c15681850c795166033843728e21acc358809102a617dc5f9850f0d5e025c9c2863d1d16359a984c4e9261110de21b93e586965164a3853098fc6309284bc34b0c4e2f9c9c28dc7853a0f9221bc0a700ce51c44209433107e10dc0484067a8e2019c357959d212e054c4ddd3e51b8d019e0538067085a52d21edc42d2afd019e0539471108210b4215957f2a0e51c43888067014e2104984815307b626ec963964d17a94c26a38871100ce029c42085f70be2143c275964d0c86525c0c19309137555feaae80a5145a1c12655cdd92611019ea3880670d4e55fa033c0a728e221040338caa8fdb0c243f64f018f7e1da434a8e4f8e863c0443e4cab908250cc655883f07b217dc7ef960d08f62804184830521b132ae4209611107e57d41ec86290bee393c23d93de814f51c442080a70e2a5a1cacd94e11a8e3a0444996872b3651c438a88412bb65844afa90ed2cda007419287e11955584602380490e1157d62f685f102a2557423d8048abb7566c57587d917762a4c0a58c86ab3f12cca254bbf895e2efaaced4710d971a9c3655577868a3072aa8c86b28bf22247895097a8e21a9cabb4d4995762bf24d6c8890115029ea3888412aa25674053959b2c9a425ca7089ad1ea63522740c34b28b126b6a388841014e566ca709551212e5674b2689ad1a9335241a58c1c9a9343b4b0693e308fe143c321926506360ab24d6d59b1a9249142a6c01d003626ea053d4712b3a55444208627270a26b425980a71d0253842a649ad8c4e21044d686af1b8e53824d6c627135a371ca2f559d97e62104a2f94e18d621acc4dd545f908220fc1a595348a9b51c4ace8097012a210431384a3107e0d2c1a6937d29c212bca2f854cab3b3d4c4d6964cab2f0ccc5964aebab363524922801d0036012457553df8e121c0c18387ec95d74f7c575557f8d5e55dc3138dc70d9555dea388bf30d9528063f691fc938f2da43df8b66935b189c9c28be70c522f1c15096568d971acc35886910d9600945008a07135a271c3df96389c9f2f1c727555d8e123efc3815551a8e22104353968f107e0d34a9ad3e3272d54ce2a285410e0554b638285490e115436a998b54a4b3224492c539b80e2186c9cd547182aa210c329889520d2594aa2dcdc91611514e34d8744a76708c46d453a39bb218f41a5808ea6f7195c6a44ccb869a332a9a3c2310f8236a299ccf4b0f614aee0e3868e9e473c8c43f4ef1907620e41538ef0a51b2db4add8b5ca49730dcae585b927fd481e16d8222a35b5464a9a5111a51a17c287bcb4116862d1c2318b4aa1671dacb1150af82f6117a815c6a9054246743b14faf8e4e21427c6c05305093c866c786dd0a2201ca748c3b32765384e3c085551ced2aee1998aba9b932c04582846315fd13de27b8e529b1f1b8416d86dc9a9335040a8959b12ca02326a0c093012a594269ac3b51efd2716443861d1b9227149c285170d09334e553959682ab05544218d4119a60554925865f108635246c788891ab634d485790691f5e384c5f3928505ae117c1d895552c2d384e43884152c76384a6a4c15519a6492c32288432c6a3522669c1551086334c6a0c8931dfa41a475894bc99a73f7c79094452aaa35047908fdf02aa492c32e88431f1a20f4669926e9a83)) (q (ReplayFast.packedGroup 6 0x1e6c99257518b26179423f574fa7aa593aba6cff10b315d2e2a39652ae93166428c85969fbb2c2461f8fdd170d5d1e0c28640ae8b144c28c868aa9c333ec0799176808b04240838c0f00894fde422870327ee5382ba1c8450b4206b4aae5741a49655740d69430ae7f0fa490a573d908634dab7fc34718424f8cb7f573b91125c9a7fdc8410d4e3fec9a2d3450e115ce641d883907464d5a93cc83b01e649e28fbc4130f4247da18fd285030a1ad418f5737a50a061435a86e3063f146423b831f00e55cd624b859b250a1b8ab99c5970b32126431f57319cde3cbc7028f9b092e5aec878572f9086164c2cb8ff12e0e339cb96c65f0b495cae2c9886d10e2146c63e5729a7ca52aab93c8432d8e39a45d492af2e4b146431f572390be2ed4840572198b658744208726a2f3440c8bc571f80da18fa627c7151082313ab8ec3e909bd5c6e3579576ae3316fc5a757178b7e2d5ab8ac64716f546fe3588475237d5c4eb8987152cfa5552b89c715242659f4b88d68916c15c3e5b88b7b0ee22dd2b86c6051a4d5c2e0798596ae1335c40394d6587b63592a98d5310b315c1e7f88c51012a339ab82d5fb10f55c0e11884a90f861bc27dac6531f695c0642f886309fa05949b956ff835a1692b7ec8430762215ab7ac8892de95bb62d585a5035a5bb2b7dc1ad19cd5bceb7980be9b8f0d2c6e356f996e6191c5bf56f3ade63fc2b7bd59300e53fc64218ff0adeb210c703885514c61c7c38c83ab017e5bcc7f8cff119ad5bceb7696f1812a06b4b77cc51272d5bb6673810d0b2e008431a849cadd7221470340bf908616649f580bf0042548e66b95230b55375e6eb9548a5df1df497756e990e21e7c76f537d869a4df2b73c4a709522ef2088c3331392274c5e58917190637a412d811106c13d6e7ad8b7b170e17ec5b6440b90de21b42058edeadcb1a8c4c956e390821c6442956e19c822f0ab6fd53309dd1c965658724adbb0d241b756db907a11fa00ac0e300295b6628e863a97b32e845cb8bd917395b5e1d780ed02365b4ab6ac4d700e55106105834708265102b69d3a127de01cab68c23f06420a0ab67c2610e115b369d093fd00e55b2e66e92c103f21fa464f86951d1e36aca59835307ee264c4618ad3222d2f4e0f996270d221b1a058c0b102da2f4ab64c3a71f755b1e07983ad26d204c2b34ceff2cd15b16209888910dd5b0e3189182ad83041c9df93e324a115362d481090a994a5e1a2836f252e03cc16d8072abdf57bc2c956bf83d220ec41e952d0e0a1f943a78e1d00355af65a48abf16695aee354919d0dc6086c109933d0a1e01cab5ccb3d0c8e2cfab5bc04327ca164ca3856b58d4e3d8a0c6d4110b25062e0c6818b070540061c89000ad672e0c2de8b58ad632e0c2d98b68ad5f28346368758ad5b16cc5b156abacc62daa557c795155e209ab54c2d705ba116ab53c21b0dbd5a960a095bcad471c4c89456a1850e514ab4fc92105215a6e3bb8779118527c600e8019003627c28f2c78123c95a662ad8315125a263aa04c6a728114ba60de92e8a3633f148d851a582a246929e6c7a5105145368a68af90b662bf2947d0ed2bca4f322a6c0190a992a2e8b78a8b251d59d63e29674ad2f079c121569584620972b48c39116655a1e0a083c894f71acc53d5685859a0ab2b3cc21907520db2b3bc14b195959d611b92f6acdb1acc11e952cacc72d6c2458b8e97832d845e08b7ca6531a9c99456579852595610b8072aca33004a35564d83ca088ab20c6af0e32332ab1cc45708ba4e249d082dd02fa1072b17cb8116fa2cac51e8b14879b0f345b45621acee2d82092c45b024a115aaedd5db0bed587e5608d1315794d76942935cac2f2e4467a8b98ac2b0e441cb8af28187030c9275601973e2e8c7ca8b98abeb085c13e55db8a8211ec8d2528784264a1aaeac2910e8d573637181f31343268442451e397462ccc1f78b4692c32b8c4b091e2ab3b301c5965591973e1a545c8505984364162aa8c835078d54d64818bb8aa0f0ca410a8284a9df014c13f54c18d5a084436f54b5995a01cc43a82d90dbd51660788374a8a31164aea845ca84b2e4459b8e8516414ffe353953312ce1b74b2f8f20a7cb1b5401c53a3ab222cfa9cdc48917bd2efe3588bbf00394df61a5924ea6f70ffc18e8454a6db1a9c24b968f107e0d34b084e8d837a3a32984cb9d171e1dc45d25275847e4fd28d5c5bd16ad45f61a29521080a0b341f251138f7a3bd282ec02100460d3c7864e9181ca1662734d2af01e20eb482e83ad175200e442b4e33a2321d84368d1190da21d926f1c6d10071354666e855922f9332e3f292749017221c42846cbaa6611ecaae4441a8e2110401c45eb908239a2135c7e50ec907be7e38b4681531a54b1c4067a8e2019c05486b10d661abc0f78151035e27120f7d4711cf2202ca3880a90d4e1abc359883d0d22019c32281ef0e32197436581530032598c2158dd91a7255441f494a11aa25a0450f826b18da21ec2f5830f213a271c5cd8de316ad07bea3880a90d5e1acc358883d00ce210432e8ccb00924f240a9885103de215a665cccb014a1fb43834ccb9c664db4383808f05fe332a719d4250606332c04740a9a8e239e405449c5812602341a689c4981f35dc00d44df9c6621ea054c0670cbe137c7ef806728e23a443888c0f0152) (q (ReplayFast.packedGroup 6 0x49c22a9379034e10bc0ae84eb04d5049e190827104de399c0d28126a08f117c22c832104e209bc8e08e669f27104c1d1832d111a33ec50c817f1f2535361d184130396411c9a68a4106de4b34a1b963b2cde0d246a693e32db5411e0e58c9901da32b4b3780e3288202341d180150826411c42293e308fe1444b6b85aaa0d708fc1348e8d0031411e07183a3208e345c1b6928b290a20ec9f192510e020292823c3671ec53e36039863b064e57aa00ac83d0d621acc00a8a3e9933072c64c899993322c1c8238b6a9d0f21141a393e30b55399e35780190d96468a6a6c83d068e0d24b064c9990821c644448c989477223c0e0931508b11bfe3df8ba08397072c13086d18a361bfa140c717065a09f2130c3a31f764e84b7b41cb874620f441d83470692072cb08828104c21b4424b851b230e5b3407883671a991b4613081cb05020e8c73387af065a1b4428e859b01e20d9c7c646d184c2072c1408e670f5e461c1d196cd00e603c4029950684c3072c140883b06920d1c41e96110746328c1308e671dd21bfc3d996cd05b603c436887b284c30e8c24b851b1dd21eccb6682db01e235320e5c83b07461c5c38981cb0a36291c51d82611dd25b3407896ec84c33a1c1304a3b8e26146c24e87170f5e49a455582610df603c402984d68397072c37fc51d0b25072e389871706920d141a383a3274228ec3d78ee90f66493cb66832701e2014c26b86ff2db6072c278906b0b25072e04a948508aa115c44781ca94774e841a4834710760e8c13080f301e22f1c0398053064e135c11f86ff008e28ecb6d84e70032164c31f81c108aa1c060d785a4850309841b38347107603cc5e380f101d61abc1d196111a9a0a0438051d58e9e1c0a6a6c51b0e0301cc368c0531a990a0641d86af199601c4288926b08fe1c04029828084c31abc8ea940f1076332c13093590da1503e1d1836f281e4a14bb246d187464d34aa0940f0f721f649354261a3aa0e8c9a686af0f2e2f1c032879d1dc228fc1ba92cd286e4a5c1a4924f132e166c23a86d10e121f8c1308fbf0372061c0d38454a3ab0e8c9a6976723aa5dac5e380650f3a3b841ba8187252e09c422a81a7085d5d9e389871707464d343f2823f2ed24d3435780650f3a3b84966870d148e166a8eac7170e265d9c1d180190fc65dac5e3806523aa28fc0b994371c7a0d2492784e71f3d5dae389871707464d34bb4d5e52eca1ee2bb3c3a3269a06e45e396cd2bca5d9628d859ca57f01bc8c192beaec71f64357879310525d86285875caebf05142fa575d8f26159c412575ba71210b422d575996d618145bc51858fc21f7c00c4da796163f241188da68fcf1ab48c287e6a6eb223c63e8458996732cc274865d0bda05e43f186af1ea628bc9ba8bc72bc9405e3579016aeaf1abc7d1575589be2e92ba9c2cb065d11e623c802300e2146c99e4c8d98da2f2c6468f889f970cf419f88a309a23f2a646cc8d1d355ba62b7919eaccf2ea428c8c2ea48f3ab46008a069fcb07e4005924706ba05b47f25229a6d648a2b0dc03d007e37a2ae5c62d10e10bd643d82f510fd4f0638a8719004d330e1d78cc2a717246c44f813d2b794d7e2ac85ff1ced10362058cad0c661034438533b8d521e5c997c86d0dba146469e525790e218cc4ed525596762bd42dc8b38a3d74f045b451e9874e31ea8d8c49d0b3144ce2458af6811f22240474e8781e62f1a048c5930b2e146c385408f881221c4048808f0c46019a048c40910de21c428e9079068a007c04889db00e644ac060935e812301b40c19256811f102443788710a3a41e41a28e8705a23b8403991b10306078492b408d8122023c0468018a2030d14204938b254543ee636895d23d541e61a2840910de21c46298cad0f5a05e47e2821324013fde36b92de9f6b1dec7924f31883221ba69dcb530ed22d5a640cf3116c531063bb885e986f0d841ae816d058e47a2503c395046240524ffc23113e334243e985310de126a641a88311bee21e4a8f42638f2e1aa48994025804a102a0e2c5e109fa217a051c7bb0ec101261e58eeb05720a4a012cbe52dd100763908c80803707fc8bc4019803a006400d9667004900c607781c50251009687d80310036006400e80a3004a012483c925528621914997826280630e2c00d801d003200c483c839513520e5c1c88c37220204b469d80f11199028e87d801b003a00640518a070b6e572a051c01b003a006402490792862028c87d801d0036006402189f10cc249524f8c2630036007400c907913fe572c2e187e724aa30dc3228ba90b26166488093430c5a033419983911fee4434670933b0f761f2c4dd89f093ff27fc61b85c32b9527fe13189ff0036007400c8049006241e462085a693ff497495791010036007400c90790fce49543228597072203bc67087bb0f963e8c4f840a3a1f6006c00e8019009200c483c80a32b9616dc2de85c30fce4954ba98a0713fe30dc13185ab1076586cbaa84991882165c95780cd01de4404a5a80731f6a30a41c883331fee0b3416c910d07ca4cea620c6791881586e2c993e9268619d4195961aaeab007400d80192b9616f44ff92550ca616dc50385c3186e41e432287e724ba1274930862b255e44041c88ce10f761f2c3ae89f0aea71f9c4228708a69301b415093489f0f22347c353259072) (ReplayFast.packedGroup 6 0x3846b75872110a62214708532f9dde2d52824c63118f93bbe2dc8b009be716e45784c4ba95237cc2b78c4b194653ca6f9d6eb1896328c42997a50e4222146f988211c230e9c2098eef10dd37ce65196eb0e421c5462597a928762964bd388532f4a5e8c44290692f420e4c025825b122233747088df32d8a4cba708cc4b19462d7c54a8acd2dd61c84bd188532f4a07fc1cc87152f525e9c41a88310fe6216c66e8ce31c221b1c1ae8361091237cc16380d71ace2cec41a883120a6230c569822b20915ea65b9856f16c95e9e5a7856f16995e965b8856f16c55e8e589856f16215e8657c856f15f55bb62df8b00a4fb16942d596ed035a339c2cc4c4badd61c544428c4b28e13606442927d1b0153ce5a78afb0b722d7a997cb290ade2c9a365c6b10d95032e065808ca1af435c596520382f249941f081ed055934f621094f290a7221438d87a11a7a480c41c8853088a21ba901c7a10e3622149974d3d8f421c6c442882f1a7a1c6c44292029a7b35e469e579f860e0be4413579d868a102490b83e5018205d4880579b964a33ac59349818a5a0a444908981010a193c97a518da31a27ea975d34f00de05fc9754d31884234c2bccc1c9112e117a3dbc51d05b62eec3d887b6a3ef47dc9a58cfaaf2f2c6c3b88b16af2b125c37156118a3a4a14b0853179dbe105498b5793839222341d284131432117c9a5832b19f63b7cbc55133a2662be26d9c62d1b655e463df8e42a68b4d14381578f883601b43cb9143226e3f14b9bc3472e6d4b7e1d492deaef70f2cbbd85e0af1b0e4c9d9578b88265dfe4478876adb321c4b6c886ea18f5dfc86357899bde37da7fbcff723395e1e2589408ac5b008c356962ca15f1b7424a80729b9b1c7c6e64eef882633ec3d48819215e3bba72ec6a71cb95aee4378871195a1b5c7e2527baa7245d283cc6471ba5004e83c879724f6314c00981852d75039e073808caf0b39046e95783911232a27fdc4751ff55e064218e04ae6f0d141a4933d08ee0232806c6a90f1e403217dc45908be0bec19750c78d521e5c629886d030a01cc16c9737218d5dfe3ce886d18165df628c8262aef7261c4a657798d52457468d902f069a125c0465777a6da40babbac7db0fba0062bb9c88710d91f0e52f885e8a4b1f0c29287f6aee31a4c34c82389fd721047f54d2d871a34b2bb7c89f090a2f72696c3331c2234b45f7576d868a0f928b1c33b22c63f1abb5c75f0a8a1d8a508c7e314215da63af87650a2213b2bb3d15d1f355d2e42183451a720ff41d3919306de0f7c13383e5085600640608175116e055c2d58cb32e955d0e0d7801886d3101c1b49748ae0b14642cc554981de06142cb527da70a221431a927c82732aacaa48138ad8749ecb619256adff2d645ae8b5308c62d52b7bc3b513195b765b0864716bd18e603388c70c722224b6bd0692d114eae9c4888927555b3e3238e30ac331894a38561187c23494b06c17900e555e6074808caa6b100c1ef4df9866637e2a83d2c717e72fcc0465441ae0a2e62949c6a71ac61b7c28d92929c371c448308b7f1bda45141a886bb049a01546f8891315aa2a7411897031bee1bc441888331c360c44189944115fa012c1c9825b23de54d4103544190860e9c63d8ce51be22674b9d94711eb62d84a2080cd0972163aa20c84319ca0e9ca0c812d038606f422180fb020e055c97c8bc5167d386e5bf8ded04621bc42528df71066210c6f8891328820e4c57e8e1b03e612f412c4e1ba1622cfc70d92f8a88308c46f8891304ba2fbc12b804b084207cc57e90b1167d3ace1548eb2a81f1f54211887ca61717fc52f8f24a06f225c985430b8d3a40da120c01904824e3c3f2830aa43b196c90e53c58d6212c49bcd44b0cb24d625d8c49d176202329acd4312e86512a99bd34327894c5636f86dd04364afe24c8072a52303cc31785969d0f211435396b51cde3a1a945c7bf160549ae28b87b2a29b4534abc5097a12e0062928d3d50eba491426e8018a3ab152c33051a385b6087a835d24b2ab93a1eb7f8e86a08f4f8c259801907fa10b40a68e3c9f271abc288933523a939ae323961884df2104948426d8c8e2d42132cb7d0c8e2dc20aed26714c9011e1d1815d01c6011c04683472721011e258815d01c6072c00a8127233a59bc35783a304ca1f8c1378e670e1a08f402384e72db60db2132c15d01c6072c00a8127233a59bc35783a304ca09bc73387030e1a08fc136906b28ca0062733c83b06d909be16d820b0f720234288847e84cb057407181cb002a049c8ce966f0d5e0e8c3a787e50032099441d847f06da082c04642658d5e0e8c132836d2db639aa132c1bd0d5e0e8c13784551cce1c2413294649ccf09d4a32426f84e25b3a133c42d07bd057635783a306ea4b340ae81bd04de099c6a6c7e319331f9400c426f82ba06f40e483a3002a049cb668511269a12cca1b83a3259a006464c83212c82226422b415d8746005409396cd0a220dd48ce934d039659bc0ae826f026105761d196dd02b9099e38182670e1932663578c9904d600620aec3a308aa50dc0ae836e99334cdc1808a2d885a00620aec08d0d5e0d14b6d93370eca28b40d5812a824f01bc036841101da29043dc40158746104c64c80151f2635343ce8bc70f3e070c95f80ed274e0dd4a1b8345069202348238867030e)))) (q (q (ReplayFast.packedGroup 6 0x9e65c688f5076652a45d18f810e4e0aac03680ef0386165c09885f90c4a4d0c0c2827916ee2e0c22f8d070c8e212c20f887f1462327c7478b9b020e166455b8a7e9f030ecc7874dd7a232375a155c8f50e4e0ecc15580f12d9a5c1495742ab908623d462d8b831f020aac47a8107156e20fa083c1071fe23a427c0cba31ab652842188b771c2f17fcb6742ab91ea316c41e82ab069a164c53fd11914fe375e55592610eb929fe7c08fd6869b18fc287851d0eba385c77d42ab91ea2e8c5ca8b8d0d260d345a391e3055657bc21087bb0bf24bea1a6c83d076645741a68f9b09d629fc87a85970b2617d4a2e8ff109261c2c1ec811b26f529fe09c87bb09d617e49b5953f0ece38c442f8645144a4e5c6f68dd6855720f4ab48a5314fe0aaa76ac3330d260e3476a50ab8462244449e89d71462095c0cc94b713e2533280cc231071a465a5efc13b17bd020603f80810fad369619981ff215534de42092da974f041c9df48f5908223d469b826f00aa2e9c694c3ad255e5cec3418e34974f2d645b488f524e64eba47acb332dee2c741c683b3213e01544208c7b1746571c47a841f1a525c845c185eb16ee17fc6d245eb8766210442b86b9213e31ec74e8ba71d0255b49f185eb2862168cba8831b00725d3c3d74da59082215c35c909f171a07fc1c68ba3066636941b080cd0b2e1664098851902fe18fa6d2c93512662fc45128d0110be2e6c3b3956d09623bea681cd0306b934a65d18b1d071a01541d9833316b22da40338b770c0a16c45c18895039241c422c80cd07d242ea47ac3b3213e2e344208c7b17462ccc1998b59216a337467188f507ee478c69496f710ae2c7402a86b903fe34041b08b9b019a55b42cc8131025a2aac0cf93d49a53327c4ea899b15ca2ab45388b6900ce122c5bb86050ade38042c789930f0a46e247acc9f13aa338c5728aad14e20d74430886306be07e42848da50bf205bc06688bf1326165c82a8b688d735ecc37a8107286112864218d3528e23a742928cb32c82006207ad47110ae5ca47bf84a128e24f942c985f90e361dbc07a8b8316fe2e1c5c095f128a903d638d843128e24f942c9936b0566166406685f91ae21dbc07a8b9b15c229b45cf8b9316364074598838d04620ccc85d8da91cee02fc1fb8429084e1e04087847d1152192447a81b719d903d638d843128e24dac2fc876f20321ae48aa8bff05b20b4c51a946110fa191420f95692b36341c69480f4a0331c6c5cc8b9520321dac73b51558e3610c49f2876f0d722ffc51a946110fa191420f95692b360ffcb4780f5011a1aac37182d71a0e34a608d8cd68d731dbca8a8c75094a34a4762876b0d7134a63229396894351c442b93e50b264dac2cc88551a521c6c7bf80eb081e086c218948f06da345c37183472ad256a43b3808d0c8a5d443ac84a5146628d46f68e6d2a021fdc2508c752031356e29287269a5351c4b948d2911221c9a694c5250e42224442c8d5b076a0eac45094ab0c32455267bc3ab1cd203c4957883b29a253141b84525af5a356c3b787af2dfa00e43b794ab288a528429285930bf2217c5128a27143e37b47368c6d294210c4b7f84a11b822e542d6cf15248231d2292c76f288a528475d8b910ede15ec2e48cf717462e64a6a8b9f14ee16b45198a31146a37b44f08e6d0a4a52f267bc76f17462e64a6a8b9f0af617243229227272e129467b8d2913ae37b44f089fb297b58043fb855912c1490632284a5272d3aa641e8ea92f65088e903822300e2434274ec1092481356e1d8898d28e132fe1878bc3167d303641e8be7868e30323b7d7b5197e189c30e8be71ab6222463e82d71d3a0e9c65f861d2f6a22243b794711e26019ca5e4e9d88be115c0d08e9caf6b1dbca3888412a170ecc63d4cbfa9521dbca38806711123c4c4388cbf18fa302ca8594bcaf671ac4359808c9e0f1acc41f4bab87562eaa498c4b11e0d1dbebd9876f2b6e24c2bd9c62313595ec61da96e2a4ff4e0c77087ad24fd1036443840c860b0c1412457af8012554ca9b572389161decb9157ad87622632bd5c5b9160542e68d492cf001242e485d57a5812a070432d934ea7b3506c223974727b15e6e2dc8b24ae232bcc0138af49b0336045c056f396fa2e043b48b8299732bec5b98b5f169e2ca465c8b12add72cccbcd8b2c9b0336045b3561397062dfc5c08b2b2c262c52b6bcb770c8e3b12adfcb032b7e2c02b1ecb6916222d9c8e98b64a7035554b884efb8b4a16ac0d68f810cc2150c3ae4e63adea210c38f930710163becb7a88430e3e202c98396889c2319849cb4d818b6a2c0a625c1ab0b4d30361a493e32689221626793808593214c164885490a752a442996eb0e2a22146068e111cc62d92429cc0d10a622147314853981a023c7088c4b2dd61c844298b6316222be459d943b0d260e4ca9c9162981b384462596eb0e2a1c84b1e96d71b022d345888b6515f22c9c410943b0d260e64025833318195b5e70896eb0e2a214cb6b96f316c95b5e8d4963d1c22312cb7587210d265e945a68b1115f22c9c410943b07325b5abd2d6eb0e2a214cb7956d780963032b1ece112dd61c5442996f316c5384662596eb0e2a1c844298e112dae4a0443991a92c7a24f44eb929f29524cbc4218c7b071610845f78df39be62c3abd0c57b2d115b5e2bd88852dad) (ReplayFast.packedGroup 6 0x22544258027069e2d945aa8b4327120bec1d98eee90972ca486a970d164d0d3e18f8def069e1f0458e8b6916ee210c1c68333228238021a7c8951a4e17e43a0417d82e61e5c36b878f02fa0c7e59b8b99164257ec7fb417d8f2e1e3c0b980e90dae1d9c004817d063e21fc5198a31146a37c464f8e6d069e2cac5bf8b15066640121a7cf2516ee2dcc81d8b4e863f03a48ce88431ae21b54bbc96b882fb3d6c6558d2710be43545128a1f1be231b443f8333071a2fbcb7c4173863e212c9c08c9d10960c7c20f86d701d21e6c8ce87990f2e1e3c3b386a90daa05f49c48173038e341c19782f7112a49943a04173a7120d3c683817303720f84502937d054e1d5400c84ad2db50d3e19791d105ee025c04983df0eca198461095ec82fb107c4d3817d1bd6071c683832f012e15ac975868f0c8a17e4643417d934e0fa4ba3817d143a11741c58cc11eb642e41a74cc1a7b21a3c29e8688943b0c3419780970ad61a3cb0495c723760d3a425c78f00aa0c7c20f86d70f3646743cc87970ece041c0e183b31f02212c4d3963908b20c341f4818120e258248dd94f8934f22546f5484b87664e2422a82fb065e0bdc42583e30e16506218fc79701d21b5c8ce815f0f321e3c3b38def063e37d450e8a27143e39b46368ab3033621e44d384211982443c5288a8d0aa62cfa18fc78f0f3246746f7841f0dae03a40af87970ece1aa49c48f17063d37be44a862f0e83071c3a0431f863e2e8c5cc8b7b2bf62d746f78b86863f0c7c5998b2921aa2c945958def8c8e382218fc31f162a2c7483d8b0e863f37bc5ca810716ee2e0c118838d1e4a210ca198a25063e4faa6f7d0a316de2a745308ad516fe2d443e0842708524404304914d17ba2ee48258def2e05453618983f523754406213885f1cee38c45138555078639b48878bdca14741ec5aa8b4f0f82385a83dd07b0bf2210ca19883f21e2493a83dc55910be39dc50f8a290f821f243e3887918da270c55286731ebe16fc04e4ff786660e349d94f0b9de636fa55fcb29157e2cf274cc17d02f60dca737c21303e137167378f0d01191b5e3549781233a1e6436b80f3074e4e841ba86db1ae1321e851834e87570eac7bf46d790860e9c36b88570f324e841d387970f1e1c7c7fb834e8daf1e649d083a710861e5c074879b233a1e3c3b38ebf0e3e1b5c7fb837502f60bec44a8c86995741ec58a4c879eb6217c50f8c6d15665a24b6e49a7962a191c589434f96962e645908b092ade0cecafd978c82ab50745b240e9a33a3714074834f134e0554b0c970a869f03a43c78dc5190e1e6c8ce87990ece269c74c8cab10760d3c7854cab99562332785d3a722993a665cb8ba116922e143e08bc3146a39b46e08b5a99571aa46558e98934f03a4643879b0d523c2c27589a70962517418d826a9e171aa44228e99907e3cbc936434fa6d65c2a074d1010d523a64785879b190e4dac8ce88410e2220fcb5f80e9069d44066438dc522a62cfc8808008a2a73c2c8ce87e7190e1e3c88097110b825242880c79b1e164dac74c8c870f321e5c354926922025afc106823d03e21d54abd51018f36321c7858cab26d64674808c08d01d303a42cb4f0b8f2e321c3b38f0b202244045d28b49166a2dac58383ef066a03641c78a9ea2031d9c3c78797190e37148088e992202454ca9b85b52e21454ebd68e98a2032cfc5958b8715fa2d8406c8abf0716427a808cdc5190e4044aca90110f1e371464397aea0233c2c6e2878f202212845c250118f1e40442508b6aa02340443c784a09faf16dc5924f0b9b8a233274cc7970f1e3714643919d0f323a6478596b1108e4534a6e94b9108e22643b39101083e3f5c1d78009299654da880c7c110fa349c51894d7193e4c3c8a993a29faf1d9c0e1963908b20c341f491ba9f37170457a4f0b8fce3c2a74cc78f1b8a321c74c8ba1168e2ccc793d69d049d3a663cb8dc5190e467479387e71d313c9e6e2879b1e4e4dacb978f089e4f1e5c6e28c871d3351c45b58ba516922e5c5c28b350f8218347324e91a08a0c447934e478b6e2d520a4c1490119039e94a80e706dd37163cd9519233a1e643c786532b8a17c42b581730d0d32ae27584972451321e6438cab00cd321e6438653195635644668caba33a052c3cd936b0bea13ac3aa937d07ca50a465d4c87a33a052c6438eb3030a17c2643d19d0296321c9be879b0f2e541c6e2808d250a060c6554dc5aa0e13a42fb817902a601cc26c808c9a53060c770862301d60b348804c799062217c2c186c29763147422c845702fe0b5c0394ab78826005443748f58d4e1c4c00a9128869301548384107820e2da45ac8d73275d0c7e6f88de901f63fc213cc69b14065922083c349063e23d41d9884310ae316c5c182790e3e125c8f695c72dae041cbb347e781de50821a4c34929522e8a1a4d069069209e418f885b11ea3a447c0884f109616640778c5b2b8e2e0c2c987e701ea5b5a3f3c7e7233a45741a68fcd01190d262c98d7104f21c7c69a88391b1e4f1c36e431f81e2166453f834901e20eb447a8481156e20ec1a391af255e31e4046851917620dd41f48869063e2e8c5cd8dc51efe2e325d8c21504ea5b1c0394ab781e20eb474c919b1756085404684932a9201ca1a4c01f00420d247488e47255e086428c8bb094ff0154155cd292e79)) (q (ReplayFast.packedGroup 6 0x18ac2cb54bda1065206423885b26120ecc42d93091086520477154b980121322a2ec32b268547061d293a101da470422c522f912e4614917945ca9573b8c44b885b108a52ac4289308a9573b8c3b38897295612cca2e948f27d6421408494b78b864efaa55c7671dc6512ca47c8970cb2196ca2ed18500320c944135457867a5b92a2ac20b050151062de9420974f2114a1885a502122e9c83554338a2a15a2022c4b109662114022428b8516367aa10d42116f950a69f18b8b0f0e11f29f1c7790ee20f4a7b4c8970aca3da432a81db09b64f8a9ccc8972732076c9f1c0732a3240da9e3d3e32f2e4f1c1ca9308a8431dc45c053c7a78e5284a0ec89320d150665b3877116c54fae5ab877116a54f8e59093e3071a2cda9f1cb21278e52841ca930911265cf29ecd68316594f1e9e38b2107262c229e3d79707264efe581877115fd4e6e44b93a108b2115c0e39269865601ca905d20b034a007a905c0c5034a055a8e8c8bf25de080436451af9a121f4c905514b8e26010a7c2cb2309922d248d495ce9e9f07e43634ec387220ccc0cc4c618fa631824e5c33307220fdc4e58e4c9c97405c5578aca92ab1c5c19692a71052225c87f44df8392225c66144c989be2ce42648e4b1675137e2648b3b1672225476144c9a3a22bd49348b231e9e137c7c2885b10a622240758fe1168e3c4c59e8b4516722c340258399235e2d048a58a3d1392274c4ae89171906096c12f831316460e645288ac5151a46a4114835d06c2035c06783fb12a225644aa88e911363dac56984c923e146be26f8f85111241f27c2c4df108246bc3888c9b23a23e128d7c4df235e39e45a351af89be5eb45a09269161a452c8d491d115ea49a4591839916961dec7a78a51158a2a3442f8d03144a0fd41fb893f12661b243628361019e46f48d788bea3a32ce426f96f7161a49a4591838d23523d3c4208a51158a2a3469583b318b6224c444909f167e2d1c5a58b41229643ac2ac8e7723a2340c3e387c9144a287c1fa83f7127e37c4636908103324e6a934c4df24d24eceb7b8a7ea73b4d0c2ce52699f0a4e7426f4f4fa4d222547a753af9eae02327a7c4df24d221048d984df1e9e2cec934884110a21c645868855071641f45a09213168e17e459191a92296165c2c980cd09020d8449a8bf1147a42045a2877b10e62d2a9d5c4770b2549a626f884127562d2c4449268a7572cfc7a78b3b0bf2137c2ff8b3d1f0a0ecc2cb8593213e4464abe4f4faaa63d3a9cec841236549564208c5a9e9f137c7a78715167e17e4420889524aa2d2c3028b3d0ca6280434292eb0ad6142ca8152558af652a492a4f4f993a2cfa61fc1c721b9137e59c84df167630fc59f88951c9741a42dc8af4987f137c2d88b3a91e71c6c61f44df91e649cc26f48f391e6137e26f8f8491e72d0c7a78b0d1c962d1c59184df15ea1f041c691a9046223cc5288ac5151a225459c804b1c0e02fcbd29729092e3fc40868b3d01f602ac6f48cd9127a25046f881f5061632dc5ff8a33113e36a412e86f11566408457744df91e6137c6b98b3e9c97392c4794f4f87623d3c47953478d560232934cd2b1f0923ce93489cf161a2d0c11888f3108649a45a0934701f616ac2528cf313ae3b547588b22a68f49a45a1823116720934421889320d2339442a8af52352452c1c5804b19b149a65a1954b169649a40758b3ca4d32d0caa58b4b168e1f045a088f3268e2cfc323887b11123f8451a8b451cda49a29a3d2ab11e54b6e8bb859310e221b40c082dd27394aae443862d2e5549a63b48dc1167123ce92a8b430766210c63d8b4b2902552a26fd2ab09be554c59d44df968e0ecc0878b4314a22b149348b0d167201543e0855929523c3c1558b4b16464b6c59e86470bfe4d7c43d8ced09be1e043c18a3302d22f746f888f3235206dc1c6818aa5b7210c07a95692d6e1b5c35485e524db589cb2c526996860ecc4e78f4f2a9652a45a546e990661ba41c251b983f246e425b524fa4de0dca914cc2908224b7a8f1d1f32bf94746875885ea37f3ed45a345a18c8a1684a8b887aa3770ce406a8360a37320c441a8802a35f122459c5197921a08e28aad0670d8a1b0c0fc976e9bcb467498a4cdf99be194c30c8de529b1454e0ca819b29f945369a18592a2834c3c52bca57225944a60e0868aa203072c89450b9a2ee18b407790f1195a4cdca6080e4a1475d042d2507b835a4f5281dc59721e20392819c76b0f7e4d7a802c56b0a7619642d24ff79f2a173442f4fdf871a0d82781cb870ab22e8a088c393022102c601580b09ddf008c8df4e6fa4de55c26adcd5b008527160a689c49c13195c7814def868e39ba5d5c347175537ae3ec975682a74eac4d640eb9fbe1dba046c0eb0119051e0a3808c829b053404640e181c20232072c0e50119038e071808c81f3054c04640c981920232063c0c701190306060808c815702ac0464021804203e20abc02102ad007e00f8156821b007c0864cc195f22bec90a8b0899572c4c3028b10990f39046e0437f8f2e1b5c5d2919d190e32ac317859701de0dfa655c7970dae40cc5c34c878f2e2db436b9456943b5c54a2049a7a6fa346a425c71f19391b5eb4e8172869f2ca40138b3c863f041c582417d96264d1c5b9417382e61e5c07486d70f3646743cc878f0ece05f418f8def038e) (q (ReplayFast.packedGroup 6 0x4c24279c8431d61136ea0c84db2902508226dc4f310b600c498491e1283201f4a38970f0c0a3b8c44984db27d513cea0c93bf0b724faa174cee310b600c4984889300fa13cca0c94712e1e191c302942123c24fac26d82e889e7216c77180312612204c3f98c85284247843b88787139e2aa4bcb93c709e60ccc0ff8ed52155321642d803126123b8c449807d0ece191cb8790691086381c01c8eb1017d00c60188f1c86fb0df44c94bbf8ef23c549198e9318e9267e3058f6e902701f4a5e47338bf23932018c031277e170c9f540319dc6225c0e48733283200c428f858d00e20cac2fc899f2bd60fa49d088131c99267e03e88471dc61d9c42d93c70e52393441394cb07d20c2422d40318ece3b8c03e8897039219143999419108e216c4cf93c719c21eec018868f03b64d0a018c8970ace15943948055104e0cac1928073003206b4018499f8ece3b8c44b81c90c8a0cb4661895b2bd6107c0d7887f003228cc9eb8ccf0ace21249d0881387224f62399c5b727d5147e9a1858c89e749cc9ec44db89160ecc2b7925900aa41c4066858f133e2fc4b9e946c88a30ccc65a8aba80fb216c03e93091cf23b8a174c5b9277d0a8e34682658382225c40985672eb501f603e94d72956508203ec85b0dce537477187f30ece1c5cbcb93c7054621245078a15141a327c6718cb718da2f2c132807d00720ba426d86450a3e2b845c58733230a00645df85212a063da4a1494b72842272c22893d9108a12cc27947338a3e2e2c57084db10b63b8c38b9797278e4fac4248a15196e28346368bcb00fa0ba41328a0f19c6211c37394dd0fe60624a5b84212a0e1ccc9ec962506660fdc0ff942906c219242db80cd28422284a0c451f89b6191442d8ee30e2e5e5c9e38849142a32dc5068c6d179601f41748265141e338c667884729ba1dc428f81891b1650a432487cf284229f444b81c11c123214399845902120eda6c5c9cb27b21ccca83842106760fcc5eb473382a22f1228fc4db0c8a216c77187172f2e4f1c1518849142a32dc5068c6d179601f41748767007209945078ce3193e53748c28019177e1484a818f69285250844e59107108a12cc9ec950709e70ff41a283e125664f7407c44db90b63b8c38b9797278e0a8c4248a15196e28346368bcb00fa0ba43b3803904ca283c67194dd19c221fc7c484292a0e13cc3bc87710f9e0f4c0af89cb27b20ff41a28bc507be05448c98019177e03e43598f2b00e6158c26d953d0a3d13ce42d8ee30e2e5e5c9e382a310922834636887f0852338450a8cb717960ba437387f315522b8427980190a42362a279c07d10b63b8c38b93c727d60a8c4248a0d18da3e24a838ce10f760994423809502a22f14b1283e907c24acc2de883d10764df4386942108f6383c090407da5060a8c27980190312216cb878ee30e2e4f1c9f58849141a31b4507899119c6211c37394dd0fe60bd46708f892a0e1ccca14807900fa170c3e793bf14da2e2c3c385b711865064b0593d92c4a0ccc7f2885d15a64712399c0570c1639340b285df0bba11bc297873309aa2aa48665283854613cc00c818910b65c3c1328ee30e2e5e5c9e38849141a2f2c6368a15196e537432286470c9a508444b81c105d250a43058e4d07d2116c411868c85d3296c213833b10fa541c3e882e889e713cc78ed4d7284113ce771852110b65c3c38b93c7109228346368a0f1322537444b84f305ea21fc21494290c1639340b285df098e4a0a279cee30aca1914738928309e6143c34242659dc61c5c42d93c7054621245068c6d0ece107c78e842d230a006443f86452a2e1dc49cc8265112e15947389283105613cc21f850f0d154e66771871710b64f1c9f582a310923c742168019141a31b48c2841f10fe19143b3803928823da62b28f690a824e62a8bcee30e2e5e5c42d93c7054621245068c6d1e3a10b48c28019083e21fca81887d1796285465b86e70fe62b8417494b6aa07216c77187670c9e3d7cb87942109663da2174d3eb14b608b4174833304ba4f6402593bf2c16462a78ec41f1dc61c5cbcb885b278e0a8c4248a0d179631b437387f32a0e3c745548ae12a063f1c116937eaa0706242174f1daa0e537419d841f109210bc5068ccf031231b45e58bd71992296c1f993e28547216c7718717278e1b9ca6e87f305c20a8c20f842b109228346678c6d17963324a83833b033250a402b83f317ae52da151cee3064a025c42d8717278e1d9c4248a0d18da2f2c4228f1d1ebe10a4761942110fe4f6444b95290c8a193c2b38e712e1e4e84277845b05461a040e395029e3b4fac78e9440aa0f2d143b88b4085470d1471e83df107e0a8c35880f8a96f2aa49bf4f1d90b63b8c38b93c71092283c67182e127d653743b395290ace3c74a1489cb27b24e6c1d294b69e3b3b8c3b395290ace225c42d8717278e21245068c6d064a025c9f58cc92a0e108443c86450c9a39c4b8784ef1e3a26c434085ec9e3b3c7453e55079dc6225c4248a0d18da0c947c48ce10b861f3c9df8b45039226c2a6ec7850eee2e2aa6cc6590cb60062a6bc5bd27d511463b8878515522b8453684511689534632f865d0031532e4138eff0fe152f65c48771172552062d893eaa3c33b8c90994bd24e6216ca408ee3139e5e5c9e38b891716565c11880bf1fe23ab407d91e0a98b) (ReplayFast.packedGroup 6 0x2b4448f8ae928e22104b2080cd01b22ae41a48ad911e634d4013434999c6589455e8a8307160d22b20c57b28e201e403b807500b6015c02c83ef066a0d7c1b1838b27d62ae484f83d303fe2af4b12c7192c39247e67183ef066a247c2c295a0923f247c19a83ef0c0a338cb1280d52b41589619a8993193e4c3c03b807500ae2524b1288ed123a050456d9588ac4b0cd44c9805919c60fbc48281d507223a8a0eac6bf03a9247e64f8605261e01dc03a80571292338c1f78335073610841af912d28fe03542c28141132623bc48f8ada88d3119c23456198a0e141443256098c163932b01c88f1fc15806192889703925e6422e928527ad57f6038806d0c8157c69b5932722c222dc66b55eda48a0062ae7c5911975513ea2790730be957163878042ab531c5c021559b87da56f2acaccdb036155f66328800aae31a641a0c34112bd2fee41e833117f5486690c886caaa706140c0975f09d6032aaa5c0e50b3154f601186b729452efe3bb8bbeaa330b640c08072aa2f17743bd885f143e31b4512899d10f621fc17a87c703262ee44bd951709f2121c26a55179b1a163c0579066aa0f46a4ae855039a463802a7bc497134d53a60788cbaa9bb047c7f854db9cf213cc05f4f6f90864e5c2d581ad1edd535e79c87eea98b03942cb54bd8382341aa5dc1c12eb552de0d3801e86d30d1435b8369011a0dca16ac3b30392117422c941b05aa01cc0c08348a957225400454a38ebe1d8c2a284eca88322546544f0b8ed63c2a945c08d06dd204e2cb88130b31271e4e384311082326c1879441086221044e391b70f7e4a2c5c084311082271c64d54818d621acc046528ba5161efcb8b546d86261e0c6df49c7982610c442088891a56271c945831e938f10c431e871128da271a164c887059151b605e946ca8830c7c2df863ca3632ddc3df8b74a03b5eac5ab49c79826222421889c7203a1efc5ab85b916062104695501d820e2a4a7cbc0e50251304e21887111f2e427460987af29421efc18f8b59203a3e2c2458b69297651b280ecc130f7e10c43888f972c061ebc01c94a117e2289c80e885f0bf2164ca15501d9f2e304c3df843116b20c7c38887af297616e44e34c1388621c447cb87af18262e04a5d89c71fbe35cc5814fdf8b722d5a609cf9708621c4484e8b9f0e322d5c3d78039294221043318c130bf2164ca174c139736304c2df928a98272e6c2d88b6710be28944998b1b1cd22cc42cc81ff019a304c4198fde9f2f10c438894a10e322104a208b9f1636520458183b317162dd458d8b5700aa5c841878f97203a217c3238a25145224cc4e185b10ce62d9c0d982ab02622cc4066838d236152065cd8b8b16ea2d5ca408b310b7e2e04a559723294552ae30294a3817a2d9aa40cb570b7e46cc5c05441ac0610c438894a10e32210484e87bf063e2d6458e8b7728da52045f88a272881520668091b3166551b62df830ea883380405e8b689e173c2c72954298b7e2e0aa10d32328331b342cc4025910e0092a05c843272e16ac32d953aa7d70fbc55d53dd861e2f0a7fac7111fe92f9e004844190861abc41f926f17ce13ac25884412db54f663ec875e97eb2fd46ec85f10bea150c00c4bf582a22fd211dc0970476528a9e3c7bf1ce545ae1fa916b21dd15f62c4857d21d14efe38880be9977478410d8cbb0b320dbc24b926ea3c30dc48f08374a73303740059642a68f13542ed529d8f8e193467051e1907a5cd4937441b88361066770841923c1106e94e8cad01e6106c2cd86db092e493a94ed29d0b254c8e3569346a53b1264ab251e18c6e3b84656821b23c20dcc941c83d2f2a49ba8f0cee1043618dc65685910dc653dc9a350cd8bfe53a2504d6b50e1e28249be5071a6462bca600cb27149f5e6c57946f598022fba05ec8951ae6210c05e93970b56196c8388ce7298902f6527884310aa381c9398d73219a11d494e8a472e0e4984a0987190dea111c43b956d017946c60ff8cd0a19b210c70392731ae602fc6b886f509623f6c061883ea18f1bd42588276a0e3210c9cb85ab0cb63dbe673953b23613da61a288431a3502f626494f9004e02f27b3d3c51e871abcab64f1d83c620fa771c2d107c5383e30588c28f8b1f14b224e0980e64d0c34285130b25365e18494da99bf070400c40138026431a55fc38d07262bca12acafb01b22d7a05ed2c5108a2cb45998b0b0ef62b045448a4d0772365c4b68861154e0fcc12a91a90842002444a906910aa2bcc592838b216a02f42dc8b26817b33742fc83b90b26165c69f84812232033441886990d2e1b2466f8abf0c123f9c7b380fd017909565998d97165a1dec43083f3154e25b49628845166a00247048b0b164a27a42bd86630ef62b045448a4d141e28545338cdd1cda25dc59491171e8614142aa84a50d92200412a84c49c13551459a4d97944a333c6cb89e91669365e64f83b9258a21148d484210012225442a838b2169295e52b8dde9b1728945198f5f118134fe66e8c9f0d86502c42f4cb5a2921662642cd970de5204e28c92b689b7165c2c997071fe25bec9cb4031a7d632149ec885b00624c2426d8ee31126204c03e8ebb1a7e53743b389cf2f2e4f1c11883331c0e41a49df80bf009600e47f8970f01f637a466c893d03fe338c4c9830b15422b646c4857721e53216771885b0062))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x241e059858502de17e428480cd005622a447082d581ba0e7487e411999c60cd41f78363193e218c0b7802b1d460b542c280b3120e046406e4907993e0fbc431930f0a120d244a4833511b6238447488a9057644ec1e484250ba6050216acce3066a0fbc1b18c9f10c605bc987850900563a8c0aa834913260b541ce80cf15622e3c8de95d685ab0cd464f930f00621cbc67183ef06c63a8c0aa835105aa559c5c742d5993e0fbc431816f261e1424015834912920cd44ea84b711523dac47788e112424e64ade860505a9108e1a4894919c6327c1f78335261e218c7ae916d0a12108c2bd891f0c16241c7518363005622a47b588e1124204649cc4907923e252464f83ef0fe63d748b68863261e14241a4860b005a3dac4908e590ba6241c19a899303ba075248fc4230af6327c1f78863261e14248b6834919c60d4448f8feb005a3fec126839b001241bc826c663222d3fee48f8feb193e4c3c3bd83ef10c645b47ae89492099392e3549658923f0ee41a88c9f02aa1fcc98787670ef60fbc43185f9084615ec671833516f22e3ca48914b123e43f2211cc9f069205548488a750fe62dac545891911d24b8472583ef10c64c3c4a48ce3066a07747fd842306c542467258c9f0fe64c3c3bd916d07de3d7443189491fd60774826cffb02ce562472c81d1241a24727fdc02d193e4c3c3bd83ef10c614248b68f5d0692252419a88a91ed630f447789071242264c1028e5901760744ae042d5993e4b841f78863261e252419a858501aa264c0a0819305a93fae64f83ef10c64c3c284916d1eba0d244a48ce3066a3a8c1b1839d005605bc4548f6b11de238449093990847161406a899305aa108c2128adb2d0d0b56896947f05aa2b6a725cc9f07de05543f98863261e14248b68f5d0692252467183350b924854305975914b22a544548f6b1186238449081dd1a6e3a8c1b1839d273134de64f83ef10c6182c98785090692252419a8d371c953c9e543912c9cb30fbc19a83c72b120bb45434e4b987a264a655c349193e0fbc98788630c165a6c284834912920fbc19a8cab1a6e264a655c6a30ef232aa5decab114ea2ef26efc71d254d2f7e0aa8a7515620d244a4912d28fe0a3409b8bde9a931c7419682550dc932ae4a490390e7232aa69bc5d315a60744ac44cab9fce0f2261ec2c527a2075212ac49921a105566718c9f07de0cd40aa912704aa2254699484b91221c8470346bf86a22afc1c78af084ab09544e7824e8b0f108489d43bd871e396212ac3491292338c64f83ef261e218c2848255185627546d58b83063e29c463186111ed622a449088ef1dd610841c7912d187a421c54382d580fe050212acc9f07de218c2fc930f0ece0554671833504aa2df45c18f5d049e2e0438f86a90dbe07cc826836284ab09547938c9f07de218c3088c63069225245c48a65171a57dc7ae916d22e623a448c83ef077229f47758421146606448968df125f208d411b829284ab4f04b7e824e82ab338c64f83ef07720554a38825505aa0ef49078b7d0b0e1a9c5c18f5d261e2e043b38ff52c5659622c3c89316fa34dc1d98d48877b095464f8c2b0b0e224c64f82551856161c35d815528e20fbc42d83bd0d5e5a022c3c85b2856377a1dec33507de338c0aa947105aa327c61585870d76095442083ef10b60ee498796810ece1f641de42d584aa0554a388841193e0fbc42d83b916c24c3c3b382d50d7630acb408b690d5e1f644498715077b392c3af42d5993e0fbc987876728e2338c1dc8b631fea1c4435386df03e63a8c1c58d37112658aca89425582aa51c412a82d51db22d8a16ac25502aa51c46718c9f18562da438a961d139e2be41de8399162109560aa9471193e0b546158ce304aa225419a83ef2122161e38a8719063e364458e42d5912a0554a388ce304aa34dc1a882d50e2a1c6485f42d5912a34dcb0e93eb15fd09561f7833507160ec41d98c3d06be0ef40f980d90d7e2bfa0aacc9f0b0e055467183ef04aa495416a838b076230f40f983bd10961afe38886a71ac6309c0118ffa877b0fbc19a835f187a0d4454183bd10410b5664f815504aa22541f78d37109630ac7f58c9f07de2da416a8a71155a181435f484b993e48545b14255912a338c64f82550766587469b871516e230ac5bb425596be0fbc19a8afb04aa36441af8b1307165b8a0aacce3193e05545af85871ae64fac57d458790b63d6c6ef415582aa327c1f783510772161c5b1884b0e36432c64e8b609097216c431953710963d6a2c3cc9f07de48520aacc9f07de216c2c38a6916ca2a945b981552f521afe43287710f0a1e1c1a4894919c60fbc19a8fd9096e1a5c35f8fe72b7a438498d458787de0cd4231869313260b545af8b770b0e273cbd1458799c633740ff858706c50b5664f856f16d2377c449856f1292338c1f7885b066a0d441dc8f5b0ba60f1c4e7841f104232ac16a8ea307322be2ad0c6af27b10d26ad080cd06915686ad08ae900f201dc03a805b00ae01646718c9f07de0cd41af8363071607ccb128ae5071a0e3c55e8ab92dee3a0c2318ad9261e1c7c7bf876710721b7ab12c89320d20e3c55c55a199c60fbc19a8349019a5682892c91d2b790d2664f8349224a2b32adbc717254d247e066836303e6596437286a92b6d0d2664f8ddf0af6338c306860515aa) (ReplayFast.packedGroup 6 0x14241628349117e0cd41a88cab1326002482a904c800f327c98783ef10c6142408c82c5005a0d24461815515620cd461e8d37000e264a03dc15508462e844a48ce307de216c19a83510772057c308816720de2e141e3838b112e072420f9450800b338c64f83ef10c600141c8906e800b327c98783ef10c6142408c82c5005a0d244a483351152230c7b588ef120a248406c824f049a30f44c9800512e6001c00581d1078a0f242128140800f046464f930f058a0fbc4318509069200b47b589211186241445488ef12920cd41028dab2b7a02ec0a0807f03263c9a002c00500f6001c54e820518c636acb5240d9823200b464f930f07de218c28482c5069222a447788bf01b2010c4a4833506a2198c44b81c90b0e30f42c289931f92330c20f912d28fe074405d85d3222e050403d905481b3327c1f781190846338c19a8351155a07744b980d917061124970858506b6568a224c42306a2327c98783ef10c6142408c82c5005a0d246718335222e05bcad140d988460774556897306a2327c98783ef10c6142408c82c50086043c01683491292338c19a920f1ee222a44618f6b187a2384490899301b236ac9cc95a281b3241416282050016003c47c4043884605540218ba1155a2c140ee89730b7613fa021cc9f07de010c06c824f049a11244508c63153a25ca450cafb0b822dba224c04302aa0364127832d193e0fbc43185f9261e1d9c08c81f30b9256a447686e5123e23dc4508d49092e126436f8ee700a61ab413f828528221124125814905fe53ea476c5c901b2327c1f7804310c623b447b891f8c1a16ec57e48f789fe2be2476cc9f261e00c439785c901b20fbc431850902320b1401683491292338c19a857b07220d7c83788a91ed62384490939909ff327c98783ef10c6142408c82c5005a0d246718335073a36242e0911681b3327c0aa8043261e0fbc4318509023200b41a48335160e3f045c285c91ee2036461e8993023200b464f930f07de218c28482c5069222a4477815512920d441dc8eeb017605040c89153077903661a8824d0011010e0aa84ff11ee2c1c06c804291431e3c72540d982aa0fbc64f811903e607fc5c78ce3066a36441cc835f019a421c6c4834901b222845bc860910ca1d9c3bb8bd691432dac30c90fc81b32dac0ff8b8f156200b40f990f301b222845bc40d9861640e45cb8dd51739010e0aa88f7160e0e3c47b8155160e338c1f7833506be03648438d89156213fc0218663023200b41a48949193e3bac210912d03a20adc48f886511da230c88b89051146174c1028697132523b664f83ef066a0d240aa8119008613fc47b8ce3160e3624843835f01b22dac4a48eeb084244b40e882b7123e21942fc80cd163e0cb40f98351077213d43048bdf11da24740a0818900fe454c8f78019150e37c45198d3d172e08fca774bdf956200b448288a3040a118435d925e923f2c7c1968ab1112e07cc3b392a700a609fc7df8189123e1e143bb8b8f17af43045ce491f805a22a44618c3d11de228c4c98575028123de3318ce3193e0fbc4318587072241bc2c2c335069204640168c9f07de218c9878509187a264c162866319c60d7c2c2911712e63ffc54a45878232327c98782c507de218c284802d08460d244a48ce3066a4d84210839b28fe0d7c8378789123e16142c344ff8cc6046401684230692338c64f83ef066a13fc98788630a120b1447b936108420e6c83788490f12333c5eb48f782aa23dc5408af112e656a457d49738232327c98782c507de218c284802d069234dc70748f78b763cda27fc043023200b40aa83491292327c66e83ef066a2ac458384ff16f223dc58f871d0e2e2e3c5ad8b97040207e41858693132636e45698fe7123a230cade860b1b6d23de0aa811909fe2de41a48ce3193e0fbc19a81ff07322e3c6c490870e1e2f7c5ad8b972c32182402588650a0613f466084a90c9a1f4c47b8973098933060aa811909fe338c19a83ef03fe2e3c64f8b7906920e646c4908717be1824432876703e61ddc5ce86a90dc649740fd802d156207d43878b970616228c48e89492b7a04ec44f8b5b0096225c89c8ed7177a44b417082e30faa0a1c00c825d0ec20704487880d18da220c322868c89ff5714ad484ff171d2f7e558802d03fe43cc5c7870f06162e5a021c8970aca39643318cc102aa2ac42908095023200b42118349193e0fbc98788630ece1424162804316f2182c7f78bdf173a1e24bba81ff10560cb458f4cc18a420464016842302aa0d2464f83ef261e218c28482c5008633042bd8f3715022bec655860b0f12230c0ff8d369e6f046464f930f058a0fbc4318509005a0d246718335073a362442491170842442a660c119193e4c3c16283ef10c61424016834919c6216c19a8cc1073a16ec6c48849152a2d7c7f7910a80871d9cae280431ea600c272cc565112e327c1f7930f10c61d9c2fc88250a961a12483c0c50b5d0b560e482d52f31161e2e9911685ab159477f882d1e6e4a1492141198692108c64f83ef10c64c3c2848ce3066a0d8c01581190d7605bc2c3878905aa2524483491f993e4c3c4a48335120f264c21087392259161e64f83351292161a16acce3066a0fbc1b18c9f10c605bc2fc930f019a3a8c0aa8349129216140598907057644ec1e481930ba6050447688df05a9)) (q (ReplayFast.packedGroup 6 0x1dc02b807503e211f45258ae900a22b041cd8d1715da36245728d919592170c55c85b70b7a2b340038ad49b13027c050876b18b9345e5258ae900a22b041cd825115ca016403c805b00ee015c03a81f108fa5ad468942518736016403c805b00ee015c03a825107a607fc6224d1380f201dc03a805b00ae01641e98d1319de28f2525ca4b15da214c57281f100a22b0402c807900b601dc02b807508fa362468b4a4b83e20144560805900f2016c03b805700ea11f45258e7903e2016403c805b00ee015c03a847d013e028457289c70ffa36264fd893f147a2b645e9c6a71839292e03c807700ea016c02b876727c61a9c8ab405194962ba48ed8a4b15d221041268bd300a236248d98cc1159136265258ae90826522268bc7f3138e46425e9c1f114962ba402c807900b601dc02b807508fa027c05083ad01e233145648acd15ca271c3ff89fb127e33ac56c87112525292e525838b17a60dc2525cbd3149523e62db85c311f1292e0f88a4b15da104c1b94a4b80b201e402d807700ae01d423e8849141e327c1b983e91b5621847ae8ad90ece3b9c57248ed806238aa0f8c24d11da07c45258ae91a2e32aa6a4c09f01421eec3ec87ff15c9345e5748ac900aa16dc2e18acd157233de1d28bed839238d2525c8411d7d16d677381f3188907c62da8aed013e01e403b807500b6015c050805903e22b9452583d30ef620045608a4b13f6244c1c68d129497292c0f88ae517da2b0447686af013e028442086df15d21d9c1cd8c5daafa2122525c1f115ca2b0447686af18ba345c574839b1092292c50a82271cda33dc3824d1783e22b945f685b515da23b4357809f0142345c36f87bb0ece03a456887fd13f2327c7928c9b15a9292e04f809b0736292a68bcbed11da1abc36f80e91f261d9262ec8ed0d5e345c62e87049a2f2fb447686af1ef1317635788ed014e0934b4b41f197da07c46ea8ad883e307c4560824d0d76345c4208ae90736409c62e961e9a2f23b4357824d202e029cb4b41f18fb22b042da8aed11da1abc03c807700ea016c02b80591a6e0f4c0ff8d4903e20fa46c48d17044e405c420889d15d136264888349158a10045f04d4980b2016c03a807700f2015c4768d3707a616d4576883b1b86405c60f847b044e4df468b8ac5000a24420f8c05900b601d403b807900ae23b469b83d30fb22b042da8aed0d5e07c41138d1712220d2456283e5183e1d7c4228bbb02963e4a68bc1ff013e026c12c41f191da1f645f685b515da2b04357824d202e1c1c0f888410ebe307c5748fc90ece1e4c5dd933508f638ac0a484ff0bf22fd45624bed95821abc126807900ee01d402d805700b207cc5118bed07a60884112967103c6077c16d8d1727b22b9268bc5b515da23b4357809f01421dec68b8ae910821c14a9687bb0fca1fec00c89f902aa099c5624d378f1e56825f6c24d14462b044768bed1a6e3ddc5724d37958209345118bed03e616d457688ed0d5e027c0508d1715d221048178ff52052078c3b387052a5a1eec3f280190ffa27e464f815510c22b141f4826697db07cc36d95a11a2e2ba442086af049a34dc5ea956b17d934de357875f0ec61f8c92e4bed804e2b122dac8ed0b6a2b64b23933b03e622245748bed1582345e1cd8c459092317484a4bed806a2b542099143083216cc56645b591da2fb4574884124564e4c43983b3159a2b542da8ab897db0e544238bed15ca1aec47686af049a027c04d80a1109228547368cb710024644b0f909504ba1d9c3dd841303e6089c3ae88750e0a1c1c2878e67266a0e94311899897db23b444686af0fb21e443ae88250a1631f47c348ed97da23b45744bed872a2fb2476cc4517da23b468b8ac1049a0e4c55c934b178e5b1268bc38d17d931165f6824d188a32ac5748ac900aa33041c68ac0995743e456a4c4597da31141ca8ae8988b2fb41c5884518892fb6422824d17da2ba45648055195647a48d98cc195aa16c42df8acd2e4e2ae2655c24d17da2ba4564871515ca016402d807500ee01e402b88ed07a61abcb0f891313f632ac5768d171982027c050919110021eec3b3875f2ee60b3c76f4d1795aa16c49c98acc994f329c5764cf78f764642660c88724ad32ae04f80a1194d2fb64248a15196e23b4422824d013e026cb0f825d044e2fb49378bdf8d5e12c438685a520f616aa5e9cbd317af2b342db8ac897a703c44b9cab9123f170c564490581e22b3247ccacd01e22ae2476c84511da1c3c3888ae911f22b041cd8ac915d2093404f809b0b7a2b542d285ab0cb64f5442493f9142a089c9e748f98e222ba45648e870b6e2b3447bc0f1074a32ea476c4a515921c3c38886af15d20e545728ae9013e026c0508849142a39b465b89771002425426287671b79228681083148f4b5354b0b45878b3612045e945858d525a9a27fc005073638ea224d26f04c10f260e086812eea52321adc3a52f3104662748119002e0062111c2a107c905061d18d1682331ad435b80f9107a1d6c271938907c90366193807280f70ed4078919b255e33dc2cc95492e4900761d88893065a1c8400e8ed1050a077c111404389d64df2003c7b10f4a5772002c155084600145588043023200b41a48949193e0fbc9878863058a142403d8421225a0744003824d03fe1e2439c8119005a327c98783ef10c6) (ReplayFast.packedGroup 6 0x1d403b807900ae1fd41e9905b01351fd648f8ae500ea01dc02c807900ae016c3fa89051d051fd6525809b044e01440098abd047e08f435396a315820ccc5648849141a2f2c1c280fb0b7a2b543fa908494971d9c48f8ae500a2027c0508c5c923f32ac0098abd0e3a364444b8013157a0cb404d822700a24a9c77f882f0f763efc1328ac5067657221a4c7a118fa36ca09ac56724e1026e0288013157a027c03c807700ea016c02b80a100b243e456a8a4b17ae026c38b871315ca0f4c5e988490f7e28545708e6d2c06329a04dcbd721f22b5448f8ab91496004c55e93c51a26283c04d8ad90d4e42e48808aed15820d24ab68ac48137344c50a8977149643e456a891f15722e9c25293c517ae2b2409a809b014213142408d630e0a35246388aec9ac71accaa54d49942a39b45078cdd00262af448f8ab9075e292c03c807700ea016c02b80590f7635245e9847d15ca4b040f982809a2701444244cc1abea147a525ca4b1592170c55c85b7159a01d403b805900f2015c02d8e8321f22b5409a8cc099df159400c4cc180262af41d781c900a22414572832d2f32319463e938927422bb45628ac12352319e00290b498cb18ac6cd4a4b9592170c55c807500ee016403c805700b63a0c87c8ad500a2027c0508a4b189f107c00984df1579311620c859b0932125c8c1924e97a701444248c65232123e63b4913c826b2f4c5628845159201d403b805900f2015c02d8e83107620e409a8c45158210844828ae500a2004c55e83a304c23eec4248a0d18da2f0c91987bb15c23e8c28688f90b3131164828ae500a22124507834915da328c09a4bd3908a01d403b805900f2015c02d8e8317a610ac2168019120a2b9487c8ad50cb2159498e8972920b014404f80a112092f4e0288013157a027c03c807700ea016c02b80a100b22b242de85c315aa2ae442284df1d06292e57289058f82319c42448ed87c221c60a380728ff74eec2dac0ef266d160e41d888f0806102cb08887080a30144655457d8bf2147472d92fa85d31dac8894251912e0cb45078a0d193e31b443e887b083e34649cd845703820fa4bba886105d207c638e8cfc80a30e2c0098abd1592170c2db8ab9159a0e4456088f9255e4a4431596cc8027004c574839500262ba445881f080270944576888910a601441268013158247a41d3841310762164b5d8726802701442be947115a201d403b805900f2015c02d8e83159a15bc1288aed10a62b9412683330b06474c4888ae11326004c34983d28afb0944576857d25562b522bec57d04a252a4576457d959216fc55c42518afa0944560457d8afa2b9403a807700b201e402b805b00a23a0c04f80a10b6a244c2c145b593f648fa2bec2510af9160e03a807700b201e402b805b00a23a0c04f809b071a5a522bec07500ee016403c805700b60144741823115820ccc1c68893013e026c12e890f18722f2c1c280fb108616ac42884a50e3633cc1e9425190b60934564805524e633020f8c07500ee016403c805700b60144741809f01365a52028c57d1582014402c807900b601dc02b807503e211f4126858315d21fec57285b507a633bc576825103c608822dac7fb15ca1c3c2be8ac10b062ba45258051107609342da87a115da13fc6228ac503e64df47778d628b6b1fec572858315d2292c2da47fb8afa2b042c18ae91496016403c805b00ee015c03a81f108fa344c6c48aed141632aa2c1c57d1582292c02c807900b601dc02b807503e211f42c18ab91cf22b946898711193a2b542df8ac88b070ecc6628ae50afa2b04525805900f2016c03b805700ea07c423e909f1a2515f6028883b00b201e402d807700ae01d40f8847d049a2f4c2be8ae9075a29fc6628ac9159a1fec572457d97a60e940288345158a016403c805b00ee015c03a81f108fa09342be8aed0842313a2becbd303e20144525833100b201e402d807700ae01d423e8d89188a212457281f3141e337464f857d1dce0f4c9f188ed0d2a1b0c6d5899307d2160c48283748afb21245078c9f00f201dc03a805b00ae01643b38e2b10c20fa41ba80f101da2b343d883d30d2a15f2627c345158a02842098c4f10de1d9c8fb979115c9313e4468ae50f7e36da5e9c051068a2b1402c807900b601dc02b807503e211f45e98c4f15da223457287bf084236de8ba8e412321313e0288345158a016403c805b00ee015c03a81f108fa027c0508db7189e2b944e3876b2dc21ff25e9cbd31b6f2ae448f8ae89a2f12c4a054bd380a220ec6724a4b94960e4c55c4a4b80a20e34560839515d20e2c6628ae503e220ec02c807900b601dc02b807508fa09345648a7f159a1fee8d98ad520d2027c4448aed0c1a3c2a028c05114962ba2028c1f100b2016c03a807700f2015c5e983d300a207cc68b805900f2016c03b805700ea11f404f80a1212a24444898cdd13f64b04576885315ca271c3b487fa9a2f016403c805b00ee015c03a81f108fa2f4c1e9869500a207cc04f80a11a2e1c5457289c70ed246343fd4d17871638925e9ca4b17a62ba2525c05103e60e54622405180b201e402d807700ae01d40f8847d00a22b045258ae91a2e2bb46778db715b133be1cd81ff1a0233bc84a4db780b201e402d807700ae01d40f8847d14962ba40288ac10736345c5768d8915ca3b9c02c807900b6))) (q (q (ReplayFast.packedGroup 6 0x2a921c3c4cd070e00fc02084f70d262a8437786f10f8238fc55644f78fea13dc9b347f5899a210c1c38a892cc22a249b389dd150a0e1c266973d15023a9c48b803f007600f41c987f48ddf27747538917099a210c1c3803f007600f427b8a891b9a2a1437787f584b607cc1c2833b1a721322377c3871a66133227bc9dd1d4e13341c38d0f0716586a266cab1007e00f427b8aad138a13344ee8391072e3a9c5448a8125f22a34548960b0b6e2a5227bc4f715020e5c55c44f78fea13dc1c3803f007a1bbc4a08a1525f22a34424838b07220e545448a8507fa322a377c387007e00ec0208cb717fe1bcc67986f115522a843dd878f10562094186871d150a0e5412e44f7870e00fc01d80410a9e159c5488791196e25dc5ff84f7098a1bcc67986ef0b6e12045548aa10d222a543c78ba926861b8c544949903e60e4412d8a848f2300fc01e8941142a4be4546884907220e540e493891512286454244f7807601044bb84c50b6e12042c98a94870f00fc01e8387156225cc544891f158a2a844e2879113ba3a9c1ca8a851a1613da562c38715621fd448f888f08c62ad2560c5bd1539048e10c83a3065a1c7494a828504fa2af452095ff00a6048c46a4abd87461c7410c832d050a4a542088c290d56501c0718052957300fc01e8849142a28345ff8bcb26a64d9a525c5c3150125ce1c38ab1072225ca4e2c03f0082487a3fac7f5153925ce3c8891f955a225c54e8387109f2ac43fac5bd15211e461c38ab1099b00fc02087c1099a21221c3c3870e17224c55644f7a5f22a321c3c3871542118c3854387870e5a7442186e7007e01044448ab511262254a558aad153a13243e086f117fe28d443d86450c8e2a64a3885a521ea290c2fc862526d613dc8158aa88e17222455a4387870e225454e438790861b9c1c38a9928e21c2cb5b884f27ca4dac82c80f4870f191c1c3870b874e3c3a1c3c03f00821c6c55687c11c91048600985ff1e4a218c2ed85dd058e13f40b2878882331ab4355954a81430cf4b32409f88ca258c4bd84910ee2135204dc7cb295e11ac727407985520a840a6814309c201ca03bc07900ee1e44446886f0fb21e44357875d111a302c63e40798f22223403a8853171e21b4629933b18fa1c74287977c80ef214c3c8888d16b621bc429888d1fc22dac2458b970d261e4403a8b350fe6100c5a48d61066a016c2b7807900ee0cb44af8b1f1392383203cc85318fa22347f08b6b0ace544203bc01310a6100c5a487f318fa358402d888d1fc22dac2b7879100ea2cd419a84f507d22e5c24586930e5e29d455894c70f763f644af883713ae27244a78c610dd61bb436384a7039e08047f3938b22720f1a03ac41310dd016e5bb885316f1016699a8a8e80af260c26a40518dc211d4613401d9f6a2d4a009c05115d2210c03a807700b201e402b805b01363a0c0098abd013e2bb400e9441139e0f4c2318ae4803b027c5768013157a014457483b11086028457287211126401c6548053003902860288ae9108601d403b805900f2015c02d809b1d06004c55e84631efe2b6204fc013157a014457483b1108631ea04dc05115d2004cbd68abc80a3026c0098abd044e014402c805b00ea01dc03c8057109228545ff80a108fa366456e823d047e28345e5811918da027c20f8381070e21fc19980fb0c8a2b0442290470b5d027e0098abd013e2b9404d822700a2016402d807500ee01e402b8849142a2ffc050847d1b322b7438b823f065a28345e5811918da04841c0887d06661eec56083fd120a32aa090c09b044e014402c805b00ea01dc03c8057109228545ff80a108fa366456e884500262af404f8ae500a221241968a0d179604640908aed111a100c5f1845a8243026c0098abd044e014402c805b00ea01dc03c80570fea0f4c4248a1517fe028423e8d9915ba08f411f8a0f141a2f2c04f8ae5023231b44f08c9f1d1e1c2c3dd87df230a21ec60d89c50c8a131c2e6812115a11c2e02c805b00ea01dc03c80570fea0f4c74785f900262af438b809b047a08fc3858ad1126253445f94905912e116c41681c119dd1c2e02c805b00ea01dc03c80570fea0f4c9788ad5189e25ca08cc09b044e014448240a180a221245068bcb0136089c482805900b601d403b807900ae1fd41e980510136089c0508e83282e1eec849809f15ca21245068bcb00262af408c841f2bfe0e047d2833308022b04bb68175286d046604f8ae50e160464576470b88063e1a08cc05900b601d403b807900ae1fd41e980510136089c0508e83282e1eec7de824b0126025c849809f15ca21245078c9f0e160fa49c48e4d0f2617e43b0811924ba2b442c9921515991c2e02c805b00ea01dc03c80570fea0f4c028809b044e028474194170f761a4c849809f15ca21245078c9f19ba0f8c1ef8d11107a0cc49be87670f262eec3ca8765132611dc385926518f2166c56640a1813e2b940288849141a2f2c422809b044e01440508905a02a2b12050c013157a1c5c19697631b861f64357809b047a08fc4dd938900e624c49e4937d028e10b40dc93112b29027e028805900b601d403b807900ae1fd41e98849141a2f2c50a8bff1cda027c0508bd310021d9c3b4877b15c22bb44828add00a2026c1139015158a100c3dd86af0ebe0a8443988751dc2550a482c05900b6) (ReplayFast.packedGroup 6 0x30f23c4c0130f1131760098fce98a7004ca164bbf80262efa627c01323a130de01d801324091f1601d80130f89309e01d80131b152216009803b1109302e009803b22a92ff601d90aa97e7004c01d91e2930300ec009898097c7004c01d8fca97bb004c9774bd780263f925e9c03b00265b9a058c03b002602c25e8c03b0026469a5e6c0132e012ee6009803b2d952bbe0098c3695db004cad94a8b80262a2a574c0131e812b9600990529173004c45c434380760d0a570c01300762f4256ec01323bd2b660098f3e95ab00eca6649bd802600ec4de4ad3802600ec9bf4ad18076004c7f34acd807646f2564c03b002647ea533c0130076299a562c01326e52b060099370957300ec00991c4956b00ec56943c380760f0a558c01315dd2ab60098e92955300ec8614aa580764152550c03b20cd154e01d8552953b004c01d8d5e9533004c88b409d8076027254ac03b00263b02453c03b114d004601d8010914b00ec452489f8076227a548c03b0026408a451c03b1145226e01d889a951b00ec0098bb8919f00ec00988ce9197004c01d88ca915700ec00988aa918b00ec00988c4810b00ec00980849153004c4544a8980263daa031c01300c5230e00988c2950b004c5ee48bf802622fa460c01300762302540c03b0026361a525c01317f9271658c8b1708c62c724bbc3fd04cd01f603e8e2a92e70cec5a4491f96922e5c5c786931fa522065d08b97171e2c7c3e0823108422202458c8b106365a5a458c7650a861984bb480930046090a427cb3b2dba3e22420c42119a91f0e0de810902551e4621583e28e17482c2d546ef81c61b0691b812a8a6b004c01d894906762f0c7c484211d36296c0cc85351d82021405b80b51242264c77583cb0572438a27bc1e501c61aac10f44cd88260bec01e8f3085ef0bdcba94387882642348a1934a83230f141e5816503210aae17b84548083004c01d86050ade1dec3e1885f143e31b44ae8dd32a2d00f622f82d705f500ee01d8041151100ee54884f7153a00ec3778387154a072c02a803d19ee2a0201ec2ab0b862ac201dca9100822a242668a91007600f41c586ef05562ac427b8a9d00822a24948862b0b862a040e480f11c6a5b3402a403d8dde0aac558803d156a13dc54e804115124a441c38aa5108a21245078c9f099a17e45db8e5315422aa43539730899b1bbc1558ab1255e292a020c2ab156201044248a0d1796586a020c2ab07222ac201dcaad1522133427b8a9d112e1bbc1c38aa5108a00ec0e0865b0d1231942d485a5268618bc08481ab09620cac22d849d26224e847ed859880772a4427b8a9d008200ec00c4041870e2a9401fc6592b3d00ee1c38aa51522133427b8a9d245e1c5c54286ef112e0aac558803b008254a42a78567007e19d42c98481098a170c4bb8791150100fe3778387154a21141558ab1154200f455a803f007601042d28395148e21242c98a0f142a17e464f8cb712ee217c12d86c10989133654882ab1562133456040e7a4de039a266c387154a1c3c26686ef0d4e1b7424b8ee71caa48bc3858073108255e49dd484183e608341098a8515120aac558803f00760e6c458825a8e17070444b8387154a1c3c35382ab06560b64b2e821708be38642c683b6899b1bbc1c38aa50d4e1c3c36e85910e1617e424b8ee703e63954548803d156a0aac55884cd151a33e4544965d24de4e9c52544cd8dde0e1c5528e5515224e24420889709991c2e37782ab15620e2c65d8a8907360e74542870b150121062fc8387154a1bbc77381f30e1e3954353803d156a2104917934303820cacb2e845f2eb62a241c58cf9151913361558ac1156104d6868887706563b8201ec841007a1bbc447862d026a21dc3d087ab0e8232b209ac03d0dde105420b9336807b1bbc55084cd153a223cb01862d1552022c546891f15120cd409a8aad0ed200f209ac6ef099a2a74316888f12e621dc63e884f150a0e1c09a8aa492e71d9c2668a9d111e1bbc316808b151a247c54483352c062aa4550803d85562ac4377803f007a0e441c2893d19ba3f0c7c5491f909e2a1437784cd153a18b41c38aa503965e2a427c4cd153a223c377862d01162a341558ab1007e00f44278a81073e2f3497c484f95420aac55884cd153a223c377862d01162a34b018aa90d2a213c544839b066a07fc8cc8d6f1221213e37784cd153a18b444781c90d1e580cbc580f12f260e949a6926a9083133454e470b870e2a94353871705562ac41c88a89043248a2377ca9505562ac42db8a9089ef0aac2de8ab0899b213c155ca910dde2a0438586ef15020e1c55282ab1522133467480bd09ed1c2e2dc8a948ddf0e1c55282ab099a2a8401f803b007a5cf454483332f622a141c681ff19b10aae444870b070e2a9415597ad15090aae55a84cd070e2a94420824d152201543778a8105562a6474e8973123e32cc64c4973899a2a843bd87f3112a2a7455489c717d61a5405489f91a7e2a52155c4cd15421dec44a8a9d1e4a16c45128a9512260aac544838d2331247e1c38aa515221fcc44a8a9d007e00f448f8a251be24be42d884c90bd62a5248fc387154a1abc55a84cd15421dec3f98895153a217c6da85f9152a1fd66eb85928ddf2a4444a84f78b7e2a72266c4cd070e2a94388884110a222541d98a9d21b62a02266c387213e)) (q (ReplayFast.packedGroup 6 0x22540e4903e9ff7322c5bd83ad16520ed4589817d16e207fc5bb877b071a45e41fa833302a6210c52e8b4f216a337464f90ad23ea350442f43ad8a4605f41da8ffb075a5d2a7fdc17d02a62dbc2918b7119162dec421885511222ddc231971b16e5148e0a98b6f1086148c71fd1b31651148e5ba817d16e2322c5bd83b51626054c5b7852316ee34044e48c3924263ab45b9452382fa2dc46458b7b07720ed45898a5d0f7e28f44db89c917e2337460b8a2713f2308c9e38e531eba57a45ed84fb07ee0c4429188bf123225e4148800f09a5322e0a98b6f076a2c4c0be8b711086211c02d8853110e023c164840b004a2ca45af8b7503fe28f44e98c83135a100c76f82d7007a37e457d4a638c1e1844653415382a6210c5bb88931a563fea4c6c39910661a646454153876a1fcc531834f02fa2dc40a98b7b08c62dcc8288b5f10862d3c4c686af2ad63ffc0be8b7116f6118c5b986af076a198c42191b709622f7c9cb86fb116134fe421915c94c72d3c1da905116be29fc7ff49db8f8e2a324c6c17d16e21dec3f9866316ea276c34a8d3f13f1054e33188431112054c2648ce50cc60ed40044153908e22240a943b5969e26341da8b5e931b263457d93070e422ddcb7b8b7302fa2dc423196f516f526365a785bf16de22540be884310a21c8405e43b5876a16c45b743b59c7e2bec42183b5110e298a1dace3f15f649645bb83b502fa2dc45bd8463131a2dca6a8d34110f916b623d8d5082fb16b45af817d112a41445b745ad82fa2254444889320461c7c2d6834d099240a40138b28869b1aa43888843134e43c424b834d030616622d6c17d112a224c4448b7b20461c445b98b4f16ea16b44ed502982fa22545b78f7f1ff5408e0be8895169e2dbc42191b71fff16fc57d4fef950a0f0a71fc5b9169d276e5ba8b6f16ee271c3b58dc082fb05f471f8b7682fb210c6728b29108632a469589db16260e340be8b29108632a45898afb0732276c5b98231108e3fbc05f8ff1092e03ec4d38de92ca22dd27fdd71915f5276e42389da9fdf2de483494f282fb132419d842102f9354625694e693b741f45bc42fb8ed2354451e415396f2016c5b78d67135a1d9c28e8153083e0bec5ba9175146a39b45f58b4e85f726b46b3840310a64e4c4ed879f0c7205fc17d83b329e53faeb6d937c9fcf0d148eb4105837e04140944fe5a1ca12641304acb87262fba122cacb0ec21bec1224fdd98fa5dfa6d9d4e11b653f6ea4e8d3c826b1e844468e550e1e31f41a481349f9f0a3414488849f970e9c84f4fc18842132229bcf890a6e3a6a7cac095012612d4011824a8b5b27ec4fb8ded18da16b27c9d6f11fe13e1e28c8a47948e3dba5f4cf7f01ca1aac5f44f7f875a53a27bcc979117d1bd637a946a9ed7470c3304f538cc25bba7a4c1930bb93d066438f189e7f03c4770886907513cde038971e9e631aa4074926c9bcb1aa46f24f27a56e18d42cb4f07868e3c1a1d4c3a927f93c2e42290c69ddf02342cb4ed78fc61d92768c8672bbe2f1a764c4131d913b0624b937c9ba32e1432286471ba22de274cc4b115ad3a4e07883a904324782712c4991c49396e42188f29cb316a49d6858a8757210c1d54e4b8d521d72724c8431fb90b4e03693cd05a630a24c7c8df118525ae079932329ea01ca337c1ad1841000e295869b0f8219bc4b58dd30006278c4f08ded13f247624b5ca33146a37b473691d88a571a6c3e0922710f628cc5188ded13c21bac2958f948cdf1f044b5866f1ba6000c4f289e1144e27e442f90e70fed000e6c38e49033622ac4c18a8d0f823e54a298003144a37b46678d9906f22122001c86110be05c415c84fb0b9a2a1400184d28cdf28c451a8c9f13c239b442f8f950fee13ec337855a92d7361c3e08989131e25ac496887b19c2380cb118a3104a6327c4f0831510c20ae4a294e499b0e1a6c3e0887d1a4e52bc66a8e4f146628c451a84fb0a5637b464f89e11cda366443094530ff21fdc33782b904a612ecb4c496b8d3625ac465819b295e026c2554d878d361f047248a3522ea40841768d872bd139263e08e6d17fe1fe41728d989c8303e4a2746ff938e1bfa717c6ab0d5a038a712c7a30dc907ee0fd83f51139387610581409c33101c6ec4e0f858635060b88a9898975344aed9396831b06340a8809329a217c4aed86212e5a312c888418d831a350427586b51c3a4dac150953f05ba470a706cb9d07222cc26e6c11f0b3136de71789af8062217a0c6c151031a26bc9be842d22c106360c6937d035e06b49938db71c3906369be8095234a06bc993815103191bfe37f8b9c9b7b2e946d58b8e9b6f05441f0916109c62594aa980729b2303e42fa4d8b883e36a26c4c7790eee22fa6c3cf1f13f118062f185df156a18044614d6193060fcc0314d5f9f92547458f4d49a46e16a2699c2132161347e41d8d1f04321ec47e28e990d15344e14f807288d720ecb3392ae80af264464f8f5b1ca6217c43185dd0bb61e0c3c0816508d614ac031805699ef464c3af4cef9e922d9201ec89507660724af5803c99d3541c2644cb38e3e5bfa5e6c9ab144a28cc2ee85db1f122f32655c89b117d329e46588be991707fc66e8c9f19c647d41b088c3019e228a638cb1908c62c5a5dec30d2712115a050c499271100ee01d80a08027004c5de4c3d8026) (q (ReplayFast.packedGroup 6 0x1bd62b78b672a725e8cbd486f516d11dfe6b9862d09b51c868a38592886f210c8d986bb10a602f435d80eb00b6214c43989c70992221c421843716d22c9c5b38c81066a1a5442a95390762208436289c918da0d34441443781d6016c4398d7310a615bc21b8af316062c148998335283d10de075805b0ade214c43988870b722d645928b57066a3d3421b43b5914624721a6cc1712be17549e3422d829a0f8203dcb5d00f62db42d88b871ae601ec94640e98f9208b46d4407b81d201ec1a683b50d73136c7c394da8a6714a429945a3959a1b1a299c8cb2ab10ed61a6871500f639220d6c5a5286206b471f434d81d201ec5848b5d017a16fc5c3407b81d2210c1a6824d260e5bdc5ae87210a6635cc5c3807b166e168c2928f0d107e378c1da45a3866603a45c88b990d2641dc5d18a7900b628745198a35127e37b44c28e6d0efe59d478d8ab50b464842299c0e917220d34b7b8b990d264c1c390907717462d741268a79066235cc5c38f030a66016c50e8a33146a37b44c28e6d2cea3c6c55a92110582168e49483148a670d34983872110862d74b7b80e91ae63c0c5cc8b87107a2e4434990771746149474e853319ea12942d285a314a656b43b38e431b822d2c4fd8feb127e37f2299cb990d262e8c4eb8bff1bda337451a89fb1bfa2f0c6e08b4b0ece3f34ab5434d964203a45c88843069a2e641188c5b1a562e1c4498ba319e2275c5ff8a35143a39a476a8b36869b29fc59b833316420e340748b912a4e3e044218d2b29562d2c2998d6f0d2256441a6956a8a6729fc4218d2b29562d2c7c0871518b62e1c4238a310d7217acb8a887b0f761bfcab68d29096222c42d2434d8e2a210c6718361019a166455586fb17bd03a6074871b1c4203a438d8e4881d32d740748b6d2ab603a45b68b5d1ae656ea074c84301d249cc64d8d73112a4efc38897a50d9a3fc4610883e81d32d7442180e9236e410a074c0e90d5607b63568f452b625062074c711108603a41a686d70a66125c24c803903da3bea299c71101d20d3442196351ae25cc46fa434d908658d4a6f40e9908620fc3888b872c6a38149be8497017e0ecc074853301ea5c52074c843107e4df424b8711069a03a47e642ff85fe5a5a71fc10d2a7639ba6d7cd0f29da381a179c2f308b134a69ed956c99731aac23b86dc868f0d1c96a46cf90861c44ab48d390d9e3812645ce8110861a9c388977697eb273c0044a3fa51e4b1a4dccef310c5229e48d8a8c91031dac4f18a251fed21a606a80db19551e764539196889b289472942cda7263f84b01844d059a219c78492c9070d0b3622684132c064e4c43a8ee10f3a0b34784880f874a51623cec44d082621d47708ca30f3a20f4937875f0ec6566423b8545003257641b385988f3b113420996032726529a391c8811691010e2098fe1068a010c39194471dc20a844dc979d087a34a451f4723868a3f843cb8bc70f3a3eec0798261087a485c8c992a28087188c846814b22f6010c5fa418f831e0272226d6032726328c0ac8f0883db4cd425a85490eb905667f0960327263b4465c81ed1dc218d43118869089a0564ae9444d854254fc9a494a3266a139c7b585a5289620eca6b41ed9fc23b44b0188750b2e511c1f480cd02b200247c24159875e32e47f0939302b221d42c98597089a31f424984990a1a03943b1962703ce07b413e883f108a1c8a0acc3af1972322cb018fe1272618dc7708635101e21a419381590b2203946968daf00321984a4b95ad27de4cd408d85a69b5f042474681af20ba169c42285ac9a5b12b477c4159864e0ebc2cc87c302b234b424b84770ec6589c82e88450e46424c13e4d2da46e528c065829b107600646d785a899731aa435a86b701ca3c9caa54c8b8c461f9cabd908d09c631f200ac413002a21d24d0c63719f5056e31a8ee10c464e140ad8dc6901f18d47708623053e54f21d6c39b0759200e12590930fba1d7a291c8c3088b2ad44c943b58d6e552a1d6c1ff134106960ce81a5025d05f602d8b790b6e2d3a0a9c86f1dd25b6202dc15316de210c71f844516ee054c5b7903f075a1324423844500b62dec1f783b5162605f442c8b70888b1fcc0a98b6f108646cc1d683b5069d10ce3e48e90875b200c1f483b5162605f45b883ad165207fc6458b7b08662ddc3bd838d22f110ce401938902a62dbc44a83e9075a2ca42918c8b16f60ed4589817d16e21fcc2198cb9088a203cbae871516e621660ff8333071a0d7475e8ce30f0e2ff2407c895101e216265cc7930ace22541da8b1302fa2dc459481ff291a3ffcbba81c108ba0ecc6328cb888674e243c9842d085610ccbba902890070eb4594815316de0ed4589817d16e23fec81187671006107c696903e90073fec0a98b6f1122148c8118bbb038e4a943ca83b510864acc22d830d1032200c823d01716e5408e1d68ffb0a460ed40be9023209a411c21582a71a2141360a98b6f1ff6224429197750fb210b40e08b7308b60c34401504782fa0ed429183ad1ff6408c0a98b6f112240a41868803207f484c5b94803875a2ca41da8b13071a0ccc0a98b6f02fa2dc40ff86930462095c4888cdd1006317c5af8481229940a6a4685650ace52ec00c502380e20cac150953d29913ffe38a87d9104d3fee0a98b6f1ff6107c7ff817d02a62dbc05e94f29fff) (ReplayFast.packedGroup 6 0x4e2478b4c1389061b0a600d0f10b2e164c07280ef09321ab4a5a4be78d5e38125f1cb6b0ade280a0e2c9ab144a07125e0cc4315692eb65d686090c0a29645424bad94ba2d7c3098a84957f05f45af4a198b762d7a0d0c5650ace225c2af93a1143206840e380a52da900a6014802d04bd2a4e1cf907e8847283c2118a6716511b8657d8b3d072e108419d91ef186d09be10c93570dc249bc24b80532c6e09bc4cc4a7f9c5e501a529c32b2eb5293e1999088947f02144954a1d875e3e0a443c431110e22c450e81ea910f10c44298887220928762188853220a16dca864a01a8923b7a49bc32d2bd522c60e4862d18ca3124af048a5941a2f2c6368a0f202a08a429a4887a16e16f4a864855912e1c741969339254d212e3078c40908f2ffc6f68a3511025182405cbad134d1cf642580bc8deb1acc35880e314f50436086927300391af60c1868e892300642b28659263911f6010923688a70d84497893712be22cc35e858e8493122c7c5410d803a210c44a8d2b003a2254421845308fa007444a824910b615ec3318843149e009c264806700b615bc3028c9d2f4a2a4c3938d171e8600c44d7877f182639dc1998a250c8a193c3268d270a9e467c49f8a010b524bac213868502ba04341e188cb0c8202ac4c484f5154241b42ad447d939e11f455f86bf161511f623e805b049215ec00e86f5144a12442b789850666293a37ac249003a273c23e805b0ade380490a82c70dea484c52792e10e7a0ccc4c2895f124620dc51989c917fe3a9c0cc8df3265e33fc54e8df68e7b15ec84146f5803a15ec1248491a4264cbc349908288fb15ec00e921328e1111eb758b30849300744219441003a3b6400e884311e635cc124805b0c0a33a418284910c9e19342238a251466485442f95471a960b1c1fb8427119611f45388d89173511f68f28e5308f9111e00e884310b615ec124805b11e635cc6748305138e124432285a901f64e5c326864f0c0a15bc4ce8df105921bd450f8c6d1a96107c54988950e7a2154bd28e772a7604342a784b50d0a1a3404b95fd189a111c714821d1e521b8a39eca930ade4cac199876b1fbe56fa37ac605242a217caa382c70d7e4b841999089151a232c5428d890f022e6a248c60528c23b145188c9f1ca64072182c84311e61aa436b956b0b5a502a124c01d0af63b64a384247848e092418283071f79119645288e0859300bc015858e80835b4400c401d8af60074164804120a251c438880670992210caaa8d352cfa0022020c01d059215ec37a82c90c1a1cf45188c9f10be191c2b789910bb613f443182c70bba059400e86bb08ca010439e8a331bda267451882c90c8e15bc2e4801d10b615ec30688430b1e16c4aaa802b1a6a2d545ac8b0f0f82015c88e4465805e1194031896909211cf616486470e7a21ec2bd85b12aaa2d5483487c111262d6239ec2c9003a15ec37ac7111f025552248c5b10921079e51183e2803b1bd402d801d0592191c2b7860d03ce28cc5188c9f1322217c43185db0bba13f40b282c7215216c452a8b5515121a4c4ac89851fa60ccc1fc41e78592191c43d8041217a1f04b1f40418592224c2bd90692aa9007616486f500b6191c2b7860d0dce007402087f303ce289450f8c6d12ba176c263880b00623d7c7c48e1710fe0bd455c852f0e7a233c4c28d0d17c5202e449871510861abc4e787d91b86405c3ae87931fe635941218c252971079e44987151086217c4d78767139e1f6480b88252f3e43fc12181e70ec10106323963f0b6229540208b52803b191c2b7857b0c1a5c4c405887f083e58fc00e8a1f12ba17740998bc51f81202e5188c9f2c7e00762d8801c8eff271c6db46f58af651c403384c90dea1dfcb898441138e2f0a220d471088209bca38477f8af651c403384c90efe4f04164920f144a24cc9f58f8120591dfe83182c88deb1dfc2bd806709920b2442d860d1462327c42f89af0ef61bd45fa8cd28deb51c4b89810700a61bd23bfd0a905911c26299867289431abc9a287030e120d2c0f387bb0fc63efcb8e826685930b24449840da0d25e82164cb83081a0b24bd0857b00ce1324a3884a117cd10de421889321350b26bd0941d0af610dcb1089c918da2e0c164805b00ce4f742644437af420ecc2bd909f1e1e51c438d843700b51bd60339471074e210c3578441107e0eac38c96d124de534451f443785922e0a206c05b05935e8420682c9144a2d4421b8f810e3e386c58a4437881a0b24512899d127e0e9c302856f0fe615ec421885b288a2df45e0877b0b1e1b24066826f19ca07cc02a8375089e04c2206c6050fe62d4442d8b2b2f421034a228b7d2e465bdc58a440daf4215bc2e487f310863e0438f871100121324b0986a90dae269c2d68efa8593181442f877b16fa394c5c086a90ece4e5458a83a716a2210c42b90611c3628cc43e84211ed2132213cc07b04f2210c164808f1ae610341998c00881b221c4218c93110e210c2298853004a271c20688871086202c3938e8110d65e9420f842b279222c213cc07b1ae6214c21b8279017a420a13cc887108621541d8838b099249cc8d4880b1ae603ac02d887310a61c443bf86f52c7a271c21088b1094a211c5cd8b9504f22c72423d5bf108e16e45aa48b190864e5c2d5864501f6395c44148479fbe1a6c70f92412531))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc67d408380b62de40be8b290fe6020c5bd827116ea09cc1dc840314162dc434a876923620b2c6e58c07109233840fc8201141e28344f08cf51ce6308c176898084e709cc165c08316f6223c165817d1652016c5bc839b073a2c4c57d8e3f1ed909ce13882728ca32dd402d8b7916e21a543b48c07221a372c2408ae11ad909ce59e8b7500b631bc5bc4271810621cc5bd408382fa2ca452e8e1f1cde283c2118c9f19c62cf4138916d010509c66fe815f07ee218c43092e102de1d9c3bd8b5f06ca2dc45fd81f30d52346c3719325257d020e70f82cb1ade05f45948a5d1cde283c50a8a0d0846327c7368c6d17962cf47de8e2f0ece1dec5b886a90eba1d7c1538e490106218c1f4807907c24df465c84e71766006437181c125fe09cc138845480f30a9c1508079003213749998870810729743c088bf136a2a1433185f91cae020c32882f49caf2a34290921d0031392602d8ec316f138be64f8cdd00b62de40be8b2910be17e433f87c70f9238bc309850116be3b0c042892b1c920c544004e4980b62de48fa8b71169e170c81d8afa9c5f016c5bc817d1652297445f8bad9d86232a33fc05b16f237f452e887b10fa2eb433f90210ff1387e02d8b791bfa1fcc0be8b2914ba2dd43b58e6f2362283c50a8a0d193e27847368c6d22da3d7472991751ba60fdc29d82ed0cfe2eb628087f68cff2a141e1913c8a771d143a386a109f614b47bc84d285971fcc2a782cb16f639bc50a8e6d1c9205f41658b7b14ba39bc2118b3d1c3e19fc7488a0f193e1fcc6b78e2f10c20fa429d86af175a46d472b4bad8a2e5d8229dc54f00b62de40be8b2905962dec7378d6f14ba108c59e8e1f0cfe3a447178dfd227a1f243e38a0f193e21841fb83e910be1abc7de916d141a2f2c63687f300de01b474e80970a7214ec3ae8a8f00b62de4a028ec310762a341f0809117593a76037856a9d23016c5bc8dfd0a9e2dcc23187c116e244f43b3876b16ea1aa43ae85390a1613b48788abe9cdf37f471e4e1f85962dec2a787f3142a39b470f8e4996ea46c476d4e1f9c3e2dcc1658b7b02fa29742118b3d141e327c6b786af1c5e21841f48e49038e070472b85610a2e57b272bc073145e0a8429c84ed02ae0f8a724c2cb16f6283c64f886107d22854736854f1ade116c18688009c5f1abc3f987672b1a1d7270fc2cb16f605f452e8423167a2854736854f1ade118c3e08b710fee1ffc3b3876b061a2dd4354875d0ebe142c15093891e9601ca165ce1f0fe6153c02d8b79059605f45948391111e35bc0e483af08ba036422c8321064e145c2858403167a4ea45ba8c6f909231bc82042cb82fa2ca402d8b790722223c6b7834f0806282c16592e681b3223c63e937508ae071c06c4d6f82fa35bc7174e3f911e18b43198edf0c6210547c64e3d80b621245bc4e35833230da717c05b16f2107c0be8b290cc621245068c6d179621f41998e0f83323d8461b4daba57633ea67ac88f19e928b62158a2c9a871e0465342cb96e20c3402d8b7916ee212450a8e6d10021ffc3b3877b0f8246c45bd8b7310ee1abc3af82cb1dbd33d6636917524ae2dd2678c69500b62de46fe8849141e33745b88db9193e29745ba8031135e36ac6a192c082fb37f402d8b79199a05f2370c32d0746115a128c14707c105f637087bb17862cf41fe805b16f205f467a8b7710fa107c44b8dfd109228545ff82511626383c67881c115f60e9422c425187460942707d775230a38ba370ccf516ee05f46fe805b16f221245078c9f0dc2383c1ad8cd29c5f2dcc7568b749c1f0fa49d088610ace1d9ca4646e19c1e33d45bb832d00aa0c94195805b16f237f44248a0d112e198c2b2856700324e8403981c123821b840a1842d1c79383e67a8b77064a53645a7805b16f24c746f9c5c315f537163c28a849a87364c7074cf580b62de46fe8cf516e621245068c6d1a86371420f887f0c8a2cf4215842d2b3e00626a1c05b16f205f46fe8849141a2f2c6368a0f193e198c52e83b908420cec74d86e11992066407d83a50392350c6f98b5e9b8b33d45b98845167a0d440be8cf516e638bc35783fd1e2e0d146e24e2f80b62de46fe8849142a39b45078c9f0fe629745ba91b10ed63d7472995e9227a05c415f850115b9388696589bc99eb016c5bc8dfd10922834636901319ea2cf26d9c23105b727c44de417d9b662dec16d8a0b16e221cc5ba841300b62de40be8b5f0c5a203c57d8593072e12046034db396f6282c02d84131b662dda16dcb7b14160b6a6b6c59316bd0b6e447887300ea3b2416d8d6c9b675e4c6d989989bc7378c5af46e1967a2f2c636805b16f21b8419d8a5a9c3f33c457d4dfd80b62de41c58d6f16de05f45af8dfd16260e7c57d81c900aa38d26fecd6f16de05f45af805b16f20e5c57d83a981e24eec20783a899a7334c57d4caf995e3bba1b5c36b0b2d37d60e48c651c6a4e8453780549be741144658a8a84a31eec1284de38b762bea6dbc693235e2fca6b7cb2900b60e445bc4d658d8a34a61ab88609a2f0cb4bcc4d0da412233a561cac3067a0e0267fcac3047133d66788afb2c162afa678c05b16f2334e2e18b4e96df2dbc02d903c993b1a7c451406b869601aa649c10d00f5320605382ac84df0e8c1374c498fb220a2621d26f1b892fee7608bfa838b18240e24c418932) (ReplayFast.packedGroup 6 0x311424c86db2ac928665428e9e94031adc71c49b599920cec29a800b1529241e99186d32c0d23b61498190916b004447d48718d565e5219cc339114521563d3864915192026325808110f5201e42287028f4f283c5068c9f18da230443d475ba49a064233fd38302f25b6233dc8450d5e107c5168a11044e2f3a255c6ed0de21a74255463185820c522a2c5571c89150621392d2843f0ff41a2837306de0e8c10f440b8d6e1ad43ad85430a82241cbb6434f95922f0a0adc63702b509c6332885e8107152cacc86608037006c5b7405ba802169200dc05b16f2006c3dd80830c8a37f4670417d8f024b2a041c01b01060d3c5bd8b7704e21dac5ba86310a8a1e0c3c0840b02fa2dcc3f2867a82fb37f40418b7700b62de400d87bb02fa2ca452e8cd510923384726819b142a28341fb8e6d17fe31b454288bf124e109c1e188cb0ffe27c411888a08cf71f8c00c884521151946038806f266d102e318834f16f609c40be808316ee1dec5b8876b16ea1aa420587810f06198c52e85f9157e15ec54c90f102be194403893368ca35294a51454580b62de40be8b290036020c5bb8dfd0ed62dd43bd8b710d52102c33d87810f06198c52e8afb0a8a19441f493890cfe28642bd849915321b8c0f988b5247119fe6fe805b1c9a2de22a2cafb16e21aa400d817d0cfe53cc9a182a12a7e0f8c2a2925d196919fe02d8b79271218ac50c465180b62de40be801b01062ddc6fe876b16ea1dec5b8840b0cf62bec50c805b16f205f459488b50ca119ee02d8b79083e28b466a87e316e519463548f170ca219ec24b94a326fa0a84476467b8dc6166c0f980cd22920d8419883e08ca301bc24c859b2602452406183e088474b8c00c440b9bfa2ddc02d8b7914ba2cf42118848873b001497e434f8c62020c5bb805b16f205f4594888f069e072457d839d081621dc7ee83e908062cf419a85bb16be3f849e186508817016c5bc834f03922bec3168a18869f223c318808302fa19ec205834e8cf7016c5bc867b0c5a38fc6f1467b911e1a22318c05b16f205f4594876704e22dec44786311c7a0e6c1ce8b1315f638fc2c646318ece09c45bd808316ee006c3dd817d1652283c50a8a0d0c6233747368c6d038e2f1c6568b7516e228f46e991750fd21fe4965819b05ce28fc45046318ece09c45bd888f01062ddc00d87bb142a28347368c6d0c62406c3454631911e020c5bb86331dbe2f1cb548d9516e909c60418b7700361eec0be8b291bfa016c5bc8e2b1092283c50a8a0d193e39b4636916d10c20fdc33f40838036225c04188070c622dec13885f90d0a191400d8dfd0f76016c6708b788c63201c40488970f4e33ec63e8633038e116c3458273861206bc2a5801884e337f4041876700b638ac5bc4083969e016c5bc808304e22dec318808304e6215402d872904e22dec44b88771fba159c417844b1b3509ce02d8b7904e6020c1388b7b112e19ec43b840300360c24438955f059521c6041827116f6225c21a867b10ed215600d91850382020c1388b7b0cf6366c7ee467b80b62de4318c62d231d0b2e44b8c311fb909c602d8b7916e2006c3dd86631bfa21246708a15141a2ffc636827116e61f64318427190fa066c3498de1235e26f2041c05b16f2020c5bd85c315f622c48c741f1865a07c20f3ce9b23de03f4525408383ce2dd444b801b0f76016c5bc817d165237f41388b730e1e48bc0e0808285470ccc52d42719bfa016c5bc88490d3637f400d87bb00b62de43318a15141a2ffc636947d0dd612a4670887d03360bc44de41e7912e006c3dd805b16f205f459480352eea2dec0e08dfd010721246708a0f0c8a00141518b3c803705f45948d6f01062ddc1388b7b00360b2c42a81e716ea1e3c3548e6f141e001459e8f171a221d74511807907c24df45d986e283cf39bc33d81e716e635bc0418b7700360b2c42a8b13105757e450a41e79ade020c5bb801b05962154589827116f6225c0be8b2900b62de4387922f104a209c2b3832b00e613fc59e814303ce3b9a40ec87d05da14ea33dc05b16f209c45bd8d6f01062ddc44b801b05961ec40e3845b103a0c943b38dfd1c5617e4a6c868a859709c45bd866316e22d3c165863199e22dd2165c17d165209c45bd8d6f01062ddc5b88e6f141e001459e8a15196e006c6fe88970596344431882a7054215942b39029003201cc186832d1046050c58983e103fe095c17f883b0462411a318cd111e2e2dc402d882510560c341968b130e5207fc12b86af044e1d7403c83e110764df423d870c859705f45948d6f01062ddc1388b7b169e39bc5078c9f0036275466e88970cc629743b38bbb10c2217c0e3845b065a2c4c0ff91f5215a350200dc27116f6020c5bb817d1652006c2b39389167a00145078e6e84e7137c6f9401b87d2020c5bb889704e61d9c942801b16e24aec3d8401b81062ddc6b7805b16f2006c58984df19a5006e1388b7b1bfa05f400d8b2884e70fa40418b7704e22dec6fe889700b62de4415844b1c9a17e434742719ade020c5bb8271112e0b2c31882730cf6207422d46318596020c5bb8897140236ac43b42cb81062ddc44b8c7d0c62159c3d38c47105509c644b827118fa18c42b387a70d16112c4154271912e09c41398cfb103a3d2a139c567112e4c4c7ee8823287d09c644b8a0110ee)) (q (ReplayFast.packedGroup 6 0x19c0128889080641f40a941118222047c4498715200e4e0208fd2130223231c588802516ce019c00d8b6900ae09e444a927320fa2c9c5b18333147a01661f58695069a272202bcb4d079a2d845b48025138e2d9c033801b2dba40cc43d807b146a359c7369630807b222444a807b26be2d82012c057004a00f43888f66807b015c0128d730609009602b8279021a01644638057112a015c13c810d00b22d8c0b98b65007a1f8c3f2811124e6006402b8279021a0164588806702ea2da43bd8025164e20841c6917907d228b40e091c308b60cbc03895fd2659044602c805704f204340b98b65007a1f943f1801916c62c44033817516d21dec35782f72aee2c9c410838d22f20fa451690c8807b016402b8279021a05cc5b286af16c6210c01e82a9054e0bfc08f870500b2019c02b817505ee0a9c13c810d16222da43bd86af108655dc5938821071a45e41f4956b107e12bc1eb94bd003100f602b8279021a01645b18b1100ce05cc5b2817516d21dec3578a59004a1d7c3b287570a224cd45f087b921b20acc16b8b4d044e068c1c681ff22f200f41fb8af90096044412d92310d8a263448841a380ae09e4086805910862f9c59341758d5e210c3ec88910e2a5d7438184770e0905ce02b8279021a009402c8fa711222d8c2318b11287629649398b2720d220845a68333071a216457c83f707ea012c088901919b2243c07f8c39153a4bda02bc05900ce006c0d1807b021a29645b088c716220f6402b8b6302ea1a4c593882106660e3464a885907ee0fd45fe8cdd193e338c185899318be4af42bb88bf00c6226c4b48bd70b7e123a02bc3d90dce068c03d810d00b2231c42186a902e6015c3dd87c10ebe28045b482a1159e08748064057834601ec0868059118e0f64a1d8b1114b2019c00d96dd10f628cc5188ded07ba1c6c3788df716d220c402b43dd90865a3c0d1807b021a016446383d90dce05cc35486dd0dbe210c7b48d1b07ba08721ecc1a300f6043402c88c716c2019c7ad801b10862d94b6e83d90e22128429f87bb1c2e1d9c7fa8475134d14fe38886af108639ec6c1847785fe4cd43b243d980b2019c0d1807b021a2d94b6e8b6100362d8c23b83d91402592c3b38b3d14610f6602c81a300f604345b28b63118e0f6404982430d5e01640d1807b021a2d84033801b108655ac9ed84778f761f6470b877b16d10f6635781a300f6043402c88c700ce210cab584b11c224e5c04b909682eb068c03d810d00b2231c033834507fa34e49e991932eda0f7c4bb80f702ea055ca5b80e28347068c6b3427391c6331a0d1cd3f10862f945e381a3107e2f1c444921902f21e5c5f2885308ee1d441f1830904e61d3c9be805907b21fba23bd37d1a7e2f9402c8889243218e45e381790a3a068c42193db08ed147617f93f307c511de02c8889243218e43cb885310863eba1ecc4b12cde5b6a139c54b0a924e5a0d1c83d0ea5047e42191fd0e05020e2a5853f0d0d016602c827310864574041811f028e068a08fcd7100da01bc421849708ea3dbc2d585a50fce03bc9dd810923a9020e08f884322ba016413983d900e65d2423b808303474df4705956a8107210c8ae811f07b201ccba4847700b23c3435a849309c20d142c98feb1a5a56b499f9301268612c400c810919ae068c041969300aa0ecc097447781823c3435a84e11cfd0f7641e937d08ee54fa1ecc84304e6047c1ff83d185420f7c1f1883d26fa54fc5ea847b0e15047e421805904e61d3436887511aea3814ab583e307a201cc5e38bbb233a0b5c08f83d90b32452405e8f370bce335c6e695f287b3210c23a80bd0b4a179c79b411f9086164c2cb8475229216ac08f95f287a301b4932809080b309cc4218fbd00b20a8415383d907ba20f49be83d10dae1b440398d7108ea1694a6c851c8daf1d745d984e12e1114769c988430a3a124c5558bb30dae01cc449859702fe214440c8d068a3b164c6bd851d0a1e1d7236bd3931086124c5558bb300e6224c602881910a10f7642182731f7a3c3441f86af07ba531426d43dd84e60f741f080590542061403985190b32016442182731f7a0a841ee83e1030a01cc28c883f0d5e3c349d780e5017d0f7602c884304e63ef478682a1028e0304ba4807287b30a9c150818d2ae64dac00c8543234236441ee8f0c80b309cc7de884300b20f6441e964f26f90f6678680f907cd01661398fbd10860f6402c8f0d01820f9a02cc059107a4df49d5876480b309cc42192650dae01cc2a382dd178e2eec8ce83df07c620f490580590b55151e9c48d1087b3151c1ec86d78a3a143c3b043d984e6151c932939327120f7c688937d17760f622a3c8430b3653dc71943d995561662139c84304e60f6469f883f1e1a346c060881284e7210c8ae827289cf385ca2242738a8e4e4c03d8a2d169e006c4218f0d0d6a139c1eb87650ec63b5c3dd82730fb614fc3b386d71c2e511444a94268a8f28b442189a72ad6204cad88cd70a8e210cac34b4f945a59ac274862126d617dc9c482a104e60f9441e947696930394095406b8d6e01aa59ecc9f1e49101e20392968eff17fc323877e9653484c05e43eb87d63402589cf7300e51d4e35a8753028e0f9206ec0dd06c52bee323801b0c8a100c43a96770be12b862648b48957f13442658caa94bb0ca416f46db8b36) (q (ReplayFast.packedGroup 6 0x2f64218eb100cd00f603388431d62019c42191e901d6041c03d803d021a2d8c3bd80bd079a2d84033801d0992390c4e384411f52348c427403d81d6041c05e806703d60074085807b021a29645b081532cfa0eac3888b1128e22d9400d96dd0f82213c01e8155946628c43c08ded228a0f020a9d06901d5042e17b806681d74e0405ed27300cf00740758279017a0434085889500ce3c4ca9b40eb81d6019a085c10b2426019a085c0bd10a601ec0868b2700ce331400e8305099103d6179845c817f46346e040bd817e019c73c80bd01d7007426497ad001102fe033801d09921c4476c96fd0011019e00e84c9108602fc77e80671cb60022033c067017e51c44218efd003a13240758619001103ae033815328e102fe033801d017e042cab480eb1e621794b5b40eb80ce007412780eb00f61324962815514622aca05fc06728e2210c0858d5b01ea4f941d980be82170074421810a849f019c00e88430c8a55a4085d1b72dfa33a2033c0670216210caaa83b3049e58d421b826c849f019c331810b108655541d98c7b049e00742648bf52b1d09b6127810b003a54da085c0670cc6006c00e84c91086042ca85807b21964c84967410b803a019c331801b0c8e132442180bf09b63fc47c9851901f654ec24e9635021601ec86592ce8217007426484211086214c9c98c7b138e0e2cac5888280cf093c0338b610216007426488432a1646dc695889300121c7ca22410b803a1324210810b1656210c57e80bf09b60e3c7f8859101f6047c1c19635127a25040028bff00f64e4cb454067849e09b40338b6484db093c033826d04f2216c44a801d10861fcc16b8ca92a6d09b6127801d099209e459383ef10862da447989cf16c621645884067912a007426488431a1e34ac7038067076202fc8d4862b1f0e125c1e795d0849f043413c807b111210320f5c01d0992210c1278b4d021a01ec13c885301d62d6400d97a704da0f5c59283d916aa1f0400490032f0607aa1ecc01d09920f5c1278b4d021a09e403d945f00110f5e1278b4d021a01ec17bc8891086339216bc07b021a563a127ca5510860bdc5a8824f09e60e9c8f48b5910ae01ec16b8b552dfe1f04b1a8b0f069a21ec5198a31146a37b473691450a8a0e3400d83c18bfe264464f801d099245bc88388c318c62ad42ee83c106162b421c6c3a7197603cc421885728425cc407a434d8c8a191c367801a85af210c12783a7035b215c7e5871905ae3c2c0d6424f85ee210c592834d1112224c1c68857003a132412793c119650e3600e84c9164a0d34444807b000a28c449e838b0a6d0d3600e84c9164a0bdc68783058762093a17bc01d0992210c13c927318b646a45928af708420e3c63342d7803a13244218d2b276652aa156cad10345088669d8b5883d71a4c5a941a38c0217f42ef418da89619bca1841758e8a3f3c3a14153803a57ba088c83d0de9023e0028a308113192445740678b2e164ca6e84da80b3012c8b4405783c25a1201cc8a70521009695784da803b007401c889301110076012801d0072214c03d8031021a016402b8ebb00ce07ac5af8a5916ce2d945888b631c2e37dc5b089d724e62ee459340898072007402c90690d7100e600e8059007222246d74039803a016403d810d2b1e007405e8059003a511401294a10f5e01ec4e380571086022400d808f020e46dcb05817518e200e496285f926d60e342cc83331a4e217c15980cd085228945138a9f127e39b41fb815d0aa5023e0c6808f00b2210c26d96532be21974516408f80b2210c1a2937d184216ac23a80be811300944e3807b00620164273405790863bf402b96f500f6016400e873d004a00c44e3852509ce006a02bc8c7021a01ec13c863913590076044801d118e398c649401d8112019c02c802502a600740a981110112019c00d8059004a210c4e380570ade043403d808f080622244358d672c2619fc20f842b0c8e5a3c4418e8b14620f94198968d1406360202bc1530112015a0a9c08900ce006c02c8025108609e408688f316ce2d94a3d8b1116d207ac4238df6803b214c03d801d2dba3e3a088cd73295201ec4218d35021a022402c8b65287601640868b65004a2d9c03396dd1c05030691b8f4481130224011849721e235c40608d7302a604446568d6682a7166403886d117d104464218059004a18fc1d980f48183022424b85991ae21aac4218e0526010226421968f01824df402c80251086044407d92372b624c442cc8597011201b43128637030a18bc00d807b1ea6025c15683e3083e5b24b1a81531c0e10f442b415380b2009438d89c710fa28cc6f88ded2a02385c99583330d7e0e0a044c1112b62054c2cc937d10862134421808919365cca0a9c111246e56c42cb859926fa0164012884323da03d4af8843d1c0d044602c88432a45030602c811101820314ba6411190865a3a02cc05902a65eb4645811080b339e402c4175908611cc8db405980b2006c0a997ad02223a0411080250ede1ebc0c685eb023e45246738c4b28621bdc258936b1c82164a02cc02502ea054cbd681a300f61dfc5c08b8316562c545be962f066601620d1c1111d025eb4421886b295235ac21593c924f905d676c8b29022105ce4908c1482a704441a283fd074e3aa460e411fae92291c2cc41118222043403d885304f2) (ReplayFast.packedGroup 6 0xf9a3c6c06313d61e3254ec1550a6e0f3cb05833305ed29ee310862500e6086c750829d2a4221c40464a5d8e1e297253ac4c70bd9083e0bc801f041e298e313807294bb3ab413c4a47911a3ae24e7c88d0806273c93888770fbe50ca522c65f0cba0062508c9c9186a0c7a4fac695253121b6437886d0c4e31f24e7c88d2b6d26664cc89c7876e26b62d8831e93331aec498847319460c124b3c98d12ce164a4c6c5ed2a4a006a4b3d07312ce56bc2f849778d6655b24b9cab51185176641a85d907950ab63a585db051e15d41564969932225248ac81372aa124ee2e9929892630ec41d3876904e9247e1d8876b074d0ca638e83292982209c48f821714b9247e18182b0921f2644a2b8a03067e2afc05c48f38b4a269c878847b0c7e4d0a45cc6050ade327c4c892dc915f585426f85dc91430ebc22f81810255221e1d88279110e24ea088c6a7022122663fc85030ffd0c6645083188daf1ad436b4001866e000205cc835017116b625885ac86d31ad41b4486980da21a2428c06d10a101ee500807a80071dac00148958d62358a3f7c84517bd1ef641d8c0c8ea71aa4bc7472d907a1fba35cc8450ea51986422872c8c7f01b481545c98b9218fa320c5c90cc118ee2e486408beb172431d401f8b92007a0abc5c902ad13c62e484f089db1724276401b8bea006a2f6c5ed003517c62f8801a81f303e400d41498292006a2f2c5e500351396272801a8c43188400d46258c4a006a314c629003517a62f4801a828b051400d414b8296006a0a8c1510035188e311801a8c4f189c00d465f8cbe006a32bc6570035195632a801a8ca7194c00d461f8c3e006a30ec61d0035186e30d801a8c33186400d44e989d2006a32ec65d003513ae275801a89c7138c00d42e98ed61ef42ac87f713f227846c389f718da21ec3258ac70d72514c17482b914c639da449c6b1108a008c25893448afb14542be4029805222e242cc46310b122463de8f40800300045eb42a387220a8a074c42701d116b635a85ac9113499c605486bab22368a16ac89705a91d0603787408adb40142b64869830a480a42bcda705ed214e357925090a30b74b02484fa84a0d32426c8452f0d211e38e96568db7106436d446b874a11aa421c02b10d1027e283809e9033223c98b481387465b4a403c02f17a11fbe3538a7a8fcf00b457647b780e245f23bfc3a51be91dbe35a8d2c8ea71ac49ed4751805a30f23a7c34512ed08ee049823a8e9b4a145d8473d907a5cda396c6af142111e628684788e570e8cb66472988564dea1a5c6af199509ae357826a80f30aa403c415b8696056a0eac2c503a916163cd85848e4f1ab46f74723908a24c238fccfb0f6d1c6e35396a28e3340d418f4715aace09d2388cdfb06091c2ea1e83b08e0748b457046f7a3160ec237ad57515c11b3e76982748d7f3edc1e046b98b7a0eca33fc475286919be7e483c08bdf17bc00d46398b7a2caa2fbc5f7003518de1d383b724220c7a300c3251051019e91b80668bfb1abc403408f811e3e2200ec01d220917ae00e8be28bcf007470645dd803a357a2d5c01d1ba1167e00e8dbc8a7f00743914537803a25ca009c01d0025149600e891e89e700748b244e7803a5d5226dc01d1331132600e8bd8895f0074b5e44a1803a5aaa23bc01d2cc511ce00e9308888300742cf4437803a51ba206c01d29f90fae00e93ec87bb0074a6943d9803a555a1ebc01d29210f3e00e8f08879b00747f643c1803a2c7a1dbc01d17090ece00e8a74876300745ce43ab803a0eda1d3c01d17410e3600e8898869b00745d2431f803a2d6a182c01d16d50bde00e8b3485e7007458342d7803a1caa13cc01d172d09d600e8b8e84db0074396424f803a1ca2116ccdd0b26120485341eb84fe0ebc02941ad841656920aac01d1ab102e62ed85e1032a02e20a9cb370bfe2caa09cc08d2a623bba08fc13f0bbd043691b85ae821700746f68ccf10922f62075cebb1092283c4f0874516362e2c7428b30817b4df4116407b8ebe01e43ae406781c2032a01ec8ab13e9009606680ef195a21d42c881192b99007607580bd1086019c01e91b3074e07ac00e84c910ae47a403d810b16fe2e542ac80251cd20e346ad8b890ef63d5c08f808d1c861eec09c402581d6042c4218067007a46cc5bf81eb003600940868ba92dd90096085884300ce00f48f491b31e6e0092086c10b01d6210c033803d23d201ec05e8b9523662dfc0f583a710ae40cc5c9801d021a573c2c887272232204c5d595e5267904364218067007a46cc075810b16fe07ac95796ec8217019c01e83a7108606b2083d13f0ec103ae05e884300ce46cc0f5801d09921b9c075824d02161c9c083834d1706386c5199012820f041c05e884300ce46cc0f59429017a07ac075824d0dce042c3938067108646cc08387c110f628cc2df8e1a8217210c75f8066820f210c03383a70216215c05e80eb049a1b9c393831f1086019c8d9810d15fa29143e0807b020e0d3400d887b02aa385a086c0eb049a1b9c05e803d00ce210c8db8f7f0e4d03ae373884300ce00f48d983a701d633948f48857021a03c4b9d974900aa09d49d0880e821b02f40338af10756516a083c0bd007a019c4218e69071a516a075c84300ce46cc0f580eb0b7e2c52075c84300ce1b9c08580bd236607ac1d585bf2889)))) (q (q (ReplayFast.packedGroup 6 0x4ec139c34f117d044e42d800f0882225c3f9853715c2039c18283b107661d9c35d886d0ade1084356811305e6072415d854909ea14242838fdd10320e2c13987390ca32614519865084e710842b783b320ca0f2c09e813b178628cc518899d1be24264a2b858f0706227c13942bb8ece0acc16382bb1dbe0f1416589490c8a4a22089cae1001e10843b38441112e216c43686bb0fe614dc073830507620ecc089854905660b1c15d8edf078a5e2c4a582f712662aea089c767001e11043568ae10842039c182889710da15bc29b84f50a12141c7ee8c7d1dbe0ca41e08393178628cc4ce8df10b1e044c1c146ad8f76007438793128ca31cd45e145498ade1e3430381370692252c4d583cb0e761782220c00f1262247c505834c869315bc84c89850d461ce439b8ad12ef50c0e4a58a33078e0f1409d81370e6a0a3445f88830c9a232a0f6c6530b51039e3e5800f0ece039c48f834d0c5a4f0c7ee40e78f96003c32887670f96039c0078303069221c437181ed0dc90d2616c951927390c0e72e8279112e0c0c17981190efe24dc37182f70782177419981f30392164c2cc9343019a54ac1b0841f125e2f2c5f743039cba09e41d8810f0b3235c4066896b0b160bdc7a28333071e1b8c42381f307820d8461d8eac81cf1f2c00787670692039a082c1c70d11039e24c810504f2125c44b83b1003a039c18383c104623ab44ee8bff1d4e28d418186cd0a921b4c03982df0d5a164422082f70bba0ccc5f78823883e116c22b81c907551ab644b86ad038207241798393202a2b8414c9029003220344ad86848da7071c31786ad88b61a2420f8c7e8a93225c195882326864aec7d643038932125c36f86ad06060cac9a1901100e50c0e44b882729960c24181845b05be52b2183c897126e1c741968ddf00a6532c183827e81cf126444b86d90da6039c1968ddf108e532c1848f4a81cf1b4c36c81f304f2126424b889707620f041188ead13ba245c073882729960c2422d8457038e072498a83aa81cf0c34195825700e60e2c07385dc820b126424b88970d4e1c3c91781c10a9218bc9a18591108e4c5419594c100aa117c08283aa8a9348bc0e08897291e1a221a4c3b1001e1f2c24c8349069a4e249d08ae105ee001451885490e622f0a2a4c49906920d349d082f727122b840028a3113ae24f444b87671f12191447f80fb0b52169c42284a504f231446d885491bbe0f0247fc2f7112e4be474d8227071617741c7871d065a330417947cb801e1d9c23992531261095638e832d04aa1b723b6cba9092e49bc5d492af0a3217247e281790426019a390c84526891c1e2fb85f10a1e5b7a355d37d0032303c0538aaa850326b41824251a6fa09420f5c32d03d60a02300ca450be1106619682750e261a9c1a6888d2cd10bb638986a70fc208fc1918707105219fc36e41e18e3a0a2a0c5c71d105e532c413830906060f8c1ef814b107a35e44234057878209e4a4f83b0801f05544cc827507621d9c0c5834d123e003c5708057003a09e41a681e102460e7417b41e1a0120f020eec4211d99015e570834d1caa1c3c156805708920cb417b800514621c3c3538d47204a44c441440579dce2b8402b82130011015e570870f0d4e2114156934528120022007c18b069a247c4cc82750ece003c3538e550e1e3b9c9c482ad108a351c5169025039a015c773870f29820784607807302860f8a02bc845268a0774049814d00ae0f8a0eed1850c024f220e6d37d0e1e1a9c423828b04a1003e0c5834d123e266413a8a9d076e0ec400e81cd04f20d343bb87790ece003c0ee83c0801f09e434d83b90af60ecc3b381230e3a0bdc156937d001e0a2c05580f9083228cc51882ed1309106643d92330c8a107c2f883e10c424e22176c69b0eee1de464f89e11ee2362445489190af211bc2368c8485171ab4765400f85ee1ddc3bc857b07661d9c4eb8c9f14063dc41458d890016003c47e41dd8d360d341768bff124615ec1d9828b0016003c0ee428b97fe28d443d864b158e48cc4eb89e10d360ee4145803908de1d2a176c69b1bed0a2e34d83b90766275c5ff8c9f13c228d443d9233158e191432580390e96367c26389830bda018c53d8f7105ed00e6176803883bb1a6c2bc88b511fe25fc11591451c06275c325864913c20a2c54641cd84f21a6c1a683b71e3228cc5188ded14060c2c2bb81cd1bee0f020e6c2791e3228c464f827507661d9c091871d05ee3dc46c4889b039a0774156937d08320c7c2df8f4505e61b7407284990b2e58340654419a46e298c17942ad8d56125c36e41dd80e201b410b8847063e21c47a292370b7e0bca0c5c99904ea0ec454e83b70ece0774201927f10ea22342fc84191dc2188c0ad83a70dfe191c3b6818b28c228cc6f682ad042e0c7c43885590b7e33b417981b301ca0ebc36042ad84f20e9c1d8946b0781062e1db864705660bdc1d985d9063e17742ac887b19da28cc4998df1031616fc62e96b502d22fea0eec1dd133209d43b3872110e90776570899904ea0ec454e8ee108320bdc3b382ad04f204d42ec81dd0781176635387131e8d0ab61db86230c8e3b8415985f907661a6c3e58ca3074e1db46e98a31129226444f082ad13261cec21085d88db703c436d4a638b7e0c7a483c71d0432347448386e48c5318a45314aab81f2) (ReplayFast.packedGroup 6 0x1a1c2b5853901061d82379c3ff08024cda25dc4bb0de11b9675283628da7192c32488790ffe0b0481086cd947e0c62356c4e30bd90b2e44b8c7d082e100c67d90490ace52149eb974305951a2e2db87108cff164c0e4888f282519460498097108a55fa23ed4d9108a00fc2a641a5821206f4a3281a50cbe06c2228ce3708f911060de91848737223c76f868e86e7052c00d435b972a1dac5cc434386a20e6c3374341811a4a443938297266d0c8e30e85ec86071c741918826857703e42f8425b8cfe39720f8d28115c1075e1a08342830b1ac4258847e822712d462888710b32086c98040e78c36187c0394057912e07c2007c00f0ece039c0898185069e282c1a6891f0606015c1fe81d70576114412d42bb8c36187c934818a84b70bcc0eb8441245e342c1e0827904620ec418f947d13ba245c1c1830d0575075e68583c107fa0d141d8870f0a1a09e418f89dd0462245c0eb835b00de01c422882f300960e4c12d81f306e603dc2ca920088a30ff444b81c9074a0ed41eaca2d08b10e0e025839304b90d6e38781d7112e0aec195832500e611040e383b500310aee1fe835b09b5075e1fe8345112e186c30f80730656086c1ad94ff07aa03dc94d902929e21fc44ad85f680af003c0898185069e282c1a6891f112e0c0c1d8876705ee0ccc2b880570c36187c9c480730656062c387871d04f20f0411888231805062e44b8eff105e28b4a1f405785ee06140078113069e282c1a6830307621de448f83b901ce0c141d9876700ae107c1c182bb05e62aec49a8bff13ca11040c581c70a1a48bc13c869b08a2194c2f885ed03ae22dc37984a50b5e20e4a828f208a1b1c74356418b8882225c1da818b00324e241928cfd08ba1c741d54441912e195c97142bb912e07241da82bb0392225c1928d9b13610ed62b286550d150e0e0c280570852109c20f82f7001e044c1a78a0b069a247c44b80e707620ecc3b383e907ee362446585210316072495282bb8032073e0a886570be1062e44b818b00320aec0e083ab08b1062e192845707560bb40c540578ece003c089834f030a282c1a6891f0ae20bdc199830307621de407383050766110428683e907ee21f46d48d89146637c46f69099070603ec02b82f31bf203f40e7889a80af225c1d881c9126e0f0402b8a5d245e054432b83b48ae30bdc44b85dd071e1c7419682f31dfe28b426f450d8666225c505834d0ef21d9c2208abb05e60724239c6530d1111061dc83b3126a24bc4f28c6d1796220c1c083830c8a03ec0eb895f0d3609e4387922f02a207041dac42d0361075e41885730ae217b4263874b05d6075c1da434f830a044c007876708e624c430e8a4686933c6c552430785c20a420c2c113030a0d3400787670806223c437418581ce0c142b781130772003c1d883b30ece00c448f87790c0a06141e083071b1223a41a48441038248bc1a74441801e0c1c1d883b30ef2247c073811307720c142b780310c0a06141e08d8911d20d243b38441245e216ca4784db085a024c44b931d0ace1a24434863a88830ec41dc856f0c0a0f041d9834f84f208c448789d71b310d261d9870f14ba09e448789d6860f0c0c48f800f112e06141e080e7060a0ec442d856f02261d9c0af830704f21a6c1a480730ace0d3c648831f06660bdc2dc83fd05e64a94a6c931c878f16e4179434982be01c4195863b06920d3e0e484da8693225c4d8975b299640a400c880d12b61a2a183c15f123e003c44b803102261d9c387922f03820c1c5298072860f003c48f80310ece1c3c91781c1112e3974a4797448607247c007889700620ec41d987670f760074387922f104e20940c4832b0ace2b24039815f1b11061648f80310e3a039c089800f0ece061435382ed1a8e006415dc71d112e0cb40e08cfd2eb5061648f80310e3a044c0078767112e0cb467e94cb27124a9418381c72ca9044e1d88113069a1ddc3bc853715c2039c18283b308420614302834914660c0c1f98bc31f1233246c487d10c9e232a0c2c113069a11cc220853715c2039c00783b10ece061415d870f245e0d3c35086a30e621ce4353870f08422f0c18283b30ece28cc518899d12920f2c1e2816510ba1b746c48481113602bc2c7434f83120ecc41b8985129e28cc328842107960f140b2834f1b110b6684584da857706145708421076214dc7e8827883bb4e842b3931c830b003c07383050ca620c4570842102260d3423984410a6e0ec41d98767030a0aec41c884504f2007416c85ed0be2131c09981dd078e057c6c48aa5051e0f2c4f3874a878f43741e341dd8ace143498e86dd05e61c741e0839303b90f1e23d85a685b3108430d861f00e6211c19583c105b22fbc565838b2f320bca16cc93d128200145ff82f714ba597215dc653057617dc2f8861b08f6169215dc653112e0aec0e3861f0d1106163298ae10842225c1d883e9030a04cc0bb90dd078e252c6f685a90ca620e416c85670c36506c68f85ed2a0a0f0452e86dc85b301cc42382d90d9906163298ae1069a0ec42fb85f10c3606149d0847b083a0bdc16c800513ae169441c88470d9b30a4356ca5d078115261c782f288f711ec7f442bba1ba16a2089c00f0882225c29b8ae101ce0c141d88767022609d4279886d084215bc4c28a33106e253c3ba8773076619441e583c502ca)) (q (ReplayFast.packedGroup 6 0x2cac0e492c50f5e1abc3dd85b70e2200fc47f80dd143e31b40bb86192bca18ac3e58677289612c42768a8e82ef487434380190c8a08fc7c486b91e862c8a06ec03f0ece217c2fc921d003208fc35c926281b316f49dd8b2a81771c6406c871101760e44b0a817701ba1ec2144c6250b2d05de2ee80bb072205dc2f380d90e2258543bc838b2d2218e40e482890f5a1eac2b5839a8513072459b965f00062cbc38986a7266e0c9c16e95f51b1e115411e8497014a06ac5a4417781b21c4405d83912c2a467438c80dd8b7a24c459540d98fa202ee3bc86bb0bba0e2c17b8333071e0bcc06c832d0f421ec43d1878f069a070c3c685e702be0bcc1d98767049a05dc5168ae1000a0fbc9878ddb228228c47918a25032a0a24147828d10fa332449988cb151a1cfc46d8901130a081455480bb01b905de0e1832d0ece115422e83e9080220144308f2315c2287c322914118da256c143887d0032472c00e40d985ee0e3c17983330ef21d9c2ee838b074e03641a68417076e0e340bb81bd038600648ce83210bce1bfc70b83d5143e31b47af8dd30a361914b1c874d0a2217b21eac34d10c20fac1f48a2d08ad05de06c8417071a0d3417b87790ece0e2c0bb8a31193e00144308ae107d20f520bbc0d9082e0e341db834d074e0bdc19987790ece17741c58f5f02ee0c8400c851b0e9a11644f3842115c210049c4919d0a22179c37f8dd31c2e19144bf49e7876e45d443f83b10c8a191c8ce8867828a17c228dc767083e28b48ba887f10fa332457083b10c8e1f244628a8d07de4c3c6ed9141233a23bc48d8a25150e057c499907506c505de1db845f08ba4a1416e841f145a21fc20e86450c8e05dc2f8441781b20d341d382f7071e0bcc3bc87670bba0e2c0e4841700320c8440c8a3110ce115420f851a90cf0e2c3b382f701b20d341c782f303921de420b80190bba0c8440c8a31074e219c57084210a35219e06c8767069a4a141c582f7071e0bcc0e48779082e00642ee8321103228c41d384012712467428b89e70bcd206664f800510c22b841f4842b08a9146e43f887d0c8a1eec3e08818882f0bdc1c782f3039203641a683a706661de43b385dd049a062420b851b07d221845128a1f1be231b44338799233a4e240bb8ae10842450443f90452026332432288cf0362242c07d924d0711219e06c8767069a146c1f48861143e31b416e928505ee0e3c17981c9074e179c3da8dd30a2e3df228dc5dd0ef20bdc1c782f3074e03641a6841703921d9c1c593ef10ce467403985e71c52145c28d89e71462327c1f581cf1c02164c18249e79efa374a433c38b05ee0e3c1798779012653649d687c2882f107c51681af15c20014518887d20261eec40c40d985ee0e3c17987790bba0e2c65687ab082e036444786332bd60c8400c856b147503663cb80d9083e1bfc1d38767076e21f451a8e6d1b820c7a06cc7970bce0bdc1c782f3195a070c37f84170f560e9c2ee838b01b211541db830d10ce156418f4999a08221ec57d8ae090cf1d9c3fe88671c4d256e0de8e8d02120b74a7581b091ff145c2b547cb864e0b74af5477991fe0c7c47f82f7071e1de41d387cb0cc61d9c1c5895b233a1e5c1a6838d1332191432384e90bee05e42f649998ab2057c29089990f92279c42f8a1f145231b44e18f5f1407027433949e78bf217fc27483730036521479949999c2e38c443d84e90bf228c4002837315c1256e3e5877911fe0e9c17b838f0716179c37f895b069a0ba413c85dd11fe0bdc1c7882305e525fe20f874d0bd9256e1d3855905e61d9c65681c310ce321c43e4867995a105c3d58767083e10843c6845915c20c3443387fd15f65e1247fd0010f971de43e5961507225a445958a0b166e23fc498919d0bce000c01f8b2e926301b4aee490f8fa21c4247fc7110f961f462db87188f971de42ee838b074e0bdc1db838f05e607243e88cad233a0d342f386ff121e09e43e5871111fe24c40398e290ac21a1a498c69b0ece01c4193878d1a4e393c2fc860514e91f2e8ce86ff195a0d340e483a70ece4cdc36883270f961b543c6948b0b251f2e13c81c900e20c9cafa878d0f96089c3228e02921f1de48ce86ff0bce32b41a682f7071e0bcc0e483a7012e02543b385dd07161c4c4878071064e57d416e878d047a1154693842f0bf240ec2fc85dd0e261c4447f8605278a0aea487d19d0bce32b41a6877905ee0e3c17981c9074e01cc71485610a36164c388868711ff191432a86051ea11f461db8779074e1d9c037806d0fa20c3450587b50bba0edc505834d05ee0e3c179882304f21f0439b87fb0e2238048508a2690471c4c2598ba690331ce413c47d185ee0e3c17985dd0fa2223c3f8c41714391f46037806d0ef20e9c3b387b5069a0e2c03782f7071e0bcc0e4878d0bba19643e587e30e711f2e0e482790f8221f48278d268ef31d9c2ee838b065a1c743d087b10f461e3c3bc87cb05ee0edc1c782d505e51f2e2ee832d071658541c882d516551de62f385dd0e3a0cb4800838b05ee0d341c782f303861de43c6865d0e9609e400e92330d36349c5188e4f0bf2001426385ef02962b823c6c41f084211549c48ae08ef3385c3a5801c8eef13a43ae474b8d4e351a39dc073029617c239cc7130e4621149fa823d1a911cde073873589d21cc632a85ec8107) (q (ReplayFast.packedGroup 6 0x1c422a6c54d28f917162ee808307d20e2c05f832d2f32471a2a6c37910f90c0e7d282cf10721ad46a442cf8eba26ec271807281070e4414685dd0722019404187bb059e4c7c86990d5017e211401f834b07890b3e1c887190b7a2cac48780bf010617741c8854d0e2e492419683030f7601941c581c9291a5e6463285652a9201cc16787612232164c30c84ed0d6a2f822a6c3030e2a020c4878391149a019405f969121a643543e487c70e3218e43319603166e1dec4308a25143e31b44a38845007e0f1492291a9164610847758f89032b06545468c37027a175c5508984878b53642a64303810617741c883030e3a1c4c86a4303921e020c1c885dd00ca02fc156828b01ca0c0c86a85d901b3036438c430380ca177404187bb065a209c44b91c6853f0ab414582ba81070e44146838b0bba0e444878549166e02fc0e4829f06065a4404194d912620f1214fd343064e1712041c0bf03920194343854f1dea1dec99587150ff643c42cb807101ca0a7c04145c58bf24d0c6bf92fb1646107c1ff8454878b02fc0e48391121e152459b838b078a17e49a18d7f0e522c8a1e2c90f0722152459b80bf03920c0cb48838b078a01c43fd87150ef621842b5cef5143e153c20ecc6d194a1a1a1e2c2e1012e2934039856b05661ca434391a91646191432984211f1235fc791860b0c1228c445f894912323bac1e28adb12750c0e48785490bba0e4459b8065017e0e2c19691c7115e225c0e49799083e31949c492fb10fa17e451895490b261a2464f841d29b221841678309060600c488c87608a930e4403280bf0e3216f459581c9111e18b428bc59328263f7223bc5d90e263b8460042718ab218c490840bb911e187443b4065817e177403280bb0e320e441388b2b112e1f2c23b868a84e3400405d41e58d861b2434c82c30fcd02ee0f283b7063e02ec06ec5b10e2102ee2ee80bf00ca05dc0f283b7069a0bdc1c580bb065a1d9c06e87931776070c077878d04e23c8c43f83e907de28c45708b3d0c4a0382138c6450c8e1894af385ec81bb177405f806502ee07941db80dd069a02ec17b83b30e2a1d9c2f38f8b13922fc449f8c6d144e309c138887a83cb03742ee80bf00ca0bdc199838b01761c5444b87cb08ee1c441969799250a225c26f81c90ece366c40d868f271206bc2b28817085e029413e936503ca194432982790ade1a4c874447783923194498807281bb0e2c2ee80bf0176019419684810942037444b81c92f321f2c63292851ff201ca20bc845174e01142d442418e2e211444a8d472afd05de1968cfb111a1fc206ec0bf00ca120405d838b0bba0cb425080dd069a0edc3b381770f262eec0e180ef0f1a16742fc862510be191c8904177890202ec18f84a1097202fc03280dd069a02ec27985e705ee1c543b385dd07160e3c4eb8a3118ea09e438b8845112a2e9c6a38baf0962011400c85a90f861914072887b047a322206ec9a10b2502feb0a854905ed019605d87150ece177406e82f7074e0c7c0bb85e70f5e1bfc279818700ca0edc2ac80be82ef177405d80dd063e0bdc38a876702ee12042508477097e05641a6843704820edc8918159069a0bdc19983a70ece09344fc8a311b82200496c8f5f0f8e1d344658a25124a24cc18c82b307ea080420b4241869a0e9c0878767049a0e2c33186e5007e171441888ff134a0e3c49689f9146220041208319056657920bbc0bb01ba0c7c1d382f70e2a1d9c2ee824d0e8220c4349827902ee0edc2ac85b1060a05641a6873f25b23d7c28d89f91b821d3440087c7144a232c49f89250a2e1b2228dccdd0a351cfe5198a31127e146e64f8d290d9105de39780bb01ba0e9c17b87150ece17741c581c902ee0d343728711007e23fc28d873f2bca28c43438c9f1c02194a39fc6e52cde05dc1a681c90e5e0e9c47f851b2bca1ee434385110c8a06147c4873e8dcb05dc1a681c90e5e1b941d347418176037418f82f706660e9c38a87670bba09341c586c313922fc466e8c6d144e27e496c874d076e07240bb834d086e43a401f88ff0e811d361d382f7076615642d88801060a05641a689d5257a3dc457440bfaf22370405f89fb13f227dc0fc8201127e278463686c30e8a4f1c4c08dd282ef07240bb8186848300fc0e4921d0d0e167400c8645064208fc43f87ef083e0904072474190621b0c6c68bf10bf2289c90e8c2b10c2006457083e9064228b422a473f9e862b8233bc67700311b9601f851b0da21ee233bd38f04d5146e3b382b300e20c9c16e84550f1a28b4570800507de30ac6ed914114623c8c51292d91992065475788a7052505de3cf817680cb1d9c3e492d9146228d44f08e6d1b821fe41db830d05c6223c61195eb00ca0ec228bc2010631105eaf286e487d71f2418a41878392061c3d743d583f226021c7ccdd193e35920c3c88f0f961ecc28b839a81c3052c759818701c213ac00d40dd87220374146d0011655037606e85dd0392223c3e581779dbe223c1cd87410a2e01ca06ec38b0bba02ecb488391166e1c642de8b2b039205dc14692c50f5e037443d887d1786191420f8b230d0e145c3dc938927dd03761c885dd0ece02ec38c8b370b7a2cac5188a35193e39b42db87f70e22153c01f80dd243a3262146c7670bf24a14af28d27083e4fba0bbc3910bba02ec38c8b370b7a) (ReplayFast.packedGroup 6 0x179c00790992bd2134c57482e30e8d0c5612683f70c160d5c18a404d8bf202fc0e48083069a0bdc03285dd07164b6443d887d178619142148ae1009a153c343404d883e12ec33183b3021e09341ac804c8977072427a861327120c141bdd3ef0ff50d661fb860b1dea0d5e104800e809b2ba45568a850ffe22ec54689fb009a19344ba84c50b122a6215ec161017e02740e4866301060d3418f83a705ee0ccc1d985dd049a1c543bd82bd1dea1fdc1ac835707ea0fdc4fd89f913ee39b449f851b071e31b48569231091220c434c887b10fa350446185cf06f6232445142bd869a1dec2fc831f0766153c2a88555057a0c541fb8a85083a12fc39f441da5b221ec1e1887c862b218477b8a1f18da4b6443e8319085228fa15ec34d22da107450f4161813a020c1a6831f074e0bdc19983b30bba09340b085510aaa12ec38a877b10be349c5128a27084e10a449f89331cda021446587f912560c5402e82b307ea0af4627836309021284066939c8977020c1d3868b0aaa15441a682f706660ecc03280bf0bba12ec43d8f5109ce28cc51883b107ea0fdc6f689910c62230c0318f1b0616260c55a93468977020c1d3868b0aaa154417b834d017e0ecc03285dd0c9e132431886690976275c5ff8c9f146a45b44cf92d91fde21f2334c379046e349c97d8a8d0f060fdc542463184f21c4c33444c981060d341d380bf0bba0e2c2f3800f1ca6349c5128a2706f237b473684c90ff21c4c318468b8aa2020c17b834d1cca2b8405f866300ca17741c582090bce003c7a88d27084e10a44de416181060bdc1a680bf013a0e9c03285dd07160582318c30d0c6219c6106823d04f919a613c834d1cca2b8492286690cdb083411e806a8cd308cc13c4651801604fa119d4d9046518c63228233a78a21146a441619cca2b840e483b3021e093473b800f0ef609d41048549046605845188a35193e39b454d886282c34b6443d864f0c9a0582119ce77001e1dec13a86a91cca2b843b587830f020ccc1d9841f145a21f497d8521146628c451a83f71be237b44c88e6d150a230c03187ff11c6260c57482e500fe0e24bb582a90c621d743f1827904660c2c55a88a309aa02d42f04631a66602ac0814549864e0ffc150951a84131aa40e48209145a15241ff93ee8a930724073854909c64e2407080728a9356b400c86570bd90826274863f0e6d058673b87830f020214546892b150a0c541fb89b90ffd0276041834d074e0bdc1998065017e17741c583b7013a058432286470c9619242a48631151a109c96c8a33146228d46f88ded000a39b457082091a4e003c3008279046e0e2431cd3310de108261d3831f0ab217e43068209060918c6032808305ee0d341db85dd017e0e2c04e81610a920e9c18f8559076618c4308860f150a0fd43c18ef48c63019404182f7069a0edc2ee80bf071602740b08549074e0c7c2ac83b3049a39dc3c08783150a0fdc7b892fb144e287c7368c6d0da5180692285c50fc628b400c81bd0212175e0a881b08b8b49143578a010eba13a427584e3145a00649c480bc8a93192c3238645074e1eec37f87c110f211f413c86af0eba1d7c27484eb09c60a1c2a48a5715c201ec516937d2c5115261d985f90c22183c2f88a85026601ec3c18ddb15c105861d3831f076e15641a683b302c205ac2fc860d0c1e17fc1828549150a0fd48b68783143e3c8c63684211ba621ec57083b10f761f0413c86af248a01ec3004549874e0c7c1db8559069a09a45188a35000a39b457082090f761bfc3e0847d04f2062435792450eee0062104c7f717b61ffc0078275061a43c42c98597093203bc07280732712082223ec7c913b509a696c8f5f13b621ea0b5c1610ce633b44e089bf0f921f1c64f8c6d22da217c7af8d4282c33dc43088e22813b0e341db834d063e0e9c0d9809d07ee3dc40b58161143e31b44a3895d1dd62b8433684e708fa21fc3dd86ff04f2107c35784590eba4e2426385df09c502761db834d074e0ecc08782690cd2192c324809d0f92109c69387810f063172134c38d076e0c7c1d381b3069a043c3388f51076211f413c826910c6139c50f87c90f8e31b47af809c84d30fa41f7845908be2b8451684b30cc209a45d3447d8f82139c43d83e9146a117c736830d24210e46156828b01ca1b02041c3910e32020c31c41078a7a4fda06cc6af0fc61dda041c391020e2c8c06c808307d2177405f838b0392152422a832108f9152601f8a2c851b380442f86530bf2512c2f6868709665612083c7190d1617142ee83910842036404183e900ca02fc8008b2b051a21f47c487bb21a61914422803f0e72512c2d483c50962042491b832104124e3c9a18106851b02fc1c8900116560724b488083051a2cdc1f985dd01b20fa4126838b146628c449f8c9f108a00fc1e28321047e115418492750d721c54553877b0bf2164c240849d09ea0792146c3910bba02fc032808307d20a340d5c88f2bd621dc1938ede81b3243c1c885c501b2152496240d9872202fc0d585d700e6243c07780d88baf243c1c881ab09321c642c985bd26862caa0d5c5dd0722171404183e900ca02fc1c58327042e1c6416f85d70bce082415085b70e22152443880e50b7a06ac0e48b2a8357117c22a8301085e06ac9da838c8baf0e442e29691165e000c59b85b70a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x345204cc4df1a2e0cb4bba87db1b2e196c21687c30b4e4c74a0d95191f2a203413e402189be225c0e4829f065a1c746ef838f2c660b54bba8d9729b21f0c2d388a1004212d2044c0830716177405f8065006a041c14f827900ee0d34397831f065a0bdc1d983b7037a026438e87150d26022420c805d01a208dc0658f5f151a2a144ea87870402250a065c065059e020c01a8077069a0c7c17b80bf146200145708a0126fa48dc07c80cb01ca0372167c4eb0d6a1d7211bc4270faa08dc6a840d19ee2287c63685411ee2287c6368f5f06661a4c51289851bda24cc49f861107ee057c0448a8d119e23141678645060648c41b18c3501a215e2181c91b0e5e2a1c1818ae10842295a167c69307663e2443f8ae106f228041678cf30d6a129c25c80ab1e9e228a02ec69301120d3419983b30bfe191c865839100ba0fdc4cf84e7144a287c3ea898518da15dc2ba8f5f00262a3452581f911a2246c14a43918c8e1a4c20c80890722289451990cd1ebe0bd465343918d26106449f83910f0e0804362439186661a4c4c290cb1512230c1c88921156a1f5414a81f9046a235a20cd2bd176a36e21c8c6471c2e21ec1c88a3281330cb404c8828872337b43498785130a3c6c4b9438f8e3a0e420dec077076e0d343dd97750fb60e740de810915c228b422a83e9071e06c40a885ff0c8e139a1c7c3b7069a191432f85ff09cd026603b834d065a0bdc87f809900de01c42b1841915c20e743dd838e88330cb4516838f2eea2044974438f8ec23e8c84986a92c9a09f204cd0ff21a220443b0909304fa392c04c429f865a1c5c42283071b865d8c7f98c48820f00d40418065017e17741c5800f053e0c1c1db838f139e0d3420c81070f7646143f08e17021210b452285d6820f0e2c2ee80bf00ca00d414f830701060edc38b831f065a20a408385690a2a144c2c980dc886b1acc73e41078966041a20cc307108a1c5c19681bd230a56dc4148723089e110c9be84190a7a303c32080f907c1106638b8416871f0e2c2ee80bf00ca00d414f83070106003c57084192b6e11041c7441988420edc38b832d05ee22341a6839d07de376c8658f230f7604cc322882912aa4fdc2f785151fe50e3e0418ae108420e2c2ee80bf00ca00d414f8307076e1c5c2f3832d05ee0cccadb882f21a2330c22f87bb230a43fc289941b0a2a06bc0d3859310b617bc38884190c8e15bc4fa43078e2e0cb426f931f05aa46146cb865b21090a7e04182f7003a0a7c570839d006a020c03280bf0bba0d3418381c9059706ac16584de860f00d4041834d111a2b842ee832d00ca02fc1c5838f08be115c0de8306871f020c1db8035069a22342f38279003a003c1d9806507d221b4210869b0c8e34f4518894913c225a4775813b02e90c1e4468435290a10bc43b943327ad0a7e04180350bba0cb41c5829f14260d3214fc083003a09e401a800f0bce0bdc03285dd071e09d438e829f0ae20eda14fc38f04ea0ee434d83330766385c25d8a331462261464f89e122ce3dc4425885f1b6a1d144548a89053e437c4908307148912ee70b887d1e2a0de4322829f10be327c4eb947c853f17e4306829f06090e3e34d838f13ae28c42a6449f89c6539a20ac99d130a530c2c7409d907a1ad407c83e4806b020c03280bf0bba013404e8415076e072444781ab209231f4201851b09921c442b580350bce003c2b084ba806b00d423c849e8ad7177405f80650356146c0e4888f209231f4264871110e6020c03285dd0bce003c1ac84ba8ac3504c1ac451b80ca223c43644c581b2138c99e801b0bda06a433b4415810601340328415060a1314a238ae1074e0c7c2ac80bf02b2179c0079790898b01340418415060a0e9c18f809d00ca02fc2ee8ee10c46176432387150fd605641d84415810626b21cdc2a12a7e28b42f48a04813b0134041831f074e027444783b707362b8420180dd01060c7c13c8065059a21d42f3800f1122188a1cdc083063e156413c87c11c86003c16680dc813b020c13c804d063e0bdc1998065017e17741c584c507d231f420a840315c2108404e81c920920e6c18284c9a826164a1cdc39b0a1615840e4934f0c8a536432983210ade117454b8886873707241cd409d89ea0e9c3e083b3076e15648098a33146228d46f689491cda3bac160809d10d91316032886f009912ee041831f05ee0ccc75a871486b31a9c72f43579e360af434e88a2857b3c6c37686eb046e2f4a04ec13b026e04f454288c30f8a3c6c451869d094e1baa026c083069a0e9c17b83330766019405f85dd013a198c02687bb0dfe1f043e487c704f20af438a877b108a00fc18a8ae1084200141f78c2b1bb628c4791819514490c5692283c485c71abc1a58705047a08ca15ec6af0e261d7415e950502c217649a142bd8d5e1b720b0c5970bb216d2026c1610bf202fc04e81c901060d3418f83a705ee0af402683f522da1e0c2b5404d817e020c1a682f700ca17741c5804d146228d40028e6d15c20b8c3fb800f0412152430287fb06090b8e041834d05ee0134518800515c228d473689e1146617e405f81c900ca17741c5854f0aa2155418a82e30c0a0c14878868726fa0d5c00786a90de63ce4a6c435783921fe4186881929b10b8e04183b300c6260c331834d05ee0ccc03280bf0bba09341c582091532) (ReplayFast.packedGroup 6 0x3b0c0ff83ad119622740b6895107f60afc5ee806104be200484084c100511d6e010874d8086233239cc3390e7216cc463804302b11d06522827c8e7301d439c804318322d4239cc33900ea056446647198d5e2114337c83f0bf709b43de45838ade17ec87d457fa9023d8a28bc849141a31b450789e1162a2c6c6e993c7180e473432385bd12c114462fc85f08863188c218450ba026405474d833b08421d6a266c51116d112de27585f684fb09f42f88151003111ee27585ad08fd111e2f685f11486558a218c40310ea42341b984eb09d21d549be8a2d2a69102642286af1e860f7641f818d8962063219cc075079d06ae3ac8647197d01d65058074830f3d9433740bb8c5a223c0e481870a2d01d643983dd111e3aec218874700ea02ec01081ab109228545068e6d17fe31b419c81c91dba338438c864520921a2219cc0211092283c66e8ebb08121c542dd8b01197a2bc20d5cb8d17362e5458e8b691bba2cca05dc0750e8e0f74447826706721ce42668fb9081101d63a383dd1d7601d401082af1092283c66e80bb03560fa4201844723521acc28840bb80ea00841ee8747055e21245068c6d0812231c05d85bb0b062c0491a8b0280eb1d1c4478413074606ac7648edf10a201d2204c8490a2228342dd8c6d15ea410458143dd90e615fc42283dd0c3a00841578849141a31b4204850b208256aa204c021109228345e58c6d142a39b45078ce319ba223c1dc840308f64a7438a85bb0ade12dc0e4871914da2e2c5988b1b23720ccc76180e903fe264c46791bb08111c663df8dd322ea191420f868d08b6153c70a44b796062bfc25b8af28e2b1c645b1461d911e136c266c3a5039213321eec57f111e18b48bb808b0b26033424086ed004218741ee95ab004e567230ec021171a2e6c58e8b330d2a07fc3638c7719a115fe4398763108a1d343a08021017611ec28585110b7616dc2b78b531092283c5068c6d179655c429a4511999a1c52285cb4116462d141ee8b3b109215fc25b447b911e187419186530a9a1a14285847a81770ee420188c70b7602ec2b781ab15fe2bcc42484b7160506ae0c381aa81770c8c2a680bb0a2211ea3b1c7410042223c316808b22ee2124b5786450b1a1c123a6c2af0e8f18b444792da8e83223c55b473f88264c3239ccb9b172a491c58e433986722d1a398d0150e621e7217cc2f913611cc674d80fd0a691c665b38b27118e50e238ad27b16cd099e447826701151c4630e8ec88c67374c9e3864514e912de3b484b688131a5c45142678c6621cc447826708111c16422803f1cb11bb63168ec885bb223c316808b2c0621b450595cb05ba58ec63e898d2ec91bae9cf87448dcb227c4718a8d0206293a360c235052a236235ec30b193a264a313cb65162251ec8f58cbc8abb2f242ae42ed9a6e0bb44cb402d8c8a00b21bed26f01c60dc20fec6950eea07f4362402f95820df2016c6270d5900ae017802b005a4ab452640a981520c7a35bcb3120f22caa204c40910dd110666e84408d67338cb3d89928b2b296c56944ef89de17ba2a6c6530b4907be5a38a7103de0cec0cc8ac1132512de5078a15141a33744f084b71cda31b43f4857084cf10241a28edf0c3a4d74133854d01c6165202dc84500b51a2e422803f062919fe4de887a8cef195c00c4669829217c231ac1650bc118c615480bc807b00f43eb43238ca60c8a2b8cdd322ea1efc965819b0ae116562ca80f72255181e311856a86732d0c5a2947916190cde19b83388bd30cd455a8ad1123a566c46145e7908a512c2d484b112ee48da2ebc4e30036019603281512ee9174e2cd91190035173e88c92b70ec516d62c98c0109321b549c34589816a45422b8c039184515b64228f068ad7259c2cb429d9aa61b22133c29d1b8e099c00f4543830a13c404a85431d291586289856c8a9b008c895815701263a2c13344e589ca1cc229eca0f19ba3f0c361451b995e01ca264c1c918c90e46316800f0ece3f741c890ce8977191c670435986b2176424c8ee128e511868a28012889f0c142b7872f001e0ecc4918985253227944d584250e8a05d43038a8088871fb4a97444184920c7a206cda50781101e31a87ab09320d64a2383d6872318d433f4379803630441f143038c460b5689f85ec853f188ca238a2d011610f42cb86d1080e45242f88543003509f627485ec837b008c7d28c2500de13b20d4c845214504ee03986bd06dd04de30d80e727420cac3ca83c908bd041e3a487450f9e134a06ed26f27220232068c83d0d6e1ad494540cbac4e26341ba40bf84324a0c7f2409986da20f437195051319022600d85ed03523a5a041c6052dd101fe03d8bc480cb052c1678fa501f100d64aa875c8043177401a832d0106019405f838b020e01dc1a6829f04f202240e48d17112e137c1f480210e2a0264a4685670aca4e2403f82cf0ca612d434485a501ce187c639407f863e1a4c17b8ae1000a275c630893d083e0ccc1d9810f019603444a5894d129e24fc4c28987145636e42b7830501ba01fc3ea82bc81bb15d408780dd026e0624327801906021d842639119218a177a09bca4b119e4be4472810281bb04ec09b85d3151a21943c38a8481a30bdc570800513ae318449e83b3081a44b409d8287057a1d843ea84ed119e11844728a4b02064be2065c577027a)) (q (ReplayFast.packedGroup 6 0x3b920acca2d0032070422c4077805a4a0437b91a9005a136c0e4810f00421fcc01286952a8a07fc0ec8a59167601545a68077026a244449e90151d3608a407d8bc1025224a40668cd1126a2fc40fe86c70986180a09ac1ff0d2a337467181fd0d8e3a8c1b0848907da263c7cc40779326257c49e892f1d36479c1b040438b762bca016c077019204d4651801508360edc0218647005a16ac10786232aca13ac9de404380ee032409a8ca3002a010c20d80250e3214fa09ac0770192106c0648135015200541314135853e0ec41db864702ea328c064c8cd02a901de14f807702b20a7c16583b7001e0ec409a83a70dfe03246e989990c8e188a09ac02507820af4054813515c2191c7ed827882b30a7c166807780ee0562166c29f05ee00941e0827505960edc1d88ca3074e1bfc17d831e85970a7c0aa41ab83560ec215ec88d0f423cd214fc01519462332133c6490f9e33820ecc56f03fe1a546f341ab84f2007434d844e82ef2a24025892b0c05032651a8e6d17d60c7a05dc7c91e7500960128ca3017623340aa80bb804a02ec65184da817707240bb82ca8153223443687a919f618a46ae4075945a116a012c015074e009405483b7017623d4685831f04f22b842ac87c11c86003c03a85fa8177005405480bb001e0ec437f80c9002a09d41db83a7063e05d46e085ab13f2131c4f093c682eb09d41d387eb063d032600a80bb09e61bfc007827501520edc1d3830525720c7a05dc02501760b3496481aa8177005418289c701531d1c5058025002a223cb6182750e220ec40078267060a0c7c29b8eb4804b0094505802510e6005413a8025111e003c1d886ff01520324182862d22ee164c04580bb0e0a120457086451a623e2a064c015004a0ec4279800f04ea0bdc1d38333063e33ac61689c90646305c26393c681530054054830504f200941d8800f04ea0bdc1d38333063e33ac75a89c90646305ca4a40a98e8e009600a83b70502005405481590dfe0ec400783b7074e0c7c01282791122370431189f718da2662012c0a902b21c4c01282bd08ed009605480530d4e1c4c4228015076e0e9c18f85590042056437f83b1001e0bdc20380250c465ad41ac94b513321eb451a8e6d0ffa0c349d88c8102ea4e9406496df003505d614f80ff82962812012c01505e61b9c1d3831f0ab20ccc12686ff0762003c1d98647004a374c5708a33146228d421083bd126637c44f090391cda3f1c07e80ff1b3a1ff4172817503b21e72054c015074e09d40ac86ff07620edc18180a906090c0e00a815904c70ec400a8275076e0e9c18f87eb0c8a191c181415982b200540aa415982b20f3a110c3a5038603b409841e3901e519c0f191a28357211420983a31d523d5c41f818d18850096422871326da0d64b5a87ab0a864df200ac0150672009436d822082b73a4c46640758836104c8a186a90f2e4c3447a82191a1649bc96f91372a0a12545d994e70bea56642a58e970bed009611080250c46005403a83390ad6188c2da40758c4616cc8a18c7d0932138c131402580ea233421880250042145c0ad8021067201d41878b2b004e27a46708b3f142a19145ff85e72a01009600a85b300ea00840128ccd035500960108025002a16cc0adc07502b612ea15ec7ad26b630020adc7bf0e1500962018021002a16cc19c810f00ea29845c0830f16562d441998849253a338401285b50b32283c50a8a0d0c8a193c0ad849720722ffc5e585e701561b945bf869f057917ee39f926f0826290410c85b30ea64a6a2d9c79706b20b32285c8cf156a26f2266c1f319a1088603a88cc841f104c0798623211900a61dd9174802b10c41078075119a005419c84cd082600a403a880f03e6142c2d98a33127e16f438582211cc116ce3ac86470c0d142e5c096f3197e341473040158672133403a88cd0826519c16685fb1fc20b3479f8014899b00a419c810f00ea00848d48849141e28346368bcb0d6e142c3ac86470c0e16cc266450b8a2e01d4014956100ea00a401088490672043c8d48a0f141a31b45e586b70a2e1c541268849141e28345e58c6d1292473496c8199151a233c475890b0a163b1a38aca0d18da323c2d995388d6f2cfc0cc8571884226d45e1451782b20ce2014c029086301d4b5940298052083e03a94e2813b15643694029813a0ce40878075041e0e1c4f48a0f19ba58bc01485b30e2900a601089e9141e3374671802b141a31b44f083b90af6145c21886230c662cc48e680288863008435b929d0051083e19c8075041e0e1eb0588cc841f02740108075077221245078cdd13c228547368a0d18da0e1c218820f0c4618cc8d544319092283c66e89e1142a39b45068c6d070e191c6e991aa870f2e0418796f316561fa46118e6103a215c204ec0750e9a027419c807516fa0564b56420f8b66231a04ec0750eb61ce419c80751092283463687630862100c9a5838721622f1c8c98fe70e9e5db420f8a2d041e323c04e976a886301d419c87390ec60ee40878775086221245068c6d239a16cc4248a0f19c6337401587688eeb21245078ce319ba00ac1dc810f253a16cc0ac8769962200a45934763909228346368a0f19c60ee4087885b14c22c543a68b2b066607fc01487c70a5244f43be8aee805321245068c6d25b22f2c50a8cb71cda283c66e885b0666) (q (ReplayFast.packedGroup 6 0x19cc0b48ac481bf2cb4017857b01be005459b8bb7161621245078c9f0ef621840b88a4d04be283463692d917962854736894919ba0184331860f239a3d7c00488cf15ba3cf4161946d1dd901860b8877b051a20cc34a869903320af4475891b12a6265430b806105260fe421081911d35037e00a80df16662cb45858849141a31b450a8cb7141e327c66e8a4d166e1b9c1658e2b10c217e41f4817105c600245958b230c1e3d7c56e82c303fa543c5988ad30fb2107c2e28bbb02960dcc3aa83e285c7005459b8b2d1092283c64f886107d238ac2fc8b33141a2f2c6368cdd149a1b9c017857b0cc6225c14686911066435c34a819914b61f645698421164617144dd81cf17761cdc00c81c725490b2e00a8b33179631b45968b370dce1d9c01887710fb2171459191a9044b10840cc859481bf00545998b2d1616212450a8cb7141e327c66e8a4d166e00bc06f8e2b10c217e4304860b164a0b2c15982c312da07f498282bf044a1b245918b31044e3ecc03584810fb21ae457980e50b390b2e1658adc81bf00545968b0b1092285c4e18a0d18da293459b802f00621e1c3c280df1c9a0b8c0048b2b158a191c7af816905ea16f438442e3802a1d9c5268b37164a211401f82e307e62c8c2e1831515e50b8e56282cb8b86229206fc0150ece2c2c5268b370af621740a9860b11862c9446f8845007e170c57980df114a0c547c2425f976e1dec4248a0f193e21840b8929d14ce3ed43048add1092285465b8e6d141e337416183130d92200412f84c11f410a360b886c529660b0c54c4065864a0062017c01500ca00bc21b802f060a271c0108015051a28c44fc893d005e09d41a68065074e1dec18282f707660b2c512893f133a0b34199819925b2036c15e8a851112184c246857301aa163a165c015069a0ecc97082cb05bb0ccc0cc92d905790b361fa820122050b2e4ea91e515090af6546847d0a522f6a146c015005e09d41a68065074e1dec18282f719ba327c0028c791c022b84199899309e6076632985e7081102a62b786bc809b4844255402f919a00bc5b1806516d2008400a8b6d164e1dec52c8663176e21245078a15141a337464f8991000a2ee465b8c6d13aa218459d83f7118e2c4441091f51d0a543c54c8a85117e20c44198697159a4a745468979006f0eb426a80af0c9e178a017c037002a07647eb8065009a21245078cdd1a4200bc1998849141e327c97089d5141a2f2c6368a1517fe39b40548ec314b636dc5ca877b23ca2a14574847d0ff100be00a8849141e33746908a0d18da28545ff90771732505c43e961710f61a4c0cd8531005d076601b801500ca01340328849141e327c03b82af09b61dec0e4828c830307e4009406580ca055403288cc80eb1f642e240658042019413a807509420c1413c84db0d260bdc44b833303b20f0426f8937083e0fa4359893d053e03344fe818106be1144497895f0ade194c4ec85f6853f39449da426387be20ec61085a883b31a4c0ff8c5f1d5627242c0895e81b70fdc30a80db2175022e1fa820122f1019603a81d916c633bc5b28b27004200545b68a590cc621245078a15141a327c0028bb917fe31b45e589d516762d9c8d7808b02be267c1fb8bbb0ca639340328510841f0fdc88a8e4c83b3076401b41f182962eec03241d980ea3f5c03b8e4703b2008442441d9941e28545068bff18da2f2c64f92e113aa337469081858d2646bc045cec317e501de00a881e80eb005403b830505ee0d3426d88450942008419981850e2e2e9c0458045001e13cc03a418584ea0ccc18f83c103fe061441885811ffa30d20c2c275078207fc199831f03b213cc00a831f06660f040ff81d900aa0d3444b81c9030a17e43028472830b005434b8699069a0ccc0c281ff03e242044e489d113a62f2c4598c830b1e43bc54180cd07d22b8409492a501f604246f48019044e19820f8c7851086114a0ecd195186906160ff878707ea3ada03bc01509b6198c03b8a59164e2d8c5b680211092283c5068cdd193e338c5dc800518da2f2c4ea8b671676022c588882100aa0a8c8fa8cd1113a272c76180cd07d222fc46588970392148409492a527f501de00a84db00ee3f5c01085b701162d745a98a55161e02a60ff9027141e337464f8ce32372275497091f5237622fc40385a2811721143ec871705c501de00a84db1fae16dc4228b5d16a61bdc01886951d0a2c3c38b8ba7008a0ccc03ac08303d900b62758184804b100403a4015805a282c01680150dda01dc0168015004a187203bc02d11160056016888f004a01dc3169603011600541e082f704ea0f342798ae103fe0cd405483a705ba28f488489c913a631b460b8c830b2e1bfc9e380cd184617541b183bb110502a6016888f0c5a022c5708335004a0f040ff9603001e22c417983990b2e03346c24015805a01dc00a88b10152061e8078afe8153009403b802d002a22c40c3888f0c5a022c0548597019a164c8d4848103b22bc42e18b0e83b3580c0ff8361126a2fc484086c70d2a0e42054c077005a0054458907080ef00b44398077002a09d418282f709e600541d3802507820ec451e89c9182e003c01693c7098e02a42b78322815300942064077805a21cc03b827509e602a418282f70ade00941e0802d03e207fc6588a1080ef02a4012914f00ee) (ReplayFast.packedGroup 6 0x37c1ac83630af621247158a0f19ba327c93389d510c20c8c1fb86bf1532230c0ff85bd1e7a3bb207fc0750e821e4c5dd842b054e03fa1b2caeb1dd90d8e3b3803100ea1bd21acc015001200bc01580df1642549c5a58849141e33741ac884f210220ccac88481075a01d40668bbb0c4a166a1acc0151092283c6718b4b14f21d9c03a8b9f0ee60ce61998aee86474af48fa8b14848300bc01586190482225c42283178ca6512c2d486850b1a1a242588567038e1274187c58b0b39090600a802f0056186433180df0af62e8c53895c7163a21240ff8a0f19ba327c6718bb913aa47d45cd81350ece217c0a58a98826b17149228d4d0cae09f2015c13500562e34a718717005e4f145a985c315fe132426f8417093a06bc12042fb802a2e445078a0d193e31b45e5899f10be459c1518ec30c120f4c32687cf10f500ae015884885df1a5444b832d18361d243dd82871eb2472c9c4890485971c5c9e288450fb2370c1a584352792536498885a880570b2c06f813505f65acc196871705f6283c64f89d5133e28345e58c6d19c63374017857b00562114181885f10c23c949d1860907d22ee4542833305463b0c5c08a8d0cf61f641a58fbd0a421c8c17743038ece00c462487d92ec63fcc2fe42fb802a198c5078c9f13aa267c5068bcb18da00146718cdd005e15ec0158bb905f62d1c5cd86af05463b0c01f830310be17e43048a85151a193467087bb0fe90c0e42287670f0a4914542801929b22a342d285a90c9a12c4b25931085f731b4196889705ca217c430860907d22a14422803f05f61914326864f0b522a346ab82e100310bee196871719c221fc3dd841f263e10d44829207047e07aa172c7170ece00c43ec931e8597212400a813501be0b2c01782e52a990bbe05e801885cb00545068bcb18da0a8c7618a0f13c233741998ba314f2093437381fd05ca4d0c15987952b222e7c3628993207207e455a8731123a233c14884cf0e910b9600a8ba30e2e4f1493142cb826a00545d187672a9a07f600a832d0e2e225c98f882f0f76461413288491afa2d2a09ac0df026a07f400a8b17171a2e4442484ff1c56283c5a085ff193e2df443083e916a6211401f82c70b862bfa163c89703924a941e241fd805e00545c880310d5e1d9c5c687d9162e13fc5a0875d098e1d7c4248a0f193e267c4dd9245141a31b44c8872f14ca1b9c0fe8b7d0bfe191c25d90cd191e177c17a8789032600f427a852109da0bfc3f741fd971a4d0c44b803f29b2108a09ac0df005e04d40fe857b109238ac50785f90bfe337464f800524ce21845dc83e9053a2c545868b1d16361f6444b8845007e06f415f944b0b521a1425895b10ace497a15fc897256a536214ece2b0c1621245078cdd24ce182464f89d5117e2a145068bcb18da285465b899119c607fc742950f10622b347618cd1151a02bc32691f919c107f600a813501be2c84a93884f10920a7441888330d2a1a6434b8a0f09020eb471682c7019a21245068c6d141e252415f81fc858f00542448b5c857f00544248a0d179631b4373802f05664e745c386471d8636ec55c41fd802a05b453c8a89117e24844ac889b07f602bc21083cb10fa0bbc14941358ece037c373802f1092283c5068a1719ba327c6718c6d1796270c015813500621dc43c38785000a267c15186af150a054c58e8b0d0fb23b0c9228a0100f62b4c5468243083e1484294864d003207f458a85ff0ce6170462e41fd8d7253640e0816fa62206c20a9c7871092283c64f899f0f0a2a24495831711862a143b88a0d179631b450a8cb703fe095c44e8ec3045221745468ab50c9a2ae209ac0151092283c66e8ce3005628345e58c6d0dce549c1998ec3026a00245c38aef0c8e1dcc2838509214a2ae209ac0151092283c6718cd1113a05b41638a0d18da2f2c76182a31642285465b87670dce04d45ae8773173e2b4c2e1956f0d162c2209ac01519c633742bd8ae51512230c34a892b0c062d74918804b066e2bbc09a895e829705bc0b8836481bf0054373802f0af62cdc5268b2d01be09340a58153176e1dec4248a0f193e21840b88a0d18da4b645e58a151cda252466e80610b7a183c7af81fd057a0b0c4b18eec82a72edc3bd8849141e327c4308171253a18240fe8bb70c1221245068c6d25b22f2c50a8e6d141e264466e877b05860afc9608dcb0ff220c4419869703320af4467897b1542242c26a977107020e1443c8fe28297037c0a98b330e2e0934196814a83232f0c3a282b915b9052e00a8b33165a293459b86e71092283c5068cdd193e31b45e582cb10be21842fc817103222cac3078f5f03fa0acc161896d25821b145918b3110661f64bb18a5b0b8a01cc569814b06e6107c3aa8a048323005459b8849141e327c43083e910be28345e58c6d19ba2ccc5968a4d0dce00bc2bd8663112e0a34348883321ae1a540cc8a5b0fb25d8c5698aaf00e6107c7a541539666037c38b824d165a0cb40c88015149a2cdc37388491c56283c0a986090c16337464f889710c207f415982c312da4b045918b310fb25d8c41680730aca0b8e0e3802483fb21245068bcb18da283c66e8a8515ba242419d8421202a296c56182388323005406f832d0e2e2cb45268b370ece00c43c28c490fb2153c98f8b2b02a6191c4248e4d141a285c63689c31f12)))) (q (q (ReplayFast.packedGroup 6 0x209c2b2806482371fcc4248a0f19ba34845068c6d142a32dc58c81ff2a1e03fc0a9829c820b0054075802b258a212408d8b23005e28545ff802b165e539444b824f10ae570c25287bb2eba4e2415f85a5107226ec9a181051c11046e0158b2f109228345858bcb140d03ae06c802b0cc600bc2bd80eb00623aec4248e85141e29245dc8b1a81d700c40158b2f16622c2c9248849282e33840758a0f141a08bc1158cdd193e278463690a71436218460d887d0776260206cc01500562e643498b211092213c5078a1519ba338c5ff811b01b241dc65e40d9802a2cdc5908b992a4e317c283872f0fe6036453c833881b3005453c80d920be2b9208dc01517321a4ca6a8df681bf089c0f540d987da407a015c02b01be00bc16e8363026a093408d832304d22df45328849141e28545068c9f000a39b4636916d1ee22d048e68b530ab2351406c8e2b1b7e183c5744269805e037c01582dd06c604d4126857b0ef62edc4248a0f142a283466e8c9f1cda31b45e5815d22da21841fb8365257a09a21b2d16d0ef609341b243238af6538c00a87f3294209345db88490646183c5078a15141a184466e8c9f1cda31b40ae916d04d32a24542892b06322004333826886cb314c5ed88010f921f1c18c8bad12490c8e00a87f3294209345db8849141e28545068cdd193e39b46368bcb02ba45b4a5f828d1a8220cc2808bdb10021f243e38319033228fa09ac1350646538a06cc7670f020f4c0c480d8864704d406f802b06c621245078c9f22da337416e802f0af61dec5db832324ce21846a083f711863cf42de8364826b00541b1802f05ba00ac3f980df0af6198c30c83790d5e04d427584e50bda006c32b8d4d00321d743b28757054e2b7a09ac0150d5e198c4248a0f193e45b43f98027026a29945a081cf26fa353406c87671c5621846a084f5073104d600a86af0cc621245078c9f22da33743f980270ef62edc93388611a8213d428091f5227a2c343dd813526fa0e6654787b909d228b46924379802a21245078c9f22da33743f9802f0af65284a5f89af02ba0fdc6a08c530a0a44f4604909c86c70054aa6811b85ba046a17dc01516b90b7601580df05f60d8ca718bb710920e442ff860b141e28545068a61193e39b46368bcb22da2a1416e4363861e0bee01580df1092283c50a8a0d193e39b46368363000a267c8b6839106f20e645328b41150a0bec493824d0fe60c5418c87bb076b10743ff439986f2093401583630722037c4248a0f193e45b44cf8a0d179631b450a8e6d19ba1dec9338373950a249c1b9437986c600ac06f802f06f200ac1b1839101be21245078c9f22da267c5068bcb18da4a745328b17117e565c074819911950e463c086091c550bee00a87f31716528417d43799092283c64f916d133e28345e58c6d142a39b466e929d0cc615ec3bd8bb705aa499c3048bb9150a22fc493803706e70c643fc8ec308f900de4bc8849141e33749338a0d18da285465b899103fe3a14a879231106220cc566803711950d8e00a802b0fe621245ae837306c62834422803f191a2d2c1a583150fca1be4a6c85a4862b005401786af1bae0c543ab84090da2179c9f487cb00e50c5601f88450d5e491418a875f29b21c14150939c869721149e2834b26fa536400c85a926220aa4a114373802a2e445078cdd0fe62e7c43587bf097e23e21b1c015172200ac3f98849141e337406f826d1642549ca7c8a3d173e1abc01f93c526b228b49be889d07d20f841ef8f17029a0a9c9e442d59092283c64f916d133e28547368cdd253a1dec5db92670c122a2454288c31256262c79e855b1dda2f6c40081ff07d507f611380b71bd1036606c95ec823700bc07fc6530c320b5203ac11b271900ae015807501fe2e340fe94e281ff01d401580df01fe0d8c1b98b8306f2212453886e7141e283464f800518da2f2c4ea92bd1ee2217c5a38a850bf23d7c151885515a62e6c20f87410fca0a9c8e54379970629c43b380310f0e1e144248333141e2834107800518da2f2c45f8b471ebe0a8c2e288cb0f761924670437381fe1c5c42283cf082e2e9c3228a450962023c11f8baf1aee1bd40f5883d01f24d946ec436381be00ac03a80ff061d0d66210901519922b0c686430f802a553207fc1fd01fe00bc30c857b1092283c5068c6d17960ccc52d8ec3002a327c4ea866314e200145a3835910be21846a084f507d233743738bb9051a2e6c5698691026a107c3ab87b9039e3c5c1bc82d11a9a03e4120c4eb0ec907f601786190e2e225c4228653007e0b2c9e281ed082e1a1445b856709dd03fe00a802f0c322e8c38b81fd108a194c16593c5082e16a48c39261061d01d6017802b01be09045c6836300122d0400a8b91171a01d45be88491c5628342fc8c6d179603fc5c58ec304cf00545c88849141e327c43083f5141a31b44f08e2b0c22183c53282670f4e230440e83d280eb1d9c03a803086c7005458b8b910c32225c5a9884909fe283c5a08c9f06b221841f485c315fe07242c683b5254a19da1acc767026a00c2120c0150056037c373802f0af609041ac8ba314e2571c58e8b83109207fc5078a15141a337464f8cb718da34044ea83231ee2543c5cd88bf1512230c4f6892b1e7a202430188cb0c9221ec3dd85c50ece42042618eec86b30904004802f0056) (ReplayFast.packedGroup 6 0x217c2818081040a071c6684081935208c412e8673070a04540db405f86661a4c4618a89156a24840fc86c0806f005401b802b00be51149628849141e283464f89e118da2f2c0408b99172a0b0c00289d51ee22edc7da91cd21ee17e43198b930e820b84075cec31d05020600a803700be00ac4248a0d18da28545ff8de10d2646bc7368a0f258a511404095fb17463384b0b864b119622ac4928971066632f44c982711d9d020600a8849141a31b450a8bff141e33746908bcb193e51144ea8f710309017e02f8081026a03aa161c7850523183c71541359092283c66e802b1a4204d2101c6210f26175a09ac849142a2ffc5068c6d141e1a4c66e8c9f045e2f2c199820f030903ae02f80810d2600dc4248a0f19ba327c117802b1a42285c4e18a0d179631b450a8bff13221fcc017857b165647cc8d78de1026a20d407586111d1e218c0b281690472066454688c50522240c4b190df049a080c36384670b7a123a151c4eb0c8a17da148c8351616215c118838508da02dc2bc42398c22191c2ba85df0ce613542de855c826b00dc5958081005621245078cdd1a42283464f869300be264c19880eb220e184459189af10c60fa487d811f83e20f846ec8a2d148a041e27485f681d71a4c4248a0f19ba327c1178a0d18da28545ff8b2b1ebe36da040c05f1c7603ac017857b005600dc5978b7f0fe621245068c6d17960a8c64f89d514d24af47b888a91322001454289ef117e23a404090df1092283463689791232278466e88310522047c40487711f224b040838c1315b1047e64f89d514d24af47b888a91322001454289ef117e23a404090df1212230c46f8135047221245068bcb11c620d41c280b70b82040a040c849141a31b432384bb25e215dc2ff82f50fae14bc040811e826b20d40e383ac81d700ac01b8b2f16fe29a43f98849141e283464f800518da2f2c95e8f7113aa2d0c54288bf13de03ac19989930d223aec34a8acd03e2202408d864905463a0a08dcce12c961eec05584eb0eca17dc1538a4481d731b432392f10bfe202455c40878b7a013a02fc0150fe600dc015802f0af62cdc5cc8b870d2621245078a15141a337467189e117fe31b45e591af1bc203ac41a936f02360ee40438199118a22ac04290df1306248414881350e5e07c402f90a708ce15e405980b7221a36841f4841f1d660f8c05582a709d629142fb405f909228346368693142a2ffc8d78de1179620d40cc88ab13d623144ab88e1141e3374671936f0f16017c1fd835f038f17047cc4135802a2e7ca6a87a508da367a043c0151092283c50a8bff141a31b46f08693235e2e1c78c8f5f010d046e00a8b991092283c66e8ce301d620d49b78a1517fe28346368de10d2646bc5e58949170e2d2c7aa88c5010a23bc490956f202a3a6c9198c8f046a23b2043c575010d03ae00a8b991092283c3498dfe806f0054015802f006e03ac08d92c5002a071c2bd86631092283c66e8d211772001487b8a0d179631b450a8bff08c62e6c09a86190ca61d042f682a7085613ac2718269a6fa4bca0e3c0150af6198c4248a0f19ba34845dc800521ee327c4ea8a0d18da2854736824d172a2e4c3bd8bb710c205c40e38a99051a314c27a869117b620043dd8319151e249427584e9159a28b47de80aa838f2e545db8849141e327c3bd886102e2275466e8d21141a2f2c6368a151cda09341c883728237071c08d8037112e03ac015802f1092283c66e8d21020a1a4c4248a0f19ba327c1178a0d18da28545ff91af065a225c1168269133e2fcc0c4864f2eea21fc20f82c302a60b56a4690290ace0a9c2a342c389be0a765fc8b3884d308b4591814b20e108be3c3886105861b12116c849141a31b450a8bff141e08b41f99608845b327c4b68693235e2fcc115c4212475071e4248a0f01d600ac5978037005e00145a1814b1602170c5aa4153977618bc0e38401057e206a0a5c897126e13249c4411b81d600c4017811b1c5621242fc822d141d046e075802b005e15ec5348b2f1726212450786631771021e00a8ce319ba1a4c53c88ab119e27ac19b899326de2ad40fc80871865041630c86530b1a111a075c01500562cdc01780150cc62e643498849141a31b450a8bff1bc204148d78a0f14f2046c5d1907719aa03ac670411b802a2d7407f80150fe61cbc5cc8693109228346368a1517fe46bc6f08bcb141e338c66e814b18661b1c91885071d86005453c88ab119e27ac19b811a829700543f9872f132233745cc869314f207e476188c5119e052c4778ab500be1224a5989931fb202e427e86c28297005410081f919ba2e643498a791156233c4f58ab50f16264c609833682374dbc3c54105802a2e644248a0d18da28545ff91af141e29e4a6a8ce110fa03ae0cd88cf137a0ccc78d844481b3093c0324037805e15ec015866301b203ac39781051092283c66e8c9f19c6348408d803708c62c740ff8c5f090228345e58c6d142a2ffc09a86190b2504d666e8c9f13aa34844cf8184806f27545ca8b190ef62edc0ff91f502962a6445f929d006e0b5208dc02b005e21245078c9f13aa33746908a0d18da28545ff86630af6225c08d8693235e47cc09a824f00ca1d9c5dd8e2b186621840af8a9903f20d4c2914135993e27540c481c10cb62fcc344899f0c31019644b9775104a)) (q (ReplayFast.packedGroup 6 0x9ac275956a859b09d41db82c503d62b840db83a70ef60ecc16683b109e61bfc4db83031ebe374c32480df063e156420c8ef507ee22fa181c9b70ef628cc5188a351b9e24fc7368f8b1b822b62166c333049a06dc3bd83b7063e07f417a8a25144e287c6f882cd1cda31b40cc8dc11b7e4b643e386cc85eb217c79285f90e8107f611f87e508560a9c8e441eb836e0e9c61580051546289449e8a31127e06dc231877b1eaa41141ac40df95923dec46540b381be4052047c08f036d013601b83b704ea00bc02682790606003c1d884f3016600dc17b8275036e0ecc017835b144a287c49f8df118da34049608f8b078207cc0fc83330332257c23381eb0c8e385c2bb82f50f9e004a0f5c7170af622d40fe81ea86b700dc13a82f7036e26dc1d992bd1d1e3dc479280630bf2260c1ad92c1139224fc6368c170666309c4af887b1836192423784d286b721140f981ff07821c5c0f5823f047a29142f885ed0576054436540b3806e0edc17b8275036e0ecc017857b15c212bc19a83ef261e45e451281f9127e26147c580b308ce004486588fa860700dc0178275009a09e41db82f7036e0d6c06785ff0c8e0c0c7928b3d144a287c51882cd127e0c7c13c87d90e5e1fcc0db83b310fe0f3441886c5077a07fc0af83c11bd62eec4aa43cd92ba3d2455c43bd927e36e436286c3118607e42418ab5066e2612181c3b7036e17fc3ec86af04ea1d9c1818a01248a01ec3ae83c1098e07fc05e83e91a06218c41a8a5e817b1abc422851d0e1a198435c93c9145a02f21adc037005e09d40268279108a0bdc0db8ae1000a24f40048717202e089c80a4303865a1c5c1814015802a0d6a1ddc0150ed90eb600a85c88733005431d438d802a43da1bcc0150b3d0dce00a907686cb0054a2d4363802a139a1aac0152dfd049e00a812686a70054b1c434d802a4ffa19cc0152b1d0c8e00a944485e3005498c42e1802a43b216ec01528550b5600a9482858b005421b42a3802a5452138c0152add09a600a94f884cf00548c34203802a1ed20eac01514f1071e00a8b9e838b00541c641b7802a0d320dac015166d068e00a8b08832700545b6418f802a2e8a0c2c0151731058e00a8b86826b0054321411b802a2e4208ac015164102e600a8b4a809b00541db82f7069a0ecc3738693009a003c1d8801d136e0e7405c8a25144e287c49f8ded13ca31b47c886c51836514c6f083d510f502e670b89b70d264af47478f710bf22a24542892100ba1914324864b0bda2a342638e4f18360bc491289e280bb3c547018a3105d63c7a026c0150d261fcc1db82f7069a15ec397804d019e191c05c8b3d1e4a385c4e08a31144a1f4c3ea887f127e0b3436286c303f2046c02e8114823700541a68f25143e25741d984f9090a4c2c0d185770326004a08ac3b3150a045205cc015076e1cbc34987f3069a0ecc3c280b9144a287c5148ded18da270c8d78de1023601767af88cb1346017400a8647069a17fc2998673036a171a08dcc6d010204567af8a8c817300541a687850f0e0edc2ff83b90e5e1fcc1d98f7110c6020402e88a911de230c3238693017227044eb8a31235e378443f8a192b6a2a3205ccf3d0d26337405c830b1326123c7a78ab4817326446718cdd01720d541a98ae32559033e08a81f1145a1974083404d802a1a4c17b834d07662b8419a800507de275c51891af1bc23d544678085151a237c490804d019e21842579179144a287c5438985128e56240b18f98819f0fbc19a878701023dc43088a1f2176340c4a381631b59013600a834d05ee2b841f783b3009a020443084af22f228940678201127e2222040c7871b8901361f783350c22035c85d4037806e2cb40158081005e00545c48b8d2bee01345be8cd5172221245068c6d10f6066c32280031716107c50780051682327c8b680b50722267c94e92d907a502d630c80b504fa13ac27182a704d1013600a8cd5172221245068c6d10f6066c5078c9f22da28545ff8e6d14ca2b1c7b8854507a6230c81082f112de013205ac6190bd9020600a811b006e2e44015808128c63aec5c58031015f21246708e2b141e17348c04081802a046c0408037172200ac5c48b2d14ca00bc4248a0f142a28346678c9f19c600145ff8c6d1796267c5a0904b16a604d432795970a820c2c54688cf120606142bb899322d60f4c30481c510be02bc05a83610dd24d540ea418594960d5c43c8380826b225c5a98153109228346368a15196e2e24670887f0f76107c09a830d064a0cb419594d9162e4d0c2c6823115262bfa09ac89705a9046e040802b005e041644b8104822b080c0f89389140a0f84150937d00e613ac312801a810300dc5be8015006e2e443f9802b17122cb45328849141e283450b8c9f18da270c7b88ac7010212ec32385ff1e4a433478c87d50f12140c33985c1031d020600a8037172200ac5c48849141a31b45638b2d141e00145a08bcb005e1fcc5328115040607c49c48eb32b2e02042a081990d221a7434f8a8d113e02ac151811a822b00545c89463171600c4670864b04cd020600a8037172221245078c9f00562e24596802f0af6565c04083f510c20b1444e4081802a2e444248a0f132628346368ac70a822f2c0cc88c521be232c4788a8d1206237464f8f71142e270c50a8bff196e338c1e98ad50c1e) (q (ReplayFast.packedGroup 6 0x1aac049865f024103060608009000204ac033414f9a6e288c6ea412b8e1e0f3c37a884526da0462060c0c1119904866a38a2d003205442fb85f110d2143c09a40ef8fb21e3c2e282ed1ba9030600080670e1e1a9c72a8847079e06a41d781c301de0114095408f9d5a2bc2033c067011e055205bc193000a2cea047c8cd00cf030400082f700ce00245708279076e0bdc1d981b7011e0ec4007801d0d3602dc5198a311bda327c4f0947d22ce062c0a78744816f0edc0db82f7076615ec100408f8782000418f82f7076606dc35d87f30e5e033c32385ff0666023c5198a31146e16fc6f88ded193e264459e89c317de3dc486681210852109c3c488310a063184501408f8f1e1aa443d81f910fd019e04783b904f20edc1d981b70af6019c19983b1001e007434d8e17040228cc5188df1130a327c4f08f711096459c0c587450e86018c48c846f05d623ec05b83848403385c34d8333158e3d7c91980df084e23140c58a25144e24cc4c289e521be1d1401c82b707ea0d720c5cf711096062a047c3b715c206dc047801d0739023e38e86a90f1e3ddc14582ad0932023c42386450c8e189433441ff8c4a01ca060c0c1001208045958b2f164607fc598924910921a6c63495c284030304004820105aa058c0c28115109228545ff81ff1d5a071a0ffc1ff019d080637a8201043a2dfc5c08b1504ab20ac424421d8dea08044248a1517fe1c2c2de86bf1d5a2d52100c0010fe61e3c067824703fe2dfc5a88b1526a2212419981fb142a2834a8f8cb717fe31b45e58427085227c41c28ad5118a095c1c188e703e6040c0358871015507fe0008ccd0c8e1e3c3548c8f10f607e6b25841f0f7626ec03d821d10e23eb49be840107c107ae38e878f1a360ab49be40c1861e00040f58499092e0f3c0fc871d0f62211c14580c083f30ebc07781c30b2e0e3c2fc87671c5507ae000871d02320f3a0c0c6250c4201ca08cc1191ae259fa033c32d0e3a1aa43c78f7703020a2c156849910064df49c48847028e019c1f08053087a0a0a0dec0051c75062e8b388be83031aa43c7825482ef204434340d793762c4a045c2d107fe5aa433c826280bf456c1f1402f982e18ca000c037009a198c17b8275036e0ecc017857b0002003c1d8808b177227e4518805f074e1bfc6e991750ff22f6c293819b05ce0f0c465831f124a457c18c8a8503fe0fdc8bc405f805e15ec01b82f7076601343318275036e0ec45dc8911001e022c27987f300be00fc422818b03022b8406b83c103fe340418f917917e20fa41fb8a27058e3a3c179860902ed035e017804d007e00dc0c08ae1145a062c422857b05ee0ecc3318275036e2ee4518893d0116052c179831f066642d40cc8427037a0fdc06b8a9e837b1c5c44283bd13c60bba0c0c845006e0bdc0db8181261d062e4228897005e186418b405f8af60bdc1d98663036e0ec45dc8a3113ae003c13c8105003a48cc6cc91af18ea378478a864f1562233c48d833308423c6c1758ab50dd50006017804d006e0bdc13a81b707660004045805f074e0b1401f80ff03160ee451681bd078207fc8bc83e91e2e0ccc07481eb07ee217c5128a27143e24fc4998df11cda31b44ae86c521020d840cc8831057a23ac54284f923e107ae1dc80ff0e5e18243058a89117e230c490829503d62b34055826d278907ae19981ff0d8a36944e98ab50452234a0dec03f03fa0d2ca6c944b0df20c520c5c845074e0bdc0db8ae1185606066468a1e80bf0004017804d006e0bdc13a889704d6062c570815300be00fc16586af0fb206f202fc275031606dc04582790d260ccc11b805f10be467c5128a1f0aee15d449f8df11bda31b43628199235e060202fcae10e5e06dc1d985f90c12182c0f5805f05e5062e39781b707660fbc0c5917904f207fc16583c083d7225c264858d27120afa0c5c693066a00141f7930f13ae28c48bc8a25143e46bc6f0820103f224fc4c2894703d652cc1ac4001805e013401b82f704ea06dc1d987670ef60e9c44b826b000200fc16586af0fb20f040c58ae1037b49140de807b1376536481480bd2686112c344418b83fe001467c8421122228c4305887f10fa3324040864f1faa2a32000c02f009a00dc0db82750ef60e9c13587850f0e1d9c39782f7076615ec13c8693059a0d6c19982370316289450f89331be237b44c28c6d235e15dc2ba81991196004c45f81f9247200020c5c897077209e43978275036e0ecc4cf886307d20afc02f82f30296163428f824f0656062a02fc8bf046e0ccc349830300be24f44eb82f486b70bdc0db83b315c20f6419a8cf9144a287c0fc8985128e0d662ba85e8859b09d413c8693036e1dec1d387850f0e1cbc1d9885d0c16020445f82cd15c20ccc11b88590782052c179830300be172c49e8a311a1247bc5464303906e248c4c98ea717fe0bd651891ef235e232a166c693000a275c51891af1bc2108491d8a8c84d7225c30c81050ca6033c34488450be230fc2d441eb866a467c55a8a912249013601b81b704ea01341d3877b058a0edc17b83b3059a0f040ff917907ea0fdc0f583b109e61bfc51e8dcf19ba27e47af855283d706dc1d3877b078207fc8bc83f707ea0edc0f58ae1076609ac5128a27143e24fc7368c6d21024b647af82bd150a122418f426b8d5e211479282f5054e) (ReplayFast.packedGroup 6 0x165c2d4867505a5015ea81887a800f019c032827905ee001c03a80010182136c182856f0666015c2f5899307621a443c78017092210b4089405793ae24f4199805707822fbc756841f0762044c354878f002e1242060c00100ce01d4003889700ca09e417b83b3036e02dc37981430762003c00e81250bf218bc9a180c10f620cac0a389d70a19051e159869b193e338c4f0886528a61d0c1fb82870996134416f88c3066e07cc36c8bf706c1049637980b7112e165c6aa8593003228b424c8325024a0b8c976805e82871e3cbba814314024eec99b86d72af1050e354977513750196003807500ce019421680b70226136a08cc1a30b860bea089c65b0382225c084931d0d1206c42b38179073102de32d81c1112e3194344945d2eb501960038067000202dc17d81eb05f60194379811326860cac08c80ee816f001c03380b709b6225c0e48491064a4a944d883e90e66366a05bc067112e00043798065022618bc9a187b1065621245068c6d02320804340948d0f7621f420f80b68233225c0e49799254a116c00c94d926ed044e37988971aaa165c00c8a2d064a049405bc3ab08ad019637988970e3a052c0608d5521e2165c516937d22920f82019c8c70285001e0198ae105ee001c03a80670002070444b81b7000a24f419a82790cb6019426d931d021202dc3448567065a22841cc40658cb6070444b827901263194344862f2686402c1958113078100ce003806700662c8caa28b2f0382225c0008849141a196c6368bcb18ca1a24a4d862f0d52281c4238b0a8067001c0338075000200cc03281bd025501960e08897012602542bd81bd030a196c63286890c5e4d0c3d8832b02260454032924707d2071c6ab86a90b4e290c25a962710e1044e3d8871d108e1aa4a65406585f6045408c80ee80671c0c05c8b430382225c04a80011092196c5078689193e17e4317934310c61ec419583e903f2355c08985a6800f001c570800100ce01d417b81b7000a24f41f7833504f201941828605016e1c7401940b7a0160f02032c067112e000403a82f7063e06dc0028a3113ae0fbc19a827900ca17e4060871d078202dc1d8800f003a1a6ca0a940d18ea277c43284a71106289421289850aee118205bc62f0f624d0c44b86a92eea076c2b2801905361d7a032c1b707de0cd413c85970b2643c46aa80cd093213b41af81e1126a24bc49983b1001e00744f28a250d3632c43a185d110c900ce03283b1001e00740d5869b13bd001e0338001000e00cc05b81b482330cd40ea810f140e24f4671894906163a8c1af8eeb03ea04f423288ac81834d0c195862f0f62019441788271dfe532c08c86811f7e0c24029845d2a5609fc1d540b785f6212450780c10b6e02da060c185109228345e58a1517fe02e431793430f62051c1f480c1112e019419482a2828f06144248a0d1796283c6718335221a3a8c06681f3043a030638e8a07022900ce00385f900ce00040198a4d165e2c8c715884901821d9c5068b311796225cbba8ddf028d04669a1811929820ab44178eff246e19d462885a68067001c0198066829f18bc61440338bf200cc0a7421d912e18bc9a18c290b321ec41958839105e3bfc33a9508829f225c2fc800116861c0c315862f2686212472687b106560fa40fc814f0d520f2442382018756117a0a7c329029d07e644b81c92bd6116c586841f2352547a060c8491c56393450a8a0d07e62ffc636940f177d001e03a80670002225c0038b23164a21245068c6d289a164c8788d55093213b40f0949a800f01d40338001000e02e417d80c103d716dc0c940c185f6225c2c990f11aaa126427681e1038e0304077c5c3034503060c280ef248e0452003c06700ea030444b80010b2e164c8788d55019a126400c84ed000e0a7419a83ef2219078600c86a90f1e56b2003c897000e07243fd80ef20761a3ca608297101a1d840a78848839b08fcb394057912e015c9c4893680eb019c03a80010d4e1c3c0228653108a136c0f68619116e17c2022c84526f201140f641b98d36553c0c5cc9f13c2217c3a185f914e9050e588825516cd01d60a1807500ce136c329889703924c7434485670aca039c9c48a2d14d5050e033814305ee2b840db866302f70014518893d066a1084707839c828701d40a19544829f283c50a800517fe4a7a0a3ca071615050e03a80c1025701dc0c940c19092283c002870280eb019c00086190b2e194c09080b30bda03043fd8a43298201d42d341218c32194c22340ef800e078481d40c18f6205ec40d40b38c32194c81d844680cb1e3c03240678182055406080b30002019c72a83b70c8e06dc0778009029e2b8400793891c2e2cf43dd8a3110fe107c72a870f0d4e21146a38723265215a4169807305fe0f8c0a38143181d03be1db82f7036e432c0c58ae0816703040dc800100ce1c3c35380b300122b840a7812a816706dc1db83050c1a000438786a701de003c6da8a251be2048417b81b700021c3c5708cf903e602ca0dcc0010182019c0dc800914122b820dcc0011caa1a9c42386250e1e21146a38baf148a219c00c418b9caa4e243538847065a1c3c4228d4703d62ebc2788a2d00323a640c581b9039a2014bad418b9caa1a9c423870f108a1c8c21a8250824321145d78a450241030606088cc825721146a38893145a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c6a7803722da4b6476189cb01d62cfc043811316c2049423e841d10f644f432287670ed618045c0404f804244bc02783ce81d745b47b891cd151a45c4542404f802a00ac422804f016b0ccc00284212169021e94e8391194d013e38986a70dea46b45d34037800e5aca00ac0150232001c00a81b5006e0d0c4248a0d179628545ff8115030a0dcc6708645046218e46f44037802a001c01b804f031e0614043802119aa107c17d81eb015b1bcc0194037804200da027c0150172001c00a818f030a0084420404385820c643ff40158042013c0438663000e00545268b2f109243540018cd5141e28545068ce1193e26447368bff18da066c0218391253a150478d8a8d119e2ad44bd92d700f22a146fb860b0d3a393426a863480f321245068c6d0a82232c4c48925151a25ec4678a1517fe3c6c55a83911cda283c4c88003028e0c6430587ff1c9a156c0b283570bc2003426a4043802a2cbc0278087000e43540818cd519c2066c4248a0d18da28545ff866300862c2c2a08db28087335420f80031662338432280b5164e00dc0358042802b013c00a8079066621241c8929d041e283c5068c9f18da2f2c8b692d901d501e600a804f1092283c64f899f22da28346368ce307221f0494e887b0c9e0ccc2a08c57194d00ce0e483af06f500560818037009e021c33180070ca600cc5348333015a212458c8a0f142a28340fd80e9193e338c7368c6d1796272c7618c37083e005435480b516ca47940928e8308fa1074290913d0ece539c27184eb26fa4e241ef807907c104a61ff839b1e2e0aea00acb9314ee005471040ad8066021c0948033020600dc04383af015a34ba019c087020600dc0278033109228346368a1517fe198c00187c119aa338420f8177029e052c090417799aa1f04670819b1092283c64f916d141a31b450a8bff1cda338c8f292e10666109c62b89bd13fe051a0a7c19b287627c421389bc8297194c05a86190ff63b7481d82110d223caa019c04f010e040c01b824d1092283c64f916d141a31b450a8e6d19c600cc09088c723ca4b841998c57028d00ce001824d22da0ebc03580ad14da00cc4e591e5028d04a658081210b762d92092d16d23ca4b845424103824a013c04381031092283c5068c9f19c600146368bcb22da31645a18b0d0252267c1c88a85235208c4a8f8de9032e412c0748a8c82532124507800516862c345068c6d142a2ffc33187c119aa33840cd91a9046203a416d4103809e09340818129235221241c8820f141e28545068c9f19c639b4636916d18b2051e3e092d9028d04a60de8b428207093402780870cc6040c0bd8b42820746a40038849041e283c50a8a0d193e338c7368c6d179645b462c92d915663b0c3e089bd02fa051a070c1cf0e6a0062059c06d05421e6c7d583d080d70ebc0e482090f364674073840101c1013e003809d021e001c5ca8b3302960d0c4248a0d179631b450a8bff196e283c4c88ce302522c7401b8a71010e3ab45cd8247066608c40fd951f139615047618de913e223144678a8d15aa239c45e8a8504ba095c02784bd03e636c4378806b055e040c41888790b1202ca0a5c021000e021c01b809d075e0724599814b0ff606f4038806d064e21245a3938908aa283420f8c6d1a9646742a4414b800e0aba056c653039218643fd81cf0d0e17b43948539003102765398b04810f0f3c04e8087036a0d0c01b8115000e06144248a1517fe063ca3581c706fe1aa41998a0d179608c41c2951f032e31b45078ce302c607541b98ac725b23c6c6fb8a8d0d3a227c0568cd105ae40c2043c09d021e177400380871656298482b8b7f17062c549a88ce11092335419981fb033628545068427041e2ffc63686f113e22ab41c889bc810f1774003808721aa2cbc5998ce113d2335450a814b1419021e2ee8087029e2c64199884901d2083c50681fb18da3d7c8e68e830f020a420a7c5dd10921f0466a8a15141a33840a5ce6d17fe31b4324864b0f8216f43358d450da6233c118896f0955021e2ee8007172a2c7442483330462547c50a8a0d03f610a42138cb717fe31b44f888cf15aa22f4043825c82532d1c27f8b1c82275a3c81d85f91c56394c3b38b811016269c06684cd10e1027618780070042093408990d516562cbc5998ce11092335450a8a0d1cda31b404e8b248227044c00381c500420ebc126812914c2415c5bf8b8319aa21241998427083e283c50a8a0d041e327c7368c6d22da051c27a8bbd1131051e5428ae9076904a6010812882870fd41024129849a001c2de8b5516b221243e08cd5142a28346708e6d18da19ac3694113800e0084092811304e2061466a818e824b00840038b2f166621045914113800e044c82b839d167d044e01085bd037a2ce2063cb41237e2cfa061c5bd02c503062de870b16aa000c5ac4075864616f41aa40078042001a033c3f32479019664f91071eaa36da003c001000e019c032807509b6196c049870f108a1a9c0df81090466169ca01805100aa077c09493291c6e060c0bb868880eb0004387874b108a1a9c8c280192aba303c3918baf07b6000438786a700ea1e8c24d902e80eb0004387825b1051019638788450d4e4f14032865b0b52067c9888f1d0e1e1a9c773814f10350196b5a870f108a1d2c6079185278a1a9c06180c72776) (ReplayFast.packedGroup 6 0x7f433694d9046623cc26d4043908a1c4c3dd86ff0e4617f421a927509664f24a6c8a2d038205340b74005800200dc003800905ee0f5c57081b7000a24f438986a7108a0e749819014804f005401b80010012001c02186ff004e0ee41d881b7123e198c1d382f70766194c02683c1066603a4035830501b6024c04e8a31146a327c4f0818b1cda45b48f28e530a761a8c3fc8a8902e502768ba8429137a14a49658ef51cee27e41fa861313c2062c544853b0d465a7a049cdd31ea242cc51885f90c260c4c4f0818b0bda2a2435184c712425752035c8450c3203acb47903a809b194c42286a70e260134b3695331ce203e42fb404d8e26211435393df09621c1c0a880f90032083411d40278012009a021c001002a198c00482f7036e013c0bd8ae0806f00240268305000e0e9c13c82c5002a0bdc01b804307820c7c03581b70c0a15bc3e083b3066608c407480db192236a434e869f0852024c3268a8d0026049406a8a25133a37b42c784b90de1024e0db86050f820ecc43d836300ae28cc1fa87811bda22fcb8188ca80d7001c00483a70f8206dc329804f123e06e41d8404f8ca61aa402780710c7e1e6c27584e9145a04a2021c04d0086136a027c65301ce1ab439d4043849a00dc004804d060a001c1d382790f820b1400a866305ee06dc0878333063e010c329806b123e0ec434d852b031624f44eb8a310f9a066433f4043836e036c3e083b30ade1814027864d0c9e010c5198a31126637c46f68985193e0c2c78d91e51c021b943a891ba80871f0496c8085119e2a344958125144a289c4ce8ded1cda0d5c02180d500bb12fc2c7404f836e18142b780db0f820ecc43d836300ae28cc51883f50f0224cc4c288c30ea246ec054404d8012001c1628279002a0e9c17b83b3036e00dc1dc86f3009e0f040498121009a247c1d8833304620174085844c809b001c1d387c105ee01349a183330462362c0594093800e00241d38279009e0f0400a82c5006e1bcc3e0866305ee06dc19987fb046203a46d4841f085202cc48f83b1021614ac70188811379013e00a80370772002400382c5074e09e43e082f7076606dc18f833300660484027891f07621a6c295805d1ca638c4693919f144a193c21385771bda0d5c467405d8d361f042fc860b0c12165c0668a9f07ea22fc48c805d0b962614440404f8de601349a1879b0a9101362cb90f122924df475983e52af20a8499b40338de607241d787fb00660c9c10b8729083e28b4a6c887d1b5228cc1138df104f60a7c08e8f450b4e3dd425680e4806f002400383a704f21f04013c2f7004e06da015c0bd054e1e4200ac009076e0a040038009009a005401583d7076e071401b83cf108a001c1d3831f0ab206dc0278e770ece247c922915d134e090c3f7404f8bf240ec8788976806f00240038845074e0c7c2ac82f7076606dc3dd86ff006e45744d385ff0c8e12c435c8ad709c205aca0281b305f100ae004804d002a0bdc1e788450e261a9c0db8ba7016a12c4ab68ae0802b00ac9c0802b000e002400a83d707820e9c13c87c1038a01341db82f7036e0eac19982311b52107c18f82d705d20ec435497791076013c07a8a2112ca0f84050902e809f20ec77882a705fa0f9c510845c8057001c004801507ae0e9c13c83c10f82013435d83b705ee0ecc0db8333046203a46d4841f0852024c18280db0b6208c43e0802b146628c46f68c9f228a37dc8b691e50d3a210c027402b8f822b1c01588cf024a25bc5128ded0955024e0038009074e09e40db831f05ae0ba41d886a92ef220ec04996110dbe1b74511849925e5024e2c98c412075013e30687c1009e1e042ab8e76809f1f0445f8a85118600ac79e8a331bda0d2420a402b9ebe4b645638a8c804f0e74570401580120bdc19981b7000e0e9c1db8279063e09343e083b3002a0e9c18f83b70ab20ecc0db8a33146228d46f88c9f1cda02ec7b8916d0c6e151457440158ab21f047af92d9158e21ec43e88cb0cca1b4c73b89f90f021e0c64f8f71117d002601080270256001c01380931092283413480150056002417d804f003e03ba027c04f01d5024e0138015001200ac4248a0d108a1c4c35393c5191a55b405c408781261a9c04340938cda40ec9a1879b0bb1021e81d859302c208f41068f750932080a013c021004e41c40438027002a040c0044027812600540158009004e02b45268b251092299c591809d289902b60138087810e024a04ec03f003e28b405640879092283c5068c9f19c631b45e5916d133e353c96c8ec3010d009e004810f002a00ac422854d03da12c42599237078a0314424802716162294b478b22804f001c0048015005621142a684b103da48dc25983c5018a009c42281c9013a044c38140c5875e1c4c1908670813b194c30c85930ac21a1a049c007013a001c0a38015005600240a595c7055e007e0e48845007e1fec3798055145a0f14036829901260f8c00f8157018a3e5a0a5c009000e2ccc00a802b108a0ebc41182af03921fec05a83c50e522d1a0a3c00716660054004866302f62d645a3917f0227194c2f3410389b603ae32980070c321c142cb404f908a1a9c64680b92d1e55b42f3903b0bca3a62004c30f004244bc00483ce806f21144d384eb1d3100260278009109200540158845141e283464f8ce318da)) (q (ReplayFast.packedGroup 6 0x24e0038027079d0246003802702420f3a043c001074608648f080f3233a02fa02fca07161d00563818015000d013616b8de4806749bc04694fe804f23dc000401580021bd494893370436103c407829c8017000431084e3131a161c1b840078016001c0c280b9023600540c986930cc60cec4248a0f141a264c2b7803c8017002c331803317122d045328849141e28346368bcb004e00f6210833b18da2f2c01e8f888067001c0198d2e807b296c664803c8067002c33180070d26118c4248a0f142a283466e8bff18da2f2c6908de1235e0134116805f006610840f740338cc621245078cdd1a4247cc1168033006201ae02184da80cb14d411a901480bf54e419d8e34809b001c38140438002194c44b81c9074a04dc344403d833226f201bc3390b6e0d52019c849141e33743498c9f045e28347158861214e0fcc6a08487117e31e40eb400b919a001e0058007030a02e408a82712585001e0058849141e33746908a0d179631b400380ff0066299c11580271632569c452833b1786405474d864d14b600f411480fd151a40e444f4033800203fc5068c6d142a2ffc65b8a0f19ba0e345a18b0d168200cc3f9877f1bc2412c118913503122bd456a8383167100ce0008a1517fe4a441c68b43161a3ab45a28bbb01b1002e003800b030a046c34980b903aa198c4248a0f142a28345ff8c6d1796503c8d7833b1f1240540cc8993046a142a010c001042a082c9a1851a80270004196877f0746157c3708d190ace18ac368836b03823554a468fbf26c5002e4248a0f19ba34845068bcb18da001c009800b14ce0084013c22b045a412c53e833b084240544da830b03cd00860008c6d2522569c5ca83a3112e32343228e0910764fc2009c001071a2d0c5a088490efe0cb45078c9f0026164c2fc93431c5626bc2078767079229ba009c0011092283c66e832d07461a4c24090a70d8e1d9c01881f326c6446411390930146505a005c0ff000f001400a80071092283c50a8a0d142e333c66e8c9f13222ffc63689c31a420084005838d16862c3459f8b410fe6412c8f98ead226a3d7c63185ff0c8e2fcc0b48165002500860108849141e33746908a0d179631b450a8bff004e2e245038b16804f327c4b6802716fe569c16191071eaa0cec52d8649194d009e64f896d00ca281c58a4021800221245078cdd1a4228346368a1517fe0e345a18b0d167e2d0494f8231226a3d7c563941717e61eec0af86111776393416783e924de519c7cd40158172058c1388849141e28346368bcb10fa3d542e089b4800f0054003800b90922834636800b192e2df2005c849141e33746908a0d18da08b45bf86472b4d001e000801f074609344248a0f142a28345ff8007004220e441d826100e21884271800900360244ad6400799ba348464f80311d7626bc3678005193e21841f883f318da33742bd80070d861b14a59833108d21f9c45f895f001623f2010c00107461cbc4248a0f19ba34845068bcb18da252464f802117122df4a078ac71eaa0cec80a8e9b08422a3411a913b11d6246c476402180021cbc4248a0d179631b45078c9f0af625b401083e907e6034441f8331004e2dfcad382c31eaa192452d8e82804f21245078c9f12da28345e58c6d142a2ffc0cc8db6804321245078c9f12da28345e58c6d142a2ffc4a48e4d10c214243bd8021220e019454495a713e6192419d8a5b0fae2f0a010ca9902ce3baa00fc00101e24abc31286210e550056002838d1686294459f8b410fe61a4c42482c3141e28545068a17199e337464f899117fe31b44e1822f235e3d7c5f9815f0c2239344d78e8f07d205a40b28bbb001a191c009c2391799003600083a301a2003441d8e6704c2138cb13400d80020e8c068832d107e3d5c937880309d6589c40793628013188452286ac800f000464f8cdd1e222e4c5c0822f00c900161a880018042002400983c1000a009c0008037002a001c1d382f7076606dc18f800d003e0c143028e130066247c1d880571c0239dc6938a271cda443caf4831107862a1419980da806706dc18f83c10c0a384c1dc86a70d760ecc19980e901b600cc326864f151a04945428a271cda443a019c72f0c0a15bc373805710f61e043c18a3314622a244548985132222e44778a390bb6353423881890ca21a9200fc0070012211435381b7007e007c01986f3145a247c1d883ab008619148d685a48087001c00483a7036e3d44b1185f9061a165c22a84570cfa1c12006c009000e005401b8001004e001418f801307820ee435386bb0dce0e9c17b83b3036e1bfc3df87c90f8e00cc182856f0666010c43c864f08fa02140928a251be226141c082290d4a00342dc8a9480870ccc06d86050ade1f1c3e487bf0f7622e449e8a31033211f404288eb024a289450f898512ba28e42ed813f08e2002c3524033803e1022009c00905ee00dc0028333049a009c00086bb002a001c0db8043009a247c1d8805f0c9a193c01983050c0a38040418d27144a1a8435184271266004c54680d52376240c0a190ba806700240038015006e00040138005036e0bdc026891f0762017c3228043108a0ccc01f80330e0a1bcc2d48a2d277622dc77185d880bf001c0048043108a1c4c35383a7036e3d4402b85f9060a021c01f85970de628b4382805f014e5362026c8450e26) (q (ReplayFast.packedGroup 6 0x11405f88970392044a022c395022900a60008029000e0e2c38b8045065a030c05e889700a606840e68285105a20bca6c87d9230a099c38f91288243000409087231052023428a94cf0b3504863ef85631051030e01480070716044406188cc8237000411e945481870114061801e814b04541cf81a28053029417d8029061e029600080bf112e001c1c580a51f72072402a8113825e0424248832508be11741f493a1083e15f46cd40a5817e001c1c5811100264f841cb8af880270004088832d112e4a44010801326c65214aff80a5004607046328448822300040e484df1a2e04440d7842f2742159cb008d9a822300040ee8d16821b000444b81370e69042e1ca8b14820700049d3806d00c903d60008055004e4abc5d4934b034a17e43109119256e01cc4d79775145d03962758a430219036e000926f09d620f41968f9f04821d74517872506021e4c1a988150505031e0008261255e14645d440bf800e524c05ec001119a001c1c583cf08d6007c95780f117521f0c28c93a108920eb423a93690b4a2354a42864081730004389826e805300042db85c303261dfc0d14007805202e44248a0d000e211464640a38e1e0004353884d035101465d3821900a101f600087132e724c341a68088808f00048ce84110d4e1c4c023826e8053028c03e8849005202fc3028e2b0e0602f439780d4817b21245078605133615bc1648a0d179631b453380c6805300a400380bd00022114426854c81ab0abc3b586f6817b028c46640ad9d0e0002051c029004e00040148e87000d0246000919d01e649e42cd8497188500ce00080c52742024405180331e5e0d1c37e80f31a261c9a051c00120b225ac0ff859a8123000435386df055a4c54109808d051101f6000800700521c3c048962d00f9024600380290083395438780bd00e6011402a804080fb0004022870f0d4e2134390404580021c3c353871b04de086455e92df0f61010600082211d0d00f62c984811f16061a014c09100620104715884901aa00a430280be8053010404880d51092283c64f8a0d18da27840148cdd007a02b2020c091008221245078c9f19ba02b400380d509b6000403e83a50222028c2fc80db008a194ca3a40db806221245078c9f10c20fc41f98cdd02ba283463694430be60bc434a8d93051a52cc7aa8272808303544668001112e0cb400387170746010400093a1119a136c44b81c90ace583c34740419a2e29bc37080530382521402040d5812200c471580010bf2001c2b692af0b2e04e40c6857e81870004422871703960e8c5d492af060e03c428c84170f864adc9258640815b00c40ae89af10c205c45a28b410d2a52cc05640bf94b2030a054cc6b02b9024600380a9108a21245078c9f01ca024406a80da8123001c04880a9108a21245068bcb18da0394397857b018e001442480bf14a22d0412f8b0c8123001c42280a91092283c64f8cdd049a024407a80d5909228345e58c6d01ca1cbc06380bf941a2f2c06a4091815221245068bcb18da001c072872f0122031c07485f9176e38ac53280be81d300049488021007e0e8c42292af0b26014c2b0921d003208fc9f340c7800e1b9c0748b46812321245068bcb18da283c64f80e50e5e001c37380c7045603a474d809118aa299a054c0e5020602a438141038002001c0818bbb0f2a072c079934b27760f3a081c00702061f6400088450d5e15b43af8c4305fe1ae2081c6af0e2e0cb41658d4718925d8c2b440f5a1d6001442f886102e22d1c59c8b3b1682479424581e4812b000493784eb012a104404440e58002039400386af108a040c07a800103961c62081c001000e211407286af0cde0004003884501ca1abc081810b04ed043e00086af276d042e23d84790945040e00088450d5e007c062883f01ff063422440f5acde00b413b40ef859e0514ac1814881cb0394003403580021f6435781cb006903ae9a5800081d30cec11240e5800221143ec86af1eae310c35c872309d61c5c17f8c1e80c34b6403040c381862cea014c9af297e3b1ca2182dd285e00a48ff40db967643ac70040d594ce24e474d40cb800217c42f680f7028a138c39540c58d5e01c431084c48187299c5b440bf94ce43aa05ec0010d4e597205dd2af000102d64248ca1297d02ce0008a4104320e8c43880dc815b00145a0822f15b90056000878f0d520b3c13b4007802a0614003818f04e23352003c015000e04ac17d809d01850136000929100990286329898d0bee187c86e91ce813300040e483a5025d017e30d806f00bd025600084eb0195017e35480a109c6017c8ce94e680bf025432a92e50bdd00ce0008499092e1b6401940158132017c00a80a98146136a053c0010f1e225c9d0807304360cac82c95d92962541424d847529b24a6ca7f883b1f3e16bc6ab9774814721245068c6d0456043c04840999092283400a8099007b198c01e40a180e21aa48ce84e32679026602f88cc812713ac99e4091941a2f2c6368571141d019600093a100e604d410d800101320dd202fc00110920054003809101264a4499b821b081e027402f8b9514d2299a02fc849141a31b45e58a0f00ca02842e1805e814300041d18e67191902760009291266e01c4207821b112e1ec4195887105be49bc84994ff06824c8c4b594d9185216446aa8cdf2719) (ReplayFast.packedGroup 6 0x5c466e86c5045e52cc0a488a921be074c4c94017804200dc00380c3031a053c0a081f3002e3aec03c925b0d8a2fc40cd8a27244101e671585f90335005e00380c3029e1e4c00b402180421dec5c48a650f061fcc0188767049a00dc00380bd2bee3354214814d253a12ec03c4021827a00dc58280070186170404f8141022600845c1413d80621d9c00b40dd8c9e10a443f4017800e04f401b80c30172027c196818d029e064c06880dd002e124c270824b0ede28b402981991e5a0a0a0a6c0c30172027c0c6814f029a064c068862101ba127c79c827d09263e720c0c0c32d69051e0a381810ba50646061883e800308840004005800a06420d5c57f000104ee09d800083534a1c00041a5920e000209bc137000101fe03f800081a3034400041a38ada000206ec0dd000106861dd8000827304e4000419f881600020cdccaf000106663708000832f06840004193843e00020c7c77f0001063670e800083133c1c00041879fce00020c2c3470001060e40780008247048c000417d889200020bdc6ef000105060a0800082ef1d3c0004173978a00020b7c585000105ae1b4800082cf1ef400041639bca0002046c08d00010586937800082bf3aa4000415d8e7a00020add2910001055e0e5800082a31c6c000414f84c20002093c127000105360dd800082971cb40004149800a1f9a0a3c7b7000105160028adc82874b34000413f89ae000209ed189000104beb058000825755040004129aa420002092d3b90001047e9d08000823b2ea4000406980d2000208ac0051589044e7dd8000821f3d5c000410b9a16000207fc8d5000103ce079800081e303c400040ed81da0002074c3670001038e1b6800081c300141d040d5800a081a063c36f0001030e1a280008183101400040b987fa0002054c2130001029610c8000813f0e8c0004077874a0002037c0e700dd01d604f8a8c80df00041a281f1003603842718e18807f194c2f640378002001c01b82fb2c1607aa01bc001000e0ff41a2803f2cf200dc0548055039201dc1d2836f2cb601c41b684f71a66038c037960b025e04240ab851d0172035403a86050b6e0294715407580ea21245068c6d0c4e168473840b9800204241fe83452cf201541d2965b00de01448ce885305ad01de00083a5000e0d141fe803f06de34cc071965b0152072430d81cf09ca28b400c82ab1fcd018650a8bff161e2d547568b56807f0004003960b0256000401b803f000e582c03082af00ee18142db80a5176e2d4a03bc00514b22c445b1807504bd0186000803f000e02a433180372c16018405c800680c329645b1807516d221245db877b141e28545068cdd193e25247368c6d179621840028060807f0004003960b118e01dc0008037000e582c46380a90182181415785b7007e2d4c31e8b5700622edc693869506ee020a01fc001000e582c46380370b6e0d5442281fd007e0f12060c0a90002001cb0588c7017300dc2db86530bce0d52054c001070e001a01bc03700aa0004003960b07fa23340e4889701324a940848490806f0004003960b074a0ff468b88cc805300041fe8345023d001e0148037000e01d42db80a5872a2c3a03ac3951621016e0008845274201cc10d836d0f7a016c785865929b20c6c18e845505be46742214051800207242c292950d520884377919d215d00a601b800700523ee2022c0a51b920e7c4e24029800e0e2c01b8055008a009c014404597da0002014c001005200dc003838b04da4abc5d491190a324e8461792b7008a042c0f1880f0f7a589c0604037818e00dc26d40498d4e02e201bc0c702560004063803700921a9c3898050809300040148075006e2114063824d000e0e2c38182af009228cc5188a35127e327c73680a90ca615340f6806705b212c425994bf003248dc1f4820b1f620474a1b40a9815238042db877b16a502a6002916f01522d345b1877b10be21841f9860903ca12fc3fb88010f922ba2033c653018501260638029055e1c0c02490410ded01260148037018e0abc381904500ea1cbc03385b714aa2d4c3bd833b08422f0c7c48645018608ac0418e0108fa1a645508a1f123604f44a3804880cf00dc03a8029018e0abc3819045108a1b9c1268a592a722d8c43f887d19920cec3bd8645018608ac23e8085121a019c512893f1be233fc744838880cf25b442f80670c122a12061c0c30c361ab2063c03700ea00a4003838b0167000406380e9268618ac20780ff2b2500de059812b09b600a40038075016600dc1c580e5005234bc15780030ded0396000821914fe072407280710f321b8c2898519092a1cf4343837d29b20a940d640e5800208649d0930d25be399c937919d00e6204c2d695d90e0210ba050c0010432194c02f93a12a824c347338f0501ca028201bc0b3005200da059c0750052001c1c580c7017a014c000821923c203cc99b8071064e103c26b8261089202cc0f490f12bfe0d4c34193ee818f0ea400040bf800203c404ac00103961abc06282610e56189404a4075879e01d4003838b017e2332061c4a3005a043a05fc001108a03c49578ba9018e1f0c28c883d24de016c9d0872b096241ac0e192b0817b0e5c1b24075879e00040ad802900e9025e00093a1065a20a42b48097290a0ac446a81c32b7201ca014c001000e0e2c0148fb900aa)))) (q (q (ReplayFast.packedGroup 6 0x2c01483b1001e007434d80111a4e217c20f8a27030e27949544011800e00dc34d83b90c22183c0088a31193e2784430874505720512008c0071e2a19140dc400b800e000c002812307820e4c13c82310fe62b8429b84211f8e36a449e89411be21f4c3ea8c9f129232dc519913b1eaa2b541c1831e8013001c01b86130c2a2a12002c00300220c1413c82750012001400583c1063e004c1d8800f0492272461c8eac8027136c05c82bf017a225c03b931d0aca0562008c009000a002c0018007031e09e413a83c10172030c44b869301b202dc1d8800f003a3ab44eb8cdd13c24b047c8874503e6120414380e30b264d0c750808b145a10ec4e6400b8172225c49b803d09b5001600180110782001400583050ade2b84004827904ea1a4c29b84210462264c8b1893d07264be417980fb00aa0262008c00b0012027c08884da8017000c004818f05e62b8444b827904ea1a4c29b815b0842002c1e082311596250465b8bff1d5a37dc1d887bb17760c7c1278383061a209a005c09f0025002600380370006001413a82790fe60edc2ff86470012002c1dc80c30172004418285b10b06287c4df8db5257a48543c3814502d205943398a39132208dc5188f5f0a65004600183b70c8e09d434980110782006c3dd8019002d006ebc4887a8033001c323876717761e5459e80f31462592c0c94017802202e405e801710721ad4068816b029a464c00c819f0ec1004605c809f031a03440189775085a05cc0ce80fe8017000c1db828100062b8400283b704f200441e0853700160bcc08e80bb01d614641d64011800e00dc0018ae104ea00141db864704f2093429b852508423e242bb8575146628c46f88c9f167a4af4883896d010222fc4a2889b046a3f1c1c4811701c1002600180070762007493b40058006001c01b827904ea1a4c0028009060a006c03783b1001e007401f83c11d5a275c5ff8cdd13c2486c51a92c11f221d0c3a281f7090e0a1c00881871306107c97a8882807f000c037801d001e0ec405c8897126e000c003827904ea1a4c25080531f22272461c8c171b321d0c11384c7027e039c01f401b80060024002801b0782000c13c8275060a01ac1d8800f1d5a11044eb401b8006001c01b801b003a003c1d8809f0a6e0024182800504f209d434981110ca60c7c25080532542065c8748f910952129c2b989c91872305c6cc8f1b0e86089c451813f12fa039c26990372445006e0048005112e027c09b81110ca600fc08685f10d5a032c27588b7290e047c0a191dc80130414002c003000e0edc0048005060a183400d8a31193e00a44d7401b817200a40018007018609e41d8800f003a26bc9198a27083e2794b5083de800b000c00483b704f2006c1e080cf07623ab46f68a33000600dc0038275144a4af44f182790d260ec4007801d135e0de43088004803701ec004c003076e002400182808013000c29b8ae1076e09e400483c10462002c179800d8006001c078807715c203d402a812d144a03ec6f892f88017000c003803704ea08dc118842107262b2c6d4893d1be21f4c66e8c9f146644d495e91071eaa329a004c003000e00dc126857b15c2108413c82750d2600241d8800f003a48cc69380791461002600f8053013e002c41d8161021e13ac06d97750fba197c00485f7023e578c0d380fe8017000c04f8ae104ea053c31084e30f26006c006800b02660fa44e489471dd500de00183b2800f06dc001c045009a000c003803702163ee2026c003006e02b40018007009a2124085808f0b860182026c0c7011a21245068c6d141e264464f899b0006001c1dc810b009a0304302856f242a380416482af23ca4a7408a816d02ca16dc697858f211e335496c842900e903064248a0d18da2da45b28a59223e4a7466a92d908520304467404d8006001c085808d006e01341e740f98d52138c3cc849f15ce17dc26c80f8818f001c001804f02910306588803715f221245068bcb142a2ffca1d8cbd1e361bc434e88a301fa1ba205ac15b266d0296052871d034a38943d880f3025102360468002811f28545ff80371602023c581408d806e136c01b809d079d01be03780c1018607c4111806e8007000c022c037023100c64dd8017032603cc5dd4003806e136c00180450061000e0018007018602e404f818d029e057c063808d092612c423f850f033501ee061818d029e18840cd403d818606340a7862b033500ae35780b900f628040154031806200dc7dc88491c56283c2fc8cdd007a433a057c845018606440d581a30d6203e40a34045800e000c010c0c31229005e4dd807f140228b40c980f301ad000e00b8007077205040188ebb0042000c02280b51c5621240b88a0f19ba327c690822f29660512022c03700890086010815302823aec0188017006e3ee409e8b8b28c602ba0a9c02102823aec0188017006e3ee40828037027a1b3a0a0c141006e0d942e183548283050401040d982a603620a6c0b902ee10b43184141800e005c01b8fb9028217e471587670292036605b80d8829300dc1e74141800e164c2cb80f3177605047d282a902ee5dd20a0c19b00e60a842e740bd88560a9c0c34017802e008601b84da80072e345c480031715005e00b8021006e001c05e8e2b0bf2030c0c6819b029d04f671588490bf214f203ccc9f10c2) (ReplayFast.packedGroup 6 0x28c464f8f5d07e645bc51a8e6d1a4e15ec18f8beb18a6390a009c001000a000c00780070022002c0098ae101721bfc2798017002a0edc18282750ca60c7c250818b19d6363451889c90bf200ba00bc00d0006004c0578ae0802700040038037001e002c0018011000a13cc13a86ff2082108451883bf1a4e3c0464f89e108de13eca5f896d18460fcc03188bf051e260c4d98aa509a6185c29681748023000400183b0801f000400380050006247a000c00d0042005c0078055002200048ce8012802f003405680108027003400280130032005c007805500221abc0e48077013200040848d4d00b6006c01180a9035205840718c4d2a0a144c73a8761054a536200dc00d00e204246a6800f02f65b042708244802f003400780550022005c0564019801a004401380ac8027000c00883b700260c7c2d885bf060a0684179401380260034008800f2d6a05840b3802d09d61b540ae806d05c20222009c00d00221abc0198799233a047c0798625030a0242008c005001e09b4006800f02ce2452007c005001a003c0238150801f00340108003001600dc003801104ea003c3978ae100320c142b78e01144a287c63689470a6e108400992d917863e24ab880dd199211f40ca891b1dd60f2c1f8829280330034002800315c2004413a809f002602cc1db40138016001c7358fb480230034001831f0022004c18285b103b20eda009c00d015e0046008800d00060c7c18285b100ce0eda008c00d013e02fc0ab809500a60314079814f02fa01cc07482cf064e04fc37d8284801f002c003800d00061d9c3bd815104e9003600280030016001c13c82c50f820034008891f07621a6c009810b001e0f02009c0030016001c34d87c115c214dc2108fd11a4e17447274011800a000c162831f00220b5c0b7805500260c142d883b709b6005e03b80508027000c01380b505e616fc1db4011800a000c085809f010e0c142d883b701ca0f1a006c003000a001c005803704f20c7c3e0800d123e0ec434d82e900220f0400d8ead13ae2ffc6f68c9f146a27ec6a592d9221e457c3fb8e531eba0f0c0048d4080230014001800b000e00dc13c831f001a0ec448f852b0d361f04162810b15c25e4480984210aaa28c404d8e4f193e134c7ae916f1ac100360058003000a09e400983c104620b1416b816f00aa1f0400b8305001a013c05e81c5148a1d0419780f9026a05fc0bc8107004900360028003001609e4118831f0f820b14006838b07260bcc0288010802f000c013816305e618941c9800d017a1d02009c007006e002c0018005058a042c18f8087060a14dc13c8ae1202628c43e08a331bda3c6c64f8a8b154a16c41db805f025645bc8f28d691186264c34e88a3013e0284329806901ee12dc055400f9d5a006c6f68880801b000c57085372b91002e0028003074d001600280a30006001c009800b060a003c302856f09b601dc00688970392128400b80cd0b1e2674512886507d25e6422c8d17064a0154a328490802f072403b81310f86015424884df08560442009c00b09b6001c001834f000a003417287d90ece00ac57080550d5e003c00583050132005c08482270cc25604b6040118b620eda007c00d001e002c26d400f8ca6225c03b81c9263a1a242b380e7023e0cacbcc400d80060554005c005008200140058845034604e435883dc8017000c003812f15c2063c1db807701e20014005814b001a17fc3238f891462327c59e8863135e1d9c1f487d919ee060a006c00b01e2001403b812f108a1f0c0068055025a06248c282272d81002e0018007031e001409783b700ee1c5c196811b006a055c007801f1c2e1eec0908096800b000c01b800700160064007801d04f20ec434d800502460f0400983050c0a15bc00883b90d760c7c1188c911d5a0cf419f89d713ba266c64f89e1122e21943a287430572132c26880b10076226c2c7891d1202130c60a80d504b1006600880b90026030c00280c9112e0064bba81c104ca336c3464019912e02f43c786a90172030c3ae89bb00fe40a4516843f0872159426e813a8027001c00180050016004c007801d1c2e02741db40138006004400280a5078204bc17986a90f1e0c7c0258279001602741db864704620e4c00987bb2eea21ec0a68a3310e2244c968401381861d7403f90ff145a51a408980d68023000c00281230782002c008830515c209e4009831f00aa000c11883c7002f001c44b80770392026407d810925f2124449e8325193e5cfc22f401380060554008c00315c2001404e80270a6e0edc00882f28017001c001800b000a048c1e08279002602e401483b1001e007434d8015076e194c0dc40158006001c06183050c1a36d46938a27083e27949e540138006001409183c104f22b8400983b1003a4022009c003000e00dc570800b060a001409183c10d7609e43f9872f0d521e3c29b8231084200545e18da914620e2c1c98c9f12920bcc6b4913b00860edc6da878909ea0194009806d01da05840928092802b00143c786a900161eec00a875d107613a427180170ca6010c053861f01de17c200bd381002701dc081400b800600140828027076e002c17940118006001409183c1072609e411887f308423f1c6d489411be21f4c3ea8cb714663d54042831f12560162005c003000e001409183c104f2)) (q (ReplayFast.packedGroup 3 0x287c49f8e6d13ca31b49608bdb2bd2308c06e887d03a2154415a8038802b000c0088001000a00dc0058007002613cc13a80090dfe3a3ca5f860b0c12051496b911b045d004e00280030002003c0038011001613cc13a80090dfe410421083bf1a4e17447804009801a004c0c080050002000c003800b001e004401b80130dfe2b8429b9041084228cc5188a351a4e37c464f8e6d0bf245bc7ae83e907e6005418280092132184c54588c312f2005c1e0831f1c8610ccaf4855109a62a3472786a31146040497c82531d35005e0068001000a01240a8812700f900560028001000e000c00880370016003c37f84212082) (q (ReplayFast.packedGroup 2 0x42c18f83c1221e39dc8af88bf002a1a84351889f01a6017200ac001000a000c00580070022003c00686ff00120c143028d2708422b84009810b078238045138e6d221e279402b864f0c9a020c3a2833d007100360098027001a02b4009c0010006001400380110016004c13a80090dfe0c7c00a8a25144e) (ReplayFast.packedGroup 1 0x80050006002c0088037001e001c37f8009001a0c142b786051c02015c6938a25144e287c326864f084e10844ce8e6d18da037c5468ae10026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2885 u52 52) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3833,Z863,Z863⟩,(R u96 Z1510 96),Z2333⟩,⟨⟨(R u7 Z296 7),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,Z1693,Z2476⟩,⟨⟨(R u27 Z486 27),Z3488,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2639⟩,⟨⟨(R u70 Z676 70),Z3668,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4142,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u44 Z2121 44),Z2767⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2903,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3874,Z895,Z895⟩,(R u63 (R u27 Z1547 27) 63),Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3965,Z1039,Z1039⟩,Z1744,(R u57 Z2505 57)⟩,⟨⟨Z558,Z3524,Z558,Z558⟩,⟨(R u96 Z1194 96),Z4046,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1958,Z2691⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1401 u32 32),Z4162,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u107 Z2214 107),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3027 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3901,Z937,Z937⟩,(R u96 Z1622 96),Z2380⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3983,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1812,Z2560⟩,⟨⟨(R Z602 u5 5),Z3577,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1997 71),Z2719⟩,⟨⟨(R u96 Z775 96),Z3759,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1434,(R u44 Z2242 44),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3923,Z978,Z978⟩,Z1640,(R Z2432 u127 127)⟩,⟨⟨Z448,Z3417,Z448,Z448⟩,⟨Z1110,Z4005,Z1110,Z1110⟩,Z1884,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1293 u58 58),Z4115,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2039,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3803,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1477 u125 125),(R Z2301 u61 61),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2889,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z872,Z3841,Z872,Z872⟩,Z1514,Z2337⟩,⟨⟨(R u71 Z302 71),(R u96 Z3303 96),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3947,Z1013,Z1013⟩,Z1705,(R Z2484 u108 108)⟩,⟨⟨(R u107 Z507 107),Z3500,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2644⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,⟨(R (R u27 Z1348 27) u59 59),Z4147,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u44 Z2128 44),Z2776⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),Z3878,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 (R u27 Z1553 27) 63),Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3969,Z1048,Z1048⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R Z575 u108 108),Z3547,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1202,Z4054,Z1202,Z1202⟩,(R u7 Z1968 7),(R Z2697 u100 100)⟩,⟨⟨(R u71 Z727 71),Z3735,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z3905,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1626 96),(R u63 Z2390 63)⟩,⟨⟨(R u65 Z411 65),Z3380,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,(R Z3991 u100 100),Z1079,Z1079⟩,Z1857,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R u121 Z1252 121),Z4087,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u96 Z784 96),Z3775,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1453 u61 61),Z2276,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3927,Z984,Z984⟩,(R u1 Z1650 1),Z2439⟩,⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1892,Z2610⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,Z4119,Z1307,Z1307⟩,(R Z2059 u100 100),Z2754⟩,⟨⟨(R u65 Z832 65),Z3816,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,Z2311,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2893,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3860,Z878,Z878⟩,(R u96 Z1519 96),Z2345⟩,⟨⟨(R u71 Z310 71),Z3307,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),(R Z3955 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2488⟩,⟨⟨Z529,Z3509,Z529,Z529⟩,⟨Z1170,Z4037,Z1170,Z1170⟩,(R u70 Z1941 70),Z2675⟩,⟨⟨(R u7 Z697 7),Z3697,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1379 27),Z4151,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2161,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z3882,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1614 96),Z2369⟩,⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z3973,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u107 Z1786 107),(R u121 Z2528 121)⟩,⟨⟨(R Z579 u108 108),Z3564,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1216,Z4058,Z1216,Z1216⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,(R u96 Z1419 96),(R u44 Z2234 44),Z2801⟩⟩,⟨⟨⟨Z188,(R (R Z3099 u108 108) u122 122),Z188,Z188⟩,⟨Z954,Z3911,Z954,Z954⟩,(R u96 Z1631 96),(R Z2404 u43 43)⟩,⟨⟨Z427,Z3386,Z427,Z427⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,Z2573⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,⟨Z1269,(R Z4105 u100 100),Z1269,Z1269⟩,Z2017,Z2730⟩,⟨⟨(R u1 Z798 1),Z3782,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1459,Z2281,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3207 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3931,Z990,Z990⟩,(R u1 Z1659 1),(R u44 Z2448 44)⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1902 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4133,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2072 57),Z2758⟩,⟨⟨Z840,Z3823,Z840,Z840⟩,Z1490,(R (R Z2325 u105 105) u125 125),(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2898,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3864,Z886,Z886⟩,Z1525,Z2356⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3311 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨(R u44 Z543 44),Z3517,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1189 u32 32),Z4042,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u7 Z704 7),Z3706,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4156,Z1389,Z1389⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2785⟩⟩,⟨⟨⟨Z88,(R u121 Z2936 121),Z88,Z88⟩,⟨Z921,Z3886,Z921,Z921⟩,(R u96 Z1618 96),Z2376⟩,⟨⟨(R u1 Z385 1),Z3351,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),Z3979,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u44 Z1801 44),Z2537⟩,⟨⟨Z592,Z3570,Z592,Z592⟩,⟨(R u57 Z1226 57),(R Z4078 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u96 Z768 96),Z3754,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1428,(R u44 Z2238 44),Z2805⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3104 u108 108) u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z3917,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1636 96),(R u107 Z2413 107)⟩,⟨⟨Z437,Z3407,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1879,Z2583⟩,⟨⟨(R Z630 u69 69),Z3603,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1281,(R Z4109 u100 100),Z1281,Z1281⟩,Z2028,Z2742⟩,⟨⟨(R u1 Z808 1),Z3787,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,Z2294,Z2833⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z3231 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z3935,Z996,Z996⟩,(R u65 Z1676 65),Z2465⟩,⟨⟨Z472,Z3479,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4021,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1327 27),Z4137,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R Z2086 u43 43),Z2762⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,(R Z1502 u32 32),Z2329,(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3835,Z866,Z866⟩,(R u96 Z1511 96),Z2334⟩,⟨⟨(R u7 Z297 7),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,Z1696,Z2477⟩,⟨⟨(R Z496 u43 43),Z3489,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2641⟩,⟨⟨(R u70 Z677 70),Z3670,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4143,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2122,Z2768⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3875,Z896,Z896⟩,(R u63 Z1549 63),Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3966,Z1041,Z1041⟩,(R Z1745 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z564,Z3534,Z564,Z564⟩,⟨Z1196,Z4049,Z1196,Z1196⟩,(R u7 Z1962 7),(R Z2694 u100 100)⟩,⟨⟨(R u71 Z721 71),Z3725,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1412 96),Z4163,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u107 Z2215 107),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 (R u107 Z3028 107) 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z3902,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1623 96),Z2381⟩,⟨⟨(R u65 Z402 65),Z3375,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u44 Z1814 44),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z609,Z3579,Z609,Z609⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u96 Z777 96),Z3762,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1439,(R u44 Z2243 44),Z2812⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3924,Z979,Z979⟩,(R u1 Z1644 1),Z2435⟩,⟨⟨Z450,Z3424,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4006,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1886,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1294 u58 58),Z4116,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2040,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3805,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2890,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3854,Z873,Z873⟩,Z1516,Z2339⟩,⟨⟨(R u71 Z303 71),Z3304,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1017,Z3948,Z1017,Z1017⟩,Z1707,Z2485⟩,⟨⟨(R u107 Z513 107),Z3501,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4032,Z1158,Z1158⟩,(R u70 Z1935 70),Z2645⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,Z4148,Z1375,Z1375⟩,(R u44 Z2130 44),Z2777⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3879,Z902,Z902⟩,(R u96 Z1562 96),Z2366⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨(R Z1051 u69 69),Z3970,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1768 u43 43),(R u121 Z2522 121)⟩,⟨⟨(R Z576 u108 108),Z3550,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u96 Z1204 96),Z4055,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u7 Z1971 7),(R Z2698 u100 100)⟩,⟨⟨(R u71 Z729 71),Z3737,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2796⟩⟩,⟨⟨⟨Z161,Z3083,Z161,Z161⟩,⟨(R Z950 u91 91),Z3906,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1627 96),(R u63 Z2392 63)⟩,⟨⟨(R Z417 u105 105),Z3382,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1086 70),(R Z3992 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,Z2568⟩,⟨⟨Z616,Z3593,Z616,Z616⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨Z787,Z3776,Z787,Z787⟩,(R Z1454 u61 61),Z2277,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3204,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3928,Z986,Z986⟩,(R u1 Z1653 1),(R u44 Z2440 44)⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1895,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,(R Z2060 u100 100),Z2755⟩,⟨⟨(R u65 Z834 65),Z3817,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,Z2317,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z3861,Z880,Z880⟩,(R u96 Z1520 96),Z2346⟩,⟨⟨(R u71 Z311 71),(R u96 Z3308 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),(R Z3956 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,(R u57 Z2490 57)⟩,⟨⟨(R u44 Z531 44),Z3510,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1176,Z4039,Z1176,Z1176⟩,(R u70 Z1944 70),Z2677⟩,⟨⟨(R u7 Z700 7),Z3699,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1383 27),Z4153,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3883,Z911,Z911⟩,(R u96 Z1615 96),Z2371⟩,⟨⟨(R u1 Z377 1),Z3337,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3974,Z1057,Z1057⟩,(R u107 Z1789 107),(R u121 Z2529 121)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4059,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,(R u96 Z1420 96),(R u44 Z2235 44),Z2802⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3100 u122 122),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z956,Z3912,Z956,Z956⟩,(R u96 Z1633 96),(R u107 Z2409 107)⟩,⟨⟨Z428,Z3388,Z428,Z428⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z625,Z3599,Z625,Z625⟩,⟨Z1274,(R Z4106 u100 100),Z1274,Z1274⟩,Z2019,Z2733⟩,⟨⟨(R u1 Z800 1),Z3783,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1460,Z2283,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3208 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3932,Z992,Z992⟩,Z1661,(R Z2459 u64 64)⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4016,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1903 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3652,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4134,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2074 57),Z2759⟩,⟨⟨Z845,Z3824,Z845,Z845⟩,Z1491,(R Z2326 u125 125),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3866,Z889,Z889⟩,Z1526,Z2357⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,(R Z1741 u100 100),(R u57 Z2499 57)⟩,⟨⟨Z554,Z3519,Z554,Z554⟩,⟨Z1190,Z4043,Z1190,Z1190⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨(R u7 Z706 7),Z3708,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4158,Z1390,Z1390⟩,(R (R Z2168 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3896,Z925,Z925⟩,(R u96 Z1619 96),Z2377⟩,⟨⟨(R u1 Z386 1),Z3352,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3980,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u44 Z1804 44),Z2541⟩,⟨⟨Z596,Z3572,Z596,Z596⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4079,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨Z769,Z3756,Z769,Z769⟩,Z1430,(R u44 Z2239 44),Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3158,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3918,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1637 96),(R u107 Z2415 107)⟩,⟨⟨Z440,Z3412,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,Z2586⟩,⟨⟨(R Z631 u69 69),Z3613,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1283,(R Z4110 u100 100),Z1283,Z1283⟩,Z2033,Z2745⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R Z2297 u61 61),Z2835⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3936,Z998,Z998⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨Z474,Z3481,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1328 27),Z4138,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2117,Z2764⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,(R Z1505 u32 32),Z2330,(R Z2882 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2887,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3837,Z868,Z868⟩,Z1512,Z2335⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3301,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,Z1699,(R Z2482 u108 108)⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2642⟩,⟨⟨(R u70 Z679 70),Z3680,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4144,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2124,Z2770⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3876,Z897,Z897⟩,(R u63 Z1550 63),Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3967,Z1043,Z1043⟩,Z1746,Z2511⟩,⟨⟨Z565,Z3545,Z565,Z565⟩,⟨(R u96 Z1198 96),(R Z4051 u100 100),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨(R u71 Z723 71),Z3732,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1413 96),Z4165,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 (R u107 Z3039 107) 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z3903,Z947,Z947⟩,(R u96 Z1624 96),Z2382⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3987,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1822 u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z610,Z3582,Z610,Z610⟩,⟨(R u121 Z1249 121),Z4085,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨Z778,Z3763,Z778,Z778⟩,(R Z1450 u61 61),(R u44 (R Z2246 u43 43) 44),Z2813⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3183 u58 58) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3925,Z980,Z980⟩,(R u1 Z1647 1),(R u44 Z2436 44)⟩,⟨⟨Z451,Z3425,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4007,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1295 u58 58),Z4117,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2045,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3806,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),Z2304,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2891,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3858,Z875,Z875⟩,Z1517,Z2341⟩,⟨⟨(R u71 Z308 71),(R u96 Z3305 96),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3951,Z1019,Z1019⟩,Z1710,(R Z2486 u108 108)⟩,⟨⟨(R Z521 u91 91),Z3505,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R u70 Z1938 70),Z2646⟩,⟨⟨(R u7 Z694 7),Z3691,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1377 27),Z4149,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2132 44),Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z3880,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1563 96),Z2367⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3971,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u107 Z1783 107),(R u121 Z2523 121)⟩,⟨⟨(R Z577 u108 108),Z3551,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u96 Z1207 96),Z4056,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u7 Z1973 7),(R Z2699 u100 100)⟩,⟨⟨(R u71 Z730 71),Z3739,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,(R (R u107 Z2221 107) u108 108),Z2797⟩⟩,⟨⟨⟨Z162,Z3087,Z162,Z162⟩,⟨Z951,Z3907,Z951,Z951⟩,(R u96 Z1628 96),(R u63 Z2396 63)⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1864,Z2570⟩,⟨⟨Z618,Z3595,Z618,Z618⟩,⟨(R u121 Z1261 121),(R Z4102 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2005,Z2727⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,Z1455,Z2278,Z2819⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z3929,Z987,Z987⟩,(R u1 Z1655 1),(R u44 Z2442 44)⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2063 u100 100),Z2756⟩,⟨⟨(R u65 Z835 65),Z3818,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,(R (R Z2323 u105 105) u125 125),(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2896,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3862,Z882,Z882⟩,(R u96 Z1522 96),Z2348⟩,⟨⟨(R u71 Z312 71),(R u96 Z3309 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3957,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R u44 Z536 44),Z3512,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1184 u32 32),Z4040,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1946 70),Z2678⟩,⟨⟨(R u7 Z701 7),Z3701,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1384 27),Z4154,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R (R Z2165 u105 105) u108 108),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z3884,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1616 96),Z2372⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3975,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u100 100),(R u121 Z2531 121)⟩,⟨⟨Z583,Z3568,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨Z752,Z3750,Z752,Z752⟩,Z1421,(R u44 Z2236 44),Z2803⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3101 u108 108) u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z963,(R Z3915 u100 100),Z963,Z963⟩,(R u96 Z1634 96),Z2410⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨(R u70 Z1097 70),Z3999,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R Z627 u69 69),Z3601,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1275,(R Z4107 u100 100),Z1275,Z1275⟩,Z2023,Z2736⟩,⟨⟨(R u1 Z802 1),Z3784,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1462,Z2287,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3209 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z3933,Z993,Z993⟩,(R u65 Z1670 65),Z2463⟩,⟨⟨Z468,Z3472,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,Z2623⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4135,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2081 57),Z2760⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,Z1499,(R (R Z2327 u105 105) u125 125),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2901,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z3868,Z892,Z892⟩,Z1532,Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3963,Z1035,Z1035⟩,(R Z1742 u100 100),(R u57 Z2502 57)⟩,⟨⟨Z555,Z3521,Z555,Z555⟩,⟨(R u96 Z1191 96),Z4044,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1951 70),Z2686⟩,⟨⟨(R u71 Z714 71),Z3710,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4159,Z1391,Z1391⟩,(R (R Z2169 u108 108) u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3897,Z928,Z928⟩,(R u96 Z1620 96),Z2378⟩,⟨⟨Z391,Z3353,Z391,Z391⟩,⟨(R u6 Z1069 6),Z3981,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u44 Z1808 44),Z2547⟩,⟨⟨Z599,Z3574,Z599,Z599⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4081,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1993 71),Z2712⟩,⟨⟨(R u96 Z771 96),Z3757,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1431,(R u44 Z2240 44),Z2807⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3178,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),Z3921,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1638 96),(R u107 Z2419 107)⟩,⟨⟨Z443,Z3413,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1881,(R Z2588 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3620,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1291 u58 58),(R Z4111 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2034,(R Z2747 u125 125)⟩,⟨⟨Z814,Z3792,Z814,Z814⟩,Z1471,(R Z2299 u61 61),Z2836⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3941,Z999,Z999⟩,(R u65 Z1682 65),Z2471⟩,⟨⟨(R u27 Z477 27),Z3483,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),Z2629⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1333 27),Z4140,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u44 Z2118 44),Z2765⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,(R u96 Z1508 96),Z2331,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2888,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z870,Z3839,Z870,Z870⟩,Z1513,Z2336⟩,⟨⟨(R u71 Z301 71),Z3302,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,Z1701,(R Z2483 u108 108)⟩,⟨⟨(R u107 Z504 107),Z3495,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2643⟩,⟨⟨Z682,Z3684,Z682,Z682⟩,⟨(R (R u27 Z1347 27) u59 59),Z4145,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2126,Z2771⟩⟩,⟨⟨⟨Z35,Z2907,Z35,Z35⟩,⟨Z898,Z3877,Z898,Z898⟩,(R u63 (R u27 Z1552 27) 63),Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3968,Z1045,Z1045⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,⟨(R u96 Z1200 96),Z4052,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u7 Z1967 7),(R Z2696 u100 100)⟩,⟨⟨(R u71 Z726 71),Z3733,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1414 96),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z3904,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1625 96),(R u63 Z2385 63)⟩,⟨⟨(R u65 Z408 65),Z3378,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3988,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R u121 Z1251 121),Z4086,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u96 Z781 96),Z3773,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1451 u61 61),(R u44 (R Z2247 u43 43) 44),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3198,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3926,Z981,Z981⟩,(R u1 Z1649 1),Z2437⟩,⟨⟨Z453,Z3427,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4008,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,Z2594⟩,⟨⟨(R u6 Z642 6),Z3639,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1303,Z4118,Z1303,Z1303⟩,Z2051,Z2753⟩,⟨⟨(R u65 Z830 65),Z3809,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),Z2306,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2892,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3859,Z876,Z876⟩,(R u96 Z1518 96),Z2343⟩,⟨⟨(R u71 Z309 71),(R u96 Z3306 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3952,Z1022,Z1022⟩,Z1715,(R Z2487 u108 108)⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,⟨Z1164,(R Z4036 u100 100),Z1164,Z1164⟩,(R u70 Z1940 70),Z2674⟩,⟨⟨(R u7 Z695 7),Z3696,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1378 27),Z4150,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R Z2142 u58 58),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3881,Z905,Z905⟩,(R (R Z1586 u91 91) u127 127),Z2368⟩,⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z3972,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨(R Z578 u108 108),Z3563,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1212,Z4057,Z1212,Z1212⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u71 Z732 71),Z3743,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1418 96),(R u107 (R Z2222 u105 105) 107),Z2800⟩⟩,⟨⟨⟨Z163,Z3096,Z163,Z163⟩,⟨Z952,Z3908,Z952,Z952⟩,(R u96 Z1629 96),(R u63 Z2398 63)⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1866,Z2571⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R Z1263 u91 91),(R Z4104 u100 100),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2011,Z2729⟩,⟨⟨(R u1 Z795 1),Z3780,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2280,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3206 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3930,Z989,Z989⟩,(R u1 Z1658 1),(R u44 Z2446 44)⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4012,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),Z4132,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2070 57),Z2757⟩,⟨⟨(R u65 Z837 65),Z3820,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1488,(R Z2324 u105 105),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2897,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3863,Z884,Z884⟩,(R u96 Z1523 96),Z2351⟩,⟨⟨(R u71 Z313 71),(R u96 Z3310 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3958,Z1031,Z1031⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨(R u44 Z537 44),Z3515,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1187 u32 32),Z4041,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨(R u7 Z703 7),Z3703,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1385 27),Z4155,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z3885,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1617 96),Z2374⟩,⟨⟨(R u1 Z383 1),Z3341,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z3976,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,(R u121 Z2532 121)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,Z2706⟩,⟨⟨(R Z760 u32 32),Z3752,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1425 u91 91),(R u44 Z2237 44),Z2804⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3102 u108 108) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),(R Z3916 u100 100),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1635 96),Z2412⟩,⟨⟨Z433,Z3403,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4000,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1876 u5 5),Z2580⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,(R Z4108 u100 100),Z1280,Z1280⟩,Z2025,Z2739⟩,⟨⟨(R u1 Z804 1),Z3786,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1465,Z2289,Z2829⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3210 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3934,Z995,Z995⟩,(R u65 Z1673 65),Z2464⟩,⟨⟨Z469,Z3477,Z469,Z469⟩,⟨(R u71 Z1139 71),(R Z4020 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),Z2625⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1323 27),Z4136,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u57 Z2083 57),Z2761⟩,⟨⟨Z849,Z3826,Z849,Z849⟩,Z1500,(R (R Z2328 u105 105) u125 125),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2902,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3873,Z894,Z894⟩,Z1534,Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3964,Z1037,Z1037⟩,(R Z1743 u100 100),(R u57 Z2503 57)⟩,⟨⟨Z556,Z3522,Z556,Z556⟩,⟨Z1193,Z4045,Z1193,Z1193⟩,Z1952,Z2688⟩,⟨⟨(R u71 Z717 71),Z3712,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,Z4160,Z1395,Z1395⟩,(R u107 Z2213 107),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3900,Z931,Z931⟩,(R u96 Z1621 96),Z2379⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3982,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1810 44),Z2548⟩,⟨⟨(R Z601 u5 5),Z3575,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4082,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨Z772,Z3758,Z772,Z772⟩,Z1433,(R u44 Z2241 44),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u52 52),Z3922,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1639 96),(R u107 Z2421 107)⟩,⟨⟨Z447,Z3415,Z447,Z447⟩,⟨Z1105,Z4004,Z1105,Z1105⟩,Z1883,(R Z2589 u122 122)⟩,⟨⟨Z633,Z3623,Z633,Z633⟩,⟨(R Z1292 u58 58),Z4114,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2035,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3801,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1476 u125 125),(R Z2300 u61 61),Z2838⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,(R Z1687 u105 105),Z2475⟩,⟨⟨(R u27 Z480 27),Z3486,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2630⟩,⟨⟨(R u70 Z674 70),Z3666,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1339 27),Z4141,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u44 Z2119 44),Z2766⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,(R u96 Z1509 96),Z2332,(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
