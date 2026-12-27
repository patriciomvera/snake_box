import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3178813) (lf 286727) (lf 286727)) (node (lf 1026915284316102788) (lf 14362001480) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551866527) (lf 1044961022799544484)) (node (node (lf 1433735) (lf 3506535) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 118211393151171) (lf 1639378441399271468)) (node (node (lf 47832446984211) (lf 14362386518) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 5839167571) (lf 25233924200)) (node (node (lf 10478020867438799962132) (lf 15435874321) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103916399648939) (lf 990912328639266970) (lf 3211535))) (node (node (node (lf 1122437) (lf 3260743) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 175925887369248) (lf 127008828350631)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 1486230763086635074) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 10200743943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828761849185206420) (lf 14430134419) (lf 25502392380)) (node (node (lf 2080595991) (lf 125354526933016) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 1040475) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940888539839889416) (lf 138555109113976) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1613893) (lf 66527500738601)) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 7315497029) (lf 16040911055)) (node (node (lf 6789122479188201341064) (lf 14630469639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 990910679573217428) (lf 17181958334)) (node (node (lf 270367) (lf 139649252048936) (lf 270367) (lf 270367)) (lf 139100906021045) (lf 23622975520) (lf 3375401))) (node (node (node (lf 1679493) (lf 3408225) (lf 1679493) (lf 1679493)) (lf 8560118009301034123428) (lf 954875284410613892) (lf 15906660555)) (node (node (lf 99516339626131) (lf 1187973) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 647239) (lf 1153052362330144976)) (node (node (lf 120409073885339) (lf 12080021521) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 136903762043093) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 119858981978166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309023) (lf 59930162520101) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 16643981384) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196298414) (lf 61029942616163)) (node (node (lf 1695919) (lf 3244397) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 963883583311200390) (lf 1941677)) (node (node (lf 100615582834835) (lf 15301910628) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136125460) (lf 6107619411) (lf 141303956185305)) (node (node (lf 10805813397) (lf 16912449553) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 121510733455517) (lf 3326223))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 125358956118106) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5570601027) (lf 8781695141208057757862)) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 13758980291) (lf 1648378493358686254)) (node (node (lf 18143619751945) (lf 12080021511) (lf 18143619751945) (lf 18143619751945)) (lf 30239992635415) (lf 46734814781461) (lf 141304224522429)) (node (node (lf 253975) (lf 139648178307096) (lf 253975) (lf 253975)) (lf 68723570860077) (lf 712735) (lf 3162395))) (node (node (node (lf 237585) (lf 3490133) (lf 237585) (lf 237585)) (lf 101716168335525) (lf 55530505150531) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 15906480331) (lf 140203773452495)) (node (node (lf 7969822190145161576584) (lf 15435874311) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530070) (lf 1761367) (lf 17249067257)) (node (node (lf 270361) (lf 116560312827956) (lf 270361) (lf 270361)) (lf 139100905971869) (lf 6778806307) (lf 3522857))) (node (node (node (lf 918828892453732484) (lf 3539297) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034107016) (lf 1026937276964839556) (lf 16040878251)) (node (node (lf 117108525703317) (lf 11275378728) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 14027448519) (lf 1153052362061512880)) (node (node (lf 120409073868947) (lf 12482723857) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628740248) (lf 136354006221012) (lf 3383707)) (node (node (lf 55528894275619) (lf 138550679928886) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148527) (lf 13134568226422340206628) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 119860995244116) (lf 30239724199971) (lf 30239724199971)) (lf 4228358193) (lf 13208364209916567371846)) (node (node (lf 270353) (lf 3211631) (lf 270353) (lf 270353)) (lf 12684992683) (lf 40136939708425) (lf 16980484301)) (node (node (lf 118209782161559) (lf 16644087928) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740197) (lf 6107586579) (lf 140754200363224)) (node (node (lf 14832345237) (lf 92369177608216) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 139103053717661) (lf 3227925))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 139652607492186) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 1908841)) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 14698537163) (lf 1958095)) (node (node (lf 1261025489527668744) (lf 12482723847) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396146124410372118) (lf 1531270608053633044) (lf 140754468700348)) (node (node (lf 12819112095) (lf 11274879016) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 8523571287) (lf 3522845))) (node (node (node (lf 630813) (lf 3473751) (lf 630813) (lf 630813)) (lf 128104447402121) (lf 55531042054213) (lf 136904835915945)) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 14832738501) (lf 16040960177)) (node (node (lf 50031738707987) (lf 16912449543) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 88521156264080) (lf 126455917625396) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022429847708) (lf 15504023779) (lf 3260715))) (node (node (node (lf 385031) (lf 3424613) (lf 385031) (lf 385031)) (lf 11745468587) (lf 47834058006599) (lf 130857723248810)) (node (node (lf 7822122132367603810436) (lf 12214902838) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 16040714439) (lf 679987)) (node (node (lf 981886983818403986) (lf 14227767313) (lf 981886983818403986) (lf 981886983818403986)) (lf 94902964506261946789871642) (lf 1794139) (lf 3260681)) (node (node (lf 55528894341157) (lf 117660227125306) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 128108474425541) (lf 3473719)))) (node (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 175926021685296) (lf 13208364209366475784230)) (node (node (lf 1319057) (lf 3342703) (lf 1319057) (lf 1319057)) (lf 15906250925) (lf 12101532526851584983048) (lf 15906676909)) (node (node (lf 118209782210711) (lf 17046741118) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447589) (lf 14295916739) (lf 1153058409375531192)) (node (node (lf 2214846491) (lf 10201137176) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 1135028616763637916) (lf 3227927))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 139653278580836) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 66527500755017)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 5167996997) (lf 16040911023)) (node (node (lf 119309428007063) (lf 14227767303) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957927) (lf 121510599237781) (lf 210015244632126)) (node (node (lf 855771900802187414) (lf 125355600674856) (lf 855771900802187414) (lf 855771900802187414)) (lf 68723570810909) (lf 8523538511) (lf 3227941))) (node (node (node (lf 1417361) (lf 3391835) (lf 1417361) (lf 1417361)) (lf 128104447385737) (lf 117111747289283) (lf 16712016041)) (node (node (lf 83418980840616371454885892) (lf 1089543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686313) (lf 1695823) (lf 17248919785)) (node (node (lf 87421711769747) (lf 10200743953) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 118761685926038) (lf 3260675)) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 15504007363) (lf 3244337))) (node (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 56630687948871) (lf 1941613)) (node (node (lf 47830433718291) (lf 1089608) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 5436448841) (lf 1728691)) (node (node (lf 4093878299) (lf 14630469649) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 121510733373595) (lf 3260685)) (node (node (lf 125905692598437) (lf 136351925076026) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 128108474179749) (lf 3391803))))) (node (node (node (node (node (lf 286739) (lf 3277117) (lf 286739) (lf 286739)) (node (lf 1026919682631049348) (lf 14630469704) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551833775) (lf 1062975421309026468)) (node (node (lf 1695879) (lf 3539303) (lf 1695879) (lf 1695879)) (lf 4094042157) (lf 127007486173379) (lf 1941733)) (node (node (lf 47832447049751) (lf 14630469637) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 6107603027) (lf 3080313)) (node (node (lf 10537361557) (lf 15436226662) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 120410617757850) (lf 3244303))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 136353804124246) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 131407143297191)) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 1486237360290627659) (lf 1957999)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 14698569923) (lf 208915598770236)) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 745503) (lf 3473689))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940892388331929608) (lf 139654620758136) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 46734143692867) (lf 57731139051561)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14027432139) (lf 16040911023)) (node (node (lf 7969714099905612644488) (lf 14630838362) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841239) (lf 972894631594852500) (lf 17114710206)) (node (node (lf 2214830105) (lf 100067638165556) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 1859683) (lf 3408169))) (node (node (node (lf 1417373) (lf 3440993) (lf 1417373) (lf 1417373)) (lf 8560081976655523119240) (lf 1026932878448541828) (lf 15906660523)) (node (node (lf 117108525670547) (lf 10200743941) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 7449731143) (lf 1153052362330144944)) (node (node (lf 102815008776339) (lf 12080783412) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 119311441764505) (lf 3482023)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 8523341879) (lf 59930430971941) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 16912449608) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196298398) (lf 61029808365607)) (node (node (lf 927837191354318982) (lf 3309933) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315365933) (lf 1035941177349128326) (lf 16980484325)) (node (node (lf 118207768879251) (lf 15435874309) (lf 118207768879251) (lf 118207768879251)) (lf 1387137825643986964) (lf 5839151171) (lf 141303956185273)) (node (node (lf 12684894365) (lf 16912621692) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 139103053766861) (lf 3522835))) (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 126458467762266) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6644342851) (lf 1044962122311188646)) (node (node (lf 5570224147) (lf 3408249) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 14698520779) (lf 1648386740299874350)) (node (node (lf 1261025489527685140) (lf 12080701492) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638307581975) (lf 186922681647172) (lf 139104127525053)) (node (node (lf 516127) (lf 98967321215016) (lf 516127) (lf 516127)) (lf 68723570860061) (lf 1040463) (lf 3195163))) (node (node (node (lf 368657) (lf 3539285) (lf 368657) (lf 368657)) (lf 128104447402149) (lf 55531042021443) (lf 128108608659625)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 14027432133) (lf 140203773452463)) (node (node (lf 7969822190145161560200) (lf 15436144742) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 5839151175) (lf 17249050873)) (node (node (lf 88521357631641) (lf 117659824472116) (lf 88521357631641) (lf 88521357631641)) (lf 851282596235411612) (lf 6913024067) (lf 3162411))) (node (node (node (lf 253969) (lf 3195235) (lf 253969) (lf 253969)) (lf 1400875) (lf 1630279) (lf 16040681643)) (node (node (lf 117110136316053) (lf 12080021509) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 16040730831) (lf 1153051262549885104)) (node (node (lf 837756402579759250) (lf 12483436602) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628641944) (lf 119311374647448) (lf 3178761)) (node (node (lf 29140078370853) (lf 139650191573046) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 13134550210374361710628) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 125358553464916) (lf 56628003266595) (lf 56628003266595)) (lf 4228358177) (lf 13208364209916567371814)) (node (node (lf 401425) (lf 3244399) (lf 401425) (lf 401425)) (lf 15906218155) (lf 44535120453641) (lf 16980484269)) (node (node (lf 100615985488019) (lf 16912449541) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 102157552558725185994768402) (lf 140754200363192)) (node (node (lf 14832607389) (lf 98966247473176) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 1135028616763703500) (lf 3277077))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 126459138850916) (lf 57727112241189) (lf 57727112241189)) (lf 13624713411) (lf 66527500755045)) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14698504387) (lf 1958063)) (node (node (lf 101715094462613) (lf 12483354682) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973036613654) (lf 186922681532436) (lf 139104060407996)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 6107619359) (lf 3359011))) (node (node (node (lf 630829) (lf 3490135) (lf 630829) (lf 630829)) (lf 101716705222821) (lf 55531042086981) (lf 16712016101)) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 15906480325) (lf 17248936169)) (node (node (lf 10404224882845128286226) (lf 16912539772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974297) (lf 119311441748167) (lf 3195139)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (lf 1135011022027194524) (lf 1876195) (lf 3309867))) (node (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (lf 12550774955) (lf 56630151028807) (lf 130857723052202)) (node (node (lf 7822230220957683957892) (lf 12482723845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 1071971074416656582) (lf 203416228479026)) (node (node (lf 1286173) (lf 14228267092) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 1558295504352788506) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 119859250413626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672815) (lf 130307497681093) (lf 3506487)))) (node (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 175926021685280) (lf 128108608643271)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (lf 12684992677) (lf 12101532530700077023240) (lf 16980484301)) (node (node (lf 6715326495144419672198) (lf 1187847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 14295916691) (lf 2072701)) (node (node (lf 2214846487) (lf 116558433779736) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 1135028616360984732) (lf 3277079))) (node (node (node (lf 1122313) (lf 3195219) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 136354877866086) (lf 57727649128485) (lf 57727649128485)) (lf 15235342531) (lf 66527500754985)) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 7315497035) (lf 17114718415)) (node (node (lf 119307817394325) (lf 14228185172) (lf 119307817394325) (lf 119307817394325)) (lf 101717107957911) (lf 119311307415701) (lf 141304358887615)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 8523538463) (lf 3162407))) (node (node (node (lf 1679505) (lf 3440987) (lf 1679505) (lf 1679505)) (lf 128105521225897) (lf 125907840311491) (lf 1117020816129425576)) (node (node (lf 86321931657363) (lf 1106053) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 663631) (lf 17248919729)) (node (node (lf 102815008792731) (lf 10201735192) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 972895731106496662) (lf 3285391)) (node (node (lf 3422871587) (lf 12214403126) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 1859779) (lf 3260721))) (node (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 3288703019) (lf 98530627489893313900199942) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 14227767301) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 12396576851988690042896) (lf 15168323762)) (node (node (lf 2214830101) (lf 14630920282) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 120960977617098) (lf 3293453)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 130307497435301) (lf 3440955))))) (node (node (node (node (node (lf 548883) (lf 3244351) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 15301640264) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 1062977070777794724)) (node (node (lf 1433759) (lf 3178861) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 127008023044291) (lf 2072813)) (node (node (lf 84023517438318590189256710) (lf 14630821978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 5704933443) (lf 25233924200)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 121510733455565) (lf 3260687))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 138552827412566) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 1071984270166999238)) (node (node (lf 3422724115) (lf 3539315) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 13893214411) (lf 69826438291535)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 14698569875) (lf 208915598770236)) (node (node (lf 253979) (lf 136349643374616) (lf 253979) (lf 253979)) (lf 33539064504349) (lf 712783) (lf 3490073))) (node (node (node (lf 684626317392527492) (lf 3424597) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940892388331913224) (lf 139654889193596) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 55530236715075) (lf 66527500509225)) (node (node (lf 29138736029715) (lf 3506557) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 13758980293) (lf 17114718415)) (node (node (lf 7969822190145161576596) (lf 15301640199) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 990909030104334484) (lf 141304359002361)) (node (node (lf 2214830105) (lf 102266661453876) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 6913040483) (lf 3424553))) (node (node (node (lf 1679517) (lf 3490145) (lf 1679517) (lf 1679517)) (lf 8560118005452542083208) (lf 1026937276495052932) (lf 15906463915)) (node (node (lf 117110136283283) (lf 10201636888) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 909391) (lf 1071986469257216176)) (node (node (lf 120407194820755) (lf 12214255633) (lf 120407194820755) (lf 120407194820755)) (lf 833265998702641304) (lf 136903762043033) (lf 3514795)) (node (node (lf 29139809902627) (lf 126456051843126) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 59930162274341) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 17046683720) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 56631493189671)) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 1035945575395639430) (lf 15906676941)) (node (node (lf 100615985504407) (lf 15436128358) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 5839151123) (lf 141303956054201)) (node (node (lf 14832378013) (lf 17046683665) (lf 14832378013) (lf 14832378013)) (lf 102816351084699) (lf 139103053766813) (lf 3178773))) (node (node (node (lf 188423) (lf 3539273) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 1071984270166769830)) (node (node (lf 3422773267) (lf 3424633) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 120410416439491) (lf 1958119)) (node (node (lf 1261021641035644936) (lf 12214255623) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036711974) (lf 186922681647124) (lf 140754468831452)) (node (node (lf 10805829787) (lf 100066832859176) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 1040415) (lf 3244315))) (node (node (node (lf 630801) (lf 3359063) (lf 630801) (lf 630801)) (lf 101716705222823) (lf 46734412161093) (lf 16712016103)) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 14832771277) (lf 16040960233)) (node (node (lf 1269787) (lf 16643981319) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 5839151127) (lf 141304291885304)) (node (node (lf 88521290514576) (lf 119858847760436) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913260) (lf 6913024035) (lf 3195179))) (node (node (node (lf 385041) (lf 3375461) (lf 385041) (lf 385041)) (lf 1342097980676988962) (lf 47833655337027) (lf 15235375275)) (node (node (lf 117110136348821) (lf 12080685108) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 13893198023) (lf 811091)) (node (node (lf 981871590655615122) (lf 589841) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424494424216) (lf 136354006220952) (lf 3211529)) (node (node (lf 55528357437477) (lf 12482838586) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 13134568224772871192612) (lf 3408183)))) (node (node (node (node (lf 106662426886276) (lf 3547567) (lf 106662426886276) (lf 106662426886276)) (node (lf 56628540137507) (lf 126458065109076) (lf 56628540137507) (lf 56628540137507)) (lf 4228259873) (lf 13208337187768711561254)) (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (lf 11879686309) (lf 12101532530700077023300) (lf 16980484325)) (node (node (lf 118208171532435) (lf 16912523388) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995749) (lf 14430150867) (lf 140754200232120)) (node (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 995415378645057692) (lf 3162391))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 136354743648356) (lf 26940786663433) (lf 26940786663433)) (lf 14161584323) (lf 57731273498697)) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 981897982156300482) (lf 17114718439)) (node (node (lf 119307280507029) (lf 589831) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579116744491030) (lf 119311307530437) (lf 2089087)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 8523571279) (lf 3178789))) (node (node (node (lf 9887797121271134814212) (lf 3539287) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104984289445) (lf 97926090784102505085681668) (lf 15638241449)) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702701) (lf 15906611405) (lf 16040927409)) (node (node (lf 10404368998033204142098) (lf 17046683655) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 119311441649815) (lf 3219847)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 15369789635) (lf 3178801))) (node (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (lf 12550791339) (lf 56630687899719) (lf 129757540335786)) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 1712209) (lf 1859795)) (node (node (lf 2214830107) (lf 14362001425) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 121510733439179) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 125356808634426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672799) (lf 125909316706469) (lf 3522871)))) (node (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 88859811120685952419553286) (lf 119861129461846) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1441185969645944864) (lf 131407277777095)) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (lf 15906218149) (lf 12101532530700077006856) (lf 16980484269)) (node (node (lf 7895918115861830975622) (lf 1105937) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 14698602707) (lf 25502392428)) (node (node (lf 4228128799) (lf 117657945423896) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 745559) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3227987) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 138553901154406) (lf 57727112224777) (lf 57727112224777)) (lf 15235375299) (lf 57731273269289)) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 5436448837) (lf 17114718383)) (node (node (lf 119309428007061) (lf 14362001415) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 121510330671253) (lf 17181958382)) (node (node (lf 2214846489) (lf 136350717116456) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 12913288354633530064926) (lf 3227943))) (node (node (node (lf 1286277) (lf 3277151) (lf 1286277) (lf 1286277)) (lf 128105521160329) (lf 125908377182403) (lf 16040960203)) (node (node (lf 99516071190675) (lf 1187845) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 7449747535) (lf 17248886993)) (node (node (lf 102814874558611) (lf 11274616849) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 118761685827734) (lf 3350935)) (node (node (lf 6644097059) (lf 116560447045686) (lf 6644097059) (lf 6644097059)) (lf 8523341883) (lf 1876069) (lf 3309873))) (node (node (node (lf 1695889) (lf 3424615) (lf 1695889) (lf 1695889)) (lf 3020251173) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 47830836387863) (lf 14228168788) (lf 47830836387863) (lf 47830836387863)) (lf 837769598330101906) (lf 114912791199888) (lf 2039929)) (node (node (lf 4093911069) (lf 15301640209) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 120960977617050) (lf 3326221)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 1062977070778040516) (lf 3506491))))) (node (node (node (node (node (lf 548899) (lf 3277119) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 15435874376) (lf 30239321546787) (lf 30239321546787)) (lf 860289795624386718) (lf 1892455)) (node (node (lf 1695903) (lf 3195245) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 127008023109831) (lf 1941709)) (node (node (lf 84023517546408279781031942) (lf 15301640197) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136125476) (lf 5704933395) (lf 25233924200)) (node (node (lf 14832345243) (lf 16644186232) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 139103053766869) (lf 3293455))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 139652339056726) (lf 819750800968704134) (lf 819750800968704134)) (lf 5033730115) (lf 1071984270166999206)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 120410282221763) (lf 69826438291503)) (node (node (lf 18143619768329) (lf 11275395112) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 1744981) (lf 141304224653533)) (node (node (lf 4228112407) (lf 138548666662936) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 1040471) (lf 3522841))) (node (node (node (lf 756683911430455428) (lf 3473749) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121824421) (lf 46734412128323) (lf 15638257893)) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 14832738507) (lf 17114718383)) (node (node (lf 7969822186296669536392) (lf 15301927012) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552530086) (lf 990910679573102740) (lf 17249067261)) (node (node (lf 270365) (lf 12080185396) (lf 270365) (lf 270365)) (lf 139100905971885) (lf 6778806339) (lf 3457321))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 16040878283)) (node (node (lf 99516339658901) (lf 11274616837) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 14027448523) (lf 1153052362329948336)) (node (node (lf 120409073901723) (lf 12215001142) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628740264) (lf 136903762026649) (lf 3547567)) (node (node (lf 55528088969251) (lf 136351656640566) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 13134568226422340206660) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (lf 1144019320927797406) (lf 61029808136231)) (node (node (lf 139273) (lf 3162479) (lf 139273) (lf 139273)) (lf 11611234469) (lf 1035945575865442438) (lf 15906676909)) (node (node (lf 118208171548823) (lf 16643981317) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 6107586627) (lf 136904835801273)) (node (node (lf 12684861589) (lf 17046839422) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 139103053717709) (lf 3195157))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 97322144410151951708749891) (lf 1071983720075411622)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 13893198019) (lf 2089199)) (node (node (lf 1261025489527685128) (lf 12214919222) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396149973036711958) (lf 1531270608053633044) (lf 140754468831420)) (node (node (lf 10805829783) (lf 102265856147496) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 6107619407) (lf 3277083))) (node (node (node (lf 368669) (lf 3408215) (lf 368669) (lf 368669)) (lf 128105521160359) (lf 55530505183301) (lf 15638257833)) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 15906513101) (lf 17248936173)) (node (node (lf 50031738724379) (lf 16644104312) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 5839052823) (lf 3162371)) (node (node (lf 88521290481808) (lf 125356405981236) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022429913244) (lf 13060754226330580041762) (lf 3244331))) (node (node (node (lf 647185) (lf 3391845) (lf 647185) (lf 647185)) (lf 1342104577880981547) (lf 56629748359235) (lf 130857723248842)) (node (node (lf 6641530511650192507012) (lf 12214255621) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 16040714443) (lf 811059)) (node (node (lf 981886983952629915) (lf 1187912) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 136354006204568) (lf 3227913)) (node (node (lf 55528894308389) (lf 116560715481146) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 13134568226422339960868) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3490115) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 4094042145) (lf 13208364209916567142438)) (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (lf 12685025453) (lf 12101424440460528091144) (lf 15906676941)) (node (node (lf 118209782145171) (lf 17046683653) (lf 118209782145171) (lf 118209782145171)) (lf 99517816152213) (lf 14698586323) (lf 136904768684216)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 1135028616763703452) (lf 3211543))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 138553766936676) (lf 57727649128487) (lf 57727649128487)) (lf 15235326147) (lf 57731273498665)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 1679437) (lf 16040911055)) (node (node (lf 119307817394327) (lf 1105992) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091763) (lf 121510599237829) (lf 8523735103)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 8523571231) (lf 3195173))) (node (node (node (lf 1286289) (lf 3359067) (lf 1286289) (lf 1286289)) (lf 128105521160357) (lf 97926681079912863791333380) (lf 136904835899561)) (node (node (lf 83418980732527781374738436) (lf 1105925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702697) (lf 8707854109071898132676) (lf 17248936113)) (node (node (lf 10404369013426501156891) (lf 17046757502) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107875993) (lf 118761685926086) (lf 3227907)) (node (node (lf 6644080675) (lf 139650057355316) (lf 6644080675) (lf 6644080675)) (lf 4228341815) (lf 1892579) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3539301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266259734699) (lf 56630687883331) (lf 130857051963562)) (node (node (lf 30238247673875) (lf 589829) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 5436465225) (lf 1859763)) (node (node (lf 1946378261) (lf 14362484822) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 121510733439131) (lf 3244301)) (node (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (lf 96114251522628260181950494) (lf 130307766132933) (lf 3359035)))) (node (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 125358687682646) (lf 100617059377319) (lf 100617059377319)) (lf 175926021586976) (lf 131407143526599)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1663051) (lf 139104127590605)) (node (node (lf 7896026202252887867526) (lf 1187975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163571348) (lf 14430134467) (lf 208915598770236)) (node (node (lf 270367) (lf 119856968712216) (lf 270367) (lf 270367)) (lf 4094124061) (lf 745551) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3277139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331929636) (lf 139653412798566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8338874188302428700867) (lf 66527500738633)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 7315529805) (lf 17114718439)) (node (node (lf 119309428072601) (lf 14362402902) (lf 119309428072601) (lf 119309428072601)) (lf 105015777091735) (lf 990910679573217476) (lf 140754603065534)) (node (node (lf 2214846489) (lf 138549740404776) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 663585) (lf 3326247))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (lf 6789194545579406164104) (lf 125908377247941) (lf 16040960171)) (node (node (lf 117108257235091) (lf 1089553) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 647243) (lf 17248886961)) (node (node (lf 120407060603027) (lf 11275477032) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 118211594469526) (lf 3416479)) (node (node (lf 6644129827) (lf 117659958689846) (lf 6644129827) (lf 6644129827)) (lf 4228309039) (lf 59930162520133) (lf 3375413))) (node (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (lf 4094009387) (lf 98531217821735768159698950) (lf 1639370194458083372)) (node (node (lf 47832447000599) (lf 14362001413) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 1728595) (lf 25233924200)) (node (node (lf 4093878293) (lf 15302008932) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 120960977551514) (lf 3162383)) (node (node (lf 810742502202318980) (lf 14227767368) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866543) (lf 1062977070778040484) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300655b84b497bf121c5ef4bff89a211825fec4850c4a18ac35c822697f71ae43744bf98d6a260a5fbca0d0c8628e25fac631004a009c47c863d0c8624344848bf38ba218025f8c03d02612fbe513856114352fb65f58a070c8626ea5f5c6350c6e26c25f4c51d0b0615ec2af80b90b1a05aa542c58d15092cd62b18b3497cf1ab43124be5964a23ba5f1c8ab0e012f865b386fe9053226c4144bdf8d6e18925eec2f3151d2f6e31383d7040a0cb25ecc2ab083d2f5e3818b9f11552f5658588aa8ecb2124380876511652f4e14d806897a30f8c39c4bcf8e621cbc5e6c58d14c92f2e1b0871497930d843894bc78bae18925e2c20506952f0e58188ba9783159438b4bbf87322b825dec6af15752eee1d88720909b232c4264bb98c6219343298bb792162bcc48348078f0a22544034bb583f619542ff4bb38d0a1cb25d8c4750c212ebe28b86fa9757145c5bec5d30df52c9600e801b05be2c925b0c1fb0caa2d6e2e987c78d0617fa3c4c01f003614ca3b0c761121e006c00c870311661d943d28b9c8ebb01dc3ae87888ec70e9c1ba476181ea2d8407f88ef0ec2072400f801b003204c43cf87a30ebe1d8c42187c710522d6c4758b7d17560e6448987310a6623ec2c3859d12052eae1d88b7c8ec323bc5d5870d0392006400d81310f421d844078baf16a60d2447582f716fa0e6c4794baf87aa106c2d389170e8a0ff448983a111e52eae0e48baa975b1bdc3384bab8032006c09887a30ec61f1c3d08761101e23bc5d588eb16fa0ec43a589129757007400c8b5315b20bc41aa83d5040a1c5c20d86310732090418e824b11cd2ea60b4858296f32de42994ba78862122a5b0c8ff01ea007c00d8019039204c43cf875f10862b1c5b04ba585be0c2a5d1c46b0abd2e861aa8716973f1d7c4218532973b07240984b9b87821cca5ccc169072d2e5e34b8068972b22d412087c98ece1f225c9c6830dc91f1645787c497232e343904b8f962a2b2a579c01f003a2bca5c6ca530fc52e2e17b83909713294c4224b878b8a18425c2c5c50c292e0e111862696b7007c00e801915b20d5410287130c6209045ad88f697030bdc1fe839096ff088c58c4b7d803a006c00c8131061e1f843cf4b7b858a022a5bcc8450b822dde3b0886296eb19343884b7386aa1c525b8c7e110192dbe3d2876511661c0a3f0c8bf0fc12db631c870490df22fc43747c194ce1f025b5c8670f492da63f588cb10152d9e3b088ac8f5322dc3d44b65915a22bc4074b6389ca1ce25b0c53311f52d7e17983908f0301dc0aa87810f5722e43d5475580ee1e043aa87ab0b4205525aec3c107212d5600f801b16a92d6e24c88e708ea088c4854b598d8a1cf25abc45f00d12d56280852e96a70bc41aa834896a30e843904b4f8ec61f1a5a6c4b10b052d2e22c853e96931a840344b478d6a1cfa5a2c4850abd2d0e3828b418e422cfe4558b3d917e22f259dc75f117a1c8259cc5610e2d2cde2b0871495bb007c00d8adc966b14542ad4b3394ce1f7a571cae304812bc657887c696631fac3b48b2f91521c0a596c6af0e792cae25985828fd31d9c3f44b299642210a593c76911921ce2592c30b16471f84590c75f163f22ac3814b1d960a1c0a58dc705115622fc3f0830a96330bc41a8834a962f1d944244b158a5e2c4e439889b108d2c461858b0f90922c3643387e6961722fc4214b0986be1c5a562c3b115892c1e54c87e495cb2b9424c4b0591522c0e46588c895fb171457e4b018c222bfe56788a895fb007c00e8afb8bd62be6557870495ef1bdc18e4af58eb60552579c5c50bd52bc644d88b08f971d443e5826c95df0be400a47bd914e1ef2576c6ad0c4d1fde3b487f695d71da4454870495d30b8400e801b06152b8e57187c695cf1924388482b8eca20aa572c82915c71d8c458870495c31a2c3974adf88f21394308481f914e207a56ec5030a5d2b6e35a86e8955b1c143e8caad0fc11d6e3d7875b0fa209b256cc2f106aa0d2a56bc7af15ab22543e84ad385c20e9c1834ad185be083c18586150fbe2b3e4658878959b13440344acb88a217aa564c5c50bd12ade2638ab6958f14542b08558958b0b7c46488cf0ed21d843ef880b0fde0c2420d8125065d2b0e30085ff09a61a640344ac18c0217fc2698460957b13c455e4abf8d5a19da55ec2c901152aee3a4873c9573232c3e04ab789921cb255ac6f9070615f2559c6bb15631d1c39e4aaf90de2ab645f88aa9557040c0808a5a9553226c43f4aa7818614b2552c1e30c052a8e05d86fa954310043a14a9f8a361bea54ec0c306152a6e0b4857c95331d8c4394a9781fe0cba54ac4510a552a4e107832c952313543374a8f8bae1bea546c6af0e7d2a2e3af88430a592a26065852c950f180c2fe865703fd29b600481f114d92a162c5806895070f145324a8185f6005253fc6710cee0a7c264806894fb1e0453dc0550eeb1d543ba4a798ea2032c53bc74f001129d62ed84b30ce929ce2ed801494e3034c537c00914db01543a788b70ee529ae1968a699152299e46587ea94cb1a4c348806894c712c42bd4a618dee292a52fc3ed0e7129761d8871e94b7085410b8a59801201dc3a988b90f01295e3c0807694ab1c74529c7611181294644e88cb1151293e21b84330cdd293623586149497088c3154a4981d6150a523c1fb0c01) (q (ReplayFast.packedGroup 6 0xe3a682ccfd131e262c4b38d050e06027404d88ab115a22fc45788bd119e1c7433c86e70d462f42682ccfd193b1bf43a64c8591821fbc19747a592ee1e9467e898f19be259c28e8c9d0abe03d4692807b00f20164470891f190a1ca4393840f0e0622b445488af1196233c3f58739065e1a8c1738d0512d629cc0858d22990b263c6428c690c6234fe69c86fe8feb20543fa4c9d99be33f428e861f19392c065808c4a993b263c64e86a307c634f63818d39915a347e45788cf0e7132764c1846b19be327431886ff1162226c43f8d1f0e4e1a546348b8712fd347e03d805911c2247c03e8d3d1a0b1bec33786710966341230fccdf0a3a01ec02c88e1123e121430f86fb15021a1435682770ce11e9666f89770a3a1e942af8d1f090a2bbc37d861f8c36187c64e4d1f99be147448f807d091610ec69f47a599be161c4b989770a3a238448f80f5022e04444ad8d390e06072445988670f4a04ac068896305e2347a580c5c51601353e55486109a9b1ab464e4d3992ee337c28e811700f2238448f8a731a7133f663586af131633f46a5c6ff115622fc45e873d1a4f2d446934cfd813a026c3188cfd13061ad4372868318b225fa6a4c5830cda0e526a2cd451a8f0f546674d4587c6263a6a1c07900ae350605f816a9a7f10e42c18d3b0df534f621d848a95df238448f8aee9a7701e402b82f705f205aa69cc6fb17d314742af811705ee2fa425980149a6f147437d4d3587620c22699c2f10df534c617b86fa9a5f1a8c3384d2d88a214ca695c8e1123e30e437d4d2985ba2a3a693c73b12d534961f189669a4701e448f811b180e348605c83909a3f1bec21d80149a3b0bc468dca730df534663a38ce495d72aa4428487995d621e263cc6310cb231e2634c09d013631a268bc4b50cdd345604e809b0cf21ab43724d139156344645f88bd1775343e45788ad0e0534361798b7c9a170bdc5be4d0996a22f844604b8b87aa0f8c1ee8b8a98f331e43094d0785e61bea682ca8104ed340e17a86fa9a031a5404e809b0e9633fe32986ea99fb18e44b74cfb8a2a155a586c5d103f6192c300484990922c341844cf987ba1ce267bc63f19eb1144679c7650a5533c61e08ae099df299c4204ced8656185a675c6ef06592aae1978aab06591e0e3c1807699d32c0437f4ce78c8e17f2672c6bf0e79337e4bd805700b6337c2cc4c698d4631a264dc6ad1935338e34a8c5699c307242e04cdf8b4233764c78cdb8e8e2cb266cc6a30dcd335e57587ea95b718c431c8adb13052196598832e8ebf219c432473b80b6015c2cc8ccf123e016c02b88e10b36145c39d86fb15020e24595473b999e1cec55d89870e06015c02d859b11561d7c45e86f70a2e262c48f88e114e605a42c1866d18e60e52668c91f11c219a432f86fb19a62a022bbc57702d2334437d4cd5967e1c92669c6f9096629d41c685828c3b17f430e843e99a3247c4708a72999f1abc3a14ccd8132025c1b085671975332e27f86fa9987027404d8cc299930ff439f4b21964222f2663c679198b1abc3734cc38d5e1ba255cc6f304822ae444e4c3d8b8a30f2660c3b1197132fe39081ef197b231c3f48306997703ac0a54cb997861c8265bc74d0dcd32d652a870099670e844b54cb1967a2182657c099012e0444656c35b029132ae16f830698cb11ac6324ca581863292654c0e5064531ae3a38c6a966b044459a4ca786ce03ac1b54ca58882150a651c1ef159132863348396993f15945e54b8b92d62e2c4b34c9d813a026c37487270dc9326e04e809b0e96326632686e8992f175c4c14c958cf2179a649c0d1061532462e28c8f841e184a646c32d119e1fbe45787ee9917233c644c8af10f9321e0f78307160e2b2a642c09d01361a143754c83965214b2640c5d70cdd31fe342872e98fb016c02b859a98f71a542ff47f390a6219c3f94c79841e257a63bc2f118eb174437d4b7796ee22b2639c3990e41210e0688c5b108607243af879f025531c6198832f041e0f541f18983168e263a637c84d115131b6322870498d7027404d86af18d31a143734c678a0214aa632c6a30c21318e04d809706b23012630c5870af5317e1af871298bb169c4c74c5b8a0214b257ccaf90bd129463798a510e09316631f896e98af1d1c3974c5587ba314e0e4841a98a31d1c396481388361d9e3b38812989f0b9c1974a5394a621c2626c09b012e0d641344c4b8c661bfa624c32d045e1062623c44f0bcd3116222846d0931310e07f8c4187ae0cba61fc4410a8930f61078614987714142838a6e98730bd400a4c37847204c261ac64d0e961c4a619c12f18631fac465879c985f246c46e808d018e033c5374c2d8ac225bc228897298570f8c199475391721d4a614c1c9084129f653e8076984f11ac2a84c2581fe1542611c28705021082610c0ff0661307e16f832e983b0d7c1344c1b819a0c2260cc39b0835305e170839b060d2b6e04e809b0e8e2b6a3b9c77300a929de2d08a7694ab29544564c1581a214b2609c63f08a2179a53bc57b12f51d463a88a76982303441844c0f88a2179c589852a969b14745a64c0d80ee1aa43c3885f112d20be45b882e879f10cc2628466879b0f3c03183cc9817145c2be4c098e621cbc464c59114c91da639088bb0ed2232452f4c078176046a602c22304cd300e26784cb0bf9) (ReplayFast.packedGroup 6 0x1944631448980721222246c0390919123e01c848e891700e42454465804e1192023c033008d13f604e84fc81df008c07740f1804603c2079c02301e50b6e04d82da839f02640e741d181320742022c03300892af601c8abc823700d408d411d806a047208fc035023d089e01b8226824300d40904461804e11820e6c099039908ae01b822a845300dc1144467804e119a231c02708c511a60138468840700941014201804a08020ffc02503fd361e0118d86879f009c1e74c278cae1c5a316cc270c591d3e2e285cb0b9a00240fa874f116e1ed26dcc2f71add36de0c9859b00ce0f4a6dac4870c5d36ce258866e89d71b8c27586ea9b6318fc5f04daf8962175c360866e9b5b175c31748ad915e22b46254dab896213ca6d4c51d0aad369e218862a9b4b33543814da38cca16026d0c3070fc722bc3f14d9f83f217fa346c68d0cde13142fe4d9d8a12283a6cdc6870d1201a26ccca650e5d365e139838e8eff1dfc03b4d7388ea35ca6cac4d10c050ee61dc8720856b0ad4159832c9b2703341dc83088ef7015442f877a9b231bb42f34d8f81ea0cc26c6c5c51425201e40380768ea71d4c004477580aa1dd43eb4bad975a0e3a6c5c2a9054e0cb26c4c275071d361e059818301e536162e985fe9b070a3c1c74d818d7e1d0a6bfc6a30e8535f615f83969af708542e686129a430bec6904d7982ce06e26b9cd730c2135de32b8712913712bc21f487f91361a8c43f86169aeb14245084d738dda15425cbc397071e061453f46998d322e5a6b8c0770efe1f5240ec8b7103935be111834690fb22bc43e86129adb0b9c1f683749ad7145c2c38731181635a62bd829f030a2adc034440b836e2b1a204c40b010a1022468c6ef11a21ce268fcd1f10f9359e24484e909e21b926b2c3fb1579358e3e883069ac316442c780689abf019403383ca95ff18cc3808aff0c293576190831d031e03c2560cac11ab7009c30044cf899e13f2607c5c5181d35663a48a8c9aaf0b9c6aac3d70659354e32c8c5e913f227c3794d5188a2280a5bdc03716f5353e35e83ff0e7d353601180270a852a562818a949a97194c3024d45852e0f2a6a1c2e105be276269dc5150ac21502692c4050e8134760f78d1d1945348e0db855e8eff22dc3bf4d1d960e0c1a68dc02319fb063c5324cef8046009c2a24cd199a2260c61c898f180e262c53989870d6a352a668c9831872263c603897f14e6261c04e809b00f601e4318864112be1ad437487430bae189c1118cfc98fb2c8438e4c398b4e15da447c8b7111d301e4bf8c391306301c3188d4c980f15dc66f858712e614045398c07130d30e62bb8cdf0b0e29cc61c898698e30b841834b138a562c4c2f54c3992fe25cc3198c2d8a02301e5c98cf297d30ff41a74b9388a225ba577c7450e792a063a4871094e715dc2d38bbd131d22f64c1863512dd21ce470891f187121c604e809b0d5a2e4a422cb890a551fae45788448f4b0e3437d461f915e21c22bbccdf00f2238448f89770a3a1e944c388bd0aee159430f855f0fd61bec5f48c068fd7337c4bb851d117a1e944c3861f0abe175c4c186f70b8603d42bb896f0aca256c2c3897311c2247c53985d3022e02c44bf8967185a18d46a287eb1596078c439896305be03441978cef0a6521ce4bb87a5130e337c28e861f0abe03d42bb856512b622f4191832107321ca41e0835f12d6257c0e4841b05ce2da463847eb90da21cc465889b0fd6211c29586f1065d187e48f807d0c3e10ec2eb848a8c3f22f466f89770a3a238448f86fb0c3e160c6a1838d15021a1453a461f92ee22f448f807d0872187c24545778f4a261c45e8cdf12ee147403d807911c2247c2ac855715de1d143a08715067e101c2bb86fb07123344540457780f622f43d2898715de1d1466f89770e8214742ac8715067e01e439e84070dee15dc333858295df337c4bb851d0aae1564470891f18fa045c5778d1a8f4322bc3d04aef9a7633445774c7d931e1e944c388bd0e9631f2468cd4f11a1334621c858298fb259c66f89770a3a1e944c388bd0ab2155c1f187150e22187c318896708d603d403c891f130631f408d836106c6258c4af82df041e0cbc3f8889b10fe31a430b4c7d923e01f4009848a917b22f43d2898712ee015c02d85610b3522f645e8967131625dc66f851d0ab203d4668896318fa34744b583d71909347666f896712ee14742ac80f50aae238448f8a810872160c1c48ccf131e34161f18c8498fb337c45e89770a3a156463e88e1123e34140858d1a9a0b14742ac807911c2247c02d811b0162150c28e80130df6174c2314cd199be31f43d2898712ee14742ac88bd00f601e448f8ccd12b6046c60380b919a2263c37d85830cce1d0c39e8cfd8e76101a668c51d0ab202e44b38cfd07aa0fb4668896a99fb14742ac80b901ea262c4b3873500f601e420781c919a225ac1d082e708362da41974cd1872e1bec64ec66d0b05321616f8c8517752e2e378852c917b25dc3d2898719be147402b88e1123e016c2cd8561158e155c6578117117a03bc2a1843115de346a45eccdf171625da413c8af104d1e964bb87a519fa327445e4b8b8a3a238448f8d1c917b341467e898f1316337c28e809d01361c0c45588ad117e22bc45e88cf0e3a1c8433c83990dce1a8c39c83d516a22e2c4b58d3b19a2))) (q (ReplayFast.packedGroup 6 0x35442994b1181a22c4460a4e5f9cbe398e2d08a2c9cc30b0c13b4e5f919e16845088e5f1452194c4bc894112061f8c3f582e10e2215944cf8a0301a20c2c18481e503d60e9460a85331caa11343b94e5f919e1f8c4914e558a0a141c3a84e4781ea2b1a482ce47120a394e2d089cc9c1f14443ab49059c8e24146ed8e531caa383c72b4e5d8bd6295c2608a7a9cb71e0c3cc81069cb31a0402a888c9cab395472bc5a11451395617085a1145a158438a8ac701ea0f74491839b0fbe1f84533880d065e314c4f0835b133d394e7238e518b4226da727c5610e2139364c0894914f9392e0f78ca49c9319145024e47920a376c51c89c113ae0b8449187df0fce1fa45338b6b116a39245218561158e03d47234e499b8a1c02723c715138228347238c4113d5391e1ad89a91c8b00f4721c1c9025d38f6614891d13520d6c4f54ca590de1f842f58ca50615389e28a856312f704442ac49059c7a1684482897b1c4e28ba720c50f107538fe106820914b138f648c898f1c4e291271dc39b061138e627a86e69c6f1c043228a0a9c6b305c11d84189c6718042fe829d03fd38c660184fc9c5f04441a44e2d874638ae0f583069c53158470f4e278d16389c6b0872c9c4f1a842e9872f05360a4430186710cea11742778c009c4b1a8c2e9868b0cde1cb43978ab71c47064c2ca4e2189ee29f270fc6530e213876184837518a6106c0ba80a30332386e0aa80d71c331e443d64e1787da0cba70ac5d10c9218923e5c0d70f961e32709c4e909f938461f883ef14f9383e59189229c1b035c00487929c1719343894e098c6217a2703c5671c0b0d6c38a4e0381ae0c22700c7910eed37fe1eb89ea9bfb287c2ce8a289bf725ec008800f10ad37e6481894112f226dc51681ef0e0637ac4554df78f0e2cba6fac52b08a228026f9c703145937c61ad87129bdf1e643c14ded85c21bcc3f489229bd70b8458587e110760c2c63885c70b92034c06583a30ea21dcc6f4c4530a55379e2ce89f09bcb27346f1c59d13953786508859d141d377e3d58a569bbb295c3c780d492470e6c4914ddb9baa37662d08dd78b4e28726eaca271ba716745184dd185ce0cb26e7c2710ce537362a184310ab5372e1eb8dc9874210626e3c03d0489371651c86411381370e34c806908be180a6e0cd9b0cdd36fe33b829304ed36f601c80350ab5356e0128d5a987b28e44e08a3f187a27aa6ddc02500460c8268ec6d30db219ba5fec5190bb61bea57ec5d90c492a7e100832492af025c02342fd80160bf24a9c94f0b3214fa4a7c543032214fa4a5c2f5153d251e08b834892870a34338492b85ea24aa49fc06502d524ee0128023064924de01c80370c5d24ce4c9835b138524be0f78ad292570394493c321063e0a6c100492385c2247e0f78306923b0f5c20c4915896610fa149c66f052619da46dc28f03fd235e17383d7041e0cb45b484189197293c2e9845f1a2d22fe0f68ac8917318dc68e48b78bb22ff2457c63315f900564808014914f23f445348a591e22292451c9151145228648888a0913f246444f489d91f2227244ac8ed1129221e472888690d7243443548679212219a42fc8e910bd216647a885890af241442b408b91c2022a429c8e110a520fe46f883e80670084019402991b200a2404c0171011011e0108046808b00840224041811e010201fc08f007d010e0478042808300ac020403f805600fa021c02b0085022e46d808a80230044045400f801e022a00ac93f0029229e49d8014914b24bc00a48a392a60052450c94f0029227e4ab8014913b24dc00a489592560052443c923002921ae4a5801490cf251c00a485f924e005242cc9330029215e4a1801490a7247c00a483f923a0052040c081002901fe03f8014807300e400a4037806e0052019c033002900a601480149013235c00a40838106005201ac0350029015640480548f7f20243df407790be01da3bcc8950ef11d6644a8758801322540044821912a20823edc8950fb51dc644a87708efb229c3be4757914e1d5a3dcc8a70f711e6645387988f23229c3c8476f914e1dba2e7c8b90b9d1e1645c8784907b22e444347cd91721f323dbc8b90f6d1e3e45c878e8f7722dc3dd4795916e1e523c5c8af0f1520ee45f889e902f22fc42c47f9917e1fe23c3c8cb0f0d078646581e0902b232c42b4181902a0602057c815015d1ffe40a87fe8f4f20543d3442f90ce10ba3d9c86710a51bce45286f28f63228c379478b91421bca3c3c89d0de5173e43585ce8a2720fc28947859076144a3bec83d0a2510be40b842e83c31ecc0f041818f620602057c78b015d01de3c380768ef31e1403b40558efa01523bbc77700a91d663bc805480131d6400447578eae0022643c643190d303e31a8c0e8c3b176430e4bfd80222ff252dc02f14b5359e01c8d668e9f00743a74aff8b8a2bfa346c5d30d19359601c8d6496bb0bcc5ae4ca38c6e328a082c02d02092afe2eb8abe85a7024c16940d78036035a06cc01b01b107ce00e81f283eb00740fa4107805a041a10dc02f043508660178218843b00bc10e447b806211ea23fc03108fd11f6018847c88af007c22b4455803e1152020c019008100fe00c803e89f7025427d40438032010a06ac01b01a9133e04e84ce995f159465748718c8e21c25d3c039174d2ffe0138bfe98c7) (q (ReplayFast.packedGroup 6 0x15c4743830901963ab474e89e7125a25947514ead934a25644908ea38e0622ac750c7f906ea1e041b94e9d8d460e6c1ee82e11d3a1f7c3f487f7116a0dd4381814d1446147437385831d3f139c27e4e9d83ca0e6c1ee82e10ae23a1c18480cb1cd21fec1ba837302aa0abc3ad4e6983de1fac4138b670e0625344c28a3514461474088855f08d6282411e878b0a5614a62e184410c0508f600e8e690a5213e424b823d0929377e46787e31c5a3a1c17088d50ece23343fc83dd07363a4c20c837506e631c418482cf1bbd0e8e170857112ba24944de83dd07360e8c3818739115616b42d587e10ff23a1c184837506e6032c3c04e8f92ce256c65789769beb3a3c7508e9d05c20dbc74f85a70e6e3ab47518bcd0ff6203c7578731073231c41ba87e7029a2c5c2be84ff0a3a37d2757cbcd0cf20b842c6839b18a622e4532890111ca24342b28b749d5b0dbc351872f0e5a357c2c683cb1d530a5c1488ea89d57175c3384ea98dce13f427386729d4b11442f74e9d83de0dbc2d38e9f179a3a7274fc05700b229cc1e58730979b1a2c74f8a1f0a3a2f346b44e9d86de1cbc396858d07961cbc14b872d0b1a0e6439b85a703de1a8c1b78ea50fc220346298e9c9d4b1cbc14b872d0b1a0e640f786a305c20dbc18480d11d3b3a7432986e29d3b017c50f8e9713413a5674e83f11d293a762b88e9c9d433a847528cf89d4f03446964ea5919e3a8e3f18c169d4333e474785ab0b5a0f7446787e31d0e07bc2b88ea111aa1d9c1cd841b012235ac34a89449d43233c3f18e87119a1fe40f581e505c215c4397839906120dd41b980cb02aa1ebc56a88d50ece1064167826c9d3b233c46687f911aa1d9c74e4e9f8d16242274ec7e31d0e0b841ee839b083231c4184837506e60b3c16881e501962bd2747c95f11d2169c4da851d1ad21634170836f1d1e1cdc1cd8e9713223a6e0688c531d332dc41844e978a3a15942ac8557021e042c0b58583087236f2747c8e912be15c44ae89250b5a169c4da851d1ad22a1413c83dd1d1e1ce21d1c8d50ece23343fc88cf0fc60e6c1ee892512ba15c46388e9307463a3a74ac8d50ece3a4e1cd8e918382106a1d1c3a305c209f41ee83729d1f233c3f18e8711aa1d9c46687f905c20f741cd8d6b08320dd418480751d1b028c745c1550f5e1f6c1694e898a021e2a743c2e1074a3a0606983089bbf032c0ea8af49ad723543b388cd0ff2233c3f182e107ba0e6c1ba8373061210640518155054a377a5e7c905179e35ac7408a449d0b004400780369c6f26fc71b8a409d070c240bb83749d0326fc52085711c6d39e62e886831cf139fe2e9868f0c0539f601e849c9cf7174473cc6470bfd38de4c4895107ba384c39c84e50b5a39d471b4d6b9ad6270450d8a430b0e1cc43968399155a1a2c51c4d6b9ad639e450b4e5d83de171465186a71cb939e64d9893912e216b42d58e778e0639d645588b50fc21fe43b38e1d85c20f741cd8e749ad738742c387310e5a0e6428b8cef1ad6261c556868b12fd2ab60f78641155a31c2738c1ef0bdd38762c3851719de257c6b44bcf920a2f3c50c89bf148a169c51285611c9e2b1c07a8e1d0ca628da70ec71505c20f74491839b0fbe1f84533880d065e314c4f4835b134d384e46a8767119a1fe446787e305c20f741cd8e1c979f2f3c4c78e5f14352f3e17085711ce225cc47e89b312e224e42d685ab0b4e283c28e8d690b162a145e78a130d420f741cd8e771c261ce4407880d0fc61fe4184837506e6028c0bb8781855e1e0273bc39b05c2233c46688d50fc61fe43b38e7586120dd420c8c530836028c0ba82cf01ae1e443c14bcf92e623f42d38a0f0a3a35a4542858d0b162f3c40788cf14ca384e3978399052e0f74629873913361a8c2b286e71c26155a6b4c7310e5a35a42be4bcf83de23f44b987e318e20e645e74e1b8146386a738ce5f0b0e1cc4396829f06de015c1e54e5f8b0e1cb428b8cef1ad524164828df99ca6275a588c7ff11a9241617089051bb637e448b8955131a27045228a1b1462140c5888a430e0622ac58587e1107614ac2e18e5f147239c45df8c709ce712f42e04e718882078c736c68b0c05397e0f78dea9623286c28189c105c22c4451c8e1f135203447364b1185c207bc58889a90aca1c4449187df0f0e1714712c64d147d37e617089051bb6394472f85a10b5a16ac5088903128225e45178df914521c0c45588a916161f845818e250f0639c441d852b0a5a10ac065875703ae305a716c2e11c5939c6508894112061414283875703ca305a6fcc70311561f8443786fd05c207bc3208df91cdf0c2c735c6ed0a5217aa72fce5f1ccf16845174e5f85c2397c2d085ad0b5628444a08979145a399c5148e2514ae1e0c3cc8e1f133e03447358e6d982a212c3f48e3a9cd716b42d085050a0e39aa70fc5651c3d39ae4a089030ea607943d5897905c21524068830b0fbe1f9c3fb8b1716d6280c2998bf1007a11340e2812d14f6055408383a31ad938961f78e250e7139a60f281eb1875399e2d089791282240c2d585ad05c207bc7338b11133e159438a835b13c233e41ee892307361f7c53387f70f0e0cbc15a83750b8e172452b80a90ea5399e2d082e109fe399c4cf85650e2a15641ad80f513c20f741978b339666248a733c1ef01a20c2c3f38b171ccb) (ReplayFast.packedGroup 6 0x6ac2d28a569e33159c7028dfe9e2f171431b85ea8347068c77642ad855a09b278ac7ab02a93c4e3f187fa96472c8c1844f0f8ae208f41ee8f0f1d0624944ae82e1074e16b42d58bbb118222ec3f187f716060c241ba83730e72028c3c04f118146035a77dc9e71df62692787ce831e1d01ce3bd80729d070b841d38e8280e73bb43e980729e1f15c417083a71776230445d87e30fee2c0c6388e2d06120dd41b9873903ca028c15785ad15e901ce039826c9e1b1c0c4a64e838772230445d87e30fee3a0a785c93912e215c417085a717763c145078b3d13361474784c5651d913c1e1dc8b8d1b253c162d585ad05c20e9c5dd88c111761f8c3fb8b0306120dd41b987391e0703143c04e019c02035a780cd130e053bfe0ea827d04d93bf627b8a569df7169c7138a229df315842b3899c8ec3006c00c876102593bde4ee899b1ad2283a77ac111028d3bce6388e2d1de307945374eef88ba14fa776c2e11c5a0c243ac80a31dd71ebc0aa4ee9964638b23adc23d0eb62704773cbbb11822d9c3f187eb131a255448b82e1074e1c0c6388e871c5a0c244978a4303ca032c0688a391352387c513850118ce1e2c21587510ee63a5e2268a0c8eb708f41ee875a83bf0b8446088bb0fc61e2c3fb837506e6077c136804f03d60554065830c8eb72eec45d8b030b5616b439c83a705c21fdc1b982af06ea23043f187eb0ae21e24544875b12ba24943bc8a570f5e0554069830d0a5a075476a4e3981a60c326b4c51d179b15944bd475b8b5a1ce415787e30ae231c47168b2703ca1d6a593c2e11d0e0c2406581549513141c54449058b8a321a11ec905047a275c4b189d5164e397c4e44b2793aa2f344e983dd12c623b42d389cb0a3a35a42c68a851d2e264c0e48ee7101638e45934ee792c623b420d83991b3138e635186930e5e0e6414b841b10221d7c71c85c09d2f258c476851d1ad216341b78e969dcb033c0984ee38e621cbc3508a84979b27544b0892911d626ac1b783dd179a190437f88ab116222a445a8b0b1052299c58187670e72169c27285ad1396147475b81e703da3b7c16782b3083e37442df89c31dc207244c94ee18222271c2af845108d6125276fc77f14ae3b54641852b08a6112c3b980c90ea53ade75b89c69dbb114424c4edb88a23aa676a8cf2979b258c476870311522c0c39c85a70d462f34397872d1abe3aa45424ed98efe295c76c8ed519053b6606780c70ee6111c3a94ec38b92171c3a94bcf8ba631ea11ec2e1120a2f3c11e8a451d86269c1ee8dde9daf305476ac5050a0e1d4a769c7e7162e1f9454c8eb09da311043004ecf8efe1e0c3ab84470ee53b0e4df82e10ae23b0c52083dd1d96248c51b8e1f1d9b169c5124ecb8fc2169c512851d0aca1564764811113d13b263f6832f1d8b03d42ac4ec393122544760c70311561f841ee8e259d3e305a11ecbcf047a2412424c0d301961dcc3bb87510ede0824020824087471184301423d87460b84424823d1352377e1cd8e9a847b21244e0823d148626344aa891705c215c41cd8e25144e140476089eb1d863a1c7168c710612078c0f280cb1bbe3b14763c92314713b162e1865318f5377e1cd82e10f161e1c3fd880f10820dd47498dde9d870e6c17087df0fce1f8453387f7162e2034197832d06ea3a4c20d84190202081c0ba82d11bbf377c0aa4e2585c2387c2b28ebd0e2228e44f589230fbe299c196820f1c493afe2808a269093270411e8a4305c23afc5138ec3135203441cd88489d87270411e8a4307ae27ac760c35b0e26283476081ef0ca628e2424c84918b53b061cd8c710fca1f9c54c8b170ca63ac451c4ebf85c20e6c1eb89eb1d7a26a406881c906121f9c5b58bf114193af62b28e04847b26344aa891705c215c438188ab116a2c2c3f087f90ece3a1c716839b182e0c240f280cb1bbe08f47498ebb82aa0dd211ec70311561f844c68955122e305c0f28e2d1d0e0f641ed823d1bd616945134ddf8f5a1ebc3ab84470eb108f638188ab0fc20b844c68955122e377c51c839b0612305c0f28e2d1d0e22c441483d907b608f46f5452985f2227a11ec51d03c6263c4c689551232136c2708d69150a28343508645047a1254294883a9d73121c7424eb790de2c2c7584eb5811e024c1224eb384d619c2758c4510c863abe29586ed15953ab615582b3047d37ae38188ab161637aa74fc70311522c0c2d585ad0e7222ac3f08e870ff22c2c0f2801d05c2351474f85050a563a8e215883a9d3f00243ab87af0f060554157837a9d3b0e640a683749beb1dfc3b984530a6537ae3bf87830ee6111c6a287569bbf1f8443782e103de19047378dea9a8b141c0658c82888f1414223852a87471a1417083dd073615c46fa83a31bbe1ce435185a70b5616b46a28c710fbe1fa43f087f7116a20341ba8373083610640a68175055e024416682d10e06243c4a68a230dce1dfc28e87730b0612dc74f4d458ae237d41d185ad0b56169c1ee8ddf0e723a8c0f581e306de1cbc3968d5f0b1a351474e4ea385c20e6c74d8c490e063a86170894d130a3a843ef8a670fee0cbc6f780a906e93a861708e870612032c7504c49915222d4533876718913a864a689851bde3a843f64def865e0ad46f781049d3b0b841ee839b1d363a8c3f488b50e06269474e89e69d470b841ee839b1d36)))) (q (q (ReplayFast.packedGroup 6 0xdd446087e31e6201dc3bc8a570fa61ebc0ef85071daa05540f28e389ca70e9c1708e531e0b3c646084e539ca60b8478385a112723c1279dc97912b225946b489749def3bdc5084b8d971a0c22729c97101a2394a70dccef074e0b8429385a10b5a0f7479d8e831776230445d87e30fee0c2470d83749e773cdc5dd4f398a2a145c6ed4f37918e3cd63b38f1e9e672cf47644f31803600741864f0389f21252774c88b0cfd3b2e42688249d2b19f43b94e138c921c5a6b5c67b0cfa29ea677ccef00e600043a589be99df0004170807319de1d2c4a8898914320f741cd8ddf134e16842d685ab0b4e28bc5128ecb0a3a3a542b28e8713d235ac52f8ec90ff21e02656c1110aca32b2677ccef1c26399a70ec3a51c5a29ea709c0730e960002677c0010a4e15c41ee8cef1c2626244a885170a4e0b842d38b630b5a28942b08ac701ea3ba44d38e2713d20cbc7648ecb14ce1fe44058e1c9dd316b45b18739131225442b882e107363a8460d880f101a1f8c3fc83a506123c0c1b94cef87ba00041b78ee90a2e161c67785a71df215ec60585410a7e10cc5bb80e901be01fc0b54ee98b0e306c0a68c0a9d2b169c74a4eab87320c2274acd691449000603980010e361d32749c6830bf939d630188e791b619d203ac0d318b5000603a88e7000201d458e89bd1d2a285a71dc5250f970be437d4075800238ec73a89bd145a3aac4c2894d0a4e23543b388cd0ff2233c3f182e11c5a0f741cd8e931c3a0dd41b98c71061201d40a7815103ca1f2a76cc46b16693b0632385d118f53aae46a87671d430f7474fc39b18a539d658e80009c6b0e6c71a4e3b8ae2149c70980009c6f00f424c4b77830602cc0774b2789c61252000c00105c20dbc2d08b27148228b42c38c0b029a0f7460d8b769c4b060c2a24c1b85c20e6c62983750ff220325bbc5a1145a145c2d38a231df626942b18ae90fc23b22593c5a10002149c71b870311561fe42d0800105c22c9c4db8587181605341ee8070964f1c0c45585ab0b5a1684000852707ba2c9c4a089791ce92c9e3fc82e10b0e302c0a6807094d318ec107870114d23742574c5170b0e33bc2a08c0b0186060c059816b061201e41cc8a650e651e06170830906ea0dcc06581a50f01000600088e78b4225044bc89b714223b0451645cf8d161cca238c46b093501c61cd83748003000417085ad0b56169c038895d11ce24944de89b3135a1c0c1f68a5f1a8a22ac4548b0b0fc2299c6f78dd1056a034460a8a570616074c76a40718b5616b42b882e10b9e01c44b88939142e27743818ee907da297c45588a90fc21fe453383a5065e374415a80f7040e295c3d587cd02aa11c2038c57101a2394c03889e707da377a038c5ab0b5a2ba41f780708b9f169c2d585ad05c22c9c4b88939142e27741f68a5f0e0622ac45487e114ce37bc1978dd1056a000c00280a10156083c52b830b107607bc2e74b27964e169c2d585ad0ae22ddc4f383ed14be0e6c7504b7785c21c0c4548a6707ba2ddc016802f066a24b25bbc70311561f84712400180020b845bb89bd13661c0c06888ab0fc238ea5bbc5ab0b5a39a45bb43a585c20e9460d4e778ade1562734c3dd1bbf0b846ef407181a216ac2d682e10e062ba445580710fc23a7c1854e53812a024404785c102621e844314ae981a20b843818ee9115622cc58587e116d62ba418581e51db200b4015812c800300044de89b3124a239c4ae82e10b5a16ac1ee87390736351438188ab16161f843fc8c171d0e0dcc0ea827d055e3b3a000c5ad0b5600045bbc971127239dc50b400180e60f7439c8001164f025404889850b822ddc3814ad58a3a25ea000c0010fc63a1c0008b670e06269452087e30b4e0b841cd892318e20c2451a81e30d2a39a2000c6a30b4e0b843fd8001074a394c1b9837514822694511826b029a1474088857d0b06157c393843909da3aac2454001901e1fec2d585ad0ae20b841cd841906e60dd416782d10002253452b87ab02aa2c9c5878a88800315c46a281550f5e2b543bc800104d9394e38187d11d0d11c6136837a87e30fc41f78a56847b13dc238849a80e701cc11e8e5313ad3cbe5a888c70ece3caa796c67d117d385e1738e169e570f7478f4f29897e29f2793c37306ee0bbc0aa4f219e4219144e34f2185560acc121803d138d29ae31d820f14d61c02729cf211ca53c9670f88cc9e47130c27e4f219dce274c1ee8b51118e2cf43b385a713963c7678e89931e3f0e846294f1d8a3a35a42b289c305ce3b22787c963001e004444a4ee78e0639464558e1f967a2d423adceb108a219ec0f38c3b0a5501ce11e80730eb627047738a1b177623045b387e3125e28e43818a431c52376a3adc0731ca201cc11e83dd0b42344c3818a2d1e3216844bc89411d0624bc514875b1e0a267a3adc5a10b4e387c50e41a38a2a150a039c75b1e1e27042b8823d034601cc78cc7e9118e2eea702c1a101520552039cf0114863a0c4c6891705c20e9c6388e2d061207945dd88c1117623143f787f70ebe0dd41b98e051e3a01ca702c0a3143626a406b85671c0a1e344f587a9065e06840aa41a38eb63c3c50d857105c208f41d38f0114862eec46088bb118a1fdc3af8f1913523c7478382e10fc6270463881e51c5a263448b81a30ef60de43e982ac9e3b283427c8ce09e37) (q (ReplayFast.packedGroup 6 0x3ed47ce88fd05ba00340058d3501a223942b2871706c6217c1d8891e9a6b0b7469a4fc58ca63eb44844fc38c4a3f0631586c3044d3efe0a58147035e07327dec6850cdd3eee22881ef16253ee61ea8b469f6f1b140454fb59202169c7d9cbbd12313ec637b8027004a194c3004faf961e14aa7d6c00d0016193432c886b10be241447c4fab88a6112c5374fa196a23e827d4c45111393e9e006800b16a221641798fa5977622527d1c78711753e8647682f310b13e7e363873e9f3b1be42b08d4c9f371afc4864f9983621d027cbc7450046008457787410592101c0db81b102813e5633e83b30e493e4e10785cb066204043ab4f9181d60c7a575c399064521462a88aeb0c29105610780ff08ea18f401e8c2510a221545a787a70fea090c0978415066511e623b847914b13e3e1e383c900d12b36397872d078e0f245664bd38e5e1cb42ff819317a51bce3fa86f29f1b140c60a4f8b82c216027c4c18707293e1e1c88291072d3e160fd85fe9f070ec40f78f7a9f031bec05a80389eff0ed40e184209efb0cbc7b283e10efd3dee30f87e31ef317a47bbc6ef060d3dd61fe838e94db07a45364be78bae2f9a1dbc3b70cfa1c7a7b9c5c905c620ea7b8c355068d3dbe0188a7b1ed1230e54c88c30e393db65338787065e0cb42e580f701f6296a7b5c1b302353da62708f678356295a7b2c32f05620cc2236c50b08da15427b1c22306b209927b0c0c505ca0c227afc3b10fc6187c1878307019a031437782e30bd217ac33d867d088a29ba5abc5410a86064c5ab4dbf8dee36fa7aec6410e013d6e00880349eb323045dd4f578046009c2a34f558c761c027a9cb071e2d3d4622f8ce69e9f0254047849d12d93d3677f8372964703445914f4b8fa20c227a4c0d102593ba63bd8ee89e8f1ffc463415182a2053c06b4f45962e1ec27a1c43108c53d0621c84ed09113cfe587852e9e7b00ac01789451e7707bc1204b498d3e2d22798c025004e39b2790c031005a154278ec76b008129e653c87729e17248c514407381a214ba023c04713ae079403983dd0b42169c4e689cb16a2231c59e87671e393bce32687169d6f0eac390407383ca1c6c3a680729963226435441e5808e01cc4ea874b03c908e60e4841e83cb011c4ea89d712c224a447589ab13a607944e48cb10c8a1bfc45588b1115222cc45a882914ce2c0c3af876707ba2d8c39c85a70b4216b435189cb139a147477989931e0e270c08882390abe274423586851e16273c2288aff1d6e08c424c4f0b8ba61bec33782f909662252783c2e7065e37bc770c5070142320a11cc6a311da04442af846b090a3c1c4e784511d6e3b8424c85bf0472107a783c5d10c8e1bec31382f9006d3bce1ee81c918aa107c1cf839d059e295c53d8eed89f21702763c20f1ba138762e682090c25079602389d31356079465889cf0c821bfc45a876711662dac4548b0311622d3c4eb83dd16c61ce42d385a10b5a3ce44e589cd0b0e15ec70e89930ac63a5e29f8e83886613142314e1d8a4e2584494803d039231547908131025e0e7c52b80a10f1e0362658c047138d079602389d30e0622ac3fc81e51326275c2d385a11e72272c4e68e270b0e15f44e185cf029a0e646b641e58e0622d43b381e513ad306e5bb854483cb31542d08399139a161c2e74047800207944e08047147224be78c892e808f3c647808a43008e286c5dd88c10fde0b841d389c1182226a474187eb05c20c240658e87131a255448b852b0f1610ac74b8ef2808f27047808a43074e0b845068527131a255448b8653008e159c5f789a90b3a16a42d28d930392306c27c8bbb1962170260dce1d1dda295c1ec8c1a808f3ce456983a705c20c240618a0d138226344aa89170a862eec22088c1118e209c3b38047059e08ec11c8499093a13842df84f908360f5c1ed89eb14ae387438b835b135107960008073148a1d2c0f24e8389fe14042818a27146215946b4855913d638f607a8c408edf1dbc3bb4047931e30a42108e3d135206ec023814a9b2b072406b4c7b8ece30a20f2c0011382290c38188ab0fc23b1c0008a451486079438188ab0fc201cc34a8c1703c631ec624c5d31b2a312263dc1e30d2a0dbc2e78d5f1893174c30185ff0da62ba652784608a53140c29541e5800227045218a4505c201cc1cd8aad14721c0c45588b3116a1f845b58767182e07944d485291c4e27ac1eb8c488a533ce41cd82e10fc20c240618c1703c61a544c789191bb6161c2bd857d0a8a1ccc262818500d20a444c789190ba629fc3698c7a83cb0e6c17089c10612305c0f28955122e0dbc09181c918a630a4062836d07aa0f5c1ed823913d604bc07a8ae90a92041c1a487970a52108c3a94ae99bb615b45744e5381862c8a71cc0a102092a760f18a9c9c37158c2a04cef8552090a48ec5170b0e1502000c2e119de1c6c1d3800112ba249470d8bbb118222ec3f587f716060f742d0837506e6169c5b18739034a0abc4da8a570f5626dc28e814d136615f42c184c70b3605cc5448154866b344440641df967a1fb2000ccef074e00041708e1b07ba16847298e391776230445d88c70fde1fdc581876706ea169c5b18739034a0cd40ef8093123a3cea71cce530b42284474185a71e163bda19ac02d005e2504490893d066a35a449641df85c222ec3fb8373055e) (ReplayFast.packedGroup 6 0x31be63785509fff1a0c01380250caa18127fec0270046161c7fdc5170a89200e3ac88029ff30fb446f88d90e0622a45818a670b4e16b439c8b631e0d3fde4538ff58ac2353628a8d4c9fe331cc1c84fef8fea0cc27f5c48b0abd3f9e63983229fb31e1c4544fd387aa1d0a7d0c41f02fa10627cdcf9b083605ec62d4f9b82fe316a798c5c51f353b860f48ed487030e0413b470b87421c7a36bcbbb11450ce6365808a82eb0034005870b11420b7419c89190e0622a45338fd311fa3e8447883e3065e3cc40ba8ee11fb105d619c891902ea002c0068fa111e20f8c38588a10e0622a453382dd065a081437b8021004a081c10a88e9121a193c13186d70c4d3cc679889091fa623f4006800b0e16228438188ab161614147f0c44b0a553f6619c8919001600347d088f107c61c2c45087031152299c58182dd11be236400b87530b5a1ce45b182b514ad3e867e988fd0016003419c891905e20bdc44a88f507363f62798c00b001a3e8445186f71e613f5e0f883ad060d3f4e006800b1f42228c19c8fd712313e8638d833902ea1c2c3a6493b87e60ad439c4339927622ac59e83389ab709d4338433982ea002c006874711462eec7d041759fe205d439e891882eb1bdc01380251fa605d47f8800d001624ec4548a671ab62c0c458882911561f8459e886f05ba237c46c83391fce23c41f1832f1fc20bcc47a8a5f16c606a415a8a570eba22647f588a71fae2d444514feb94ce0ad4196800d00163fbc7f5885e9fdf237c46c800d002e002c327835d10d6221c10a8ed51ed93f864788ff102ea0034005870b112a0d9c7f0825b0c9e23f447c886b08a217142f386790dce13d47f784949fcf0034005870b11420b7417882f7112a23d47f0839b124623f44748b2306ae239219cc175001a002c49d88a914ce0ce458188ab0ff21f847f882dd0dee237c46c862710d617147f388a505e20bdc44a88f51fc20e6c1ee8cf911fa2d8c41d8e870a061e027f3c00d00163fc437b8175127622a453383390c4e21ac45a876705ba008401283e3065a083c4748263059a107c20c83991fea0d747f388949feb003400581c9110d0ce616e820506723fd26adc00d00161c2c45082dd0dee18c46ad89090c66190448688e90c4e2e0c1028ff591e23fce1f1832c9fe324ec006800b0d5e246435188a9160633e442c82f717a223c27f7c46b14ce003400582dd0df20f8c19780f50a9e157c00a4fed967a3fa438e4feb841e1aa27f4cb0b1076177c295493b801a002c38582fd8e0622820bac00d001605d444a893b114e0bf448c8fe1801a002c38588a10e0622ac59e8bbb1fae228a17ec175151a3f845ac82fc927700340058175112a24ec1cc8fe7876231fc4514fe58c8207bc57c42fd8116353c20182fc9fc3100420282fc9277002c0068175112a1c2c45082dd12762c8c443493b801600340ba889512763f8448c4f999f3207327f1cf9d0e793f86006800b0e16228416e802300421c0c45488b514ce1d9c7f0814101ea1d041ea8343065e23c27f0c1bb1fbf106c7eec3d50e813f6e02e802300423efa49dc00d00161c2c45082dd1646239449d88a505ee23d47ecc3dd001a002c38588a105ba237c46c80170e0622ac45488b516161f843fc8b030ece0c241838e8706e60dd439c8b630832032c0ea8281055e0694767493b801a002c38588a105ba008c01083e30e0622a445a8a670ece0cbc20d80f5123f06ec0a0417580be017417982f1127623d44788399123e2cb448c83d11fae23f4006800b0e16228416e88df11b2005c38188ab115222d458587f91606299c3b38d6d06e61ce45b18dd1065e106c20c81a5055e0764054817504f63b3a7ebc6f9004e008c006800b0a8a161c7eac5a110ad3f4e4848fd18d06180a7dac1c91a1f106c687880e9f3b1af47db491f85e223c41798fd111e91c2e48f88ed05e60bc447a88f10e1624ec7da8f9d1fa30f541f6874112313ed602f805d0e960f427cec70b123e23b417888f105e623d47da8f9d11fa003400587130e2a354c31886530c9a159447c885f121221ac7e888869f4f3954412c7b503e51c2e7da870b11f23e7447e86f70e1e356c4848451001a002c48f88ed06be217c1b08887007a2fd438682f111e20bcc47a83d700be018466c890d17be13f47d3846b093220945818fd30dd2189c15c82da9fa71a8c35a8a5f12313e9e37b8fc28e17247c47682f111e20bcc47a83d7001a002c1af885f06c2221c7da8f9d11fa3e9c318870b0ca6193447c890910d63f4601e845119b317141078dd10fda1fc44378b4f10522aa42f38243093a184c33c82cd09ea33627d3cfb50e22247c47682f111e20bcc47a83d7001a002c16e86f90e96228c7648b3d1f4d3f3e02e802300423f360a58147021e07327e4c5c70b921d42769c1ef1da60c2a48fc00b001a247c451874b1f9a1c4c7da8f9d11fa1bdc6ad89090e2200340058565110e034448f88a311f211447e48fcf11d20d6447882dd177a24641f18fcb9f963a6a7e7c8f905ba07bc5fa8f3f88a22b2c18586ed1e7d3f367da8f9d11fa002c006891f11460b747e28fcb873231fa7e4c875162e14ca7d8c5651f5b0d8c38a491f87623ed47ce88fd1f62242448f82dd1f593f1e32c88e89deb008c0108ef4923f247c3f188c11f4d34d62e385c914dd247e37b8d5b1212))) (q (q (ReplayFast.packedGroup 6 0x8c41198911073623c416f87451f8a1c42119c2ff00be01741b783cb073623c41eb806112021c94472802300421c0c68788a90376299c810814284630184480836f07361c9447288f105be003400582310e06244447c82330fda2c2c59e87e11d0231c418480cb1776228c7cb836310be319c22684431de108ce39288e500c224041188703122223e41cd88f107ae0dbc16f8027001a002c0128dd1065e0814080823311463e5c387836310be083c4868bf31212321c79885c30c4d08ce280839b11be236400b8bbb118222ec46387eb0fc61e2c3fb87671f36319c63881dd06e61134221827d14dd08c647883d700c22404006800b115622c44548b0b167a1f844148a67204a374423f88f90dae23c41cd8c7103a60b7c18480cb1d020184480836f0e4a239446f88d9001a005c0058f9706c6217c7168233041608c411e8ece88ff0184293856880c31c9447288f1001a002c41088fd11c215944508703116a1d9c03088f507ae0e6c7fc8c19123206ec432406191e201843db81b5035a11fc1f18da888ff0034005872511ca23842b288a100c2043c41088fd11e2351417f8023004205041b3822d05be1c0c45587e11d0222d43b388a914ce22c44148b0b11f2065c2a4832f08fe0cb23dbc8f105be1c944728061021e208447e800d001623842b288a10e0622ac3f08e81116a1d9c4548a67116220a458588f9032e152417f802300423edc1ea81b1065e0cb40a08367045a351423fc7b7075a11fa7dbc2ff11e205d402f805d07220e641e990130e4a239447882df001a002c470856511421c0c45a87671152299c6a6832f03761eda470c0610e4a239408780210046050c0d888e11b53333c48c4d4d91e205d4006800b083630641cc901e91c31c944728061021e002c00685590a3a3f520d1c5630345018639288e5001a002c0308821114d1b26327862680c323c4030891907c61c94364800b001a23c4030891907c601740e6872511ca0b7c0118021028603d419787ed0fea22d42d088570a3a0bf4437872511ca3f3c47882df02ea003400583630df6155c42f85c308d620ec5be85d7121221ac0f786371cd62b42364c54911ca0b7c46f88d9001a002c2b288a10e0635144548b0314ce16b439c8b631bdd125e1c8874507a5018639288e50d92208402e81cd11c2018481c83991f6e125c48885650e8a2bbc3a08731157a36a42ca4497875e0eb439288e5104223f42a488f105be0bfc0118021001a002c01286fd092e1c0c16688a914ce0cbc19680f5040a05041b388f9045a098c81d88570a3a35323b7c76f007d40ee38188b1105222ac5858d450b4611fa6a6c0f502ea003437d855f0c362acc24548218ac6353224bc6fd0a921c9447288f105be0bfc01180210e0622ac45888a9116a2c2c4148a670ece0cbc196841f01ea07040a0836711f208b46a2847f91be236400b81050f2e1e6c53d8771104213e42268447007e1d4c24b821509c211fa81cc6c900ba0734432903787aa3ca276dc4e10c21219639288e511e20b7c0118021001a002c432832f01ea050c2b288a10e0622d43b387b690cb003400587f5116a2ef417e47b791e2106c0e084190a921c9447282df05fe23640118021001a005c00580f5028605042b2856306ce228447c88fd045a1c0c6a288ab115204143f08a670f2e0c1c19687b70502074c11b8edb03e91b2602e81cd0e4a239417f805f001a002c45183d31f6e1b242b28f0111411b2639288e511e20b7c0118021001a002c0a180f5177a219445043398d920ce27dbc8f102ea003400583d507ae21641c78fb70e8540d668887eca0671ef410d50318592103a817c27507fe0e5a1d1c3b1001a0184012880f101a1f8c3c58b3d060e170c52e81ef0cf20e8c484502d87620f8c16f88cf11aa1f8c3f78767060e0cb4815c22f20530ec420c5027828604840db8740a04b0b7c1f08103065d3bc646f88d9002e07ae0f58ef09d030ebc740501791b2005c19581d3202d08de166820500420094318823704c623a25b2cb650835408e0dd814298330f5c60c4fb785863eda810c8f10a920b7c0ba800d001603d409081b3065e06dc1eb901f8722216280ec0230042002c0a3814b203706bc09050198ca21c5a80bc46d0ea5405613288e8908709d41cb4725801a002c42188a111e20bfc091836905be008401281c90e0622a445988b514ce2dac3b3872511464054196841f040a0b3412f885f046a083c098890d01a2229c7fe88570b42346448c50158016003439288a311e20f54809c3e31f672464794c7470e811c96006800b108622844788703116a1d9c459875f11561f8459e81c905be0ec46c9830718a6308c1ef83e10392237c46c80170e4a170426d8f28908723c442183e31f653c161d88f0498ff3c6418448438016003442188a30762072447882df1d36106c453880f1fea1fbc54b89009087002c0068843002a404c7fa88fd11e20b7c74d83990e9631fa809c8f107aa0f8c48c90118e8a1d02421c00d0016210c453900f9ffa167442b484391e203fc4214f6f875a3dba769c0d11da5403602e8027004601842a18f570a2e1662805c12d18620cc279fc1ef0c863cfa5c6cb8d0e3d402676a8a569033170c736445590321dac02080d108a90fd61fa81a9065d401e33d871ca00b028c0a9500387ea03ec19750018e06) (ReplayFast.packedGroup 6 0x1840ba8349068e03d408882051202140423a8850a03f11446334dbb82ea36ea80ec061004200947b1c6511ec5247e030802300420f541a2891f0839405e2808550a0270c84476500d96821c0a7ffc6c50e853fe635f862e8c47188c2af4fe3868a157a7e8c7430da61d027e7c2c504513f160e480d102553ede59e880c9f3308141a74f9787320f546294f578762228a798c229069d3c6e0308175068e0d3c736c11106d936a62e98da890cb0ac443248f183b6074c1834865854e1062093c5d31cd90186093890900c23ffc4744061801a002c78d886b00c223b40ba8023004a0c8c1cc88f1041e219278dc1271212009c01287558c8e2fca093c00d0016049c44e444385d6141c41d412788860034005875511421c0c45a87671e361064455886f0c7e049c7ab82a71f2e3cc422785ef0bce074c11785c504360b4c3de87d89f2f0034005875511423c6c0938f57040a18fc2218703116a1d9c20c82cd115621bc010802505020b4456488e9121a3dbe32782629eaf23c4006800b0eaa228438188a914ce110c03088ed1ba221646d28f6e824f110c478800d00161d544508703116a1d9c78d8419050a18fc20d88a914ce22c4414806111da05d4011802510ca3cc422784bf0cf6127445182350f6e23a419088f506ba0b9c4438127065d3cc6006800b0eaa228478d88650c7e110c38188b50ece106c20c88b110523cc47ab88a690cb23c4006800b0eaa228438188a914ce22ac59e844300c223b46e888649edf1edc4514f57838e0a9c0e081750046009403088ed06421d5446f88d9002e1dcc53d877f0fae0b4c116823506d6208411e89009e6300340058755114218fc22188f10e0622d43b38f1b083622a453388ab161621bc46f88d9002e1144299852b02f61bc428385051cd61ddc19681d30ead3c6e0308ef191da38b60ba8023004a2baa715c1c91c07170426d84fa9b53009c0128fd08887002c00688f107ae216403088ed0f6e1d5445088a30e0622ac59e84428eab2ef448c87551017169c480475580c223b40ba8023004a0c8c005800d1b52228c1e088f511e20b9c1f1832106c2221c1af885f0732237c46c8ff511fa23e40e4803d18aa203c406880b0f421fbc3fc8b03025e04c46e883f506ea2d8c07b80cf04161d526d4c8f107c60034005806111da05d4011802506420d844438323073235c60e48d4d8466106a432c8590f6e2192470c39918a5219639088a28f6f05d401180250ee30f04191472581fe0cca24bc1c908360f546ac444382ea008c0128fe686571d2c5ba423396762032057c5030a5901860308901015e169c48c42318fd6319a0abc5d70c5102be030872511ca0bfc0118021001a002c1188859015e055c66784010242050c0a0870d1fc5055e0ba805f00ba07340d881ad092e3e62057c00b001a08c442c806112021c9447282ff02ea017c02e80230042228438188a9116a299c3b3823308860f5405788a702ae21940a141578466002c00680af114e3d5c450806112021c0c4548a67116a1d9c22183d505fe017c02e902107a61ca43a040af8016003411888a111e2018448087031152299c45a87670466110c3b8884d11561f8458582df11be236400b85011d02055c1988551015e3c6c62d80cb18ce405c2268f6f060d055e03089010016003445088f10e0622a453388b50ece08cc221877102020cac0ab444391e21c9447282df00ba008c010832f01ea110c0a1477191e21c9447282df004600841ef8d8b1eca107c07a90228c330eb4715423380c208cc2b4447d875a0c1c13ec2810831055e1ea870311622aa44558b0b11be23642a78f1b18ce1dc446c801702ae1734215875282af35fc30c40af91e20b7c03089010e0622ac3f08e810a0222a45339025116a213458588df11b2005c19885510b3a3c6c2d287ab0f06055c40f80af18ce109452d847c815f032c057423391e20184480800d0016228438188a914ce4094426872505be237c46c88f904660f7c3db827d0006143408083310aa2169423a90330f0509f638188b50ece22ac3f088df11b23c6c29388df11b21e3c47085a51ae209f2470c1c70826380a13ec78f0a4e003400588e101ae09f418448e1809e0ebc16984208f6f0bfc116836700160034118885904660f5403089010e4a23940ba805f00ba008c01087b701ea0504432c1cd035a0e4480783d28f6f002c006823307aa23c445087031152299c16f8331041e1dc66c0890c88ff0e641c8423391e2003400588a10e0622d43b388a914ce1c9447282df05fe01740118021065e03d41d18233045a0d9c0a08443837607340d881ad1a990e8e1d781c71a1d08ce03089010a4e0034005823304fb0ec411bd00f114508ce030890111e20b7c38188a914ce0cbc080832d204a22d43b388b1105222ac3f0872511be23641848237083108c6478806112021c9447282df11be2364006800b07ae0e6c11888a70466159c45088f90e06343c45588b1115222d40e381c10fc220a4533876718e20c246e8832f083202841178237846e362c06b878d0f261dfc3b8803f047908ce005800d0462229c13e8233114109f6030872511ca01740118021001640343a28f99204d08c647883d700c2240439288e505be008c010800d0016149c2808231203a08cc488836310be09f44518c85074603d48118c1884fb)) (q (ReplayFast.packedGroup 6 0x23e455488b10e0e24441aa835b1fea22544438ed311f908d623f8919030201846d48909001a002c42f86370b8a181c010817511be236400b8e2d011208a41a780f50222221c63d81c906aa1edc45088a3189622c445488b3116a2aa45818b6b0ece184c3088739025e08347b482351fe23dfc6b54e2d8c0e3cc423f89190302009c0308da912120034005885f0c6e1714010817511be236400b808b054638b44438c7b03920d543db88a11146312c45888a9116622d45548b0316d61d9c30986110e7208147b4834f1fe203d433e867b025e29ec11a8f7e9c5b1474030800d02223faa63dc00b001a22540308da91212217c31b85c502ea221c1b68ff511fa0344556879f10f63f1c7cc8612955b36a448481ef10de1f846518f17061e0c2c14583af204511fe0c080610c0e0ff423f418180c236a4484800d0016217c01088f5030223b41aa83531142221c62588b50ece31ec556891898f7053c62a4aad91ea053c006800b0042018442f818111da0d544508353110e36a44848c4b116a1d9c30381c908360f5423fcf311f3a1d0a0c0c8f51b52242431b89230fc222ac3838911001a002c17085c5029e3fd447e8c871139009e23f88f5004e053e1cd8ef0804f0034005885f10ae11fc47a81811b5224242e2802100c22ab4476835506a6009c4508887050a312c63d88b4804f0034005885f10ae11fc0a78da9121218dc010806106aa0d4c4508887189622d43b3802711fa140c67948b9807a3bd2013c8f502ea017c02e80270046009445c414f91ea06046d489090b8a0084030800d0016179455688ed06aa053c4508209189622c45a7901311392ab66d48909001a002c49182e1155a1f7c3c389110a063fda0a7c8f500c236a448485c5004205d402f805d004e008c006800b004a0d541a988a1110e312c45488b50ece053c45388b98a2a151419183d10e52072462a841b1fba24620c0cda9121218dc2e2802100c2003400588b911da0d544508c4b115621bc56488bf0bce079c716903b1b522424006800b004201841aa88a1189622d43b388a906a6221c2e28175004e008c0128da511460c8c0a788a70a2a151439481c91fbd053e6d4890911be236400b850308a6112c3c382ef0eae1ddc0a781c3019e060245cc39b05c222e223fc00b001a215c030847f07fa40ee2d08918a0730ed43904ff19b5224246beca55189511fe005805d0c0e3cc40b6800d10ae36a4484885f0c6e00840308d7d112a11fc3f387e1162e22ac383891106b63fd44438f8d11f935f6005800d004236a4484806102ea0d543db88a11146312c4558b3d1fe111fe006800b10be00846d4890900c205d417f81ef1afa0d6c7fa888711fa034423f830ea04736a448488df002e130478dc44b092e1dca6bec60702ea3c6c6be82289e6301840ba808502323cc2810c1ef1e7e1bbc56550138c7e2bfc24882409b7713d416686e4923f11142e385ea892f236400b82e505c61d42010c1750046009447c8021202504de03083fb07f2022a010cdbb001a002c09b88a1092e23f46d4890900c20084012863f08a21c1c45588b510de2c2c3b3833911d20994111826910d60b342e28acb173e034418288e5123e40825e2c0f517893f6e10282649f8f0184006800b01ea04447e288869b7705d40118025202600340058137114218c438388b1105222ac585886f1b52242424b88fd11b2005c6dd88e90c9e23e443584510b8a179c565828903d22e7c06580d101a63f1c25f8447093a1d443b5803e9f8f237c46c801714f61dcc3b68751007e3bd623784989b77003400588498672227222acda91212112c22981ef11be236400b80d108aa21241428244901736a448481ef11be236400b830b0c32034442443399b5224240f78eb0826f002c0068dbb112a01846d48909092e23f40118021101624647e388e51dea3f6c09b890111f20504228810d0672228c808cc6719931fac7ac433991fa14046dd8da91212017c02e874519920f2c3978679181e243419c873c99931d1466480609f8f202c48c800b001a36ec44a8061092e23f40ba80d103923f1c1a480f502561e7c5858fb32022228a7e3c06107aa0ff46ef88f49017002c0068dbb112a125c47e90230e26202c443889d1b5224240e480d120722fc47e3503981a21e7c5858d2c90173bd44055023801a002c811874b1145408e005800d1b76225424b88fd177623043f585a7002a3bd44438fb39e0a1bc460a44979f66125c48c8ff51015125e006800b1f66408c4438ff5120236ec44a82370762125c5dd50258e9233263578cc8892f231c3b38496a02b0f9c53e4fb3801a002c4509025110e3ecc005800d1b7622546d4890900c205d41a4834b07aa409c45183b118a6203c5b3870718961904486822311d13ece006800b204a221c6dd88951b5224240308021004a3ecc1ea8345204e228c1d88c53101e2d9c38386310c824052813c3d51b522424030800d00163ff442b88f90c7e1c1c45a85a10ece246474f83fd10b13ece005800d1b76409c81988a31ffa215c2d08fb2a06722ac59e800b001a3e92813cda9121201840ba8707189619044868d6f11d14096005800d1b7622547ed85631202167442b8ffd1e02228a09bc06102ea017409b81cd03620d22811c05d004600842b38fbe9deb01842b28ef4a04336a448486350b8a) (ReplayFast.packedGroup 6 0x23b247ac4d308c523b637c869b1a36237a474c6d910412396345882091bf118c2a248c98016208442988c89093002c37c884891b3131425a438185220e02424c5611b792086005807f10421ccc62888490df215f455a88d1830a05aa424cfd5113d20862c388571042315c2d0889e9043002c041858f0b0e12d44298d610dee0a4433a47b7851e09da314c2df0c33358c380449789b63d9a19ec5d71ff10ce618f832306be08020f6c453089629b20bac00b006e00e4318863310d6175c3568628826f2b7c23b84a3085d01862e2808b00c203e409b414f89c21542030cac9117e018209bce3f14ae08fc1428a7a81f308347568612811707b4030c1e714dd017e0058037006a0b7416f82e1114a2fa442c405d83d20b8c185402781fe04aa011cbd50a5d0086068880a802f04641a4400d9e322b4a005c00b001a36a448480610042008c4728353112a0d5c42f81ef06b62284320870711561f8460b8859167a009c48685d7002e0cf409b86c10c5e13b40a74017801600346d4890900c2008401188e506a622541ab885f03de0d6c45086410e0e22ac3f08c1710b22cf44378027121a05d402f805d01f2005c33c8daf08fe022c0b383390722229c7fe83d288ff175c3618d5a8673018401188e5001a002c010835b114236a4484835710be190438388ab161621bc1a988491129005e6d489090c8207bc46f88d9001a005c0058a5d0bd217bc45186ef0b92171c7fe8619060e0c2c47e83af08a629e20a7c66f0cf21a1452e88a281f3002c00688572076002c0068da912120184010802311ca0d4c44a835710be07bc1ad88a10c821c1c45587e1182e2164013890d004b0ff46c040238392008403080f911da0ce43db88f5029e00340058355114236a4484835110be190438388b50ece106c1ee8919067203e4476817500460094191800d001600840308355114236a4484835110be190438388b50ece009c48686b51f2e1d1c39f433981f223b40ba8023004a2bac006800b11460034005802100c203e44768355114236a4484835110be0bf63208b4281f3002c00680f9114e048c17e88a3001600344538175004e24342eb86fb0a2a403c48042fd85fe009c486802106720bf422ac8c114b90bf60108027121a0bfc19c800d00162d9c17e8da912120034005901d10be2fd47c1433980c219e435685d70672193c5c143398bae1ab4030805f001a0db47fa864d17ce189c11282db1acd03e60688da91212003400580f9075a08dc3f0880d11560ce442f82d1185103e60688da912120bfc091802111be003400b800b01f208b40f7836d08fe211c4258a990fd20c2c18786ef07320ebc1d888a308aa36a448485ed0cf21d2c397447f81a203e424b847f0a5d202e3218451162a408224bcda9121207bc378830b0fca2a6479f88f888ff36a4484800d00163ea222ac4531e3503e64748339115622cc5b580f886730034005806100420d6417e40f981a236a448488df002e2c2c3f083391d0211545cf4027801600340308021004e0d4444a835911420d5c44380f911fa36a4484822d189622ac58588b316d61f84068823706723a045cf8da91212237c00b845588a6114453d876d00862e7219cc0d11b52242446f80170de214bc22984510896125c3b587730086070c0984237875a07c418740f98016003407c8857004201840138da912120d644508c4b11562cf41a88895046e168448c8f290dad08de6d48909001a002c0308021004e0d644508c4b116a1d9c1a8889506ae221c1ea90271eae314a0c0c1190ab103e6005800d00c2008401383511b5224241ac88a118963ff481988a2804f009c480800d0016217c6d48909046e115407c88a1189622ac458886f10520ce44438181113903e60138901001a002c030802106b6221c11b8355112a03440e4885f155a1e7c09580f901fa14046d489090c6e171443d8adf03de237c46c80171626153c2258e3f0c2908de01389011b522424006800b10be18dc0108061114e11fc1aa889503de23e411b800d00160184010835b110e0d5444a8da91212237c46c8017100f3d7c7ac447f8016003445380271202217c0108da91212018446f80171142312c45588b3116a21bc59e87e10ebe1d9c2ce88571ffa228c23f812306a622540f78ca3076219ec33e830f060e0ee41728e0088ff0034005885f00420184193817511be23640118025110e0db40e485c106462d4426d83990b4e16a4614841b059e201c1fb44559b52242431b802100c2003400587c3169e22c4383891106aa0d6c44a888701a22ab219ccda912120034005885f0c6e1714010806106b60d4c450889518963f940f788ab1e2e2b2c3f08454846b0b440f6823e830318dc23a84511c6d009e23f891903020184006800b10be008401386a70d4a08d444a833912220d6c7fa888711fa07240688aad0f3e2fc444e43399b522424006800b10be060423f8919004e1a9c3528235112a07bc31b85c500421bf46258fe506da22ac458882110de2c2c3f08b4f11fa3c5c19c8455955a13042258455092e202a11ac0211b52242403088df11b2003400b800b06aa0d4c3db88a1110e228c62581c9115622cc59e875f0b821c747ca87210b5a12fc1da8a7c804f11fc48c80270a3a01846d48909001a002c42f86370b8a008411a83d5067e157c235861111a2))))) (q (q (q (ReplayFast.packedGroup 6 0x25c16f8bf5040a098c13381e306c6324c4ad47758eea0b4a827c9730a2a41362f08d30a0972fc416950498bc21bea823c9671a6225aa822c50119e51136226852aa0870d6c38b4b299652319a820c68312fd326604e809b0d6a326281fc6490e25115e7f68456a07b19345f3503b8a461bea54dc525153540ce292852310a5409e2598852a04717842bd8d2b896634aa05fc51d0afa15ec25986fb017e214a810c3b3083140761798322a0270f8c54b500f896615ea525c64b14953ff62068b529ff32e0c4af4c9783de3c3a2f0c5e1192d3fde31f845115f53fd61738c40985b0c84058890c8bc330b430386f500fa19842f085568cc310ec24545e1985a181c2f0866100fa15bc2ed8ff710a530b62e9897f0cc2261c31985e112e630b44bb4fdd850a10622f0c5d300b63f7c2f04d27869e093c1a445e18bc2262c2e98c070dea151429f85db10a6037c330807d0162403c2b64cdf8b0e337a2f0c5e11a4e181c2e88cd09a4f260c7ee8661130e17842bb85a71896263c4558b3d1a4e1c727f3c1690729349e2f0871b1a4e331a2f0c5d30bc12b463c880d48bc319844c3807b00f201f44bf8ad10bae176c4c188531896027c4558b0b167a1f847f38f0f1fea25cc80385e112ee3fdc4ad80d1015e37ec7fe896b05c20e9c1844ff78dea042c7f545e18cc2261c62588ab1616316c06985011236023446e85e103da3fe22f0c0d310de170c04688dd0bce17842f54ff580fa01ec03c8fe71e1e3fd4330898712fe175c4c18c4b11562cf456883b711622aa43f085db10a6027c37a85c30a8a030c05980b100ba302c6fd900f12ee142441d82e112d6401c7fb500f8bb6175c37a8fea9fef2cf437b85c30a1220ec16f89671fee185410285b1069e0ff44c74ff79236023446e84770ea20ee43b94ff580b63f7a7f3c97f0cc2261c2eb8983189622ac58585db10a62b4437a805b1fee3fd42ed885312fe175c4c189730cc2261c62588ab16163fdc59e86f71ff2078c7f34ffd8dea2a6a7fcc661130e312c455886f0b862b2c4b74ff78dea01ec03c807d018602cc072857d12e602bc6fd4c2f9afa260a568cff912fd29de41b84fa8cc33f746178a730dee170c03d807900fa016c2ee8ff90bae260c53b85611fee25dc4b780c308ea176c42980e501623c3c3308ffd0e1e19644af8f3103de2b444b3466180fa01ec03c8a7700b629cc61785dd1fee176c42980b30ac225dc37a86610b022b327fec09d0136404c3724a7792e625bc8078c2f0e123fe42e1809d013629dc7fe86e6a0271abc62e500f9ff2170c04e809b14ee1b947fec6790d0a3fc44c54a7794e61abc3338a77131d3fe62eb88bc9fef1bd47facfdf0a8931e67db841a985f30bc5398749131e1bd403d807900fa169c4bb85570ab2168421d8dfb0afa02e44294a778dea29da617c5d312fe3fd44c787110c621c5453986f50b86027404d805b16ea19644c1895f12de3f7c29f897308a23fdc4c58ff10cf219f433d86e70d4630bc2f581ef12c60d544b383e31a3e31e2617c96f0cb2257c318886d10ea2b3c58b85a718f2387430885331d1e11bc6174ff794e62eca7fac7110c6229cc37a805b0ca625fc4b78fdf0a7e25cc7fa898b0e5a1b3439e4ff58b863fc4663c09d0136331a7f8c4511186179a7efc43708c53f762e9897e91eb10dc47a4aa3817a2a8a7eac46b17cd3f1e04c809706a605227cec2e9040e3fca7ccc6790e393e5e24486249f1f21c44bf4f818a3614644294f7f81d615027bbc4390cdd3d9e17982f11eb70e844ec4f578cb20d643894f3f87820bcc1c74f3186963f3c1a44f1b83222ffc00980f09dc70c8418e818f1dc53bd6179831d1de30ef41df80689dc70a7c0344ed78eba2262763c2fb11493ae61ff8e858d8e1d0a716c65116111786144830300aa20ec44685e10cfd383e28a85610a7d380629285231149370e26a819300d137062878e0e9b7b0bcc7c84daf87861cba6d4c73111ca1cb26cdc8e907921cc26ccc61f0fc63ddc2f542218c9e08843134c478cf6311a6b5c967001e0044452484985ea21226b1c73916c6067c1558a569ac327ec6aa89e89abb0bd42eb893705e20bcc6df84390c4a18bc68dc64f044d17be00f801d0bdd33f622182e90ead31ee07280ed02d930264ad8011001e221a5fac2df06592f5637c8347069606dc08e4bd3973e0cb4197820f01fe268a5cfca211d8e27c2566c59d1bf5002e0058acc972f002c7c74b5780163d6a5a4c00b16912c560058d9895d7002c5e94ac380162d5a556c00b1f012a1e0058ee2950b002c75c4a8380163a1253fc00b1b850206005808094f3002c6e0407f801601fa01ac00b0069020e0058082806f002c01b4a6d801636f201cc00b007124de005893694cb002c6b0469980161a6248cc00b172d24460058d9a921b002c6ae490980163022480c00b150923f60058ac291f3002c5434069801601a2476c00b14fd23a60058a6491cb002c541404381a2072402e81311dae1db402148c98326061c1c94821919223b439888210e962282410c00b119223b439886f91042239447a8545006e00e437b88e90c5621ac433889d0c6a19e40198c4b115621bc56481e311f203b444a8ca310be1b6c13148f9801620844298a6491db002c37c88c91042239447a854510a633f2474c8c911d21cc4472882110a6) (q (ReplayFast.packedGroup 6 0x3c3c491896a80af08142ee809b012e01644af805705e2080c7b7405780fa01ec03c895f192e3c3c05f898f12de18fc19382050c0e072438388ab116a1f843b38c9b069e015c158821d0f761ef43ea880503560fdc1cd8c170842308c1694057817e263c64d81c9024601e402b8e9f083625ac1cc83911a4205b408e851d2099326e1ea83fd1d3e25aa64bc2050136025c1a8864f04cd318e3538c4d8e720ac481148bd8a8e150428c84628f830cc43e082408f970b7c54b4455802603ba187ccb90e7102fe04e809b017e22f4351830f20b61f2c63189830b8a11544c586590dca313433c81e3118617a23e5c30f017e169c4bb8caf14e6178402b895f192e145469d87cb1a6603ba3e5c5150bc21f2a64bc97312de0c3c45e8c97130611544c585c5017e0c9c2d38e8f14e625dc82c905b0d46178403e805b1fe219e4824851d0a3e345a64bc0bf064e0c3c2d38e8f20b622f435185e112de00f42288c97093211ac3268624992f02fc193830f0b4e3a3c0e4873500f601e441687a7026204bc82880d101ea41347fe8962986f159c779430f861e34fa54ec45319e50c3e4c38a9d130618cc37f88b30ebe22ac43785c5061e256c0e48c970bce39cc4c38a9d130618cc37f88b50ece0c3c4ad81c9115621bc64b8ac9184622cc5b588bd0d4e1a9448d808d11ba16b439b80770efe107c20d87dd0ee60b4c0bf8c36992f261c54e89830c661bfc459875f061e256c0e488b50ece22f435386a50d461cd448d809d0136023433c8ad50dce1d3438d8b270d0222142d6877e964f0a14145842095ab12fc2e0430f953a260c4c380bf02220c3c05f8111130e2a744c18633117a1a9c2b1896f1cb625ca187c6330dfe22ac3f0886f0b8a026404b808d00f601e446e807d028605247e380c306ae3c3c11b895f03de3f9478b830f09820ebc1d88e58953b261c45e86a3017e1cd403d807900fa2a7437f88b1116a2d3c3b385a712ee326c56a83e50556107c82981c90c9e256c4af81111d5a3f1c64b4ad58b4e25dc4c38c9b017e22f43518a9d0dfe22d43b388b316d622a4581891b011a01ec03c807d164e2d8c2d685a100ee37ec3ee851d15aa15644ad80f5039204bc4b7841f083600f47f4c28305a52c9e2d38977130e02fc1ee896b209e0f9c45e80bf0d462a7437f88b11052181c48d808d12de114460684f7164d32f637686ef1fd1326e2d38977130e02fc45e86a3153a25bc64d895b0222158c4b98cbd1cb71cdc22886ff11562c2c29984510dfe22a458188ab10de02fc48d8099012e023403d807911ba01f4061814106a60d5c787895f03de032c57d891f0b922d8c3ab85ad0f0532f664d895b130e02fc45e86a3153a1bfc45a876711622d3c39a83e50556414c327895f197a3ab420c81e303de0e644b183530639326e4c385a712de02fc45e86a3153a1bfc45a876711662dac19387350392414c327895f007a04c409780a10b5a16ac64d83e517b1326e48d808d1cb52a762f086310c823fe245ec0bf0bc2326c31888bd130e1904319895f13061ab45c148bd817e326c54e88bd1935416e31885dd00b2416c62c898720ba260c31b895f0406313282ecc59130e2a766318a9d12bd416e318809b012e416c4c386410c66257c4c183511809416e4b786350c86260c631895ea0b332bc03d807900ae01f417b82f905e225ac78780ef07ba377c69d8972a04717143094c9b99360f744b580bf05ee178437d807b00f201f42d3902312ed414682889769937326c69fc5a712ed326e69f89871936260c2e280bf064e15247478739119e235464487670c260814828904d0e6a01ec03c896b081a3a844b18f7185e23dc2828c07b00f201f4811c51d0b4237ea64dc0bf1936257c6318d3f130d326e39c88cf119a2d9c59e8f5d130e326c4c5871d0c9a345264dc739119e2d9c7ae8c9b130d32f617b82f1008e25aa634c2f71a6d301e1f185c50c6e083c68f8612953b190c4b744558e9631a205fc5dd08aa301c03d80790bc201f42d08dfb0b4e02fc4bb487d8d0a1cca22ac96708aa257c1f18735013a026c03d807900fa2a7443e86e50dce1d343848a730c9a16842d38dfb12ee14742bd90550aad2a764c58679153a31f44c34b1d859e1dfa54ec96708aa257c33c8b1d153a258a58ec1ef05be0ec465e8a5c953b01e403d807d0b422a746fd487d8d461ab439c8983119e171431b820f10f92a76819902288ab259c2f0809d0136025c03d807900fa2c743519051130e196437486e50e9619e44c5845512c60d7c133822b1aba16846fd90330df511561f18a9d08a941462d3807900f601f44b38b1d0d461c0c45485a11bf6299c455886f1236023446e89770aee41444c185c50c661a94353896f0a3a41644c58c470b5a1dfc80683b3076a1dca82cc07900f601f42d08dfb0bc21a143378671096615f482bc07b00b2214c0b48276a0ab10e42455053813a026c37486e50d0a1d32828c5e10c9e189c3128205090a3fcc42982dd17a3148437d4b1da0a2261c58e8bd112cd41464b383e30e72259c82a88ce953b1fbc3f18a730136025c16f8bf520a2414c102897312ee098c54e8d3aa0ab1fbc32c83e300f601e403e85a70b4225dc6fd90551e1e0b7c828832f1c8e25ca82ac51d204729cc81150538136025c16f8bf5152e08144ad836304cd41463f787e30136) (ReplayFast.packedGroup 6 0x299c39a871b00b2178403d807900fa016c78788710caa191c4af81e5130625ac2d38977086a34c44b388dd87c6083c5fa4435886a1454230487180ae25fc6808987012e1bfc45587e11a42178403d807900fa17fc0f18c170b4225ac6fd85a712ee14742f085771a621ccc4b383990c51025e02b897f1a02025c4c3480591621c0a18bc05712fe027404d8cfe8133145437d40978c7221c44c1405980b2015c4bf85e11a4217f202cc05712fe0164329898680b3015c4bf8647012e25dc4c184750c62015c4bf85e10caa34844af805912ce169c30181e30e0e083c48d88dd116222a45a78aa914ce185430b86ef0b9a139475686ab1f26224a02ccd2100ae25fc32a85e100b2025c4bb807b00f201f456685e1206634ca04bc05712fe194c4c38647130619544af863100f634ac4b182291a7e36444b3820f00ae25fc402809701ea1c144548a6706620b745be409780ae25fc2f08d210c06201404c80970df60c5c18881409b230bc40888353069534fe02b897f0bc23484301880503c6261c4ad803d15c6083c4b385e11a6534ae690805712fe195417f805712fe178402cc05903fe180a690c0572081345e1788c2d1e613456698896699bb236c3384b8d874e2e32668c6571725307602b897f0cae026c04b8c1c998f03ac64dc35d06413266075856c98b32c8452e4c1d83f630725d2c3a70e3d2e4e2b38ae586c61c5a539c3e317e929561438283047d22f64c1887580ae3e3a2f1cfef110502fe5398131025e030c07f8d3b12ed015e05f898f14aa1d2402b421d8b8a3fc202bc5e314aa015c4ad80bf131e01ec03c807d18b23c3c10e8ae50cb2260c4af896f194621d458b88bd0ace15944b9901f12ed22f605f898f14aa08744c185c517262b944b7865917da262c2f188bd1fe225ca45ec5e300fa01ec03c8c591e1e2b9452a865912be02fc4c7821d1306328c43b87e903de29cc02b895b0bba016c70388bd12ce030c5d24c598bc602fc4c78a5500ae256c6668bcb12e615944bb896f0a02303c10e89828bc7178c52a80bf0e92263a52ac0bf131e29543a38c589007200c1dd4c59930e326c4c58c590e0e22ac6638a550bc2326468e898718b21c1c4558cd1167a177402c872116a20e644b582f304020c8a668cb0b00ae256c03d807900fa030c07580dd12e602bc8138dfa998f2cf4585886f00ae256c64d898b19323164327835d130625bc2e2872116a20e644b58dbd12e62b2c22881e3198714cc659c0c3064932be07585449937262c03d807900fa3c3c4c383b118b22d0a64ccc99017e263c04e809b0cf21abc3724c99930e32d462ccc59130d295652a863115c929564c38b9314aa262a64bc0eb064531e628e855e94ab1c1c2f18a54985f0ec47c1885391821c7a3adcb0b10de1d6a046c86f0fc23de202bc0bf131e015c4c1808d153222c46258bbd130d178e05f8cc7131d023602b89830b8a02fc4c785e100f6016404685e30e92261c3198af90cf21abc338827710a602fc4c78b93011a015c4c185c50bc61d244c386330dfe22ac59e85e1185e258c7c08d06985f2eec4c545e3817e263c6638e0915c9023605f898f10a62e4c4c58f810392178403d807900fa023437d85e31e1e0ec43578a5d118e1d9c7e9841a8bc7072417982f112d6259c1d083d718f21c7a046c0bf131e1abc42985e100f6016403e805b0cf219c4337808d12c6178c25a8bfd05e609da2f1c5e10a2e34aa046c0bf131e2e4c4c58cc70e92261c2f186ff116a1d9c4558b3d0cf619f40e4808d11ba07bc1d883b9185d31ae20d842105520b4a617c41b084229ec15487d705a5214e05f898f18d6214a5c9c0bf19b9214e4b980571306171405f898f1316214c3a48cc715ca18c45c985e695cb02fc661898e90a725cc02b8983024602fc4c785e1011a237403e8987189622ac4598b0b167a1d7c35788530cf219f433d866f207229ec41b8e2b08a241542b7852b18ce13fc2ab897690a730bc02bc05712dd2016290851f10a51d6e6c8852a8b930b7c1984235a0ae302a02bc805017e263c10e89870b921d1c4c5870711562cf402b895f0c9e345438e4057900a172405f898f043a261c38388b316d622c45a788ab167a2c2c43781c90e8e262c02b803d046a04c412081ef12c61d6c4b98b5112d60bcc7c08a8e8eb7246c04688dd019e1d6c38e45c9817e263c10e89870d6a178404e809b00f61ba4327895f0b9218bc11388050136027405f898f0d6a1b9c33c821d130e1c144558c6b168e2cf44c583fd19661c7a2e4c03d100a015c23585c912ce2b94402845112e61c144588b4f04823e040f7896310e70bc454745c988d600f440280570e0a22c44598b4f10522dac120849b093207bc2e4845112c625dc4b98515090a21cc5474805817e263c31f8987043b1d2464c4057817e263c2f0820500ae18c435a862680af015c4b3896f040a178410e862f0c4e11ac327864d12be261c103820b007a1c1445888b310522dac24d849909ee1114721891b011a237407d80f714b1172607f85bf025d0fde2e481d30bd1087605f86bf131d015e05f898f0d7e015c4c382050bc21934313405792de015c01e80bf131e18fc10285dd0c0e33440e48707115622cc45a87e116d61d9c09780f5043a0d3c1ea83fd083625ac1cc83a113161d1c398421d80f601e403e82f105ee))) (q (ReplayFast.packedGroup 6 0x422669d8e0f031e134c03447bb8f7615f2843c51718161eee2bd8161095601a210dc3b110ca1064183847d045e086c3dd81f4a10b148c292886aa107158467d50818786365a5eac03717a91a6e484869b0e5e1cb42c78b96a0ff0dec1bb82ed05de0eac1d48a6ea0fb3acc1b9469b8d362e5a83dcb5113e106ee0dd841aa0f312243175077872a06d40b65075878a41ce1e18068a0e31cc439683c5169141be1e18a64a0db1d1c6d44ca7863a329c191506b8a2a146c28c8014981b1ce45b18c0c9fbb0a2c7ee427d850e09f2834c38b1ea1419e35886b3001d419683289b90c7628ca832c6330c8226ea6e1ca370c8226fa02bc0571b853bd602b8ef49b53015c6d4400b80ae002a5cbc057172d2d2602b8b48962b015c58a4aeb80ae2baa561c05715852a1e02b8a869cbf015c72f4a8580ae2a1253fc05714fd29e602b8a78801f015c007401180ae0042532c05714c91a6602b86989acb015c6b2491980ae2462488c0571221242602b89089203015c48048fd80ae23f2022c05700892af602b8abc80d3015c03448ed80ae23b2474c05711d1239602b88e49bef14046fb50638a0a141c52d50618c6607c4564828b060d417e02b895f001e004401c8156a0bb171431985e6a0b71a14339505980ae16242c28068a0af03ac0c5818d1f221be42a0504786a603ac82350558536080a829c3571c5d414602b80111141413e37a84d309aa1512771c05703f63e1430084d31dc541365678a671d1e412637783309de3015c77850479f220c84820c29b2067064c1e85027853e0a74192501f9e563edc385500580ae23a43384ffd80ae148c0348901094e15ea7fcc0570022217a4b3c057069618ac4b386269fe313bc7e3c51d0b0631e42bd8f9f830e2a0a7c7cf830ab2145429080f09f0702c408d44f788e613dc24d4f81841e18dc2e281ef0bd621b443b8a670f921fa4196823f08220c1a645cc8b2045398633a8e610cdd3de602b800f002221627bacf510ce53dbe1eb8aaa9ed71abc3398f698e7e3d4616082769e5b015c2c5858d172e2c526cdc0571b361cb2747c20f0c7a1852739c4ed087212d272dc117069d393617d88949c7f1224009811c9c131b2c3a14a8383662a0a6e6c38b0ce9369e2e28c129a7f0b2416086709a57191c3134d2182c20e5268ac0df021605123ddc7bb0f69340620284031e1d33fe2b981a5200933f608a807e846308c44604cdf836e0302666c4e71e45331602389c498e30a3416d40ad815a054a62ec2250c4d312614d838e98732cf43854c1d938a0b9c4e14bf99f461c725e2c9f503de26ba5bdc1b7080d2d5e2c1857b030e05aa56dc0630b352a0e05c816a94e3270c4c989c5131f0f5c78f498b80ae003c5ab498793a23ecc4d149838a0a07a4538497f879e160c2bd818709a2166a4bbc18f07a525ce2018f9e92df015c008800f114525ae6ef89a692cf06dc55e49639e0a2642163c2c712bf015c541421d8c6a0872000c2ff0001251e17c89468b2f015c0c180688b27164c032859692b71bbc67e408b803a022a0f6c01d03d911e6018847892370bfc02348f58d063122000c735000122fe0178e3e917b14646e6487592163932438c6971ea11f1631b88be8e7718dc79642218d72088224bc095092d17ce0188f688bc30bdc7ba4577857e09da21ac4ed20a90c5e2f988f483cb02e47b540bf80ae003c008886a813b015c0078011126d025e4de8223147501f65bd805780ae25ba03dc7a7109501e63f08c7080b70f5439c405987da374202bc05712fe17846908097131607944c38653062e17fc3a481e3131e10d402c896700b6258c60e835505e2257c03c81c9007a01ec4078f2b0b4e25ac8288d3080f71e843e2812f178a090203cc1e5130e016469083170e92263c2d38e8e80b7016c04b8cc1131501660f289871a42178402b897f0ca617fc0f18097131601ec03c807d00b6233c3f180591e1e026e1d88caa80b302fc4b981e5130e30744af8d2100b6233c64487eb086a026c04e805712fe194c37286a300b2110429588750dda323c4c140bf83ca261c60e895f00b6233c3d08ccd12b6072401e80be886b016c2bb88cc80b707944c38d21062e1d244c7809b013a015c4bf86530dca1a8c02c85e100b633e42d3873912d625dc1f184351a2915de0f28987012e262c59e8bbb12c630744af863d117908d66d3846083cb025c690809d01361bf40f286310aee1d3437541e5812e262c0f289770dfe22ac59e88a914ce016c02c84351a42015c4bf85e1013a026c03d807900fa1bec16e82350dca1954323895f13061cec4b3820f065a0f5c4b582f317763c3a39dc1e512ee025c4c585e100b6016421a807b00f201f46998f011e1d08d635781e512ee025c37f88a91606016c02c84350dfa34842f0809d0136263c3a686e70d461ce467c83e3208d079662e85770d5e079469080590bc201ec03c807d00b6167452786711bf608d423045779a42027404d86310c722fe437241e5812e262c690809d01361bfc4558b3d16a225ac39d8cc4812f348402c844100ae25fc6808987012e263c6288adb0aee337c8228972812f015c4bf8d01130e348402c85e100f601e403e805b012e1bfc4548b0303ca30e439983c112d633e42d385a10d4625dc6fd84350af615f421990570ce1079602b897f1a02261c04b86ff1152) (q (ReplayFast.packedGroup 6 0x19bc1618674a35319cc0448276a34f27ec67c8a44a34b1b1c1388670a3470be403f51a183ee0c728cfc31f04ae0c8a8cec2910645466e1f189d8a33345fc28b8464a32f0e9c1bc519587da29aa8c9c16500fd46465578f16a31f045c01a518d9d06196c3568c80a3170cdc7e84d0f83920e841eb8d0ea3134474191518790d6217c42c88a1114a0f5c5354d4387ae27a260ecd43183946161f689dca30727ec1f689e8a037052c495901b028d46061ee89f4a2ff3a0c23184d10af545f61ee89faa2f707bc4ea4a6993f627a41eb8a68a2ef27ec4ea8e9f134d0df63298462866f0cdc8bb837ca2f30b0415d82a0a2ef10dc219852322d619d28b8c2730ce9454632a8462a2271bec17d8a6c879f27ac4eb82df22250df61e79171066e45442fc85f120b2145c13986fb0ce21b541be51759316439c25886729b571b146d551738d5e19c28a0c2f3228145ae1c58582a29b06dc4c550f992020f0c543437d870e0df41504337879e37341e783370a2e2ffa233c53717fd0cde19b84670be20f3c5ff853d081234fc8a6840c9f6b169c4f8433788ce194c19b4d019776274a19bc3cf1b9a45ac23385f11a7e45c428b85890a7a14dc2c39173066e34041ea8631080e2dec87c81b1028609740a24d0188ce17c469f83d50c62255c87c836716f6051a19bcd3f07aa10140e686fb228a0be419b8d0120a23de4019814b07363ed46045173879e37348b884670a2e17c46998d3f22da101a6e6c5231b9945c65ff83cea2df4114453516d8df60bd403f516b88ce17c41e7851d0df637345ff85370ab245a605d80349b9b004c2598dcca2cf011c4fe516594321404512516385ea29b28b0c9ef143600044e4515f86460c741a980f0a2bb230445d8b6716061bfc39c8a42a2b706440c98322a2b30d448964b05960a31b28a3c48b010e13a48a34d419a82160a8abc9ef221233ca8aac2f10645454e1a9912ca2a30f3c8a7c4d108c5119e23383cea29b06dc0da807f05f203027a3c3a717763d1c1b950f9a1f227ec52089d5134e0e6c7da50f9a1f2265c4fc89c507623ed287cc3a10e42450c59e90f913a529a64fd89e9147a290453489bea2972d444fa5149801e3de4773905088cf13442348e8308c6145c2c485830026119a8a3c40d0e9a42d616490b4a28b0be404151438dfe22ac59e87211f6a269a6e6c583030e119e0da816a879f119c1e78dcd0a2e302c1c48b7c9b9b119c8998dcca2833bc419143cfa276119c1e78dcca22b19bc33986f5071616026e6c57b0afe1bd46e64467a282445423385f11a7e302c89f816b00c63d4433886af0819450623385f107d644e289fc52514c6003a89ec1b500fe14942be5139a26644e4230446788ce44ee28b8e830af524fe37f89f51ca228da233c3cf222244dc89083cf127e00442c084670dea44e60338e60a26f0b246e78f74843723c410d4ca985ea32a289ac55f0aae15940f25133898a10cc2304b9f93be2e7c4da4c2d92d62752471c2f1185a0d2a3b0c76111c544c627f85230a4a229c67988a080e30b84038512f8112101a896c2f1064144ae5e289c4a25310c4244512786ba0c7a892c4cb09f9448e3f78b670e02307c4f351218af6447e2918525010524fe008800f127e119a88ec0b32219446e291852501014466032806707a1445e1d889cea22b06d46055113938228fc5218a6b13d544460da857ea21f011c4fd510d830605aa011c0230dfd442e4fb89d11d3e268a884c9f10a0227ba883c35f06393e0616f8f80a20b3b3452251038b4e287a880c5a7144143fe5138c67143543f62d38a2290ef1d9c43b50fb85be29aa87cc7ed11561bfc4f389a50f96288a87bc3c500d143d62658460a1e742cc05f800f12de41444338809107e00a431986ff115622c44548b3d15522c0c38e872116c616b4631867b051629f2878c069095629e2690cef11a4140f6162840ea01f11ac23a903d147d21e6319887920450fae291900e87d30fa41f58a56a1df1bd42ac41bf837e06a409750ed9596260e5448533130614aa875c3c70d3a1cba3b8c2f30ee143a684783229ca7394c2a250e78d621acc4c550e58dce1b8415b828d0caa0b6a871cc670a56140c50e50e18caa3b8a86fc2ef0f0d437637d82f50071436e37b8320a1b341ac2b18f7ea1af158c86a80eb0a8213445328b9703ee0c923b7c1c703921dba86ac0eb0345434e085855ea1a317443258626a19f06140b750cd8e8e1a6a865c45110892e961d38ba521933d1c1ba50c78a86253c07750c583c60032861c63f0e0d425600884812129044e2028113069d1b2635a86c8a18312cc33750bf890a00e284dd09b217200d285ec3b1083535962438d6507f20fec30d50bb858e18aa525c5d1149542e6242862ea16f045c84d50b585761b9a859c00f0022227a858c27d05a20912772c1c31dc942be08b85210abd42b6290851f113d42ae35b86b913150a6637486e105320b6a854c7b90eed429e2598e60a14b0bc41a88d6ea1471214243800f00714286008800f0029186e82f809d0c361bd42af509f844a2a142af509d8142041a119c3a104663c7a84dc5d90069243648680f100c6080284cc03d15c5425e2748488a12b147c2af509387fa1d0a848c6b305ae1b92847c2f5113d31be2808c6f0dfd1cae395831f01ce23a2846c2230695422e36f86d90541) (ReplayFast.packedGroup 6 0x4634902920924170bcc90552098ba647ec6ad92050c06059c46d8a7503fe0a6c1ca82fb114148160079050a31b463417992052412482e5be85230a4a01fa904c5d31ab647ec903c5a72141481628e8d0ca31b174c6ad91fb0caa03cc31892050ba61bfc30188b11552236c53a86710cea1a8c69c83d5240e46340b386f9072d463625588db240e059c2be918d1192166a903c8db017e003c85081ff10be227423a829b0c2e0e3c1078ec785ee3b1a6adc6b31ab5362669f8d88a40b195407986310dfe22a458192050ba647ec30188db0ce21a8c359805b11b614748c681671fd5481631886ff11522c0c32a80f30ba6180c28e91fb11b619c435186b30e720f547f581670afa36dc1c94c49989207fa901c4350abd3fae008898b1fd547ee25886b10cdd326629f8c990a8947d6353877ea31b302c1c9829b20b12b6e0338adaa2bf169c00a5139a2b6457a6c1c3370abd2f4e3ab87ce8be328f44df8a4113d243ec4ea4469912a229443588a121f6217a233c29b07250cde2ea803481e706b432681ad066e360407942318a4600440b3858281e703cc118858709a211a432381ac846306b48c680f3066e17c411885170a6e416422e9139222609cc8fd42318be203cc26884410c6244cc23085230862160c0c38bd3150631e411841ad835a119c07984d108d12c161d889d291eb169c507446781e613440d691f5035a03cc5828d8308ce17e448088f514ea47be148872ea3b70f746ff51b592ae46d28abd15b0b352c166c18467086210cc0d68fc7088218c4118cb0522ae285c4fc8231144546468ed8a42a2df41448b790a09b0706b407984d1226611842918583030e17c45e9d17100d12f0e4d9820f13b906b619b8fd103590de68a082f3051e47ba0d6cd830ca63a0c28b8583029a03cc2688f43210619644ab8fdf06fa161c82c853d0b1214dc3188a4f14ea0b0c8b88d1d0d461ac41358291051e004454181ad02862f0c5b9832306f244125cfc5a714890de616e8bc306f23d9c8c888cf119a1fbc6448b9f23e62f4c59e920122952f4e4dd8a3f1b2e2f4a900c5c5176146468df919086f31c8445d8b030fee46fc1bc89fc9787443c8b391d1178646fa6a1cd4313f547f63578a4e9b070cdc7e880f30a6e145c2688d8323fa47fe7a18556a3fb360c07990590a6e145c2f8845d2272469c8b851f9807200d42ae51a7886a155a6c1c0f30b0e41643188d83086e10cc52791710d46470438088ab11522cf458191a7237e46ea8c8c3a113f9360e07991f909a20cdc22086312272360c8a8905904e647ec37b8f8702d246428fcc0f3066e17c422e913923f247ee82c86750af23e1c17d80150b4e227a8fcc27320b147de3248468a3eb194c23451f393da26c450391d313b52c165828a40a3cf3b9c4fe518993aa282c50c89bf146e3b4c4d348d191a24622079c0f30866479a8f8c9c903de26ca839c73308b241ca8f7cef1071d47b61f189e6a3d7087c16551e78a4615ea6a7c7491a9d478e1c686748f4b1e9433a40f381e6194c8f140f381e615ec262915123d6360c89c91e7088218c454d919191422254433886b10be1c1c0f79190a3d744e407987bb04e617c433885f923d61b5415051eba27203cc55a8b7ca3d315ec2be84c502c201a28f3c64723c745fc079c51701e611927c0ca391382275c7c089ea81e7194c079517ba2f626fa079c51d0a2e15a40794d9787c62792079c5171b061494230806501e613fc2208631114200cc4538895006a01fc01180d1039a050c4434d83a2720cdc17991e31b2e134429e90591de2360c8a04d97a272478c28b8d970a7645fc2fc845f22814636327918c9b2f478c28b854101da44e419b8d97098a15ea6cbc2f31de2365c03451e3a3c611928f2cc6314f9478e329913905e61104318913116f9478635790f0a24b15fc1c28674823b449408e51df8a2e15ea8eed1ad1e6144e689c84670a2e45fa8ccca331376248c4e84f5383de3d4c491518b94a6179a8c3d1d322c7077c5a8504785e20d544934a7f94ce474a233c65314fe119c2c38bfe88cf4664323918b14fe119c8cc85f90c6219545ff853d208e27e451d89bd148629045a888c1118e1fbc3b391d31e563bea823d1870a2e47548b1832307321c0445588b5167a1d9c39089fb148a29a48238c55134d461e37f88ab167a44148e88c7306460bd41789186a3b727e48eccb5123af2f0c67c51d58e0222ac59e91d1221d455e6849156a3a7083c6ab51d18e420e845dd89c4a39f0e841d889c4846308c45a84b05943241145124a7fa3322c1439687330bf217c43698d1d0ce244cc148851714fe06142be51cd87ba27b28e5c95f13160d328e4c39901860c8a8e3c0c30255471605c80349bff37fc4fe51c387ba27da8e0d0fd148544960d9857e9d7f3afc50d4b05a24a46642f891390a2e298c8c586551609449689c919318152c168928b050e9a4702582c6a30d66419c7bc90b31ff2414444e8b0519f147068728670a37f33e47da51bd99f2466c39c519585ce46528ddcb5113f946e61788351063946de022836904bd0ab61bc82ad06e94696007815f234a01a28dac3670281461e16e9186973f27c44ef83d7173d46ce031815f010209da89cd1990be244e2854d0a903e546c61eb89dca35f0b9c4f34f4b9e961c028d6c0b1006946ae1b589268587)))) (q (q (ReplayFast.packedGroup 6 0x28f45058a1913aa17142288ff70dfe33cc0f488ab1162141c28287571caa2c2c3ad882911121dac299868101a2493a7d4c03f09393e962ed84b305253b7e5a889f69cd70bd491c4da796a2216212ac3cf0c62095433c8689210e1bfc455886f167a3e6451b8cdf947a282c6d38a1884ab0f3c12a8a37248a18c437f88ab11522cf45818cdf1776273a66fca3704b645ac88187210a3a0e643dd925304ea219c0b48583169a1b5436bc4ab032201a212ad2450c620954843916b0dae28f464a89d08daf421c8b582d904e6019c13c851704b61b5c0b482fb24123f9c2c1829b09621d3427e86e7216a419c36a83fb01be08ac8db46d7912a00a4404883f114616ac2d686ff115622c44548b3d24422aa458183858772479212ac6310dfe22ac4378b0b167a09545038a15147a1144390852b0a660e640618e6b03c60c1480e89d084ab18c492283cf0dfe22ac59e925104b609541c28cdf0f750e1637f88b11552171490f88ab10de2bcc4548b03167a2c2c12d838504ea337c36b859b0956160c0b48895114e227441f88a30b5616b47fb8c63076e07a476f4cdf8a3a14947d291048daf06440b0858309621b5c36ac2fb2412337c00743858dfe22c455485c5243e22ac4378af304b60e1492a859a870b05cc0b0819311920e547f383d50dee47ec6ad807f21e5095631892450dfe22ac59e925104b6095454d87bb0a3a457a12dc5db096647ec6ad823084ab0bcc31892450dfe22c455485c5243e22ac4378af3167a49447d486d504aa096c92b925b00ca12ac87886f5063a0e142c1525b80d23bc40c88324a4a70bcc690838f09560f5433986a30e713ea631892450dfe22c455485c5243e22ac4378af3167a494492b92530a4a3ea4453525384ea1d3431892450dfe22c455485c5243e22ac4378af3167a494492d84ab099a160c37386b124a5496e034925b226305842c14fa98a4a3ea4898525b896219ac92cc4fd196d495e6909255895619cc33a86b10d66494c37a8582a4a705a40b3896f107e48ba690c2f31a4201a2928cadb22d60fac54d86d78dae2252927c03f097e1272926c2a11fce078c7fb889ca2d70ef416c827303ee0a82860c2f70a2e45ac92590c10d621acc90281671f0e43ea860c8a10bb643028b5c3fb07f2481425886b122d619ca925c2fb241140561f29014a4930fec1fc9204a48f05a4450405ba46e016c4c2894d121e1a9c52b8a7b02e6166c54d88a0918719ec46191d494a71cec5298f94a48b0f3c32d5087a0b2421a921d20b00d148de1798ef1246d490613c8068a21b0244049841e9ae7302c1f58d731ff6464c886523f808e27d27fcc00f1ff143de91b908121ed48f65cb8732a4773adc708523981660c8a91bc391071e058491252358d0a486c13983c314ea3f9c435520d8b5a16ac52b878f116a1d9c4548b0311562c2c7d0920d00a2000c91880d51be93e8639c86a714ae1dfc53d87d505a63e82919c3d507ba0f8c4f789dd05ee420490d523191661d7c455886f03922b542e084bd20b948be45588b111522cf49108aa916061c74631867d245148b627d85c0922b176c48a522b812a02442e052298b5616b452b903914f5489e10686a7204548961398068a44722ac59e9038a4432cf4803521f806200bc30a521d8d0a486c13983c314ea3f9c433521b92021eea90cc6a707ca1ce290bc4ab09ad40861689020992b344c37f41ad8c62110464a81aca42b0a3c1005015a0724052906c5ad1dbd4756229867b0bcd44e61ea8d9723860bc41e08f3f16ba05a40b088e9173624042c3828f22714656270854b085a11ea72ec6a51cb9380607a812e8fa31f4460b4d7381ca3fea66eccdd03fa24042e74cdd85361a2c2e98b970956398230cccf913dd0f3e30c920f0d2a0f3c66e85d30c0607f44808e610b9e12ac5cb4cdd8c32483c34a85d30c0633743968a8705362402084c109006934e62e586109493145c5244ced830e160a60dc47519da35ca552d0fb20b2306a30cd20d241e174c3418aa50c32180c0fe8e610966423c44f8d2f8a4a1bea30cca4513fa1a0c2e9920f13ae0b841d386031486275c31881e30c312a9634185d3241a483c552860303fa39842598d391a5e228269cd20f154a1a0c2e9860303fa483473084ab00d2482c25986550c623804178919523aa174c341870107ba34e435186710f6e446c69951d593da27dc42c89ef13e214940af80e108ea485406051958a3a34ca700ce61096647547009217232a34bc42f5217a10a340c435520b8a2e482a700ce011a062292905c0ed2415475642c8d2f8a4a340a552d20d0d06483c8ea8a4113a627e417083a70ba60f7469787e3154a2b4a697c7fb119e0dcc39c826b1a5d475690686550c62475290ac0f518dd484e1d382e106e5484602389f699df083467741c3838629f2907c5f70359483634183cea3db47b452150fba0b2302a828c40107fa0ffc00783d507fe10046b580bf20a23fe487d8f0e879f03cc1e785d30c06483487c8cdd8ba619543698cdca1f343e43964fe785f63f9a906cb9b03fa2402905d0590a89129e291857d0af605842538068a41305a454d8f870722160c82c8193231b131c2cd43cf81e619548c685d323f6356c859920b0ba647ec6ad90b302ce48241ea83fb079d4826301846791b6119c0ff518d8ba6356c8fd865501e6) (q (ReplayFast.packedGroup 6 0x48f45bb43f18a26281c50a845107e21bb467943f18b5a16ac228851d246a27dc485894913021bfc4548b0311561fe45858ff71c221ce489c83f113a207a47544e119292260439b8c0d05460abc0f1851d19e614cc37880c306f60dcc0a68399060a2d342c189d1017e12cc03f82f50645144e28e85c50dfe22c4554921f115621bc57988a9160620a42a48be1092a144c3b4c57b09561a1491e86ff17c217143b488b11552487c455886f10521fe438d873709ca1a9c2d68e1108a23fdc6098f4f05121de43ae8a570f2622340944e118afa05344f780711391125637f8be10b8a1da44588aa9243e22ac4378af311522c0c414858d16021254289c7390c22408c0d582b109c248cc2288ff71e9e33cc0e99008892b1bfc459875f0e6e139435385ad2456240413c85c50dfe22c4554921f115621bc579882911521c6c2b887790eba295c3c9888d025227bc453809f1c22272417087870a26111423785e7092a13e43404e11920209e42c588b50ece22a4581822d172e07dc17a831d06ba3e84918899a8253171437f88b11552487c455886f15e622cc3af8829161611447fb8c1319e614cc34085071daa014427c8ad503d2127409480d497c317143b488b11552487c45587f911521a144b689ff13da16ac2d68be10af612ac91e89c705c21e1c6c9873707de18443ae88232329364e2be8cb7829a01c25f0c9ed11522c0c4808be1239a1ce25f0c2790b5a16ac4b685c511622aa490f88ab10de2bcc454871b0d4e1d7452b8823111a2f844e382e10f0e465476a8b8503a60fdc2f584c10d012f86353873704f225b411682ff24191da6342825b24360f0c16c8273249a3f9c453454d812a023c4ba847509350c0e3188be0838b07a41564165860614ba02dc16514820f3c51a8a3b0b8a491402d8517038a15343b4905921f60fac2bd84ab00d2057c450476993f2274c1e78a351476171450486311a02230430f8c4711761fdc46087e30b5a16ac13c82e1147626144a6890f1c221da46c98efa8ed30b841d383ed0ed235b490986a702ee01dc18687d31dfd15364e98a410c62421c34482d901e6430412d888913ce0e6414d82df23da3d6489187e30fde1e2c2a6830917ea288c0618205034646da0e2c05b0a2e0f3c0e2905907d615ec8bf84ab248507160b2924500b63c0c4fc8a41079e28d451d85c5141226144a6890f0c6209e434482d903ee03cc8e085ab0b5a435402289a520fe2304462861f0ebe311c70881c523ae170435184f5196d38463b98e110efe1a9c8ae507fa00e3adc2d685ab130a2534487893f0ee6233c3bf8c890d4e408c102821704be0d444f34f039966421a02dc16514820f3c51a8a3b0b8a28243188a1708a2016c78189d320fe0edc33e918aa0ff243c4a6898513f20b842e2907f1182187c3f5878b188e2b2c283850503d21d5c3bb80d31a5941fe4fc83a70e413c0e0b2805b13f2285c520924514120f3c51a8a3b130a2534487822d0c6215c417f8cdf88a21714461821d0cfa3c0c49f88c11176187c3f58c890fee337a781c4510b8a233c466861f0fd632243fc8cdf9596337c2954eeb8d461da266fcfa70a0a074c0ea90230e6e139483f81a51a4d016e0b28a17148228241e78a35147626144a6890f0c62016c4e98c4d88a217142d585ad11860874626867d1182187c3f590ec989b17141db83b90ee61dfc3538cdf10f623346264cdf88a221bc58590ec987714cc29580d31875016e0b28a17148228241e78a351476016c33c821c80b70bcc0b28a09079e28d450b8451148228ec2e286311186087433e805b119e233430f87eb167a2b2c299872103c64722659c68922d524fe2d585ad1d6e48ec3b991f50e7122261398fe71141016e12d91c10b5616b428e805b09560e16923858284ab19f41d4871e82cb0f3c31881650cf2095465a8a3684ab059448886890cf20f3c31882550a2e416487d857b03063a0c7fd42558dfe22ac4378b3d0e3a337a0b2c16504aa0f3c318893e82cb05940798255248a08b43188cb3070a28f45058a190b8a3fdc37f88ab10de337c1448eeb05fe2222775ca19141628f42e28ff70dfe22ac4378cdf051222c455487f908a227ec4c48951122615c42d585ad19e6349e37885071f4e074c0ea90230e6e1a9c1bd83730ef205e47754cb38a2e416487d857b0956165c7fd43858c621bfc12a86311ca20e1212bc19122b6095c18f4c6583c632ca1d2c5db214d0e16479893112d248bc4fb416584aa0f3c318893f00c609e40798255248a18c40b28517070a28f450591050b8a169c2d585ad0dfe22ac45888a9116a1f844148aa91606299c3b38b0118ca2754451809f074a045c17c855f228e349a1d2c9fb05c226244a8891313d2460c52f832d1bde1a9c1d2860f14b6295c2228f0314f531960fb90d5134e228c17a80e5064645f44704b018bb612cc21f8c6514f10e1612a816504f249143188b010dfe22ac45888a9167a2aa458187210e3a19ec2d585ad070a2eec1d589d112c223ac49491e4870b23cc4e2893112d20e144fb4b018c6207dc37f88ab167a31cc654851700c603cc3188da70bb612cc21f8a7908d61a8c5808ede82cb018c12a8adb02ca441428e857d0af6419e541920282cb18c437f88ab167a2b6c1f5924505b2019c6d385250afa15ec0b284b120ce4962444c91312a2) (ReplayFast.packedGroup 6 0x95c31880f30cb61bfc12f88ed80c6482a12fc0f30a2e016c12f84ab0b0a15ea12fc069196635cc16c81f719661abc4548a6711562cf428b8f6d04be0e641488a7511da19cc73586f70af203940608ccf22b203d41ea8b4113d2313c4fd425f83ee46e415082710456097c19182f5155636fa12fc0eb01ca0114735825f06262ff27d4c00f1cd53dae4548a670665095e02d86af04ae1b6439e4aab896639aa48ac6d9165921ae291891484af095c02d86af10d62aac03183a51ed619c403182772366446c2be4fa1a0f628927b5c86b1556018c1d2825700b63db431886f50dfe22ac59e8e6b02be15f2555c86b04ae03cc02d8aab00d212ac90b86dd1ed52aae318805b1eda2aac37f88ab167a21ac12b8fa10dea176c32d8a6303ee3f4437f88ab167a39ac1ea913d001e45e41cc91429f431abc7b68fa0955721ac12b805b0c62196c37f88ab167a2aac8f080690dea12ac2bd4aab9eda1abc0fb8fa90ce219bc1488aaa9f530d742ed90db01ba39aa7d0c6710cde0a441478aab89662aac735cda711452aae2928e6b0af921ae12b805b1eda1abc31882f31f4201940b983bf02c248dc8178b8107aa100488a8a9b096212cc45188a710d600a4404883f10ce00d401c88a50dfe171463c88ab116222a400a916f167a2aa4533845308963e5456f877712b62aaa7d0c25700b63e84659865a9f4303cc35780690956485c88a86dd0e7d095e02d82571edb1d1c6c94f4f88023c1e008800f114d095e56d805b0d5e196c78383a51e9e3db4338819304ee020417a82569edb064c37b82569e9f2b6c357859b09563dd47e84f0785e63c1c0c982569e5b042c01a4f0795b61abc8f0859b0dea12ac3398fd11e0741a42c14ee1a3260e2c20341ed819607b275dc6f11d013aa62e28ac903da179a737c169010538462c5872c95f3171457c47fd8a3a1ff26d1c1611b4634826c9cf2d1b352f56800847714b60cc25d4c293210d2a2681390588ffb148c2928bd4831706240c5831e879f265c5a889a6814f029c06b43c58a0e0352181caa9187906b60948772826f04dc3a841299caa437c3a840b988d62e1202dc05b079e28e451f85c506061ff41e28a8913fa0e6452186310172275c17087011e9622ac061886f0fc206b48308ffb025102e63fe830300b60f3c51c8a3f0b8a0f1405c8a899486161c2c58901172e09e409443c58ffa0c0c02d83c507863ff44808d928ffb0c0c3fe8a890e621b643994a8980b60f3c51c8a3f0b8a290c2c3890104f22ea409447698ee629ec3bf8837038248b2094c63114361bfc458882911561f8458589fd12aa245c4c689d707360b845448923182e3a1c59181ed03d228343b4812918752ea63188a4314361bfc4548a6704f227f451c8a3f0b8a255448b82ff0cb6283411681f708a23fdc8dc8cf313d637fc7d381d31ba11ff6181805b0d0a2ea44c089008607016c18188c117c21ff26c9ca9b113d349e3908a4497c331cc52247fd8ffa016c5228303118246ea3fec3cf00b628e451f85c5060623043fe8ba995360fac44f47fd948a28e4521863116a21ff44fe430380b60c0c52147fd948a1ff433c891103221bfc4558d1115f2275c0f1901c8ffb096c3fe8be1113e12c488f8ba88ffb059c69390fb04e61ff2693c167148a1bfc4558d1113ae0bcc5af81b7113e14940608583032246325f0d0b3113e09d47f3498184e6096c3fecfe7113d153615b86e6892b0b041c843f18a022772182c86f0fc239bc41d412989f21db47d440b98d0a03cc91e8d9b0dba485a02dc12921fa0f3c0948a351476016c922851d060a0fac2be857b086a228405c855e860b28241f88a1708a226144a6890f045a18c42b8890104f216ac2d6849513f215341ee85c50e72233c466861f0fd632243fc85eb0a6614ac81180a70de2141469381d300120c1406987af1d75153648083f1142e28242d685ab04f2162c2e28451130a2534487871b045a18c439b86a70ef21d7403b8a570f5e1e4c44687d30fba0b4c2a687fb0ffa187c3f5875f0bd6179c299852b0d02029c76a805115aa07a4444c1c901a9153624a89f904f228241f88a1708a2253448786310ae215344e982e107361da41b9880d04da000c1cd8071083a071c0aa476990de20ec77085ea8a9b12544fc851d0ae22e5c87581f72372422c4f3826b04e20b9c1bd8373029a0e7c5a6858302aa4814259809f00fd1256342825b07862222094c3cf00b60fc492286310252284c88186ff11561fe451984950a3a48744fa86850af612ac91e89cf2302364a24ac51d243a27d42a486ff116a1d9c4548b03092a460439c4495920209e42d685ab128a25f411687370d4e01dc3ee82d3092a273c289c39b08311256480858b14ce25144be8907172e07dc8dc89e305ce3fcc8318f6d1e0d04a609483f18d0a03cc28b8587181615ec39983eb1ff612ac2cb919307864472094c6310d0a03cc1f891010b8a18c437f88ab0d0a125409486f509fe1cb4399883b0da6347433884ab052248f403483c50b4e27c417089ca8563169c50041298dfe17144548b0311622aa441486850e3615ec3b48be109561ce430890230a9a480491e92330562272c7fb85f303e21e3c41e8128892b1a1407986311202125437a85751a3a47bc33a44958b4e12521f8c6850a3a0fc42c38c0b0af614fc7fd84ab0ac6))) (q (q (ReplayFast.packedGroup 6 0x11c766870fa16a1c3c4bf4af783aa2ef457b90df0a2e19643298fb512ae011c54f901b0b4e26d44ef899d1e5643ce5b491d2a03703ac1b085672035437e2b090b4994b329443d4c6588a2437a436c451171e0b743c3886d10822b2c632852e971f114418f831d0186078c5c74af7a1e62bdc7da8631056243b61d083dd0b4e23fc4ba893d035a283a57bc1d50ca62ef432c8631216a1c3c2b2897f008e23cc4b4893113da2714895899723a23d7c460497f8a3a2a7c4bf84350b0615ec0c38adb12220f441008af71cc142d628e90b50ab12a7e1aa90ec92ff14744bf855f226a21ac7cf857d235a12ac56d859b03262a7a879c1d50ca6196488189b913ea07548a588c1118e1fbc3b391d31e56278c6b489a0a1db0bc482386fb1e62176c8d650df807a0fb466c50c98736321a427c8510aa20814427834705ba20ea860d18513dd42d62ab84351f3d1d963b28c5a9c231a7c7084f9f8af63e7c2c150a787ae377a845c0d303d941fe17383a10e160f5c8644e899d12288a83dc7cf1dfd41a60fd9158a04f08547d35023810e44ba256c4030e8505ae0438013095a05ac2c1501d8536061403450099e1e305c7bc4af58832106c152819915e92b5e56b81549ffb48f4255866e9fe3273c2e289d085271bd4480857505253f461eb8d6a9edf07dc8dc4eb98cc2157a6d9c6c51b653ace2788ff09d170a3c53a4e6ba34a02026d1c4b105252a461738f6e90bf06c40db81488f7f1094308438589562a420eac05b03aa368c3df838510be1a0c735438583aa1efc02d8da316b2016c42f86d9070a39ae75c825b1f524812592cb2514751efe0ea805b1b461efc42fc6951d151efe0ea8da31cd6016c3df86550c621abc3418eb904b636ac7598fa92142003c05f8d6b0dfe20fc014889d10be20244538475041e22c44548c6f1552299c0d48e8f0c2e3e4e37785cd1f260ad427287829f5310047a8c07f1dc314949254eb38a3a2a847f54e8b8e8e43e2735c05b0ba61abc34186711c7b09cc8434dab8ba647ea6d1c05b1fa207549078bd300b5361e0c283d099db27bc5e18dd113b9326e78783a71ef12f4e35786830d392d066058ffb036a447234ec5d31a7e19c43db860284af240434e8dae83ab016c7e8825700b607541ff8401240a2d045ac4bb189622a0c6768a62975312c45d44b4180b6095c0ea83ff080248141c2c6d923f61bd4258825b070907560ea8cdb00b52a0e48891fa83ab095c51d8a3500b62a0c7e886311482285c4fc83a1130a253448783d5141206b62e287211182187c8ea88bb0fee1fac2288acb043a14ac299867d0de214141ba837302ee07540d64b25a3a6279a541c05b15062cb2580c3a1167a1fe438583730cf23aca541c05b199e095c52086d9146a2c04592887b01e628ec541865b1b9a41644508a2301e6145c2e28631141211d49008b8505662d040fb82f501ca326c2b6854295070fac5414b4193f2274c17083d5129a243c82c8dcd1a023d1c13c88a11182076404f878b04da142c5e94b25901a03cc02d86af0a2e095c4fc874307aa2c944e990d51e3e2692592c80d0fda3a7c17089a50ac6389c2ac8e3d13cd2c064fc8e1f14812a0e1d18c0a922b004443347bf87fa3f42194c61506521e1a3bec215065911a649189b288773fac0db81b52406160a1e6c1c9004d095e12b891500b5097e4558b3d0e1622ac59e8a5d1389096689d85170afa44742a2425780b62cb412f82590a2e03cc12b83eb074615f212bc63104be095c02d86ff11622aa445587e1167a196c1168747079a1b7412c851701e615c42c4905904f211a421d877d147a28dc4fd89d50b8a0e6c1708c171602078c735908b013e09ac7e88197116a1d9c4548a6711561fe41ea84050832106c1b889e91b16071c745477d8c62095c12f87758dfe123636f88aa88771bfc45a876711622aa44558b3d1152145c29386af0e6a15c455584d91b5612c48fd846b087600e433985830b86123404f911d1ffe15240d183d51dc2442c19386110c2a0acc355889911261efc10c800703b61df43c3446984b24164318825f04ae016c37f88ab0fc21d1c1e6846903c61b7c4fd8c1713a91b7e59e91d088d309c484543a3a32644747fd425f80b6096412b863104be08b43a385170d5e421c75c825b04f209cc3388673199e170c25883d507fa10044b786ff1ad63c3c05f8feb2142003c1d188ab116222a445a8b250762227441f886710de2aa453387671762311c5fa841905661dd212fc2590a2e095c12f90590f75096602d8b2d00b63f4402d863104ae196c5a087470dbe3d441f586dd01e6485c1ea86ff11562cf44548a67079a44f42348e6b0112446c1608403091615f460e8d8702be2a0c03481cd18f20a847d0856904b2050c6d14f6995a629c26d1c3cf152e368a7a8c3d50dfe22a453388ab167a1abc56d8dcd1cd63dd47a88525095615e433880690dee064406080f5036e45d42018c1d065e368e4f48d7396a227625a0c05b19b6095c31886ff1156096c6b98a9b168135ce6db8b410a4a0bec64ecc4f0df52d065a088a2989f1bd40b48c9d1fcd2d066888894955700447d4446987d63f44735913d227d097e02d86af04e629d433984b11fa20f541ff83fd0802003c234425780b61abc12b851704be1b6448886890d0e16244768da3062e3a0c7b4867684bf) (ReplayFast.packedGroup 6 0x3b7c4e882e11e0a2cf44d18d690aca25ae76489e4927f2f144eb484f850206b4384884f13f62864522917d13aa377c5e089a6909f0a0428e81ad109e27f450d89d705c23c144d48d690aca27ac6ff855901ea3212427c2810a3a06b409a87090ec61c5c3ffd1d111821fac2b287891cd225ac4948961138a271c1ee8f368ec727bc47d89711272284c4e482e107ba15f40a68763174a1fe43ff867b0cfa2334463893e8503321c88281ad050227f451c8ebf13ae0b845dd85c51f4506b609a81ad147e169c4278a20835b04d442781ac930f03c418f8321223240724bfc29b00d1213e38487170aca14744279122835b06b4882484f85e215f437d80f121b60c7c82381f71b0d06b68af8281122e25544c689fd1472289c75f8a0d22860e842e2863508ea06b41ea884e850343b47da40f18166060c0784135826a1c2451e8edf11821fac6438a15050248444c382858aca2b92140c2810e2e0d8461642818aca30b209ac135216a04d456d8af320661c342b2828113de27ec4fa89ed043a19e4142896b13890a161d2851d10b20bd418f86fb235a480c7cf4281826a15942b882811cd225ac6768047138e275c4ea88eb12522584116863519bd0a0609a856515e61c3456d903305020a144bf8a45122e25544c68a391bfe283479bc3a11e6925fe09a856507ba25fc51b914b1e6e26824bfcaf315b640cc09a870d0aca0a1414082ff0b8a3da448989511312282c4d389e908a218d41738f4512fe08b4857861f0fde179c5658ff30512409a857c1c907ba203c43188cf18aa107c2d585c10b5a33e41ce839f055613e453e4f6995e62b6c81981350e1a0f74140851d07422d4446088bb0fd61fdc5648375029a160c21a84b30abe46b401a82f506713cd631a81ac95930b743788aa7063d25fe386897e850b0bc418f819101e2004c8578117128e122c56c82c5010e1032140c1350aca2bcc3868a1912e224e45098a1b133627fc1d08b5107ba47644bf81c90c6a230446384e50b5a1a9c116861f0ece1dfc20e87d505a60a141408ac8826b2bcc09a87091ed23cd489c87169e6b451c79a91429ed32bcc09a91471ed20d841b180469ed31c2438b4ecd8f6e19d209ac70d0ad6451c7668f6905ba0b8409a913f9396123e2d389d6826b2b6c819831f026a064406e8ad90b36134401b8523091d43b615891030c6a43b25e2cf0513512b5e2b8913f15ae27ec8e883b111821fac3f18fb3132e35a41b18c1d178a0c1a56bd13f008e0d8c1ac8e690b8a2b5c52289eb1bfe321289fc9ef22c20d8c676496b92d627bc4fd89971f6f4744626cb891f6525ae6768c4d148a45f44b54c4d85c2474446087eb0f123c14490899912b218d462689a89ed3457c8ba915f220a0f748b54af38e121c4c8bc87110aca2bcc616c9f7147a28fc8e189a31e6e3b7a579c71322f21c442b2913f15b615c457989ef13fa27ec4fa89ed132e087433c83a5185a0d7c60e8f05138930b64ec89f515b626bc1b28c070d46080442c86e105ea13348ab4af3a27e2bcc1af8e690b8a33b456b8dff1352377c4eb4ad787ba30b41ee8c1d23a20e8446088bb118e1f8c3c58b030fee1d9c28385ad0e720dcc1ba8a711ed21a9c77f8e8715ad33b650c8a1b133627248e88fb71d412bce6768af3148a245c4aa898d147237fc50683a117d606b2579caf3146e27a44df8a0b134e2fac6324af395e626e48a5915913c52bce1ee85c517d60e845a888c1118e187c3f78c890ece2bcc8f9921f221a06b2676ca19143646c44cd8ced16d23caa89fc35506b248fc89f9210a2f344e47669146a2b3077c8e9513986aa0d6489c5143948a28e44f58ebf22b13cd688283dd16a2169c4638f3513393b368af8c8722860b9c766917594723afc506916f8b8a11447a24ecd990e457c8a182e707ba3b348b5c2b12206171422886351e8a0e8428088ff12ea24f40d6515f91ea286a8aec5a713f945665a885c505ce3e8a8a3cfb513f9450e4f585a713bd44fe5f5913e8e1f18f44dc470983aa1c3c89785171cbe161c3848541181614fc0c188e901e544be3878cdb03aa194c897513d822e3cc2897c1d50cb2075489e912f0c6242d42b29143242144f60ea8659227939a64fa89cf1472284c73489a0a28744fc91f4f459e8a14aa89fc5c5008e33144f789af13da44ac4cb84511da61bc45894ded8b8a37b289ed12f227144ee2288b12a273459c0238fb4a25f07543878d938e96364a891c51d0afa15ec21a9134a22b0fac28e857b086a43f62af90af006943e6162822aa1bf27ec50c8a45134e27547f7d17d1bbd3e7e28e8f9f0abe198427891a89cff4164435c1fd1cfd123e435816b091d3c662288a0c95ef1014163898b15b1213e5a980f5109d245600789148e1f07545de8af7147e1c3c86f91008e1f2bdc51e870f03aa194c32c89d113ee3c648cc470f95ee075432c86530e1e07545de8c87a20228fa57bc1d5177a19644ab86530c622bdc50689fd190e145c86f8a2708ea459c51389c1153e27ac80d8c3d05ce083c4d4888301fe3fba643c1d50ca62ef457b8a39141a286c2e28a4513fa19644e090f913ae0b841d38c86a1f307545de8af7148a194c4fe8a0d0cb243e44608b50a1f3286c51c845113821fac3f7853323a6030c82389ea95ef075457b90f921be3b3287ccaf703aa194c4fd8bbd0cb2)) (q (ReplayFast.packedGroup 6 0x1d2439f4af392be00444c58d6b1d8e2fa2574ced70d5504e64c18139108b1a8c329868d232e1a0c574413f8cee447c78141398dfa04a457991950dfa04a44c18af3150e2c3c8cc88c1108a34e462181390c6233b209cc2df177611d45438501137e105410789a70c2e220c3298a811a9e1d243fa8b590e260cb44b78139027e0f546bc4c43977627a43298c4295e7123c4c1919911822bcc2d3918b97762912766caf313052c3e37e8129161e46542474b0f9306466446088450dfa04a45878657231615ac5404b0f8cae2bcc5878ecd06b2169c4f54b0fa20a0ec452e86790ba6465c2ff844103c6319c5878caa9d9b169c76689ea9ed33da46d44d398dfa04a44c19199118234e42d38a0c9a732a1c5058a5d0cf2174c8178db31f52227223bc4771a713b3617b8ecd16f946961ef8478a333260c42287eb18ce11048cbc65322d546566a7874916b23c3c8c6c4010e81462e3a49138a30b319c220916a908b1bf442281289c2327745e18a72950f1d145438e1120e92116422874922f32d647a78740a2eb1fac3d087e3008544c67d48915205f44c417d8169205d3ea60428fa9046312cc11851318d8e09d404085db211712cc33b4f4f87fe3d3a4c1c6fd0252260c12bc74b04ae36a2744d03b0105260e5de913f177a44148458e8911fe25d449e8a21143e2eec2e288c10c3e1fac50084510c6a087462385eb0cfa260a897c2df07c60a042d6832f0e722d8c0558dee9d132ef42d38e8885030b7c140508b977a457a81dc5db20753a267448a389edb422c1834e8994362eec46087eb1e3243fa66ec4b122622a0a523c4b300fd21162d38a1a825304d409491c084cb07ec1324129826a21144e98a3b144604a42e185c5146a33745238e3b1a66148c4504cdd8d1633747cf920f0c05291e51d85c5146a170c4fc8a1714822d44460912f0fd61fbc6338b250882291c4de402783921ffc6188026825304d442289d302523db45204129908a04d450b89f9144614044a6890f16a21694460912f0fd63a246338c5b05de0bb42208129146a45ae2e98e9282532d44462875f11821fac45d8de908a2112c094878d106a13ec2e081c9038e03528b0cae5153d2b265858b3d159220ea8acc98f1339455e3458bcf22871edc338513d9eae011a44ec00f0022227289cc3631aed3836655830903d238327ecc5d30d0634fa6a5c2970dcd2bce3298d4a8dd31d2c32c8af2899f1b8c26786e8908b04d451d8fd90b8a27e489782ff22721c6c422513581a614b27ecc1351446285c28089f91fb204d489a8a40a27329045e28a34a26b04d466d91c09cbb18dc72e4c1b8c72306a00cc091003142663229098a1eb18d490050f38d0a314285ac35d216943b6281857282270be4089502780ae409a72dc2f91cb5018631b80608f0313943c04cd98c6a336236ac1690da9358e0498d629e8f0b847a34fa785f244f23b7c01d1f4d006600c876e8c37262c30d504d841e413286cc63318c522e631e88b895ef0b2457b50d78c6e489a1bcc06706f142d628a90d6971b0b845c64c4185be31026c1c6f51b0542261709196a08f37341f55027853e422280ec54921b134562b18d14950b08945424fdb86de476a78dc53d1e3521c62e888709c9b0bcc72648d98866236202bc29f00ad3f66170828089470244049842083db10bc2d284a2826f032c2808de920c207a40f680550ee620cc09b4fa38b8a3f64625441d85a61072422c135108a3e8a6d5c6831b55211642289d316b712344ea48458e120b841cd88450e063c044558a3d122625444c48a2510de2c2c3f08501182e0c2474081e301963f6c5ad8a369fb718cc6f490611cb23aa2422c2e10e1228ec5118a410a022eec42288c108823a242e185c51d2628d27d1ca1714323c044e4448d891a1c0a5e2c5d30d1617f45e285fe9f3f174c3458cdd0bfd2c461ee8cf9162201c2766c6f90a4a148c5d9c037006a0d2a09ac1350e121d2c7b48bb29a971d2c54386951d9a1cb42ea890105360a5c6a590f50dd53da62c5858d120223a43978f37852e3b4637584eb09f93b36708869515d5337e3d48154990f26a46ff89eb138243cc78f41ad8e7a1d045ac86bd035902ee28e85590ba61bec05d91f8826b337c09a8709190d39a62458c78959331cc5644d8789a217f2643cc8719d933ae1078ceb191d35a60fd835f04cb09a413282d7045533b62e986830bfa17fc89988e68e330d8c38c4ad795ae319a66fc1350e12174c34185fd0bfe44cc0fe8e60990f174c34185fd0bfe44cc0fc8e6098872a043a48df10ad530b62fe8bc5a2662e961618ecc95e70d8c3894ae58ba634ca56bc1e31da1211642291d092d706540d881ce92672da43ff484f86aa1c4a3ffc2e718851d8e6448f5f170a078c7ed443b85ce3c7c4ca41ad8a3a10ea09acbbd035a213c09a851d147a28fc8e18edf185a2cf46b4856506c230744b54135909e06b409a876313f6286451b8a4522fa1ffc4ea910f1bbe0d8c4d347ff8b8a27ec28e835506be27a44df863723a6083c3f88aa90afa185423591348ec7213c28e81ad026a2b943b191d111821fac3ff89d722ce3ecc1b189a88fff4744463876711821fbc28e87ff0ab203d456b89c51e56385c49947638ec6286a572c3552245213e8bc81ac85031e2c7ac41ad835a0a0428e884f13ee28f450a8a3f2386) (ReplayFast.packedGroup 6 0xb042598489067a01f415f8b470db219c2160c5d71ed234741608b46a3ef176403f45f78bee03ca710c4f91c4147d659e87f914ba01c44fd51f38ba2117437d82fb006d47be27e86e4926f18fc32089b08463145c54786bf0bae40bc17d8fd1046224da8f2c1c70835476e1799141077a0a3c1ca51cd839226828e5c43915f9382e3a48e0aa3931ad455d4aa58a2e2a925bcc3b116f13f4628b86c509622ea4737c5830bb639ba0c6c1cd031206342a04ca58b8a0b7c74781ef19493de67e88f78a373408c7ff4a8981be150a524c5670a2e3dfc07583611512159c1b08a4901e61c5a499c933131d46262b38364a2eb3a0c3398e83062e19da897c5671f5942f61978b69217944962f186f10829448e54b8b691e3d446e18b80f2a22b0ec41834ef58022003c77a50f78bc611d43768c248bc711d410780ff0bc63a3a783c64d1e0d439e24482c6a1772b0471981ff00ce11826b7c22306b2259c6b74e89822e3a24079490d921a249a7b4c6c30ced05ae2c1857b030e05aa7a8c4011b013c1e35a905e9deb257c01c833c8317062c0e64e0987fe3822770d21507293b7e1f189e89d13134c8fb42b9857a0ae43134ab584e61a243384257822e175c55a8257022e1934744911f19b93a2608b8e891d353b4e2918525006d3a260b381ad00fe14947444e9b858e01f455e86269d13045c683857d0b0636dc26384b30b3600dc0c882fb092a1b5255ac2571dc2045c32685d7156a1adc312848301052ad612b81170c9a2ad201bc037007218aa55acee1158a2ad43568911013a24dc0b0911b165533b60088034993b176401a4c87939e0b7c4f14be9943628344eb89c11352008451c4ab59dc22b1423f8011007242ec49b46918d22162c83a89010b1a23a41398be88d232ad437c90f70d2212ac8928732956b1bec90d8ab50d261cca163c62b058e18925f6c4ef09da1892278c62709e218aa5ccc2fb17311c3e5f6870f14090b2e13582ca8e1f1c3c5194c698d06174c6ad43f187e2277a627c067099223e2608c2df18212fae300829d0bf92de616f8c7e958b3d440d6c085010e08c209cc363184d045e09c81170e9206b2186c0d10619258e44e8f071ff230247878ed31229099e483894512fa29f201ac039006a157a10fc40d239504d616b821f04cd045e08b8134920b3b7c51e48f7990e27f246ec9fb137e474c4f448878cb20a123d2c51d05e61bec6768038892b12541ca441d947a27544df88dd13d1077e37586e1057a0b6a08bc13911ee045c09c87a504ae2b145bc8beb02721e9412b888716f214748918db703bd096e16f8ed283bf3a6c0ef890513a2271c20e821d0cf2096a482c2df189a0ec44b189a3120a2662443cb79110e2fae50a88fb12e224e4509899b13fe27248f88beb100d221e09c82f7207631a428e91151b6e313c20e8c4d110d2de650c89a72312275451b89bf14161bc40104ac584ae04e408b8ef50272159428e91230aae156456d84350216043c87380350b06176c0b090f083bf270c6268994822f04e447b86591ed2077c5228a1b02720a1408b893f13d5077e09c81df11ef0bcc81d851d0df633b4744808100fe3faa0efd1752392077a44ac2df07620f8c59d8ec883bf19647b48139050a473432c8f6902720a140ef88fb12e224e4509899b13ba27fc50c89c90b8a0f8c31a8ac51eb22d8c39c8f5f0c3e1a9c0f88c471d99077e09c8659050a3da411681390a3a15248918db716f2077c4668b3d0e3a19e412d8bbb083b393464e889483bf3a6c2e281df11ee18d410e88c30cfa31344b0892911d610744e14c4d989a2eea0efc99312b224844ca8bbb03be44ba74dc9e3134246e44e74b799226269c4ea8a3713d2282c4c480d105be171422881c907c618d46968b791d36211c27c83ad075e2a6472c85e69ed31d2c7b45175822e04e247bc93511ee271c50291751eb1475e3a58f56927f24fc4eb4ac59336286456289c8a39b28544f289a313a246e451e51c98f4a04e2781c51d0aae156421a8f028f4b14742e991970d0644cc3d28582a3730b7c78251b38d3217f28d4cbbb138546661b08bc0a32b0f8c19751078cae35a26bbc3591aed24fe16f893e9c0338042af508581a2402a7f3c58d12022d246cf4f0383ca160a77ac2f702220d6c798411785ee0d6481d8bb3128e05a408b83fb169a01f41a54be997d245c2646cc8d0e712e3e2e28635171d3b5e0fd91069d9b0f8c2d68a57245229ec46381c7076a204a20ec3e30e722d8c2d686a72452295c03b88c714f61f743b381c7076a1072763c7491aa534be175875682732ef409c86fd02520bcc6978ec719db05a437a8c4f19da160a697c1390dfa04a41798d2f0dfa04a409c82f31d8f40ec744889f010201fc9034d79a42a080414d8fe69a730e140344ced89563bc2543c06303fa23f24c1c65706be3b8a422c2f31de23bd418f81fd01ce01a2347c60301e617fa09cc6fd0252260c09c8845150e174c8178ced080242846d984b10d8a1a3c09f4ceda05e3ffc621cfa92141211609c89cb13061bf40948a271d9a21145128a0f177623043f58fb3133a22ec581873907aa0f8c77089df05ee0d6c1a483371a62148c00a4be98af20e4a09cc9830dfa04a409c8be9150e174c8178c43080202fc3628da3096219dc8428f02988740bc7ff8fa9017d2fa62d38a3e961f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35541029078827f0b0401d813f0cd2044c36284b1223e44842c18adb02c205a40348385114119a63489205035a10043348aa0827f0b0401d8cdb152e04fc62186c50962447c890858315b605840b48069002a0e162ed8384952f0c9c1fe8fff158a2bca09fc13f0962447c7378bb0827f333c2008cdb058204fc6b5840112de00ec7a7870311562c2c633844107aa22d43b38f9b1152299c2808c83001e004441f8029101207546888a9722d644c2348c6c51e421cf2334c69100fe19a45cc4f218962447c890921b0e4e09cc339413f9b021afc2eb8401013a12c46d1813e9d0b03748344d2b89ea1b9259fcb3f189534567cd8a97967a2c2c2808de91f2a112c3ac87770f26256c1978a97020203525a0c2f1168131be11190d09683043468a4a91806200b480b893c8d9700c40168c6f1279008e2288022895b28242288a34858300ec16081170d962aea160c2c100762a4450b8a411d0a0ffc4fc83a105921cf41ea8985129a243c5a08fd9147628d479a8a0888ef28546258a1285831c0c4558b3d205e2a441608e011a562d444548a670d8e1d0c39e8b41208e0f54256808913d20b9c23b4d2b91562cf436387430e7a2d0438489fb1f320aec04491371e461b925a0c5d716821b6469f4bd58ba234aa23bc32f01ea39a2160c03b0a920b0423b902f025111de160803b152240bc384847721222ba638188ab161646121b8ce0506e111de160902f15220a8c39a857122861af4256823108ee0326064863303db3b9c4fa40c98dfe22ac59e914b0dfe22ac5858c670896114c2288c5b0a0222a44268f210b5216945aa88b30ebe299c4588aa9167a2d447ca896913b21da43ae8783019220cc4ad81ed17a911de4c4891312a227ec51b89e90b4a16a43198ae908ed467644b86aaa28740bc01d8a912123286477389eea0a323f40fc806885831524042808905822d027e8ca1913de277438182e71156175c58041ed8b521714280854f0202185452d844b03d92a4635e8ab088ef1c1c45888a91552299c23b8a9086e30e7420c827b06e13f1e1ce8a7a9e8f10e424442c78c9217441634e9b9e1e2c647fc4e6b92be0cf2449c757112538065908fa09a032d444f44c29955e281c5abc63f14650b2e16682ca826f04dc7a54465886e11925a0c085011236042eb8e9a9557419438042d785ae47aa456cc29132d1a3604384b116ad009e01389a485ab02d441042598c0618c40f18b1a81771764040403b8d5e02ec7e887090076174c3418dab1c6219c40b5c5ff0dca0adc3db403b977a00ec66d8a410d5e3f444fc80bb0e12145c51a816b010e1dd4456858920b216144e98d01122213f446086e50fc60b6449189bc82d72ef401d8cdb14821abc7e889f901761c2412c858920b2161448882d5096205ac33989d304d63ffc1ea8f4685ab0b5490242599fa20962089cfa9240900ee05d8bbd0d5e07547e8803b115a044c2e986831b5645ac543868d0bfe19c48fe90fb1cd61eda456c517010e1dd42c490590b0a244427e86e5051a0a5c14a8a75195201fa089c03b1fa21abc12c858920b22444089816b8a2e0224258816b010619cc6df80e50f6e4672089cfd1177a02ec0ea8aab20a2230448a88ad017d00ee7e880bb177a0754357811300761d0c8238e0109162d040db8c789c031abc28b8a630962162482c8fc7122213a47004b418d5e1d0c05d851716823faa3bac3eb232615f201dc6af01762ef40ea8fd10076044e2e986831b5638c42ff86710dca1edc16b88da807700ec7e88113155e1dd2555cfd101762ef40ea8cdb1556414635787431683145c82382bb22fe2d042c48585122247ba089c03b0176281c4e88a330c7e325201dcbbd19b63f4405d81d50d5e28f45058a250c7211d437f88b1155200ec04281130ba6311634191430bfd044e66d80bb147a282c31c8bbd03aa28dc5c29051040a021c66d80bb147a1abc28b8583188a12cc4df807f041e044c4f450518d5e06d43a14c458a2e160c87d8f230d1208f616c86e480772ef466d80bb147a282c31c86ff1152299c4588aa9105222ac3f08fd113f60754357803b146e174c3418dab1c6217fc338896f2122236a01dccdb141611d431c895113121cd487a8b85040a0acc01d896f09b21aac44b85a900ed00ee505863912a2262448989d5182e078c8bd82d704c6098401d804506ae311411e8a9113d13f4605d8bbd03aa1abc8438fd12126019c3448ab509fa1b9437b8297052a0b643a18ca720a12fae2e98beaa3f72abc31c863b0ba61a0c7c289b09fcb28f412fc25f0e053806339828d0dc908c611889f69a2b0d4c1a44ba988d6124c7004b4785b207dc1344aaf8c6618e4502492f969201a4399829b0bfd0b5616a91ee8c37312c557905c86cf0b64134829d0dc908c67738a3c817708c46c08b47208e0d9c5d48bd30a6e02ea1b3c2310bae145c5d88cdb1b022d1c82383d50d7e2ef48bf8fe50b1241642c2891109fa19c469f828d006a186c372894b080a06c4318864f06ce34548fd8a35148226f44fc892f13a547ee37f91f9915622d459e8767079e47444fd8e9f13a93f965a08d80975336042eb851714c615f45a081b50bee3a6a5a3c6bf0bae38245d48aa10c350b1651b89d51fca26fa118c6bf0bae08c428b8d81208e2ec4244833d0c4a01f4162864f080a089a160c6bf0bae) (q (ReplayFast.packedGroup 6 0xbd437d8525039635f63a48dda9a07022416d42c785261adc16341cb8c9a174401b85d10a42340a03dc07b0261043608681cb01ce05026b9cd530d9e3e12584c65916112e9e5638ba7010e3e0a680c2df1a0125de7c389770721311656380f5188a474269ac5a113c131164608c45118d03be52289a713d227544fd8d151d4102c62b08515016215042a184d123fd02c62b0851521062b1c05890c701de10c403284629a2b203c3f78e47232931163f7876718892fc65f88f829a030e6c74c8c18988b30746224ced892a103a622d1951386265475089d8823715845d8811b158d30c68d080688237158428a811b17e3021c5d3908282373e0c08d85410026163c2314bdb8cb21d2c7274bb18a2a150c86380b1158d2a262b3851b15112eae3498a64971b28e45c68db114852e362a88a1b14721fac5c681ef138219642958a1b1d7e140c51889430aca3a9c4d44b8d8fd628e450d8551171a1f8c30f8acb0c622fdc4e0852b0de23afc2818a311286159464989a8971b1bb42954b3f83fa01a2589c2fb104111ce5f882d1019a29ea237c46f08e62962580cfc90cfd1f2e1d88c7e879b1f2c61883cc95d319446b741c38832106c16781c2887f1bdc37c843e94df13542ca489f8a06140450e479d859e0f6411c45f9814a05fc537411581da018c5068ae913522c045898b3f13d62eac1918ed7138200f45c69059030e07245cc894f08ba17d42fc85fb113e030407a812f0f3a1e8443185c11bb613d42ab811508d6413451f90ab21460ae43724b8d8a8e150422e8b8c97572c4c076806315862e6628c8b8d8a36227a59fc0ed06aa2e84896831f0bf2064c2a34b1396262c045d54b138ac2376a580c5270df2423c22e88ed129e23445f74ae999a2255c0a5c0ed06c2159c82b814a8dd71bb489242bd89d6022415e8e310dc113ae2758e310dd52a5e2818a308033211c585882910c2127400c85c0950707bc589880b0196034c69a410b8216426a531c3632031250e4a19019022d250e1af835913d60d8c38889d705be26a450d8f050e962912468c5491bb5228651882570a2e039468385d9113d1ece37c8eee8eeb0ec41f18bbb1eb2231c3f187ef0ece0c1c8158ff28d230bfc8e8468d804e27ca334d0352025166e4fc8b8d13a50e962e986990c0607f473084c700d1067674583a480b7009c02d85f71c1e045a0cdc19d03360cba2a8ca1b1e3228e21c2c4ad142d0b0634489430dc508c60fe85fe827f262c4af8e9a826f192c7c2407583f223f201dc501189622ac4378b0b0fc2418403a8de90b4a16a453e4027804e00ec8e481168253004487341138ca2317a04ec7b30aa1009e0138cdb058204a40898137240a027463c81b7199d04de28e8384813b0b040949205013a044c013851d0eea333c6e6848a813b04a401d8a1719b6290408989f9004e147416085711b021afc2eb8ce5090e0f5404e8b99032e06dc4f38b5107421dd42ac82e7118222ec56d856f0fd61fbc3fb91e102460dd41b9817304d619c434186d9095a189c299820501462fd40aa8e1901a9044e09b8129004e0b040898b4d1ffe05840b4838b027e228209bc129058219a2094c0270a3a04a409b8231070b3acc3468742852717443238624846304a40138b4d1ffe05840b4838b010604fe4888a74826f2acc094ccdb004e147416080c9199e3ea482381290582009c28e80c919b63ea401d8d810bae2e641ea9047036e06c40da85590b0615f42b784ab0b3606448b68d73236a08143644129836e39a2064c00f19d9009e01d813f019204a435f873d15d204fc01d80c90252360482383d50d7e175c4fc82c11732279c173802714822c0473787ed17b5009e2eb8b9913ce360490281b50362411c35f89f9144600ec50b8a9709560e14013813713a5009e8b68b9705263ff447481950186039c013413793ce0b9c2eb8a230a0204dc11843858d2228d209bc39b0fc20c244c2894d026d08c617387ed070904de58587e11eda14aa064c13f00760b042b88cdb01921b147ff873d208e08c48a28dab15d21a3437a8db311a219e47f2870311562cf47d081370e1635f44fa4137943226244898951147a27ec51b813713a91a3625886c500761a34531858315b6057c4888f7491a312c436280870cee2ec454187b70a4a456c4684137989622c455488ab0fc22c2c43788b30b8a18cc28082e10736305c89a813695d312c42eb8abf1b4634742bb86268463032409f91b88193032401d8cdb027e380484882310e122ba2118c13f0192174c16086bf0c8e3112064c2c101922e6466d813f199e411c202896f001e02fc48a8b3f1b4d032601d8cdb027e15c47908e01019208c21b8c2e71f45032684880c90e0622ac45488b516162cf43fc8a67109a1d9c5aa8d01152216942d482e707ae35548868f9b065e085c10a8a5702021eac1b88ece819327ec4ec87031156344468a83df01913c8601d8cdb027e0b046c086bf0bae0f548238fd11c0239bc31382051ae60bfc68a8703115622a459e8a671ba2340268ac50111e624c44b489fb13b227d438188ab115222d46418b0b14ce1d9c68a8c669ae7307438188ab11522cf45338d61065a35ca737c64f0912089c19e48d191a215fa621c9c91d3e266a3e8c7d10e052e666c086bf0bae101404e4a97a2220a4c2c146918d161a742fb9156870b) (ReplayFast.packedGroup 6 0x22dc2a1810d229d03be326835f079a14542b080b51502150c07791f301610f365129105004e167451740b58c9a0c4c1af83cd0ac22a0407785610a2a1bec88980b5218e117405840ef93d2275416f80ee879b0c4c1af89d50186174405883cd150244121e6ca25134e27a438691051f720f32189c31301ca0d92189cbaf0626009c540856107e12ebe2ec88a286270d94189809922092ea61788ee28aa735844fd82e713d10a66267855305312d4e31286f521a6327258bc0cf0a592c0600a835504152ab62b08361029603ac7e6418b86c20bc46568e2f0362062a4c3c65105e22dfc85b8d6e925717447e08e14806f292c24282230c96174472d80368b2b1344191915b0a7a1652446ccd50dfd206e1ac8c2688af146422e854500ae180a180c979004e2632002cb3d1616140c390871d0a560a2c0bf84c10ee61d6402a879310362234495800501aa0c04580883a800b0014052845692572c2c281852b0982114433f48f589be1282450c5a70b3a27ac01389e090a7145469d854308be16623d9c51512961bec6838a6d08ba0e943d944a78a2a159c0a58a4921aa3dfc268859885633dec429411d85621c6c00a836106be0d548e48869094e3ce42a48bdd13d627f4173811c8aa713f403382da894f129c158871b002a0d7c1aa810d0c9a21a44e08a270a2a072445b856119f62b1c5068bf708d603d401e812f0f4620a424c84410bae2ab42a144a7802a0d841588bbd135108e617980e50a3608e42a185410672134421dc0630b310ac600a835506be1c6c39a886901760ac428d8bdc8563193400a835506be1c6c39a88690bae00dc28c8bdd017508e66bc8ca8817700541af83550e361cd44348361044a02ec28b843b1176231446382b116061d7c3b3899713da25a449888f313b226bc0e48239204217042d58739055613e4766443b8c9a1c7433c8be70bae1ab47bb8db285631cd411288c7167a1d9c2d3843b0562267477c8ec913290ac639a82251e3d02ee00a836111410056086864d1c1630d400a80bb0562376c6ff91990aa6129c450c5a1133e3cbc4f944a7946227f42818ba916a10ac625382b08ffb0e7c7e344a78a3a1934253455391ea2862158ce0b002a457c70580bb186a4414086801505fe154c0918da3220616b42d585a7056225d449e8fa113e235cc22888c111760f741d086f10a0e1fac58187f719f20dd41b9853302ee0abc6ee4553986a382c88280bb0ffa169c4fe8b51167a23043f687eb0aa51ff661a8e0b220a02ec6d845539c1630d400a80bb0b4e316c4d489fd01861ffc4f582f1225a1ff44c3831f053640cc2be40bb802a382c77982571bb619345f385d70aa6341a00ac92b186e011432680bb168e3bcc2b08c351c16376c882857120b222845138ef91e5e00544f848a18b4e27ac4d488a1162d24ae6c980bb9de6382c2b08ddb1de630dc326810d16a61ab405d411d844a27ac5228a271352448c4fe40bb9256047405d8036823b145c2ec8afd0c4e10c4476811d175e0bcc6a0411d92561584042822705e2047429c892696a704344958ef30ac2193435691cb01762fb47cb40bba3ee02ec041905e823b04748888b529b27193417885d71add129e5f384851b6500562538a9b002922865cc88a1146247a47fd4b17926627f21f8ca2f06571674512420b865621a408683f11b2619348cc820b162e26a2105c20b1b9b234c50d420b844a3734518894112062784514897913e626dc50182e7215e190c22887eb0fde209c2958dd11f3a400c73e8ed504163bf26e6c503044a168448b8955131a27044fe8bf7141a154401e852b108e212c5a788290f4e1d9c73e8ee50f3a42c40df8e2090d30cac0868dcd1bfe21a450d8a310a062ea45a889fd0bae42b46834ba9943623043f585510a5521a6326919910d22c5e2d0899e90d3043469a886911a71684508486987c6072446985a116c61ce44a08903145225e44db8b170b8221844348b3d0ece1c747ca841f0cf60aac7664b1792f2240c4a081c9140600f4321845109f22c5c46288111f2a48a458ec2cf083d2c5e58b8b6b105614ac24c84ff1751234e46788cd11a623543f58b3d0ebe1d9c3c490390e3a1704915841f097e2c9c2d085ab0b5a1dcc4a08b1d136d37fe7338a449b9b193419588b70a3a36ce3268be70bae437247ac99b14363cbc4f7432b8656095c6ed43f185e61d2c6d483c10e5e23a48ad81871dc10cae19582251aea227c8848d9322ca3cbc1f88d7511ea45948848d750de214042838975127a3e848ec88c10b5616b43f78dee865704341958361186a36cc6d18a449b67169c6b9ca1f141e28048658fa086570434326856b065635cc5128db1933a289c79789f09ae73f546b985a71b4715444fe90ff17122d426bacebf004e227a6b9ca0b134e26fc4f48a19144a28dc0e5803d184a190c765849897f73d6c4f44983872a0e3c0da9030913f35d444f8a0e844b37fc7ed919a8397282c2288a3682530f8c4f0410d8ba219340e58bfb13062e841aa82f11ade1ab470a8bd5090a10c424182250ad6255c2fe8129021a1a624c1c1cb1306174432682931ae636c26bac89f1ae92fee0e5845d232d260e218919685733f6c6e841cb8ba2193401b82f51306072c6d1884f1b62425c24482b9044e13c215cc2b917f536c62e88fc10525368e32685d1006e))) (q (ReplayFast.packedGroup 6 0x4064548a67041e22c4554863b0c261bbc198832d034e172c30b8e1d109a2d3c60d80ff020211e43a88f1d19dd0326008800f1042009c6fd859d02e900ce008800f0072257c0198915019206a4008800f027e229c850906b1fd506a601a90b3004e2b320bad06b16f9032632582c6806700cc4b78073240a1c0c4558b3d0e3a03240399205006625bc38180352166009c6fd9223001e004478088b50ece22a453388b1155222ac1168039107e2024014895f0cf63f743bb877314f61f5c19e8175017e17140d483a110b22bcc0dd82e90ef906ee2e2888f0f7207cc6e08afb10760bac3a884250c2a184410b84e50d5506a620c82d310ca0aac30940338022003c09f88a7006a42cc03992050bba03240138dfb0066257c3a3869b12123c3c1cc905500be06a4532858f052e098c381863122a222d47a587670186167462990a1034630220d4c03521e642ca09fc0352166009c6fd850300e64814064822d0022003c019898b035222945798859027e017c1cd8b2319061c0c60480c3116a0d5c3b381bb028106a6008800f006a42cc0138dfb0a0601cc90280c9107e20246418703115622a45858a670a56077442c8ff505ce37440d480a110763bd421580bf0b3e296a0eec073240a1c0c45a87671152299c45587e1006a42cc0138dfb0a06320c0618011001e0a2445180c906de077420d841902f6067c108827d19563c3c72683c10699084601a90b3004e37ec2818b0b0a56205c0648011001e20fc4048029088e08443b987770f521dfc67f8d8b084e256a223c0352166009c2cf8dfa83bb0dbc03992050e0622d43b380352166009c6fd85031906030c22380352166009c6fd850300e64814641817f0e0622ac4548a6705120324008800f107e202401481dd0b3e0842223c399019200441d682831e1e393420f834da24e072460442118a062c2c2958817088e12e42b98cff014606943d687ab0eae295c4ad821106590776641817f0e0622ac585852b1152299c41f88090052200c3b9805f17ea351441d81dd08561d42144c0352166009c6fd850300e64814008800f107e202438188ab16162cf440b80af0a5640e45a8871d0e420a2c26087730f5220bc13fccff084e23d2064c0352166009c6fd8073240a0044007883f101200a41ea828912de1c0c4558b0b167a205c06488a70a061c8481c8f011b4e1c74295839907663c3c57984c116be1dcc1ef83e1029a1dfc26f90ec819309fc850906b01910a2601a9037216509fe01a90b30022003c13f9037114509fe01a90b3004e37ec28483d5045a01cc9028011001e00a44c5895f0e0622ac59e87e104fe21647bc83a10e160d3458c813f06ae402402f8c09051220ec7b08ef50e9e02fa13fc03521660f5457983df07c201cc902803521661c0c4558817167a009c6fd85090022003c41f8809005216bc3bf8bbb1e1e09fc1cc83b3076a2d7c3b9814d082b15cc25d871c84ff01cc806920484db0dec6b6827f04d90b1e2e8862a85330cc419982eb05d24692039c0731139087e89286ed082901ce007801100e6202c850821f14d90a0616f8668843f009c6fd800f002201cc4058868817720ec02f8f0e80e72ef4039864d022e21246fd40738022003c10f8d6b0072257c039874b0e9225bc85985a110ae045c12b81570176216464d8eea80e70a640398d531e1d01ce14c82c71bf60044007828110ce229c2288073017e171410f8d6b0a060b7c7a240738a06087c6b58011001e00e44af862b1aa6170c787871305be0d8c3c38c09108201ca163c011001e00e45f3811685330044007828110ce229c10f80391ff20a6442b8027022e095c5808fc310b23c3c60e85c321910a66008800f0502219c7fc8643114e114410f8d6b0a060a64351852b10822b3c2d090b31e0e324405f4281a32e00440078039058e045c6fd82811e1e194c019821f1ad2118426584d300ce077c3a488498b4242ca140c011001e0a04451874b0d2a1cb45ff91968503004400788a700720b1c08b8dfb0a06087c6b5865307620a042e18ac103c6465c65584411f5d0a0610f82811ad51fce10782df01fe43dc3f985c88f8f194c3e3421f977a003c008821f101629b4850480b8ac2212210fc011001e229c5de821f06b2262c4af8ad91e1e237460480d1175e42844b181170022003c4538dfb0a063fe44c5895f15b23c3c01c889d101624543298d832175258e7fc8f0f1812004400788a701a200e41638867113a202c3788962975f2ef4536c5a7216523761ad821f004e1d246fd8ebd10d31674850421f8022003c5d982f7043d212628a8a6c86271a5462841758022003c0ba423980c609cc80240358022003c2d385a12142215c28e803481df21a405cc35f002902d605a8dff022e095c86f8e2d016a37fc12b90df10d2045a05ad1050a2a03bc05c864d1de602d4189854081df2c2411c9105148a194c38b836501de16847818a2e847308e43d9c363083b196438b42398162441205cca3d220a15844d389e9148a26fc10780b913aa0d9420e87170fe218c43298b4f141628dc01e8f3a817344142b085150172174c5be88490f6611744a740b9947a158428a8a3701720bcc5fe8239114603941e6c54309a234ea05cc9bf0c6e27a410788dd0fe2420c55480b8847315847788239114502d688285610e2e145407780b506ca) (q (ReplayFast.packedGroup 6 0x17d62fa854481c727f448d8b9913fa174c34185fd0bfe117c22e81e303f201a403f80e30a8216440068a449093174c2fe85ff174a236c34cc8d909de19c211aca39046a0bfc5cc862a846b0bfc51c85d30a4e33445cc8b7d05f601fc22e82350bfa2fbc34c88d10b1212cc7c5462b8ba62df471982fb08ba01fa06cc12f0262028406c44f189e218ac8948e3290871ac4359800e8023045c0088dda907f148463a41a7810e069a224c753089229ea417c2f30729098e1b1804504c5208617386f31ba1206633884ef0ce91e963608db48e1b0bcc3d2870d0bae202e29086fa8f4b0bcc0448275092a0e3c1fc82c903ca202c19184c90df61e94100867f0bb615840338dcf04ae12d2264c6f50a3e14743388677099212d23d2c08905e61bec2ad82010cfe176c3d28067096a373a405c2f3092a09d41c783f903ca2b1c078470d85e61c3418e831f242a0e3c1ca81b510151c3617983551032485419185210df6176c03f91ad01660e44386800f0cc2348a386c087081e2d64386855890330e3c1ca8741036a079400786c516b21c342ac855d0dea13b433b480b830603c428a8561153e3e3a290c5210a3e01fa404c3f91085201683a874b0b1e36a2401c56706c203ac0a3440d810e022420647e994c242323d4c2fb17a1188e12b85930e96188a3a0c395071e06d420746e988020ffc007462384ae188c50885a122f2286a311c6230c4f1cf43a082c908021b14007462384ae164c01a8ddb0dd228c44eb85031f6226a47c6884b0fd21e9c4d480451f8a03d48eb89eb0f5230440f183990e5e23a40c881870cf2283432c86950e2628e46078a3f10062f7c313824d099e42b4311462784c61b4431348038dea1bdc0608c9c8dd3095c2c980350b4227347ab8d3502520b7c3748fcb133d1f5e2c481168f73038c03f47a985be324a3beca49077a0bcc0f28d490df51da61f5874f953601fa391ca3f13d627048e989fc8dab117430045238a462caa292c5d31b561a0c6348ab50cde003c8788a470a4a2a6c90d81910da90fbe35383ef0e711ae62e58e408d6f4644520467f853a08022cbc5d7099239cc2cb46698e3a29122e4c5a11419020e72b8a3881031494291807f80fe020c040800e8b2f197431245478a8e151428a856c807300e43428a450cf231f452140398d5a193c01c86e10bae14be666866e8073193c35685d70e9a1a14338866f069a18945f68439007214bc033857705f61bec85684888a5f193c3a686850bae1ab4337834d0c4a08845f6800f0a5e081425c89eb148601a411c89fd05ce2cc46aa452f887200e42eb806502b239cc769858d0af9137e2a890fe89a7175c11044b98446193c1a644798a4e332487f44618d721adc00744478b6228ba215cb3d14ae401c53d434d8bae2bb21a5c5d714f10b1e1a98e2e85133b1470b425189a2064c2cc42498ea63b54212852e806f31bc01b822314962af40db834b090a468a11ac6f908ba431a108c02d005e172449641ff8bfe17f4124853709a208d20f9c5d30d161cb42fe84d115d50776202800e83533c2c4db41a78112103a09fc355063d00d63a58034817f14fc2a084d30b2d00d61e0873119e20bcc58a806303220ce2014c2f3078241dc79f4011a332062c6c8825112ad003e01a90b30022003c01c80291cd602fa014c029006a42ca064c20f00b102ee35284e10c2d017e37782e305ca1d5c45f87830d4e184a019c6f10dda18ec647873714d500a60138dfb00e648140198ff90c761c1445580290a12428430384ff1fd500a60399205100a00440078073240a032443385c5017625bc41d886f0e6a00cc7fc880900522d3c554805f1e2e04fc2e2863b041e323c17582e901f22e14271842511261aaa02fc011001e01cc90280c910ce17140138dfb017625bc41d805f1e1e0b7443780331ff21cec59e8b0b0c7620fc404802903c6079c0d388a7027e0c9c6398ca6827f2bcc09f41a7815e4754295844b0bca17e439140bb8022003c06488670b8a02ec3428011001e032443380331ff201cc9028f5d116a1d9c4548a670c0e069c0d482f10066262c79883531812257c1a783d511c2315a0d4c073240a00cc7fc800f002235ac8e9885907820bcc3b88ca70186320c45341a7819200cc10083c718ad0326008800f034e228c0d480c90782338a064c011001e032445380271bf6140c0198ff900e6481431d8cf30882069c451868b0ba606ec30184b500ce07fa0ddc68b0ba639d20d4c073240a00cc7fc8011001e0324453863b0dfe069c45181a9114a22d43b380271bf6140c303898b12be33cc22081bb05e20d3c79883d506a630240e4841b0e8e2efa0ddc011001e03244538073240a00cc7fc863b0dfe22ac0d388a3004e37ec3f085031e1e402402f81e3103220ea0d4c011001e2164039920500663fe431d86ff14fe22a20d3c011001e032445380271bf601cc90280331ff218ec37f88ab167a1c8458580af02fe1c741458809107e140c67984c10ef6222c2ee867e819303244b7813f15e60c9c01980730022069c1cc81a90762078c7878e4d194d06a61da80331ff2083c03992050e0622c45a7863b14aa22cc3af8aa911562cf4008800f107e2024014823f04820b3c208841714d61bbc64786150e3a17042718ad509261da20d3c0331ff201cc90281758c762d0a09fc0732291) (ReplayFast.packedGroup 6 0x1a8c5778aed0b62096a0d4c33b09d619640f98957013a04cc80d8805159a21ec3f0859d03510cee08d809d00422b3427586590c6207cc3a58a1313fe28444d989dd0b3a283c5de8c9f143627243f88e1082370084275864d142a04cc08d85e28267027428a8132823713ac3268acd0e5d027608d84eb0c9a1d2c04e80210d36285208dc09d0e961a6c04e8035004203f4275865903e6284c4ee89ef178617144108bbd15e5027601080fd09d6193432c86310676027440289ff136628544ee899b139247c45e185c5007a0b7c55c409d80422b34275864d03e6027450a811b0e5e178e5de8a3e813b307419d802101fa13ac32c86310b8a02744ff89b3133647c45e186bc813b0cec07e84eb0cb202744d689d91bda270a04ec4eb0c9a07cc08d833b0b8a307407e86590bc626c44da899108ea03fc04e45e389d619340f9811b0676171460e80fd041e178c500899901fe1bcc19845e389d619340f9811b0676171460e870f1326178c4e5470f89d60cec2e28c1d01fa18c40f7870f1bda265a387c20f0d7b00f455c433b804213ac326865903e6273c4dc8a051466284c4f189a102361fcc50f40838e9643ac6cd8361159a13ac32c82f112e61cac16d88a7099a1b9c35d86bd15ee2d02010cbbd159a00842e48a0280432b343a5802101060cec518870f193e375a387cacd006a27cc51884eb0c9a28ac32c89b708a2149c07e81f30e96267c387835505e2345c5c781e307323c5c43b8c548677149c01084eb0c9a19640f9833b117e24340108035044a0cec041845109d6193432c874b0b42270451f89fd13522af44f5433b80422b343a58c9f1bb5020e56681f30105008656681f301061d2c19d88bf1d7a03f456684eb0cb22a6c4db89cd0042267a54dc1f309d603f432c85270e960cec45f8ebd0b422fa245fcacd1bb50cee0f984eb0c6219643268acd04b60cec2a5c5a1147d0cee0f984eb0c6219643268acd04b6020c566833b0a1b34d44f5433b8676142e2d089d6867713ac32c84510c6207cc19d844f8b42270219dc2df041e1fc47f98f8084b728a44db89e1145628c44e682df041e2a6a07ecacd09d6193432c863103e61d2c37880fd113e2ef44c5844f0a1614342a5833b117e140c4f0820f04b6327c53f8a9b8fe23fca12dc8bf0a060cec2758acd01fa2ef4326865903e61d2c12d80350e1d0cee275864d159a03f40f98659113e1d2c75e833b14fe24361aa82f11f4e243219dcacd01fa1d2c44f8ebd067613ac28681f30a16196422786f10dda18c40f788bf15962c1c64948bf959a03f45de88d31315152e515850314291436501850313fd142e51485031425113e4db850313650cee4cd8503133d03f62a580fd0ac213fc3a581f31c0e2dcc5d888050e2a0b46563833b12121bec6af8fde81fb1d2c34d874b0a96381c40286ed159a13ac32686590c6207cc07e88ff143e28744ba893d140226d451089f1133a272c01e81ef124607243f287e715322d3c5b585eb1e76371c098844f04120b440668a9a81fb1424285850d1452280c4db8903139a267c4bc89f31456248c01e81c90fca1f9c5a7882916d604bc79d84f701fa22fa2a5c80509fe2b34275865912ae193431881f30e962c642b381331646406c2848a29140626dc4e689e11456152c65241338ace07cc3a58715158e33ec09985410a86163c7a14b198e9613ac32681f30c6219644028acd16322c8c34d811a9647287c50089df136a28844f891d30fe21a6c4e54b198de21bb42848a03136e267c4f085e314552bce8608a1a8fe31fc45548b4f0fda21bc2e2820f1d1e07bc79d84911e2d06a64e681a913e52bb64eb8a3913fa27046f68a3e95d728144e389ed136237b45034ad9942627bc4d98a151bda2722566c4eb0c9a1d2c72f811684b7096c4f048058e9620144844abd807a3362387c70f146228a450189b7133e27cc50889e118ca28aa54dcdc10eed096e5148a03136e27344cf825b14212a5e4918b711d4129fe4e68503139113ae34284ea94df0f744f94a6d935e190c4f640c1818201fa530c9f114ab16744f946bd801e1af455d4a4793fa0b844eb498b952e286a4b7c35f063d1cbe51085b1145513ae3a5872d0e5e064c2758f3700d113ae3a5819300ce163c26681df0c46354c1e541f38ca61d2c0f942bd89d60af42ff45cd8b9a20ec0ed8614847345c411c84ef11b11cc63988a6f0e5d258e5ac89731a4a003a4afc9cb1bca169c01389d692b7174c5d4491b8a422df248ac45b0c0523d68e98a2a91c32e945f688d891bb195c62f48a78e5a388c39742bd857a0a5416d48a58ba2339a451c2db0dc9227617a807e9127039c1a9831e874b1654399400b99e21a2c6cd8ae10016064c1d240e181c201fa118c6a10461222e60181de89071744719892b2176120c8944869967e0c72433c2f305ea3984219807e8f8f174c3e348598ba619d45d288db20ea188c2e748578bae19245e28bcf0d1600d483a85fd0e6644cc31188e68f6319441424763892a0bee17d807e813b02743d842a9807228fa006c659024608b4293898d12aa245c8eb8359148a2834022871717de0ec40e4800d147212e451f84750ec6203c4608c53084216942d48f9505521dfc3ea8c6a8ec718d43b1400d9eae475c32c83590246011400682690db63612006ca451732078c0068d0b13f9)))) (q (q (ReplayFast.packedGroup 6 0x29b43248b2b132e2c1c4e289fb239e1a44463876718a629543638a81044929b6583801113f629b44e281190d222bb44fa4b898bae0642536cb0722562cac4e289f5132e23cc4b48931002227ec5c488c113da29b47af4b9180222e2658389c50d2227ea5b9c64d06992dc6102834c96570464595835b186d2cae08c874b135e2c1c4e289d90ace00444fd88bf09d627d44fe864915012c1e08c8011023a27ea3f9c355002913c62b38454813b02742784535913a1bea08ccb070fe6046459582f10ca614d45d04b418a2e2b92595cb2b14ab158452a89f0965700444fd89c50232194c59589af13da1fcc540871713fa0d6c4cb803d0392169c4f88ac701ea2cfe09787a11eb11fce4ec8b2b135e04644fb8653167e1d245408e4f168227b42b389f1138a1fcc4cb4b3f965626bc4ec8b3f138a08944fe89f7041e27b409089971f6a00f40e48ac701ea30cc1994b418232194c4fb8b2b135e276472789f113da048410f8996967f00444fd89f7165626bc4ec820f13b208943964b2b8232195c5958a5513e22f6c2b089fb15021f5c4fe4a558b4e27f40138a54965b1d248ae4b2b8232195c40d85350dee05c422e8e928a6b046434185d30bfa14d437d4b23975241a4580c5d500fd04665de914702322c02577c35908391f5e2b088870fad046658389f513ee04644ec8aef135e18dc107822516462e1423590829647220c3fa8e4706652bbe2b0801113f627f457787d79612311208ccb071646176c25991df0fae29e44218119158d2c8e5838b19a31e2b1a589c5a113f92c1e08b8bbd160327f42d089f295ef16c44f84af38ace1c5a577c363022e159c20e460d8dde18341984aed93da23045b390c313f21fbc5778aed13e52bbe328802713fa12e41a689d9183a08147f94aed91822d9c86189f90ca21fac54a89ef0b3a16844f889fd0e92393a182c1e9060a3dca575c1710df52ba63248c2d0d1d1a362d5859f0d1a27f256cc4e505561dfa566c89d06452af606180c094fb488486c8a7c800b2c2c00280ae860b1bb4378830495733b0c2f485e703d21122551c5d923592a6e0ac80c094c3039437d407b80f614b23c0ce870f011df63be825684b7033c12d498185be42f22fcc01b0bf1251e01389808fe3190c3f842b9864e0ae2105c0b90415250e0138942835f145c0d7489385e2224a1a5c6ad0695202605c8b008a37334c17d440585ee2022163c2f1058d0be635f8c8081cb146417c407f81ca01fa0aec15d00fd05660ac807e82c7058c03f40db81b601fa06fc0df00fd037606e807e82d305a403f40b7816e01fa17cc51b00fd02ce059807e82e30be403f40bd817a01fa04fc09f00fd004e009817082db004c0b6411f8026047a19bc2f10a4229842028349128e0cdc6994a8b937e42645054405880a01f2530ca61068a3ffa530ca61010e0bc42908559213e3cc4763856e95130a443394a6185e2148416381111b2210142019095213e08a4742807e81c708d40714991818602ba4bfc20f0e5925ce76f8a44929720144e14073a31a01ca495c1c9134d2436551811e90070f5c119444d943227bc119899a85eb252c5fe807e832338ec03f415f82be01fa071c0e313ad040e17d8b7c80530644532858701ca0a3c0144101916222a40808aa914ce413474781031f2507ae45388c101a6032c3f5878b089a172c0f541af81d216242a0412181d60d842b38957029632ec40181af121a2ab4090901b05ea117c7c8897f0641243640183610ace32ec0d78a8921aa0482484c0eb22a5239616f85c50c6e392a42fc7d918d51cb681a8bf4839b24241e188e514ca1cb20a4c5171a61051e1a48149028e217c07481cc890719246f88ae7227219242b38bc90905239e1d882df114d22fe1d882df197d229e5c8830691433d641d88da090ef444c242855690b3121449548578a422f32424c0eb1f7d20862b08b08900b0f8c4eb47a99142277a3a5c56714c51cbe28e85650e1f043c2ac46f38ca20d640228f63180a0a5410146c786b24062362c48515f91af60c7829b06360f2a311d07114ca1a846d745e38ca62a02275c2df0ee90cee4d4918b1712305216acc4d133d0b4637c86f515d1096e7728a8b0f3d07ce4d389e913aa286485389fa81fb1b14363800e813b1a2c0418bcf013a03f42b085150e2e2df418882d51626247442440fd8ba61a2c2fe8bcf178a44cc01a88e6813b174c34585fd179e117422d8433178a00d442c408397b6195c142809d0106175402280fd0d162f3c2fe845b0866216207ec657220e0d7c5d440838cae03f404141a98cae0a1402291068267078c5e740fd8ba61ea403f409d8ba202743d4807f013a00d45ed86570c46174442b868b08b6300c62784d6813b195c041cbdb1789008617882f5217e3f0a008c09d00422b343a580110a922ef40418b730ac2234c5f7408381061d2c04e80111d7a008407e84eb0c9a19640f98ad90ac2145438a82d11761046e02389ae81072ef40108acd100a3732008c021159a00444028de080232b34530809d004203f4275864d0cb207cc3a5811b15b22dcc2b580830021046e3a58b2d09d61964023874b0d35027607e84eb0cb2255c32681f3013a0cec402813320362bac19d81f302662b346fe833b09d619640f98957013a04cc80d864d100a046c07e8acd0c621d2c59181a921ea) (q (ReplayFast.packedGroup 6 0x263448b895510ae0084518898b152a1fac07788c113ae401c1db8a82804300844eb8bbb171a230209fc119074e31fa08ac1151352096c4e081c91436283401e813f0f3e390c09880f501a2275c3f9835506070bc4798425b822a27040088a451352286c506803d13d624fc4048a3f022e262c47b825b05e6246c50d8a0d131a245c4aa8a390aa208742e28850827f00445228a1b16162cf47d98b5113ae046412b8a310e4204fc0574115a106270450689a9007a11ac1818441022a28fc563863d01ea1df624c882d0f4e390a1becbbb13ad045608a8303086214541be4303822a1454181848506fb05c454743038a2a158408a8bb1153e194c57641158a2a158418181150a86253c5d88b010ca646ca08ac37d210604545d38d3a86fb0c0c2b08e13021a0d9208ac30308be117428a85611e3600441be8a450e2e0d940868115147e2b1c42980690efa23da181d08310aa27045fb8a39135227ac28a8561141a00f423588591c1e150c2c780c3148a072445f813113ae1e8c08e830290b311ac50689a90882134424c8d3b105a030c3d38b9c90ab420c42a85611e862ec242ac011148a047451f8bcd11ed1e963d289ea90a322e433d8e9481c7275c51c864901c5212606f85408dd71174081462393d6289c3758a2713d603fc23a820f184a214442a86ef0fea188a402c6710cea13bc25a43f9871e0fec1fc800e8f4b0b7c3c347279b1e2b1a38ac35b15e51afe03f831e8c47289c61089ea8c1b14542b08d3b1712150a2fac5d900fd16e62b3818d01be050a0a5c3610ace052c424443f8c92216209fc0c3027d00862eb8d37113a008425984851d1210fa09fc399027d1376356867088e70674239448f889617aa236c0e101810aa62ee86fd1b8a18cc1544457878e07f45618543063e117444e43c786420f1c192413f85e204fa1e3c6f708ae227214cca65078e16445328b4903fa0a6419186f7113a10ae22e8602853329940fe8591169214f410f41c38c460bcc0e18a650b0e1c9c0fe83a50646087e580860283870bcc0728b9b16921a7c07691410bea1bea05dc299139a142c05d89d51356087c4e981c313a210ac3518ab0885718ec4e1820f1326258447589290e0a22c44548aa914ce323c30b8d7b0dde172c306832d01ee0f7c3a985f28533070c4e8821f13a626ac013894b0c76270c10789930e0229ac45888a90dde2aa45338615066611ac07a80ff18f2272a05dc9ab043e274c0e189d10c76270c107899312c223ac4948701115622c445488b515522c0c533876723a6271414c89cd004e275c4a58bd101764864911902106661a8c07d842b0a4a273a14cc8a914ce274c107896111d611b44e580ff0a1240042d9829888db274c4588aa91152299c23680fb01ee03d445a876711562c2c31d820f12c223ac494848f24460cb437782e90c2a323c23584e309ba272428a855e89bb40840578ecf024a2c72247c3d5199e2012236c63b041e0ccc19883d5100a1bbc6bf8c8e8387070c285821f13a6123c4ea8703116a1d9c5388993043e274c0e189c308da13744e58e090d7e175c550800f044e1e9226ec0ff0a1240042d8846b13ae13741ea8d8089bb03fc19982050679123e0e18d190a1511b610f8b3113a5070e10f89d3135627340e18b311386264c07f89d3004e275c5e8894b12c223ac49490131f3a0ccc17582b30e0622a442685b90b76295c3a9846d138d070e4e5821f13a626ac4e189cd004e275c5e8894b1326175c69b89c705ba1a8c4b088eb125200f43228707116222a445a8b4f1052299c3b38ff3056a400c85882050c5e11ac242849b09320bec26e84bd138a295c3fe81c2843f0d9410f848f1396382c38a89cd06ca3bcc2b0804704ae046238ac365043e382c285448f9c16123a10fc21f0e2a045c4e683650ca61c4c3a4850a8e2b087c08b8a7f139a27244d589c313a2083c4e789c708a2168429589d71082212c5958a670ece00445388552843f270c4d5836513a2264c4e3821f139615845d887170e2a1b643a480f31bf12f4639a894b1a792f36778870c977f175c8894bb3831e0e4a164c2c922992ebe4cf80d114212ea62eb8b9981ca34c25c8c3b516852e262688fde96b31854159861096af0f9c7484b2d86a63e42595c74900e7353c5ac807291733d1429582e905d6211c3a8882911712c1e2b0835b06aa2ec2576c5610e2e2e841ad8bb08163208444380b09593140c5644a6d8ace2dd252ac2d3083d055e2818cf480fb118403e8156918b2abc5ab48ad81a201ea3b5c3570ed51fa62428f2c8ed704443f4908d090a05c2348c8c116ce1c0c73144bfa38a06cc0b6449d8d4a3b6a01fc4510c7e1bb457d8c1303de07c40f48e550ed61dcc25f8533093a034401f4473930e1bca0cec359006d04e63418b89033a17fa08cc1190c9a00444fd8473118a04344e28a810d2227f44cb88ad027213ac4d748c5802227ec08c88c5023a2712462c1190d22265c45689f508e600444fd88bf14c626ba456c4730232193482189d888e704644f688ad0aca27c423989f5165a120a239c47313de114463387eb11822e42456c9970d2300444fd847313de046408e8fb7138911ce479896912622c1c4e28b2b132e29544d7801113f6473c0e486911182231446387a10ebe1d9c4568c53059e17044f684f908e6125a52ac0110232) (ReplayFast.packedGroup 6 0xa7201bc021006e149c2b38bef135204544eb8011001a29144f5893311a227f4132c0750ed107ae32b8b22822b004401b852717de29142ce8a310a2e01d40108659022a0bc4347876920761bec03f896f1ff644647ef41158042196401b8567008a0d7c5a3852717de26a42ce8a310a2e01d44f589330f7627f201bc115006e2304008918a806f28340108b8d006e07aa08aca0d13ae099408a88550ad509964eb8265022b159408a426593ae283402282651012045a132c02113ae0d7c50d8a311316004432c8809147e099451c8a950c6a17143f5886d11822f8242ac9d7143600844c382f1147e045c518898b002221541cc8d2711821fac54a8aa720d228e242ac02113ae0d7c5c78ed71471096e3ee82d2806f195c50d803713d60b7c42a8a2707622eec12d88c1114e17443f58ad690ab27ac50d82ff0cae0a1449f403794360bfc32b835910aa2f0401b89a9022e03444c5852d0fd623041be48559aee096c2e88a4b18de0b44575861d88721b3c218861c8f6311bc5c246a1a38a157a302c5c5143d14de4a6890f14b111e62e991728323174c0c844298bae1372208d1fd08c50c363228498853710a475141fd85e236447e78e2e827f45d43934075804e07f4010807500221964522829b1436045c105894313ae04fc2b2855108f104fe01389d70022291412b8a47143626a4068813e853b19645248045168d0a6e01381fd004201d40588a2720b2004452289eb05360d8c1af89a913ae24cc07f81c9130227f41ea868904e629d417d84108537009c01082d90022291432c8af313520114499826913fa0a7414d894683fb009c01083590cb212e408b90590e2a26a4022800d168e275a0fcc1f705e20c845fe807e80eb009c03a81f9148a07f430280211036174c3418f850bfa14dc186468f86b2043459181168c0b009c0fc8a430e0622ac59e80750c0a31a46d590b307f62b12302d1bb148907fe3b28a2683fb191c0ff41f980ea009c04081f903fe174463b864b1a62459a0fcc85517d6240209bc169072901d601389eb026e28fc0ff8075148a161c480858d0c0a1a8408b81fd03f21bdc2ea8a4313ae270416f8a6b22ce0f54208c1691f0d07fe01381d50f62008203ac5d3004e04dc51f89eb00ea290c0ff89d7150e416450d8703115622c45858b4f0d062ed434785fd1382078c220863b041e08fc5a1852b0de210445354075804e008403a811683ff009c17f871b026e0ec40ff8117116e290a0ffc027026e28fc4f5858900ea23f450680211382078c521863d0c5104de01389eb0ba207fc52186470d4204dc45bc9d71e0229120ffc0270042174432b8fe7148a04344eb83b105be07fc03a88a7061a078c56086cf17e610c457e4075a0b2162403a41ff804e00842e886570e2240fc34181fe826f009c52185d10c8e2a1c82c870311562c2c34185fd026e110487f88b717fd21fe17d83948f63195c0ea460590aa2d24302430d804e286c34781f903c6275c08b88f904ae110408c8a47074e0df446087eb0fc643fc18687b1135121665cb832301862f5a42ac8590b0e215242cc5f70d43240435080270d1e3f9c118829b128e459a42ac5d517fd214e79680c090a3039414c8cae900f138423d44278eb21ddc3d78757084e33fa0bec17d02fe04c23f3c4851b591c9e06f85428e471acc338827121e11a6686b86a707ca347a311c5d3179e1a2c46d85fd0d3219d20a3ccfd1535038e04086fa80f70bec37d402180f6275c07189a9141a008451389c1028e043451f863d0b3a188c5188b41022d051e0088a4500f6275c08e802100f6275c08a89c117ee038c4d48a0d144e28fc2ce86231462145c54f4115944e20240a3407b9382283407189a9007a008408a8a1b1aea03440e4807a822b07ac08a85d305fe270450680e3135200f40108a270e4620ac80786830f8e465c46d8441093218f426e8a3e8e471f9c08a85d31382038c4d482ff0042283434187c7232e078c46d845d08be2b4c08c8671100a1ab428b8a3f1a6218f43114115802229144e08a3903de2fdc07189a9141a263448b8955100d038e4e0811513d61c8c09089d70022291445f8723147204544f5812113ae27040108011148a159c5138a0d01c6174c34187c7147e078c46d863d041e11d4393809a905b14642a0853f01d223a483947278ce221fc3f247238042004412d864d10121c8c5224115822a00840088a4504b619343f9872393ae0ec439188c10e411c8e4eb8021141a1fac5c690ff0ba21104719425b944e051e08b8dd2822b0d6c4ab85670296459c17b8bfd0212051a077c0470231008608a85650042286c28a897b01de07ae0088a4481df255c08a802114362ab48b380ef022a008450d85150aca193445b8bbe81df27ac4ab81150042286c55689c1147e083c4eb82df177623043f787268043045450689c1131a245c4aa852700222914010885713d603bc12b898b04b628fc0f589d70ca646620f5cb7917760ec416f81ea84b70044293811510ae27ac0108a450c92174421f91991582275c0f188e681df0454293885700220084522811916a223043f787230c92174421f9199158243144eb402193822fdc51c8527002229145068115004228fc08b85c51462262c7dd8a9513ae1fac1b088c10e420e64436402193822fdc29380110aa228e45228a0d022a))) (q (q (ReplayFast.packedGroup 6 0x25243248bc112422ce449c802b005a045442587a704ce3d24494426780b604344a4411580b625247c68083821a24a202dc115060208a449e808300b604543188e4f127200bc015802d0e2224d42b2863d124224946bb88dd125a24a4121c2df21090456041805b005e00c408a85c30b8a251434182430c2e1a8c32987c70dc61c4c12982bc822b00bc015921f11061f24121894504ce0454133921f0486251444187f5110220ac0418447084224d2223c35904211086114893d0106016c01580310841099e90f8243128a22044158229127a020c02d802b006224a4133835f126a108659b8edd1271099e0418929243e090c4a2887b10de220c02d8229127a181c210892d06aa099c59b81e312722b2c49a442181061fd4017802d0841090e44187f50f9208a449e808300b6181c017802b005a090c49488dd124a09040f18267125a1086198833305ce04641f18b2b12a9099e64f8355166e345a121c8830fea22045b5824312720844041805b045224f4015802d1d7a3d2449042438106016c1148e291279020e041894c83d7253404ec02b005a072404e4083810624d431c805b005e00ac01886ff116220a4554849b170a185c27a89450d461a0c32a86e08107249431d805b005e00ac018870511622d3c4148aa904862e1430b82cd128a1a8c34186e7126a13d424d405b80b625340f5808304ce24b2041c421128a020c49482f10452246c49e442180b62534017803115fd099e02d894d005e00b438088b111522aa45339049243d07ae31c89348107020c4aa874712a22eec4608b6700b63c32041c05b129a020c598821081071cd402d8031005e253457f89450e9a1a5417f8229127a1c0c45587e10ba6020c02389310a4234c2041c6550bfe14840f18d31182e24c202dc08300b625140088951005e00c41338b851a2221ea041c74900b6251401780311252020c1338b84810700444a8895510f62cf40418b511261020e114893d0a420bcc30386fb0bb6020c2d089408107045c3b4816900fe16148ed905880b707ac02d80830e6a08a449e8653008e0464341916b0f8e236c2e986710cea1ac421988d90a3a040a02dc05b067700444a8405b80b607ae3a4895480b708a449e86070b42250428e8117149224840f5805b0bee39fa0f5c229127a1584017802d174224b41f183330fde203c79581a99a1a0462041c229127a181c32b8083125206a41af895a810708a449e81eb12aa0cec49c808312a2195c1428c4d12410cee0418951005a158440d83379a0a24b20f5c229127a195c142892101062544303802b005a07240f58b3f125107ae32b828503520d7c0fd81eb066e238a180c94504cf18d449a42659c86248211ac02d00624002114c59d1282009c2d38954822b3cec49240958baa1c9a049c2e91a5d023e040815f018101be1788223214a0d445bf896715460c7a036c27302c6056c254806880d7021404383f90e8101360088a2c8097111c51240358c0210c45604019803204544ba4019846a024c4c2803512ba00641af836312c22564025898917b6045c0478978809700d44ae8093130a08a400cc093130a00d44ae80190093196459c4019846a024c4c2803512ba25c408b897912da0064915897d10c6218404187eb167a26240578b510e422eec061896907322584179896e80331144035806d009601bc024804d046a21d431a8035012a006454a4235806a25740498985046a02e44b0423584ca08d44c44265812600444c2422986be0992104c2990a8a117c22e8b971599052e0ae8068825f2adc83a409381261c0a08ac59d0b4e0c0204ecb6f025d00d604e898500d601b4025806f0092013401a88750c761c04049c0931165027604e8011131102464ab814a811f023c04889710a0622b204ec23512c200d4116809d094644341cc83a107aa25a408a896507c635644c6411585e63dc41148089057e0fe204ec81101271d7c9154035806a2614049897d0d0639ec0f1809d0c8a25b2049c093006a26140478641022a08247ae4035806a099c08e898884cf00d44c4826592c208d6049809107620cd421042318d0610a204ec70115e23ad201ac23512fa175c08a868b0bfa11041168035130a0274118886703222e6c14c8971165220fc4ba4191979e08c434585fd174a13148998a65247902761168115046a25f42eb868b179e236c26e4035813a175c34585fd179e00d47cf88e0813b1a2c5e785d70c46236c3388a750d8602740c88226813b175c04e42358022261432081150126023c380820991622d3c5b88242822b04543268984822b08244588b4f02290826025804d00d601b403780490c8e3d7413341158c62024c0478243040a1c1445888290c62175c04780950d5a18bc238896c80eb25042d8893c806f38741048b8509c611ea010c7210e3a0ed433d877a801b00dc01080110cb2003450d8943131615ac19d8b0913ad00360108011148a1964116891712aa01d4518856b1352045413281c913ae031400683b1177635344f588bb118e08941ef82df0ece229c2108c2305a608d43ea87d903d23f246e087a48ad7008401b87b284cb00440108a45135204544eb800d16f227aa08ac0211042375203ac021006e01d428b8541018609944fe91df095612cc06f89a9039215ac4eb80ed022a01a22b5c021001a34044f5411586be) (ReplayFast.packedGroup 6 0x1bd40da834f0c42157a29ac0e50a691e9e2d08c6114591e96075835d03f60f1a0efc1df1da2340c27e45558aaa030212dc07704b51e0e0728b7c8f032a0405a434182e20d04060477f8ba238ca3bec1fb1c5a0d7c586853b078d115e28a80eb06a6158c22b41dd880607723bdc6bd0c0511865ef846118ba003a383c1c916ca1c1a3bcc9cd1e7e27ca333c5d501b900ae0d6802a852f419465a41d5948628e443c8a3e8057059c605858705f643ec013802b0e9a09cc035829700ae145c2c186fb0bae199c0ea86e28057059c605858721f6009c17d8f8704e601ac1de83fb036e145c006840b0182030c3d485a700551dde0b881f706a6042479847739de209cc0b4882e8edf01d43c3476b99fa03023aeca23238216740138a2c8eb33cb42ac4757838e070466f81408eab23943f64753838204123a8c3af23c91c666c68a148c0b181451046cb959e299c67546c784960502049c235028100ae5128b791395008601580928033006401046c3805600643d84537803214da35ac0191dd1109e0158019084d00fe0158019007d1a3e00c802b1571194600c802b15b1192600c802b14f9040601580190201001601580190009092601582488c5f00643fe4449803200ac224446f8056006423745f9805600642fc405f803200ac02f4623805600647d54601803242a201dc02b003200ea2ffc02b1c1917de00c8e588be700ac00c8ecc8ad700640158ea8808700ac021455b80561dba284c02b00324052251c019005648a224dc019005630ea24cc019005630321f4c01900560fa224bc01920c511ee0158dc088e700ac6b1408b805600640454061803200ac03044718056125a223c01900563df2210c0190be50cee0158ed4866f00ac72a4325803200ac3c0430d803200ac72e4301805600646f542bd803200ac6fa426d805600647674267805600646f7400980560022132c02b0ea5093e0158756849700ac3a842438056006452b4241805600643c14235803200ac3bf4229805600643ae4211805600643bc40778056006403b41eb80321d620d8c0190ef5015600c805482f300643bb4149803229ea0a0c0190ee504e600c8a5a825b271c50589b109d6276a08ac9cf13c6321c4dc8775146d044e49b8e491371027600889e881070f047c4873080eb46bc4fc405b913a0bc431786c5044e093c1258324806b12fc2ad4031803200ac3fc82e714be0fb470b893b07ea13946f7807701521f4c136402f81ba1754100402d86e60dec0bc8e04805700ac01880348057020c4a68b31005624b402d8949005e00b469483308063020c4a6906b09fe08d2015c02b12aa009c4a08031127a14240418235129900c6041894d013a389c01a402b8106253404e8083129a01d4492805b129200ac01881130ba224d463681151162078c414830d0882191c300411581062534017802b0c8a2e546364113806a020c4a6802f005625147ae864111622d3c79e82411252078c484407580b625240898c6f0d46192c08a89210ed600d4041894d0ba21c0c4548b0319f201d40a489308227020c4a68035022608a449e8b350139044e041894d128a24d431f803500b625240898b7f12521c04455811512420d5c84686f905ba0bdc0b88931090a10c41cd8d11127a394c4a885b10b0e2502089c083129a02740888112822b020c0f5409d813a248201ac083129a00ac01689390272249408a89210e0622c4459882916d604b40d880c3125200d44969069128a084449a40358106253401a89550e0622a4533802f048504560a08139124a00d44aa893900b62524017802d116222a44148a67109a2a4449a8211128a192c3b581148423020c4a6802b006208420a0c0831e1904e6041894d0272191449a41399272020c4a686cb01062534380805b129200bc01588ab11622cf45a7824103c605044948f3d1d8204e20d8c02b005a3d220a0c03512aa099c49688b316d6168402d8949045a250428e82651b22044416383530abe427c0d88957090a03740a04265805600b413242938a42157a133c02f1152299c01a8955048700b46154035926a00d44928939004e25042818083129a016c4a4802f005619146368ae31156078c585852b152a11043aa8944806b00d4494805b1292020c4a686b515623c044a840359272009c4a0850300b62524041894d005600c449a82430a56211c41484990c6218fc4a285d103f61ad401a82928487016c4a4844108a22c344a242118c7e3b7208acc2b1259020e0418113845224f2041c02b005a00c40418945126a08444908113124a190c08a893908a21df208ac05b129204542b08b7482270844490805b12920454017802b005a044c32884731252393c49682431271084602d8949022a24d40418945005e00ac01688570aca327c496892905be099c108892484cf194438c42118c8607bc3e04115802204542b085651242254449c805b129204746268928822b254402d8949005a1d2408e89551252045449286c7066d04560418945022a020c4a2805b12920474494802f00563cec68887c2822b190c49a4083810604541aa892910ae2484015802d1c861e7c59e801102732eec4a841158676099c49490350421020e02d89490106016c4a48649167204544a0825712622f0449089390ba2034417082bd027224b215ec02f005600b4805411580b6)) (q (ReplayFast.packedGroup 6 0xd640ce8bbd148a10fc026c5a1009916e63568bd4887f215c21f85650ca6174408689570a3a1cbc2ab87e90b7242ea1accbbd148a0d642b285a1145e174c3418dab022e06bc3978723001d0d6632986a50cae045c3e48b38833b194c5de8887033a1a941ac8b390d311a965de87810ac21a6608b8dfe833b2ef43298887021a06743c0856103e6095c6ff4657977a37fa306c2571fde04622f9cbbd2209147e8348f308a3730645b48ff489d70afc113442981ca2a3a1d1c02707fe09d44648673098e1662160c5152172444a14ec5d50a3e341a09bc5d5086617f209ac6971b0d01160228d7d026d034e06580d30d8d0116013800d026a1ea42148659008a04744af8d110fda2dc453940458852196409a87a90582046408b8b93008a257c688880d0a124562022c4290cb2045c5c98517026a0b041af829d008a416488383eb21f645fc1d144298582046409a87a9004e00342f98047023a461c8804135804e00341608119026a10a43f9800112bd10a6013804706cf045c28b9160826b04d4134c4b9022d04d61ac871b004e196400682c102320f7428b8b93008a04d421486f70ba6176c8bf826912be2d1c476807f07a20ce2134c65917260114013800d05fe344455288cd0d120b6439c82690d461edc1b38ccd0ce510a608c8027001a1bec57582f10a4612cc4af814d1b7e1a8c58842c184ae145c01590871086019c34482731f4a146c339877302d212c44af8f871776003c1ea88c1080a1fbc3d48c1f16f203d455e4137977a376c1608119026e095a160cbbd001a13ac1b7842905821a8c79291be88532ef4427913c85832ef400683dd09d61ea417384290be6354c4af8d1105821fb440688cd2202385c6ab83f516c6085c1208b790f3214244c78e3888532ef43d483a1001a13ac160910111ae474c16687ed0c1a1b8a160c36f0bae0d3416082050aee016421487ed0c1b19e461c45f3936a14262d3859d001a009c04844eb977a376c3268709026e045a16ac03d0f3a0b5440d41378056421c421868904e63e9428d8673026e33346a5449b9486283451f89a9138227ac10790988903120444d448381ca15021dec1b10fb90b563cc8240850319040f78b1a841716846ec8a11133e389c4f041a987662c9c6d2418381221bfc5164091977a0132039c2f3063e0c7490a882f00d603c40c1816d01b9013603981a90232011c00a8a1100e60134048899e809b003437e804d145e06a4797811883531bf40268a2f0416273414081a9145201cc4db88bf13c10a06006801514220bdc5fe85a716322872105c2f30352003400a8a1117fa039403d807f0b4e183450e40158dfa01340068a2f0a4e00544f081a9145201cc4db890309d627341058a2b0b8a18dc5298699180e230c35285f2802b376c4368a2f10ae267c0068c4d1e5e273408c8355002a0d5403981a90a4e345c38683bd0401034670788111a7501ce0688a11050244bc4cf80110cb23d5c5178e4f13c22874468893300e50a0614089cd01a2284400886590e9228bc00683b11776231c3b38b93133e314c094835905a90a060688a11104235f46a940d1850203446a989cc81a306a451480d1133e0a04501845110da28bc7d685650f8d0a06501886d145e1d240068483145602e44e68bbb11821fac068899f035228a422890e30aca148442b828089071d2432c886d145e03444cf81a91452240c2e28a03043a18d433e867b090627348cc8dda890711445dd88c10c3e1fac56581e909350a0644a89e081a303444368a2e81a3280c06889cd035228a44818ec701720034515821d0cfa18d42e288c308a216b42d582810a6614ac06380cf0a0a0504125823507ca1a9c109828599161ce2140c8410fd62c0c46084a30a121a9c39c40d181a206a451486fd140634b46648866835306a4140874900190a064368a2f050226dc14286530906195c08689cd0efe11043be89e10e2a215c50887c7a02228723bed02d0e5a1ce410286a317a9195e3298285050226dc4368a2f1456375c8cc8bc1139a0d6c32b448382520d6c5e08dd686231744698428585020a14341810d1cf6236c1184285850a21b439a8281136e28bc5158311139a011c08c84830cad1b5646d8c488caf2784094897e86231cd432988d1143a145459c8b7d0dee227418886d485ab2ce46ed4285933e28444368a2f189a2734797811905e6169c48d8a1c85030a044e681fb0f8d0a0632b873505020a146ed42818502284443682d5145d0a0632b828106b22ce46eb448385ee1e0a140ccd1008a21b45178281139a1df48834281933e278409482df0502287429085611e662eea0d4c6fd009a2ef40d488d1143906a63298bbd001a21842418a2f10ea27344cf8f2f0a4206a243ac99f05022de450e8e4f175d120e43a8483145521d689c89b7177a003443083e3041e21b4517872d139a194c5e4486d8dfa0132430c6fd10c2219e0268a2e90c327843298df1109e267c4e68653177a31345088e4f1bb501ce039811889072b9c2b2848290ab0aec267484b8d06195433784e70dc1211e11488990d5520ae12087bd0431206e0e48e43213a04c2408cbf1158d1ff67238e168feb2a247ba47c99632117458347c381ca15123e0c5151c351aee04486bb114510ee033843a8f770bc459647b380fe15023d8c5d71a6118862ec918f0dee) (ReplayFast.packedGroup 6 0x285a10fc34512cd05f607287b28163161c058874e827f0394104853b043d027604e85630f51027604e89ad00be279c4ca813f13ca276c2b6817d0dee174c2ed89e3218622ac45988b5167a1d7c3b38cdb13d21c74390867907321abc3a183d523520724670807f233e36ec20f417d935a05f41b089e286c702643a18671070e1454337869d086a11748b4855e86c3145401386af0caa45ac341845d1196040c8dc417d80be279c31c90c311562cf428a805f13ce336c4f48b432352341c5fd413f8bae02744d6805f0ada339402f89e70c9e1d1c5ef822113d2003c3818f511156387c4ec412d8b8a2e145ac882a813b1ea402f89e7013a278c2e989db0c8a336c04c89e916863d9c78089c2813b017c4f388ef0f5215242b1899513b600f463688ab11662cf45b58cdb13d21c7439081bf0cfa19ec0be81490f2e206a02fc361027e027402f850913be15847818d34824317d437d409d813a017c008864d13d200544ee811d06ca2ce43d4409d813a1ea2058c58707d5027604e80b1239227aa058c09d002227a400a89dd0ac214543eb80b10ba221da058c01113d2005405889dc81e711142f3409d802227a409f805f008a158404e80d1083a0d7c4e1409d802227a409f80450ac21964540405f813a017c4e1409d827e048432c80f280bf03cc32c80f30ca626b417f80f30c62027409f856713c600444f48c2f0cf21d2432689eb00be2792079c13f0ace04b438b409d813a04fc2b387110ca603cc1b0cbbd13d503ce4f1813f0ace1c443188bcb138644bc4d68c2f0cf20d844f2873500bf169c02389df0232145402f809101e638f453a872680bf18c402f436194da04fe4ee8015013904b6286812d027e278a096c361004e145c1b18047025a0462286c01113d200544ee85671502143209fc01113d200544ee8567150227ac69a801113d200544ee8567150227ac579836113860ec44ed819d135a190c0f782b10cf2177428b85a7008e277c08c872f108638f453a813e8dcf117c428443d887a2a32352cb33164910f653282911756164435280270d8e408c35787f5200a10f460046c795660772352d06f20d91a6620083ff1566003a041cd9b004e33c41e082f318ae1cc4395808322b60d7490a441590b6230420a4657842e0f7c196419b916a1d9c4548a6707c2066c20d454f91522c0c1f18b6311622aa431d92190c5629ac01982410dde0bac3cc83290a9e0412315c63b041e3dac38045bf8cce436a128c4f90b7e18bc20d42079152299c58188ab00b2081c01841158c663f7413e8af881a3003400a80d10dea1be4530825081a3003417f801515de09440228cfb0ab22ec4068843101ea13446828463022a34d2128c11711a5079600785591f0607942a0854304a21252096c6530c55045622e8517001a040c3eb405f87620bfc38d8bbb025a04544608b3d0c3e09a45dc89ad03de017a30ec3e30e590c1e2db85b50469017e2e288c10c3e1f8c644891f060e12742db805e8c1b0f8c4ee45f397da3d1a26ec5d901ba249a230c0a1065d10fe3388c710dcd09a616f83e31d9107ce3cb859f0b46090c0828f64802b2ef400a40e396a2046200ac00d002a16840484015802a149c08b8257101204641348046802b149c0f9810d002a045c2e880e286b3028c0bb815283e70034293810d002a095c0f98119044a231c59e85a70ece10fc1ac89e3143e0b9c4c7851d1e12268221fc257044a04644ed8a0105ce263c28e8f0913310d66006810d002a07cc45d87f711821fac2938257044a04641ac84510b5646f42d6852b0a661bc428383a106ea0dcc0bb82af06cf05543d5824286b3233459e81f305a3043404841f38a4e1c8408b82571012473a086c5a10019038e12b868315d102e60c481d08097012c32b40b5840a2e8c5c2404d952a2862025c10d146e282c5de804b009a09a44df8643016a45ec12b811913aa0b8408b8a19039629142eb917d0736248c6cc87e50ff62a641b98e7104d619e426e40b5809a0bc402581170bae038a026cbbd1bfe012c02680b9177a095c40481f2809b01345de85652209013605a80b9009a298c4df404d977a291402582d104ae0132168c2d1017227a408c810d146e2ef452289230fbe299c02c820516e50b464ea8bbd0172012c40440b9977a012c34c40b5977a02d2025c5f3009615845de80b505a228942b08bbd15de26fc02589a7141600f46ff9083158e03d472187a3105211ac50580b9147a043451b89bf0c6e158402589a71c6e11041b38bb085a32ef45cf40b981720d644df40b98096043405c86f305a10d660868a370096269c1ac89e9177a29143f989d5152e2ea44fd4359864e0b46326804b177a1e042b091048097012c0cec6591725012e0ce82d106b20bdc02585171a621c542b3911b17fa1c9a1accbbd221d012e0ce8567009614544bd404b977a012c52242d1833a0d6c08682f1035f03ac493419d833a04844df89e9147a083c5de8a45021a28dc4ea8a730fe2282a0cec64d13d22bcc1b089d505be04342b38bbd12e626fc51b8a450b4228bc28b819d147a1d54549419d95e60d842b38bbd148a011c4fd85a1145e06bc1a6891108fe089a0c0c5d11ade2e0c52582d10c3a05c2086cbbd220a0d64086819d0a42269c4ea85d10ca6195c21f85610f020604230443f977a29143068a18833b))))) (q (q (q (ReplayFast.packedGroup 6 0x24451682fd0e22273451885e7020a06ac4468a2f03a627cc3a3808283a7024451682fd1422179c08281ab0dfe22ac43787f91152299c45a876703a6278438889cd146200945158af903c6454c0618b0b171628c40128a2b0b8a1c444e682fd012228b40d586ff11622aa445586f91075074e17383d71fea106c20c837506e608bc0e380a904f62bd20d5c091035628b2082c091145a04140d5c63f140504165188711139a066c0488a2d05fa284437f88ab197a04120cdc679096e19ec5178b9718ad041651882fd1422179c0488a2d0dfe22ac59e88b50ece06ac44f84710a0a140428386f11152299c3fc81230e222734481819b08363f740e0875702f20dd43cc89f3020a0cbc4f083fd058d066e4548a6702460244516890307aa0b1c4f0819b07ae27cc39681790f32093c082833103a63fdc5014471a072071c51781dda06e106a0d5c2fd012228b450886ff116a1d9c459875f11622aa44558b0b0bce1c444e68a31120620ec16e81ab13c20b9c22182e913e61cac1ef872d03ba071c67985c108960994238472d8cf219f451783c118ad1cae20d8fdd038e07763118cf2835702445168de9120600941a98a2b035628746c882c7040a0f540ee8879083610647ee84d90382071c1558092835700945158091145a37a44818adf03561cac1ea8347040a35fc43c472b88323f747cd8141046a21941558878835707040d5841a8df313fc44f8d9102220814526855e8bcf0bf45088091145a1c0c4558b0b10de1c441228a2f073228c437c85e71bd21bb45018c130e4f19e462b46f991562c2c508817f1cc9179e17e8a11012228b438188ab0e22048c4818d51161621bc29585330dda141c06a879303d60a1c14585ec848b048c0488a2d1422240c38183b3076a22ac5858b3d0e3a19ec0bc87911aa214ac1e2853280833ac47018041082e091217ec091145a177438889cd01ca1be4517872b136e3d74455886f0bce03ac17e8399074227cc1798727064628ac0f182011e2e10ec61f42fd812228b437c8a2f0e560bf44db45e7812228b437c8a2f0e5626dc320899f16861be45178091145a1cac4db87110a4e240c1d083b513e61c9c5158f5d116a1d9c0e481a911661d7c5b592310b8205e402a84db0f2220e42f384fa8e571be45178527012228b438889cd12061cac51586330b8a060c45588b111662cf45548b6b0ebe1cb44f982f30e3a1c847ca867b07320ed40bc814100aa1e4444788390e5e267c0e480d90b82380c26d849316b21aac5c3472f81d6449a396ce5103051cae37c8a2f012228b450190c311562cf43938b5113e51c9e072871117ba273237cca310e221be2391c89d00fe0c8c74e80c08857175421547118e2228bc09289f30e2f28c434cc6af0e8e1a6439f471585ca093a388c0911e0228b2386c4c70cdd16f62de821110b91c26417867302ba2442350c5db0cda13b4350882e8df343344e646c78c6247ea34ec5ad11522c0c533893b0931009668c8091145a2c7c01289f3167a2d445174659837a03ec09543f787ee23020d0c3d707360b7c45588a90fc21fe45338e811882355c18488f106ea032c0d0815510761eb4282824e8bf33bc422f860306361f0a2fac5d11731179e01e80d886db037c03f836c8b7708a4658453b86a62d74078877085970b9c1d08d571b960dcc10282ca84370ec439682df0435143691288048907385c80180f70271052e16f893a80db09d4139806d001e1294257814a888b024451686451405107633d814887ef2d9c1f5436781ca2d2c0be42a58636120a12dc5c5093a192211dc3e1048508be1fb82e9065904961cd82e106de02445168125146229bc0bd8cf916c6066420d8419033e19443c683eb11561f843fc8309064a01c40e381c91e2106661cd82e1101e20343f187f906120dcc03882af034a028c0bb836682f70e6c17088cf119a23543f18b670ff21d9c60b83090e020dcc038841b08fa106411d817b054a0664746412587360b841b784450a1a27841eb83eb115622a445a825b03361f845338767182e0c246ab8ff508fa1064432822f0142049420e450d812228b42098f01145d11160488a2d0e0622ac45a8d110ece28bc60c841313c1096e4f988ab1a2228bc45a87671152299c3f0839b012228b41708445082634644f08a2b07ae066c32b8a6b0b4a11f412d84188a131f54169444593e60b841cd88ab0fc20c2445a876711522c0c3fc8a3114de16ec20c841b00e205ec23980a31e29107608282d30fb61e6a209c6c71e510fae0488df286cb02445168b21012228b41b28f0113990d960488a2d16a227cc179870311562c2c1f58a3106ca1c745148679098214ac2e98bb509fe1bc44db8c751a6228ac4f0812914d50fae0488a2d0e0622ac585873507d60bcc27f871d0cf62df41b043eb8e6a0bcc6f4891b06c10d9633d809118fa28b20ebc091145a1c0c4558b3d200e024451687031152299c1da8287120605040eb86f1066e074c1968ff307aa333c51841d792060ed41438149106e0244516870311661d7c4548a6711562c2c43783b108260fac30082e903ae074c60983650659104e2f2852a87d7079c0488a2d0c820a1c48183b5029220dc0488a2d0e0622cc3af88a914ce22ac5858cf30a5a114422586230bf2028419783658826380a1b0ca29004e28e21a2ca191e02) (q (ReplayFast.packedGroup 6 0xd040b18a848217048c7e280f50a4239da039c025005e27341f588a916062d8c45a87670ea216b4459875f14ce22ac3f0890305be052c23e8235028201cc4cf81c901e33bb45014073804a0244516802f139a0fac4548a6714e6081445a876711561f8416f847d183e2c0c0a585a7143a1ce43518b630ea216b404189f31206048c133800301560c0441d8a110b86158c160402f812228b4597802f133e07240488a2d004a240c581807307ca03c45178703115622cc45a8b3d0ebe1d9c0d4810a81e32c0c03983d5010627cc5ae82ff0ef20f040128129005e0bcc39a8ddb01e20d44092853b0ee203940768c7b1a6212fc04386211d7104966ed891b242903c618f834901e206cc63d4073804a16b4017899f01061ce45b1812500e628ba092c1c9012228b401289030e06403434888b3116a0ecc3af8767083e0aac085c4a315aa1c72039c1c9012228b417f871b0e0622cc45a8b6b0ebe1d9c20f841b0556194414187d5100220d41dd805102fe170482584fa805f020c4f982f305fe009439a8091145a048c01789e1025201cc1e0812501ca070c3978ca7145248544db8f5d0ef2260c035903d0b5a153c6ed8a2b0ac6042c2ac4125812228b40128a110e0622a445a8b0314ce1d9c2d685a70e722d8c0738c8301ab04943c6813501aa05fc8f24135814a1182092c795046a38e4159833281cf1bc4073410599062e2c073c50704cd01ce0488a2d004a0bfc4818a2f1bae01cc508870318fa1a441b29223024a1c841d986b480e702445168025005e375c4f08123010627cc17980e5203a43542688ef10e5e26dc22281830b5a153c5ee8a2a80df0e645a1402f812228b40178a2f06a6020c4f98073108a12dc2ee806f136e009448185a718fa1c0c50e88ab116a0b1c59e876707aa40e481086b4805f0d4c04189f300e621140338091145a01bc17983c10d3e1b9c073831f1736284401780c3026a320c32381fd113d01ce0378353010627cc17980250e6a04141e08b2d00e5041603789b7012228b45148f5d11562cf41a9808313e60bcc17f81af024901be193812305fe00940488a2d020a07ec514806f0e0622ac59e81250a4e082a092c125145d01be08281fb14520d4c04189f305e60f0418f8b2d0186284403788ab16163992037c09100de28b2082c35307ee020c4f982f3020a0c72092c2450e41041604189f307320f043908a2e80df1bfc625863100de28aa05ec2f1172e224c6184083812228b409289cd010628bc01283dd06de1cd448180bd14221c0c45588a9116622d42d68b0b0ff22c0c533875f0ece33e42d386a31bb604140a7899f0062278417883531b22066c0e381ab00ca019c25b857703a610641cc831f0cce40120e9c3dd08e6105c3d5814904f63c9a0d5c35305e22e5c44988688337106c20f85c107320e741cf8651063e050406184bd0a65053e1ee89030392315420f85c1073a0e7c328814109f2280a082c091145a009405e870311522c0c67c88b50ece22cc3af85ad115628441ee8903145204140e48c55083e0e741cf82ab0ca205043ea845315aa0b4c320875a820b28a40128735012228b438188a91606376c1ee85a719f2299c2d688ab024a27344cf803113c20bc4088810506a6053c51589270a422d1406e414f86a61cd46ed860703f904166c88205022202445168b7f0a4228ac5d18afe80632d8c17380310006099a05ec083145e02445168125139a00941ee87350a4e1c0c45485ad1606169c5b18ddb017a267c10590b5040e26da05ec8a9160633e445a876711661d7c1ee89030392107c2e082ab04860944501408381223b9c5164025804a28bc1f588ab167a2d44518808313e602861fe8cce810702f405089e1004a28bc0418a290e2227340488a2d1a1e267c3d289b7088a342205ec711139a028407289f3017a341a050c0bd13c200945178091145a1c444e680831452240c5088703115622a45858b3d14ce213481c8b510e421c744f9839907660bcc08280c3063e0c8c0fd836b0246332c29584c1028205e43c880d5014a027c050829d088e053c50e4105812228b46658c82817b020c2e98a2881531744333810906a6147a012c0831452174c0418a29020a0e645188025133e07241f588b50ece0772012ca310e2227340418a290e2e27cc08281ab172e1a7c0cd84b7073202445168903004a278438182e707ae22ac45488b50ff2299c3b38ff506e60dd420d841904f602a43ab4025804a0d4c69980bd01ba147a0d5cb970d3e175422d86030bfa07ec4db8631012228b438088a914ce104c32388f513c1066e37b889d062a2452082cce31461039e1e082f30646039c3338b49074a180a041c10505fa28440488a2d0106267c38188b50ece22cc3af88ab167a2c2c43781c90e2227345188903145e40e40d48b510e421c744f9819b0d5e0154849883913c2380c0eb84510c7e3aba082c091145a020c4cf8703116a1d9c459875f1152299c0e48711139a041417882f313c227cc1eb8d571fea1ffc20f82a701f6170426d85bc820b02445168083133e1c0c45a8767039228c4082839903b904165188091145a04143198d1914550416518872705fa28440488a2d0106267c38188b316d6072438889cd020a078c19180c3025603d464184ff1cee227a082c2fd142202445168703115621bc7528a028107) (ReplayFast.packedGroup 6 0x2ef40ee40e38022012c688879f06b62c1c2208ac701ea03f407189bb1346391450340fd937226847228a0481c700ac08c8f5302361d244b140bf801a00ac08c82e70a2a15841f68ec9167a0044025802b01c502ce010817880c7175c13a847f0b2e3da2015cb2b0022012c00a802b04ae081a02bc07b044e42e201ac6f7041500ae07280fd00ae00ac0b188428057015c0158bfd0bb60e340318675086600d44648e24806b015c5fe838d0bb6018c33a84330952062417981f5006a16641508dda80c7244407e805702b6210a02bc0fd005608240f28bfd05e6018c32f865d07260a7c02b80b308b211740348203031e2afc35986cf0da21b342a0822b0e26098c8c440b38a8a14fc0c784f080c700ac07e81e517fa018c08780bf0a8a0a9c05981cc817f116405f8068854f012c01a8044821f00ac07e81e500c62ff4179803508aa159c08780b0831338f453a410f839a20b4059c72914ca09cc1c94063805603f40f285db006a082405980e90312243403140b3805603f40f280b3086619ac4648544816703f43578035005603f40f285db0cea38f46ed40638372210a01ac0fd0056145401a806302ba0792031c5150ac2253c2189082806b018c28a80fd005600d403482a70166043c0f2c2fb194201ea087c51500c600d403482a717fa176c22c84a905e612041618455001e043c56340b381662ff42ed84a923c500d603185150ac200ac13980350a7e34ec16080bf8dee0bec2199170806b00ac28a856100c600d41e1827300ce02fc7c382fb14ea166205fc02b0a2a15840318035078609cc033838303ca166201ac273071e0e4c37b82fb22e229d421c803480c714542b080fd0056197c81383931222018c46480be85fb19bc52784a9129e01a2168c0b9037103f607e802b1c7a2c3c16842c78a7e254c26a870c81fb00ac07e81e50dee422c17d41e597fa05a41cb40fd805603f40f282c197fa02cc1cb41e583ca03f401580e50dee0bcc17d8677086614fc2b3845516ee2eca0f2c0fd0056232415981e511d216620f2cbad0ce23bc483a86f70bb602cc4bb40fd83ca03f4159c4d5098e19ca07ec02b03ca232407e41e581ca1514375917481fb01a455a802b00d2039437b85d3210216648ba854480570824015838b07122ff40728169016605740da80fd122219cc0f28283896a2364263854483cb2aec0d3402b841200ac5fe85db070e079420580fd0cee10e484141e5802202c6022804a805700445de8209034e039417d80b10056012c14180450ac2102c0f2428385f6039410480df0506030421d81b7053a33b2153c561079902c607282f317fa08246838d0d00fe03040db80b101fa0a9c139837f06710a9e4178673209e3bc207ec0fd206102c6336882f1de2131c2628544805700ac0138209081e40c460585170162012c82c8fa500f61d8c2eb80571b9e01142b091a685431d140e6429d83260f4a141c0e50ace2122137c74b0de5082610480110095091617b8bfd231d0826022820905ee2ff458c42198a2a2a7a105c5db0cc605741ca42098022012c00a8257204a081e469800c83eb14fc278854483c304644fc41dd801a290a004c703003a07c40f481ef089e00242d08038801322a400487870b8a152a004c8b50ece22ac3f0850308f6143c28887d900121e4c2d089fd073631ac18481c9038e035a0cdc3c304e6066a0ebc399035f1b4c57041ab9b1219d4338874109de0fe20cdc2d90541060e90a85e0829f1514104845f0bf648f2094c2f312321a0c2fc866f00da2d7a078c14914ed0246568817881071a0c5da40738d0600be2e986710cde33348724025812228b401789cd010600941f588ab115221bc3f08b030b5a01cc51585ab2432090c3e680f10b8a04a40a782e303d20784830826e829f00940488a2d005e27341f588a914ce04a453989e112062c0c2d680731456486407885c515fe020c4f982f70c6616ac12188b11552053c3c382e50d86280a0a7c903085a0cec1328a1117fa027a09ec4c10bed04a60488a2d00e628ac0788633004a00bc4e683eb11522c0c2d692190b56090c45585a70252000c0038f73060a1e12094c0250b4e1cd46ed8091145a01cc51580f10c66171401789cd07d622a458185ad243216ac12087bd048608d445a876714ce22c455488ab0fc221bc481813d02521d4439c81410c1e0c3410c923105be307c194814b8156099a094c205005e0fac4548b03012200940398a2b243216ac2d6808313e60f5409483e305ee20ac1a78347045a39b209ec6330b8a418408a81f105ca1cdc57d8265084a2e1a078c02507d622a4581808313e61cd45148ddb01e21ce4094812585ee246a078c0251452169c39a8ddb005e27341f588a9160616b40398a2b243216ac1208799046a1f543da88b50ece299c45587e1010627cc39b85d30a4234c44f082df14e6307c549847d042a0b4c0fa841f0616072471c4073804a1cd46ed802500e604a404189f301e204944cf40f18a92009403983e307ca0244516802f139a0fac2d688b316d616ac120879901e23f146a2810681e300940398129010627cc5d48a1080e7009401789cd07d622a458185ad116a1d9c459875f010627cc48187510b4e1ce450e807313c204944cf81c918a6107c1d6865101e20502092c52102220bdc4bd855f090a3594717834f027a))) (q (q (ReplayFast.packedGroup 6 0x56c1758623013228620adc83b0d722a4c288824b104904a63198701115621bc2e285e91152299c16f81e903e220ec35c851108f609940bc923103e500d6006811d0c4e1b6c3578911212602dc343867919b600442e186f50dee176c2eb8663006a05741cb8ef1031e415487c82c501823cb48db411d804e02dc33c8cdb0207009463e832a816f00343ae800d002228d43578cdb12221a1c52080270cf21c7446087e3118e1d9c08180b70b8a28ec2e18aa10c4e1b64031c06317be003a081c173004e009427f90930206026c17980350df5026e00689e70a1e144428186f1121e2c1404d4103801a279c28785110a061bc448783991de2026e4e988bf013617fc0f481f1039211ec42f40b7801a336c5208027004a004433c871d1176205446087eb146a1a1c48886af17f20b7484989e705be274c77881030cc602da081c395029a15cc24f80350ced02de17a8a09152a285a041c095203901b651e89e906e228da008c15b016e048c34c811d04ea1abc34180110106174c3378027004a01b4200800f095e01ec072870311562c2c1f88de115ba0012036c00d02b602dc08e86af0d06174c337806d0106040c8b586030caa255c2338b5f06323bc41df831b098e3efc094856882071abc34185d30cde009c7ff88d8816f0034357868302b6174c55a8083016e03942b682fd020502de35785d30d0619bc0ad8699023a01b413a80270b261d0c200837f070e003c0e78b7d095e129405b81950a19056e2e986af0d0619bc08e8ccd02d618c435785d30d0619bc0418ccd002204748728747004e00940a1c3f1026f1bfc4558b3d16a2379a041c0830d5e1a0c08e85d30cde04dc0138743028623645e941438d5e1d0c341811d0ba619bc09b84ed20462cd48998bd2826f2a8413a814281071a0c35785d30e7a1d1c337811d004e1d0c7ec808307fa10041c5837f070e003c0e78521013212bc27684a50abe164c2868f830329020e35787431fb21a0c2e9866f023a1edc3018e7906c644ca008c00d0d5e051400889a503921a0c2e9873d0cde04dc04186e50c8e10d41b1856f0a42155a041c00d0d5e174c39e87471482047415b828d05b61d0c04183d5160a353209bc0270986139c36e8137096900460088145801a1d72008c11b0ba61abc341866f0e8600447ec81e10802050e0078521095e13b4796855e80230034357874306de408c5588a410742279c17383d5004e00945048123121e1c8446088bb0fd61fdc1b9826b0992047451a9175152a285c2b190d50ab2274c07a8b7b002222fc51d84d3137904763418478823700343578027004a258c3a38a410e86424c71389f9142e0e84390850311821fac295844117a60e1208cc7470d5e00343a1909307aa011602289f8822f19c4036866e821b036c06040fd8bb63e9469c40ef810206dc2c186d70181038e0408b4d19ba176c0b440d18a5614b40678622817f00343978ca6812b4354268872f198e42d4778904080bf0ff45ad404b805647e43818045801a26941198a40805727144fd8f0103c100564d480151c4e27aa00aca451352077400a8a390056275c16f804911561f8402280c301d20a04185830911d227040f183990e66066c5324045948a26a43e08bab0089012638181dc808b29144d487c114ca158c48e81a3008a10dc11c4045948a26a43e081a30b1e0054231402b802a0c9c179901d21aa0f0439780eb0b0e163c53285910b2a48548ed8379130601ac0d3816d11b21c2200ac0150782070a00ac1dd064e158c28a89d705be1c0c45587e10056030c7558014805700342b185150f82068c2c7859108ba0bec79690ef0182058c0c68145028646d412e9050802b030c0748b490e6614f404a82590bf900462e2839b07ae307c28d87ed038e1f8441d86b90a2217fa006c05f239200ac08c8049008e0034008804b002a00ac08c8049017e272468883dd101a16846218ea10b4e0094022851d1dee159413440bf80be193402480bf04de06047ab40bf801a00ac008804b0fae011202fc02b0022012c02480bf177a0034071819d01de017c60e80450ac234540688a7081df012c57785610089038e5de804901c502fe008804b002a01244e48117005604645a888c10fc61bf401285a103ba03bc022811b0e923d5c05f40ef8022012c08b801501de15946f040ef8e9200440258015005604642f18fad08d2284a058c027004901260778049022e0094008804b002a011450a80fd1d8e0432024c011009603bc08e80b1009202fa08ec0ef06be02fc022411b80960054015811923621132087c6f709b903be008811d0095038e01580ee817f255c01581190022012c00a80e30ca602fc50a89bb0ac2178c00691c3021e017c1738d150eea263c4e884a71345043e00a8a150ac200ac42b8ba113a20cd488540bf8022012c07e80e30ca600ac08c85610bc62ce40238355017d03f600a8549005604644d989ff0c7a2d4446088c70f421fbc413876723a6017c42b899b007a13dc0df82d481c70044025801512ae00ac08c80e3136628544ff8a1316a223043d087e30fde248c8e989c900be062c1aa8303133603d472240e381c6086407e8b370e9202fe05f805e81fb038c1aa805f177a02fa071c02b01c62ef466240e3805604640718b370e92011a071c02b023200440258d110fda1bf4071805f0ffa) (ReplayFast.packedGroup 6 0x2d441da8149106e02244f7850319ee38ac00240898022336c01a804b004e00940318703115621bc59e89050c662edc38e867b0e420ed433e81eb0f26052441b8b510b8a22cc3af8b6b11622aa417f852700da265c0e480d90d1a168c70185c109262d64121406d8056004480e90d509a21042031c1ed146d017e013802500be018c03681ed06a22c7c59e890516a2171456489ee80db28dc50c850319ee282a02fc22d004e0094246891313f628dc51e89d505c20e6c31985c51e961c0445588b510de1f843fc883b0d721d9c8308c170a0614440f4847b04961f3c3ec878d055a31ac0e4815080970034022822d006a336c0088027004a290451a804b160a2cec406805f12c6046c08c405f801a2c1439088c10fc6274c51d85c5121e279c16f8cab0f1607a40f8809b08f6071c42f404b801a009c66d8a41002228d402286af004a012c4fc8b510742230445d88c70fd61fdc3b38a09152a285c031807513ce0f5c4c7837300be2692031c515004e0d441788bfd231e01fc0608349063e06d4867404b801a282400686af2126279c01a874307aa0bfc0138cdb148228ec0088a35121e0114116802500960ed41d9806d142e140c10e867b00c501b60068cdb1482009c0128011008a28d4357802b0a42424c3a183d5006a012c1d983b5073228ec31a89e70dd20bcc2e2890f05ea2ff403f872f06461a848cf831f134a078c12986730dca0e2c27a80c119c203d4431861f0fde311c48f80b3065d012e025872080c7171431a916f22760ba4300404b801a23043f582f31a9a07244d2835d14122a5450b8cc7012a36f42b182a4808b1abc3a1800d008a022401586af006a004401383ff1a7e0aec89b85db096a130c32d86e4808b003401a80110cb61abc022804b0056009c0318e7300ce130c45140638d5e00d401586610cdd012e00680350056004435784ed09d2196c33986e5051a1aea022c00d0d5e1d0c1ea803519b60044031804521261ba429085570abe03d402586f70bb646b479691ab017617c42b78c850139012e01586af0cde2ad402540458d5e1d0c02284070a42348a022c6af0e8600d466d80110a4201142af404b89ce1aea022c3d501ea044419f8343008a2aac8fc906500da012c5a189fa80db2aac4558b3d079e22cc5b58399063e07248e34063801a00d4008865a80971bfc68488b51256204a01ac02b0d5e009c01a847f00962a8485180632126346c19e404b828a336c01383f100561abc01a85d7022e11fc17c804b0c62193c7a0833d044e01bc5c0404b8be6189201ac02b05f21abc2eb867119b6009c01280350aee0afc0338e7317ce18c432782270096050c0a2404b8a423f8c3a14035801a00ac17c85d719b600440138025067a1b241a6843909da18c4244804b148228d44fc8a09137a2d4446087eb0fc62a544918a17006a274a025c04b0dfe22ac59e91d1113a02645a8914b13de27b46658cf68097009c01289fb146e282c4df90c311562c2c3f0804d1246275401ac89d013100ae0138689006a00ac67286d90b2e0d342bb8abe805700340138cdb0cf200ac081875c8057003401a891102e61a24343867919b600443578027004a012c05b802b148228d44fc8a3b0e3a0e842e288c11176231c3f187f70ece046c03a89e70ede0f5c281809b06e6285c02fd0d504d645d2015c12302e6009c012802b18fa244c4fd8a37147a27a402f806d1896186c29385110a1e22ac22082e70fc243544ea839b0bfd017e4fd8a190a0601b2015c111023a3f9440582dd02e203a40158027004a2abc12f805f0b8a28da074c56301d222f208ec111004e36442bb86771ce60a4a05bc00d009600d448881730cf2336c00886af004e009406d8d47023a244c52089fb146e28f449589a70e0622ac45988b5016e2c2c3af876705e2045404c804d0b8248c42cf80f0823b004466d8679006a1abc06d89630e3a23045b387030231036e01380251fa6011438188ab115222cc45a8b3d14ce2dac3b3871d0ec227ec51b8a3d13d224ac2a981150c66171410a82e71832056c57c40b7915622d459e87670e1645da025c6af00961cf2022c00d0089017e5288d090a062862025c00d0d5e336c48880350dea1bdc2ed804b0cf2004405b874307aa408c8c783170ab2036c060814d030a061c2a2856f1126046c7f2805f155e47d45f140db801a1ee406d856e809733f40ac874301820f5406d80e1009502de00686db0db2198c2ed86f70dea170c01a8689122219e466d80110d5e009c012800f016e29044fd8a37147a18cc08e89e914d20f5c1738701115622a443787f91076299c82e85e90a06154c7fa844103c6286410280f50f721c8c13081a306d104760068a410806463c16b8201023a0b1205bc00d001e198c2ed86f70dea00d434489110cf20044357871d11822d9c05b8403231e0b5c1008aab146a28ec4de8637185e274c08ec0e10646061406040b7801a009c01286790e3a231c3b388c10fc622ec2ed86f70dea170c0b980b7146a27e43b789e7013641fc4c780e1029a214c4d240b78cf231f201ac679016e31f401a40638bae018a01ac11d0c4e1b64357891121262a8405b81730cf2336c0088027146e27a401a816b00c628f20b5c9130a92009c01285c50c661c0445588a9116a21bc53387670bd2417409489d505e61d0c1ea822f04fa)) (q (ReplayFast.packedGroup 6 0x81e2e9884a84072a2c059420188ee023a0fec2c50165068e0d18c3c801b148400641f58caa41420a7c299029d07ce1a1821e83db18cc57c40d38036034a0eac35303f9073e00f8448803b007430041cd80ce476a05ec353017902a644e80a88323174c0c841c385ee0fe20cac357032906fe5f280be835b0aa40ee4039802200e20d2cdc30165068e6e281dc833b22bc05f4195822214840ca419b8afe00920cad08d168a05c20c6c583004904362af84e909150036796810c80130034004410b801a042a0c5c00d0d490626006836c830700341a24181801a07520bec00d0f4d05ce006854682db00348d5416b801a126a03ac00d00e9056e0068e7682b3003429b4151801a1ada01cc00d0071050e006859a827b00342564137801a4922094c00d1649047600685f0823700348f64119801a2c12081c00d193103f60068a6881df00346534097801a025a074c00d1df5038e006836a81b700344de40bf801a243a05dc00d13cd02de006874c8167003452040ad801a2822050c00d0ad902760068a22813300342b7408f801a285a03dc00d13a5017e00689a48097003451d4045801a28d201ac00d0cb5009e2eb8660803300340a28a41002207742d080250a3a006435188430d6e2b140b383d50b0615f418784ab0cd62b6c6908b04803300340088a41142e05140ee85a1004a16b42d58019118222ec46387eb0fc61fbc3fb8767004e27e435b83dd074200d4025814d0089012e00689f90a3a0dd41bb86f100ea0bbc17682af0a562b9429b844b1469011600681dd13f20f7428e8a41169a160c291857d0956227456d806901c2023c67e918f001e279c20482ca806b003452089f9074200440ee83dd0b420c944e94027808a1da401a802715b60a7429182fb0721009e3b4803515b60a7429182fb004d011628e82f30ed22b6c01a8583095648dc7788026806b058407e8168804f2d3424a852301de003a00cc00d002207742d08025028a29044878bbb16a21c844e981e107660bcc3b4852515b628d480384a30546038c0078ac502ce06b407740118022336c01a80450032051439a8d75004e009402f804b0655017e00f8907121623ec47f86332089012e6f08dfd0b3a167c67b8a210c66312c5a18cf3115622cc1da83b308a600143af80f119c100ae2b981a50159006601a80450056336c00886af00be108c2ed851923fa051401383f1004e009403d8019009501ee0138dfc8033009c01287350c6617146258b4311560ed41d9886f167a2edc38e807b003219ec699889702f20b1c04e8021013101ee4558b3d1776378a02fc00d004e0094022805f0b3a288a02fc05f004e009466d804506563c046f1405f804e00940088cdb006a0114025802b0d5e227402f814500f61cbc557839916860caa03dc027004a336c0088045006a012c0a282ff0a4e01ec1f8409b894215ca03dc59d11fe287c302899d0c66312c0e48b43116222cc91885a30b3e0ed41d98aa916d61d7c0bc81410b821e4411a80f101b201b62498b5880bf00343ae802707e20034832889d004e00945a1839900be01b403f91ab03060c8a036d065026d018e072807f0135017e44e80eb165a02fc90a86710ce61bd41418201094a10ec46f404b8b3a2882022c0350056336c00886af008a012c02f806305e601ec03680a117fa01fc4d18a07147a1c0c0e488c5168622cc1cc875f233e0c7c19185c104a634aa03dc6af0056017c29080b300f6176c8fe848081671ba43a1407b801a148403d84e90aae157c796856e80f7009c66d8593008a017c0318cb30d5e00ac290801100f602cc03480e11de20bcc8a0831f233e094c37240b3894a119426b40a180be018c17986af0a422a840088bfd00fe026c050854508c63a0c8ba84cb04ea003c05b87428143017c05080110d5e00ac290806305e62ff403f8cdb013602740258aaf006a01b438088ab10de2edc17a85c3008a32cc550873507461d0c00783d509b202cc26384cd056602de279838b0aa902ce38088b50ece22cc3af88a914ce22c455488ab167a21bc04f82f31de201a48a0831f233e05cc0ae81e304a6030437280f509ea0ccc10a8217016617ac05b8115027a2be205bc7210e3a0ecc33d801902f2225c12786ab0f7d02ce8e685c0813705f48a7854280c7017c050804b008a08b42a4803519b60044013802500c62c7c59e91a901362eec4e8409b967a1c743908b3d10de009c01287350762445c1da83b311d63fc433d8633003205e444b809905d20084300891f138d026631987011152299c4588aa91076195c23d8089842a35ec57f84e30d55018e4898a37147a27a44ea86330b8a0b7c38088ab115222d443787e110761ae4533876720c2144403183af025217dc91884c10bd607a413281f280c7144428182df0c5207a423d87d918d6071c0e485fe80bf012c022803519b60044013802500be018c60e848d122627ec51b8a3d13d2350c4ea839b0c6617143808629115622a40f487f91076299c23d83730cae41ea031c0890022336c01a80450096017c013802500c61c0c455886f167a24143198bb70b8a22d43b388a914ce08b435789fb13d2350c173832d1076195c10a850308f628643ec806d01b624ac7ee8a548113004466d80350096009c01280630e0622ac4378b3d120a18cc5db88b30ebe1c74390867d0cf6) (ReplayFast.packedGroup 6 0x540ee85a10026005403d802903c20e6c17080090ba61a2c0ee8233043201e42e78d5f05ae117402b8aeb01b6012c1ee812905061fb435187f920f9015e2e981f502be097a014c01501be077200ac011002a021c004806b002600a42d08a0d13fa459c51f865516da22ac3f08133182d00a600a80870012004c38188ab00521f844fe9167182e19540994029802601ac00a82330432002434a87330052086412f8261030a419a014c70311561fe402b40158052021c03580090e360b2c28a8703116222a44598aa914ce2dac06f8917141a28fc00a86390392167c2e98d3113d60b7c32b80f300b6090403b919d049d03ce06280f70255037e2d0802881430b8c38a40878026275c2d080870012004c34a806b04661ccc1cc821913ae27141ee89d1138e18e4383899312be097c13085630f8244740d984350ab9021e009850b00530864014406b80123b040f1808700d601e43e88b1280d70024323869504fa3b0443880130bea41d417d873314ca09d414a828f107e1b540358d67034e01f2043c0090026275c2d080798c8e1a5443885d104660864399892f030a097a004c0110011016e1f080fb183d015e4af8fb504be0f7465b402984661a14399813920e9002607280130052015c03c89d703ba291c4fe8a39009222ac3f08c170012016a031c19500bd015e01480130e36018c03c89d703ba005451c8a0d0e0618fc4588aa90b3e1a1402b8d310f6209142e18a3f0b46157c235861116b2211a02bc1dd141a1c0c2cf88a914ce22ac3f08a39122e27ac16f8fd700ae28fc2e2865724621c0c455886f0246168c121883d02921a0406680870261015e35685d7007211fc02b4087918a03ca03cc5a100c700a4009805b8466016c12f82610ac62ddc74181728053004c0148063010e275c0ee8a4713fa28e4381839b1156002403c40878b42018e119802900261a143998d5f010e0f2c14880630a8a14fc13080a1044e037a014c0290d0a1ccc83a82cb0273087c012811f8582059c4214087831e0614042c5451d060092031ce831fbe19d202dc2191d2e0982009d0cd0025009e2ce8a268027004c5cb858f004e4074165805a804f018c0098085010e145417883c907822ff403f86fb231e009c0604087810a004c5cb85150b1e0a92042c013172e163c050836680c7433400983c1044a2e5c2c7813f0732053c03185a1147226a40d6870680c7004c5cb805b8b1e08641524013a19a21f4532829901ca163c2c8823300260b2c86a856308c61c3c17e401390fa299407285910466047c009805b05e20c8c17a8bfd051e463c0608063004f05bc2af8087004d018e178806b03861a84163405b90fa047c009859105322994119814f05f205b411282dd113a0bf4042819700b61c0c45488b3116a299c5b5875f0ece16843b08a0d135227ac51f89fd19c2195c2cf82510485016e44e86ad090a016a009ca650d260a64072858f0142150c0318fdf1d06004c8b88ba522a9047e072807f0bb634cc43e802900fe108c29c80c3053208cc0a78139026100a61658232802708cc532859105fa074414c8029023e102400981b885fb176c4218a79200a12bc138800e85f30a642c782f914c904e667d848500fd04c638188b316d61d843af85a10b46167c2e48a39135227ac51f81c919c204ac09880f7092604e457f416d82da0c8a17cc2f3228205b60fb816c859716742d08a2682fb0bcc8a0872f0cfd053e0a7869b05961ca409f90cd03ba05f416dc5a7013905f60ee82f10a2a2ff403f85451d0605f2165d0cd0d0a0774165873285af1dec2a242d597fa01fc191414fa19a07740a782cb01d61f040a2414fa19a046c0ee868500be053c165c5a1046500a634d872914ca0bcc65980ef005205b20a7c5a7013a14545cd923d0e6601d40f0839918aa20343fc83750b42053410f8024827f1a2c0a783c1172e1af409f8366858f210c82d42c58b46090a11dc3df04750b0e37b85db0d7d0b0615f8168836b06d40cd42bf844e176c337428587e61a9c10b82848567087415942bb890e2d4a15bc6f70bb605a41ca424f9af60adc2e5824e856f35ec3098611042e11ba153c5d70d820a9a154c2a90cdd0ace15685db0eb10ab63378ab50553087c03442a7845619ba152c21f04c10a860b08024853f05a412f429d83660d3a131c3531089028e0518530831305c40c491dc801b435422e889d0a2a158c86a8f7f09a2098c0c3800c85270c7c19181fb01c50a363a38313087a338a141c0db0e6a02ec08d820f191a02ea13ec5d508ba17f213ac5d10c96367a137c21d18e909ae215807e838316b45b18242821f071c0e080928213176417883530212423408742038406269a087c5d1021d008e31f802284d308ac130403b85be00ea0fcc35103f100de31b803680571bc4015410188ea0402103c6b1040d053e072814e83e70cfc0f940a98baa02a2131c5710b31004e2b8801282df15c40b740258b020092130c57b0049097e2be802484bb464c012416982d200920afc15f004909662c2802484af162401242538b1a0092125c579004905860b0802482cf059c01242398aea0092119c587004908be2c58024845712c401242278966009210fc4ab004902060408024843b147401242198a2e009200dc01b084d00de003803680b71bdc02d420b959e0ca2104c5ef0d1d)))) (q (q (ReplayFast.packedGroup 6 0x8bc0348279013e2e1c2708421046a02f441e883500a2071c3408c131c05027e272884680cb1a1403280f30d4608140c0401d943628e40d686ff116a1d9c51f8115010e27f408782ff11622aa44558b0b122e1a1438d809f03022e1c102846b09c203cc129822f00d2041c05e820d04260072083c1970b520bf4513821d21f903ce342923d020e019410f81b51085027e17880f3035a1bfc45a8767147e1a8c15f806504a608bc3948069013e0aac20f81c913520d4c3bb831c813f139417f86ff11622aa448b812b0d5616a44488a27029202d491889a880b7004c043800900b60f748c083e507ce23cc4f7809f138a1c0c0d988ab13ee2c2c3f0813f0b8a18cc38188b1155222ac437849d060a05941208301014207c4247409f87ba021c033809f13ed041e1788685247a019410f8843053a066a05ec253045e4904095409f85e20f5439b8fb510f2087410286fb020e0d3a02dc013010e068402d809f0e0622ac45488b50fc21fe45818767017a16b41f7810f16c607043e680df139e067608a812a817b1c0c45a876711522c0c45589f5138a23cc08a87510c660c145b185ad24320c0204fc05b0342004c17882ff0c0e021c3428703115622c445488b516161fe45548b030ece02f467c85ad021e0fbc5b185a70d46090c03282bf0f56094c117806904f204ac4838a1f043a1bec8c7809f0b86157c086815504da11ac176837b03b21854318823d20c904ae11a878d0e0622ac585819d0c660af40a08a9d24620f1205ec0bd13e9041e2ed918e817b22d43b381150c6623cc4598b6b11522c0c4588aa9064e1ce45b185ad0b4e48643518fb5046a090415f80b50f32265c04f81c92462041c20d812b02fe050202dc1a10026021c05e8703115622a43f087f9160606cc4e889f70736016a0d9c6850d5a0afc0b88081151d02f600980870d0a019c4fb8703115222d4581876719f22d8c2d691010d4616ec03282ab045e107c0e489a3017a0752033c6850d5a175c439866f0472019691e8065029e1bd403341a18026021c0048a1313de05bc50a863311f6312c45588b1115222d43f087f915522c0c3b385ab0b4e16b490c8077141e090c3e980df139202d44cd818f98aa48c4317416f8d0a1ab42eb84b90cde011c10f8873047248f2043c685023e021c098c22f010204e2043c40505ee41d41c8839501020fec139800f00d208ac12982a08087053c12f803b84a601a2009c0090e36004c48b8a1b147227ac0d68703115622a445a8b0b14ce1d9c0438a3f0b8a00ec11289fd022a0ae48e98215021e068400ec0431bd20072087c1c7073e106a00ec01d0bee07b2021c5c5066e156c44281ed15f6114c340403b8b8a1c0c45581ad122e1c6c0b989d705be0c14528803b067608ec27084e519d100ee16f87031152299c196821515260cbc32b803b115621bc3f09061161604fc2e288b30ebe2dac4588829088629442b5833b007e17dc56a879700861d4a043c039002a06fc8b340138012043c0438013044a05bc60e87031152299c58188ab0ff21f8409891bd0b5a2d8c0c786a7048606cc3e681d101be20ec4e18497065905962e286330e0622ac2d5830514a20cec12140ab8b5616b410880770f361f7403581c91c72320a009c0870012043c38188a9160622ac3f08b0b026216b405580131b2e0f941f1894b0b56090412189e3027e18cc2e2830506760c0441d81f102ca0282009c6850e721a8c15f801304a608bc03482ad20ea09cc15b40ab8e0622a458185ad116a1d9c53381311426277450a8719139218cc1f185a7243204542d582df183e1d445288739038202ac0a4923104cd021e0878703116a1d9c4548a671606181c0df8225183a46f42d68499056a0aac04341bf8d0a1ab42eb82bf055a094c009415f8b5616b40af410f8e0622ac4548b03001200540b9816f044a063c0d991bd03a21a142d39219038206fc35182bf113a16ac2d68229104608d43ea883b09fe053c91e825300d209e410089e311de1c0c19d88b1116a2aa43b38037021e26b201bc03703ce3fda087c279045a07dc035885908a6043a100c5ad0b56486411a87d50b4e1c0c53588a9116a0b4c5338767083e072401841d18b8a182c30489e319ae355a0dfc6f105ce0bbc17689e311de0994319844b19e506ce4ec89f511e61c0c31985c5115622a41428b0b14ce16ac2d68241032a294424b8ff2832b1bc47f08020831f27944fb870305ce1a720b7c9dd142a08041f188ab115222d45818a670ece27bc30c91d30b4e0fbc2d684e5006208d40b741738d0a047c1e08b9b105e094c1179224802b1a1435685d7054e3ef415f8671043e22745cb923d04a6092c00a82ad051e09c42048323001e03748d682d082df07243ea806a80c701ec0ee83dd008e377c03140b5843a02d20b6c5070a0a22c455488ab10de0504045881d066e2b2c01b416588962bea0afc077021e1f7403540b59b22044405a415b915622a45818a671c2e00c407a812302b5053e11782a4827f3aec89a41338d1619c433788db2266049a098c1bf11d503de5aa88fe81e7366c129822f172e2c5206fc2e107363d3460b40878832270c1cd89d880f3193c21f406b883e3fa420d406791d20054033923c80b70c9467c405790de2c2c41d8165159500a62818de8802b23a4154401381020a7a004c009051a) (q (ReplayFast.packedGroup 6 0x2aa463185c5093a16b4121878f116a1d9c45587e110de149c00183ad03e2418411b808d05ca365459340038c661c044548b0311622aa463185c5093a16b4121878f11561f8429381492462028400180d700b9028600089a70a9218cc38088a9160622c45548c630b8a1274121878f0482299c45988ab0a4e028437880a7050204b41f187390296307a096c00113d23b6409640a180020524437883b05be0b9405089e90412073c59a84bb08d610ba097c633192904ae15a82170301049e33d8cb4824309643438138823f08ac0c641118c661c044548b0311622aa463188ab244217144378b3d01be22d43b38111033e0f9c91183bd00d5044631981079722096a06fc67d0e3e0a1c2f440ab860e2e440a040998022026204fc00113f645f406f409b94ce0a2204cc001013e02645228a39141a430c455886f167a1f841dc80390002291451c83b70c7e245c4e081ef200e247c0bc80a122290266000809f0132000404d809f0c9e02ac05b85d70d5a032c33c8c58819714bc37040ab8002026c327809f1416430c4548a6709720d344f4820514e5014e000891313f645f4170839b02f633e45b181990a262d5c20d82ab0ca21f54169804f00a611f478981d281370004055809f0c0e00fc0658a371372041c52e88c1118e1f8c5b387670e02044408a809b13c504561f1821a822327d48c08e34820f000405b80f28197000404f80b701963164079c6790bae1ab4338866f199a153421f40cb800202ac023803f0432027c0d289bf22f627ec38088ab10de1f84069810703fa39c437784410616032c07941078002011c4fd803f0cf203ce2eb86ad08fe0ab412b806481a7000488240cb8186244412b8544815702ac05ec5a1007102ae04f80ab0226000464a8a368157027c2d08001148a27046898f5c813f027c4eb89cf0a16252c05e80011386273c47589d50e0222ac4549223167a2c0c7ca873916c602aa05ec63f138d02ae65a86a3007e08645338b030c0e19e433d85d70282223c35482a31276307415682570075027e25c89d7007e33142d0809b84321ec201fc0010032000404d8001007e015e51b8f01139d00fe04f870311562cf45dd80010e0622c441488ab0fc22c2c43789131416072c31f813f060a00fc0118de900ae1bbc2e38fd701a5027e000801113aa23ac4eb89c70e0631f431f845119ee22ac45888a90b5a19f433d8b430dda1bc4283850516162aa45818a671fee14cc2d5817f0c92052404589d1048626ac49d84b91385026e0c189c881333c0451b408782c2244408f407180e21bfa03ac001017622fc0594071800a22aa033c6430159019610e803a80b714540904043844e063201dc26904be059c00740298a9222a45818a5f07da056a00ec5031b39000600880008017167c16240098a062c2c295844b0a5a2b74014881710760b9c0ca87ad10620d6404d40018002004c021803b00021a14004870311562c2c0058a1b0a0614ac220801d0ba617f4093865511b6459c0dd813310321b4c09781c2808700040098001001600ec17880430b3a246c513404380020024005801c8077000400980430076174c00080090016286c4f589d70a061c0c4558b0b0fc214ac220812722d6078c32a8cab03ae04ca021c001002600ec5b080010d0a00240058a1b13d627042818703115622c45858b4f155214ac2d18441024e22948b581e3147e18c41078a0d15c608fc24882cf013e185a01dc0010012004c2d0801d943628e42818cf71419004e2d081dc80171684000c00900260004043800b0076011c00e403b810e00ea00ec0130002021c00e9147043a2df200ec0870ba61a140b882bf044e1acc33a8ba5070206bc5e740018026002400e800b008601ec0ee81e100760002021c0090026007400580430076011a021cc1d044a00244fe89d90e0622a45338ff3040a16e44fb8a6b135e00ee32a8bc4802b1c0c45a87670b5616b424b80aa8017174c342800b0322347410f9133247a21ac01d40138026077400a808703c20f74004808f008601ec6ef805f008a05142d585ad043a04442af813d015a021c0f0839b05c207741ee805b009610d431a818d029a45bc58880710a0a141c35387fb02b207a46cc405b810e05bc0f0404380260054004806705e21a140a2805b043a2e5c91e86fb04a6176c8c780690ab23dbc0ea8098803b1a1409880810085005600980bb002a01ec16f811b008a002404781dd017e05142d585ad00b60874032804b0b8a010c0f0818b073600743fd880f119e0dcc20c8cf9055e09ec328850880871a1408f907500860634139822710fd019634286ad0bae06fc338866f03c23334023864f04421b9416c827680b7051410e814e802b004c0ee817303c2011400a804b0b8a01d417f80bb0236002404780bf0d0a05142d585ad043a053c91e825300d209e400e87fb101e218c467810f07de171411a82430f1a1eac3e6814108a63d14283849702aa01641bd87ed1dfe21bc58585ed057a222456a401d8fde1e2c24b82b88027004c04380090e36016c48b8a1b147227f40d6816f0dfe28fc45588b110de2c2c3f08829003a291c4eb8fd71d020e6c18480cb0ad617dc6f4803f1419007602d80091436004c04389fd02de007404389fd07b20f6c17f8a39035a1bfc459875f11622aa4455886f147e171438d806504a6) (ReplayFast.packedGroup 6 0x299c4588aa9167a00c40228a3f13d60d844e081a30b8a0b9c0938eb70e76323c549814909c60fa2022d065155622ac4378bb71152299c58188b11552011451989b90192278a022cb3d04aa01144f281271d6e16b4173893b0b56024a022cb3d04aa0112018d065155622ac4378bb711522c0c4588aa913ee27f44d789f50e76013a016c13301ae017406680990262053431985c505ce0a1438088ab11521fe45818a670b421ce45b185ad00b2385c03b82110062120c3e987af053600b477f8afa80a708b40298c291a11022604485a11471022638088ab10de2edc4548a6711622aa45a183a90756168451f89eb0b8a0b9c093812b107605e40d8847b112e0222031c0970266035c02e80cd013217143198701116222a445a8aa916061d9c24e8c630b5a090c031807b031e04b204bc063011f419455588ab11622aa44548b031a1221bc5db8b3d13ee27f44fa8c6324423e54251407b83aa000a031c00306a20bc428a8bfd0df601fc161918f03f203040c280a080a727dc47989fd022227d2028c2ff0005011e10e87b0808b2cf475b85ad04b5000e0088002802f0fec00b403b93ee3d544d740158c7618e44d84003807607742d0803b03ba01ec05980150c0e000c2ee8045011e2eec46088c70fc61d9c08a80bb028a018c04b81e0808b00ec0ee807b0166000c00a821900a2078418880bb05be22840f18e78807701142d0803b008a02dc00a80ad008e169c0534047802a02dc02380ad025e08b4029870311522c0c2d6810711662dac5338549043a1ec40b2813116c61ce416f8d450216099a056c70311561b7c03cc8ab167a012e03c871c808f005401c8003002a21c42e881f504ae08641168047025e014c0b0825e808f000c38188a91606010c246403b8006005411888db1cf1005601d8019008a00ec00a8047009604fc2d080d3015a025e0438096815b059408e4097843a047c04b40158076006400a8045819a3c044eb401580760114023804b01ae034c2d080b7045a000c04382070e0622a458192190b4204bc0998a670a92025c0b2813105be0cb400a8c1e812f0bdc2028065001e04e41fd839080971c0c459875f11522c0c4558b3d1616000c2ee8c7d0f1216b439085ab0516344c4e89039243208d435a878d09822b54295853303920f12023c16f13910116116870311562cf404b85a123a2014a01dc003008a02cc03d81dd009602b406d804703c202dc05f80bb001a027403986b10d6604dc2ce803a817f083c30e40ad83ba014404f81e080a302cc68888cd0b4e0142022c045015a28fc06689d713820ec40ba40ad808a011c00180ad0e0622a45818043816e039403986a30e7216841ea808700860792056c05d239e27dc0ba89ae80cf095c0344045808a44fc38188ab167a019c5dd80cc80cf011438188a9160602dc0018067013f1954341878304fa0bea033d1bf0d4601ca022c0b70006195403389c713a22db44558b3d008a025e8e8812e80cf000c05b86551e02033406b80c516da22ac45487e10ff22c0c2d592190b5a01dc3e9809f008b45ac22f845d05f6145432a85d30d06032c0fa884302ba1ee43b5403f84ae0964034400d85ee14545be40038022000c022800d007e077403d86070c6202cc1a68067040a025c30e80ba80f319e403a403b81ca0bdc09080871f0e0e440348193007500fe0258635015900360018145000601ec01f88cd001900fe68880b2801b000c05b800d0a92077403d8045007e01440f080b300ea19e461780db0c9e12e41a680bb040a187203ac6ad0bae11fc33780cb199a01e2028c5ad01660b846888cf907ba1fb440684e51d3e1f2c074813504cd003600181dd008a00fc293804b00a202cc08c807b198214540ee80b30b5616b40068c2f14ba0ac406d88c1118e07c4644876718c608d43ea82d318d640a40e483d50236017c17b9052801b077405980bf0cfa19ec2d08121010e097c0c68257044e08ac5dd806905f623044638f8719121d9c1ea813718c601d40af4001800200320b8c001040500660008018809b0004026416f8002060a0b3c00112550596000897282a300040a8415b800219a20acc001039505560009164829f00045fd411d8002047207ec00101f905360009182829700048be41438002446209fc001221d04f600081a4827300046db41338002244a05bc001016d04c600089e881670004059412f80022752096c001134d041e0008a1881af000451e40cd80022912062c0011415029e0008a24814300041e84099800228da046c001137d017600089fa80a300042e2807b016602fc0f082e11a220e9c43d88cd093a318c2d6824100ee090c3c887d300a2017438f81430562230445d8eff0f161fdc8448177014d01761d382e10cfa015c1dc88bb18fe229c3fb81770389014600080b300f607841d380bf00a2015c38f81430562230406281f10c3e082202bc67d083901461d382e1019a31fa001c00100ae004404c800313a22c7c0008d111479000e0008099007e18cc38088ab10de2cf45db800306fa2912001c0010c661c044548b0311622aa44558b3d10de171400189d501be013e2d68106800704bc027800301a5013e319870111522c0c4588aa918c6171424e85ad046a1f54121883d116a1d9c455886f009e01441d781c718d61a0465140038c661c044548b031162))) (q (q (ReplayFast.packedGroup 6 0x1a0c5a183990063000c10e80b705e6174c043805d035619ac0c640278006012400482f30046009401e82630d2e01c422b8027006101c6001835300120bcc50d8b4307320c7c06181d503fd01662e88631009b013c341805880931684023403b8076000a023c0030046002401dc0811a1900c6001826301521eec12c85f8804b000c1ae81fb0b7e00c2011c03b004a023404c813d1eba22ac45888a9116a2c2c55487670092014408380c514ce2c0c0668123009a16b402381650262169c5b1873901aa039c0114047801201c402380d280e302440014049800600940758099007602347ae88a916060334004804902ca16842d38739014e1a8c80e856304ae09641598ef102f9012600180eb00120bcc1a98926808328542db8092804b00ec0918009016e044c0128041196a012433c80711435010601d8113016e002437f88ab167a012c001803b006a010405b800905e640341cc8c97242a0e3c3a08983034e2152020c003022601bc3dd40258076044c01286ff115622c4459886f16162cf45a7875f008201e401d8113012d01060918a3900822702012c003001203ac10c80a1203a040c741808700490286001825704b201a404381cc8083049c48b8a1b02b63e545a1903900ae05043b68837008217940f3833719e5024e1da825a80eb419403e403b807601d4066403b800600ec1ae812300120bcc03a8a39141a18fc5a1804907323e4450d40758b4200ea038c075012501262818070807700ec04c800300a20334091800905e6031486188ab115222d45858b0314ce1d9c2d6804902ca04c42d3873916c6034c06a8053020a041a024c003018a430c4588aa90c7e0024024809181a602d406b404980060d743278db916fe04240f9403b82460284048807914722834024863f11562d0c01c83b5007501e605b800900fa30a403c870280fb000c37f88a91606002404382f3010201bc417849516be0f542078739031a06dc351807c8123000c1ae800905e603940488f90814312e461480978102023e0048087080a023a049cc290dfe22ac4378bb711522c0c4588aa9167a284c50a8f95200e318c251409182423bc203ec66d044e199403e82ac811f01bc0018009010e2d7c1fd800f823e003a044ca1b1426044450a408384d6000a038ccf3003e01c203fc0030c9e1b1444e80dd00fe050c893407f8c9e01fc04486e080ff0aec27e407d88da000a031c00305e2193c11190a516fe10344b381b700fa042471f4029800642945bf8029081a0b2202ec66f0ce2087c11584fd21c9014e0418002807701444378bb7167a2c2c51f8a3913d6154450d85c501be110c29991d5012100b60c68261030e29e2004c011001100a6001822316fe1f9c8c74009805a00ec016800900ba03340a58099018a18fc029810702b2041c066870111522c0c45a876711622d3c4558b0b0b42034c2d6821d005204c400185ad19f2181c25c8499011a0b3c756879d0832078c096839906a6330a029c009005a033406985a100a5016605b888b03bd0026004803b005900f64e08645141900ee323804f046215dc2dc40098012004401d808f005a12e401c8b2f005a181c5818a670b6201644f8400980760024089870111562cf403f8b5113da27bc0ab89f4801301fc01680110076175c25c864f007208841128bdf001e065c38188ab11522cf45818a6700c62d8c28187210e3a00f48a5814f0bbe002203fc02d007601fc08980110e0222ac59e85a1237501fe00180110d5a175c3278bdf069a1b1405b84cf113a01fc12682470641023e089870111562cf48dd85a10075016602c89de8113000c48886ad0bae193c1108bdf0d8a3574007852101c2051a031c02d0c0e286c4f7805913b900ee016803b02261c044558b3d016202dc079871c807700b405884b90c9e102401d80030c9e1ab42eb821d178e1b1411090a3113a33f412e85590372030409d80b880b30b9c1f6893b07ea1262029c003043a1ab42eb80530a6a1f9c36282270c9e13ac55f405390e6000a027c0030ba22a1a01ec70311562c2c59e852b0e420e844f7403b8e0622ac59e871d0cf2451c45a8767044a02dc01686ad0dc60b346e4402d802200b2018d0e1000500be038899a805b00b40178044805b000c017802d00622d8407e40318062034a017d1e700a600b4017800316c20054684402f800600f44ec88f3044a00bc0168b61007626bc00a89ed115229ac31586cb0dde1bc417482eb04161a9c2db846e807b014c001802d16c200f4773802f11e627bc01d89af0a0622ac4548b670c762d0c65a8b0b16060ecc1da85b50b6e48640558211082a13043d780a302a500f6001802d005e1b1c38088a911662c0c5b585b50b6e4864684800304221e6c5b0832715ee26bc4f6854908ae265c01e881a805f479c029802f0c76018c77389ae805f00b405b8059009e1c0445588a9167a2c0c38e802f237901de5b0800280c7000c5b0802c80b31c0c45588a9167a2c0c38e91bf005f19e4351802e80a73b9c4fb404f806200b2022c5a1019900c610e85d30061005600a8a070c8a26ea018cd33000500b6016803101a500b6028802d0062035c02e80cd0132041c31986ff115222d4581876707de16b42d5814b021e0672018c053011d00b62a48063005a014c832803101122c4a018d065155622ac4378bb71152) (ReplayFast.packedGroup 6 0x6008800d019a16840008007001e0034066812d000a18c4004802704de029c00b813102ca009400a40178056001a00ac1550e0603fc4548b0314ce213439c802f0665003e0068005013218fc062400d80220034003800f00b20012007c00d02260012006c0770022003405e8006801b001c01c84b900f1001e002801500ee30a4002c011000a001c006800f01a500360008007025a005c083800d0e0a22d43b388b316d622a45338b0311622aa44558b0b0262035c0668133000a002401381652432007439c8b630482090c35185d30d0601dc08b808d041e3e74535862b00661c9437782eb004203d410580a70492108c2908abc802f005c00380050002002404f800d01c6035c004809f011a04c410780010d0605c40f18083015900360188007000a033400685b1014d00c6004803b000900be35182050c5900ae040805c804b000400480270c8e027c438804f01c601c403480470079001e0028007003f174432380770099003e0048027107d00360928008800f001c000870111562cf458580050012009c006801f001e00ea006c007001a1c044558b0b01ee149c59e9039000226a438088b50ece22ac58580050bba43fc0e48cb5098206a435a401f800e003438088ab161603dc4548b03167a40e404b87210e3a01442da85b70a520a2c90c823509820502006c0070e020034002401d8002002401381bd07c2196420d8399018602e2006c8ab167a2c2c0008009004e0494290800d001f1c841cc89910171003634185d31ab6021c0188065031a131c0384007800e001400482cb0075001e00280770e0222cc5b588a914ce2c0c4588aa9000200243b08007142a286c4cd89b3243204944ee8bc30c1a3e747f9862b00661bbc17580fb041611bc4ff4007800a1a0c03b870111522c0c0008009001a003c0378006801f010c004400782d6078c2158083012500160088009000a000438188b50ece22a458180cd02ce16842d68087000e035c00783d5009201c4012821f0695003e39c8bd90931001e00280cd000e041c000812d0e0622a458181670b5616b42d088b50ece22c455488ab161621bc04c81330012171463180d3046a08a412185490faa208c007808d006e0cec58b8de902822c9c3e2400f845a003c0b2806a800f001c0028011008900160088004802f006c0044005800a1c044558b3d002d006e0138428802f002405b804a800f0024042801a8007009c02d80030bb205a401f40058022005c00f801d000a001c2d88a0e800b00040028a1b138228e448b8a3f1352289c82287651eba1714229844b019e031c45588b1011621bc5a78aa90bd203e42d985af00ae090a00ec00500022aac455886f176e22c45548b4f167a2c2c0408017003e007450d89c1147228fc4d48a2721fe1d9481c85c50b4a16a49188df708960294030401f802e001455588ab116222a44378aa916062edc00f829716860a2c0038a1b0082284a00fc21d000a000455588ab10de2edc459875f167a152400b801d1436270451c8a3f1352294c2e281c9246240e40b685c119ee136c078401d800a023c03a40178012001400b82cb0037009c10c8121010e01c405592150191005e0028017000a00040718009004e0a5c5a18679073202fc6c48741242a028200bc0b700121454013824517fa0624060815d02c624444218035021a1b82005c515004e04840438071092a02ac032827300cd001e281800906de1bfc5a18cf311560ed41d9801f16162cf440b80af0e3a130402a81eb10661ebc13f40058022002c00286ff115621bc5db8b0b045a0224003809700fa137a003c0010dfe22ac4378bb711622aa440b8b3d161600241b7801d015e1c84028802f20720ecc295871d018e130400d86b500aa07ac00385cd1fda20cc3d784e1005500162a4800b045a005c0368701115622c44378b0b167a2aa45db80890a061c8438e828b000a02bc2949039018e130435a80d102f233dc7f685df0896076c40f82e9100e18544f2406d802e002c1168009004e008c37f88ab10de2c2c59e8bb7011202bc39080c3073200f2015c4a10055005e004800b045a000401380870dfe22ac45488b510de2c2c59e8a670ece2edc007807d143628e451f89a913d63e542e291d520722d0c0e4817903620e640ca87dd0722195c1ea806a801f08740138023002e1014007400b996a00440054051944216c451f400b8e0222ac4378bb7010a152c38088b30ebe2dac4588aa90a4e00042d08a39135219f433d85c516860ed402b81790f2220dc0e480511c061704036800a810b08640048001004e028c090808700e201a41c8804704ae25aa01fc0a9007e0864042405b804e086437d400180220002001c05b0005032616a8002817f0b0c00140b98526000a05ad01d0005025604a80028163343400140ad878e000a028c05101b102ae41780028153073400140a39966000a050c0ef0005024e87480028123435400140719de2000a02ecc77000501265af8002808f03b4001403d863e000a013c2f3000500961df800280470d440014001800201140234001800600241798023004a00042e88647009900060018049141a00241798023004a00f438088ab1382245c0918a3f004e27ac0808a2700ba00140008a1a80bb000c0248917147e283400482f30046009401e87011382009c4f58101144e)) (q (ReplayFast.packedGroup 3 0x2400580bb03ba078405b8007043203cc38588bb028a158c04d400b80020774091832701d100260008009004e014c0a24009800200140f083a1197200040ee80b7000e169c04e802900fe1a8c8de4007802200040098009000e002c10c80b0801700040ee81e1001633e44668b3d16a20012005c0070d4602dc039400980020062003c00103ba0b6c00081dd0b420004003800b0031001e000800503c207741ee83a10032001c0048d7100bd002600081e1028a000400280db00f6458c0944007800207740038001000a017c79781e0800f00040ee85a1028a000410c80b50122025474181510dee1a8c01640058166) (ReplayFast.packedGroup 2 0x80190022001c00f801100020514000800503ba001c2d08002800b000400281e103ba002402f8007001602dc079901e8017001400081e10012017c00588030175002e00380230052018a004c0110012006c0034009800207742d080050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h47 h48 h58 h59 h61 h64 h81 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3598,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z894 u81 81),(R Z4103 u100 100),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1576,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z309 71),Z3791,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1069 6),Z1783,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z490,Z3920,Z490,Z490⟩,Z1275,(R u57 Z2067 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4003,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1459,(R Z2327 u125 125),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3647,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z4126,Z931,Z931⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2636⟩,⟨⟨(R u1 Z370 1),Z3837,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R (R Z1875 u5 5) u53 53),Z2797⟩,⟨⟨Z526,Z3943,Z526,Z526⟩,(R Z1319 u122 122),(R u121 Z2106 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4025,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),(R u48 (R u47 Z2385 47) 48),Z3434⟩⟩,⟨⟨⟨Z163,Z3707,Z163,Z163⟩,⟨(R Z975 u28 28),Z4165,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1693,Z2662⟩,⟨⟨Z417,Z3876,Z417,Z417⟩,(R u71 Z1150 71),(R u6 Z1924 6),(R u117 Z2844 117)⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,Z1356,(R Z2166 u122 122),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4047,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1514,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3508⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3759,(R u70 Z276 70),(R u70 Z276 70)⟩,Z999,(R Z1741 u100 100),(R u117 Z2732 117)⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,(R u57 Z1223 57),(R u47 (R u7 Z1976 7) 47),(R u120 Z2906 120)⟩,⟨⟨Z616,Z3983,Z616,Z616⟩,Z1417,Z2252,Z3333⟩,⟨⟨Z814,Z4068,Z814,Z814⟩,(R u32 Z1540 32),Z2548,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,(R Z4110 u100 100),Z902,Z902⟩,(R Z1582 u96 96),Z2595⟩,⟨⟨(R u71 Z313 71),Z3813,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),(R Z1794 u100 100),(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z503,Z3926,Z503,Z503⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2076 57),Z3095⟩,⟨⟨(R u70 Z670 70),Z4011,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2362,Z3390⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨(R Z947 u81 81),Z4133,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u1 Z1649 1),Z2643⟩,⟨⟨(R u1 Z379 1),Z3858,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u117 Z1884 117),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,Z1336,Z2126,Z3200⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z4031,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1490,(R u48 (R u47 Z2389 47) 48),Z3441⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3713,(R u6 Z255 6),(R u6 Z255 6)⟩,Z979,Z1699,Z2675⟩,⟨⟨Z428,Z3880,Z428,Z428⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2849⟩,⟨⟨Z578,Z3967,Z578,Z578⟩,(R Z1371 u123 123),Z2170,(R u120 Z3295 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4052,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1526,(R u57 Z2497 57),Z3515⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3764,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1003,(R Z1745 u100 100),(R u117 Z2739 117)⟩,⟨⟨Z460,Z3906,Z460,Z460⟩,(R u57 Z1231 57),(R u71 Z1991 71),(R u120 Z2910 120)⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,(R Z1424 u96 96),(R (R Z2270 u100 100) u112 112),Z3341⟩,⟨⟨Z854,Z4075,Z854,Z854⟩,Z1545,(R Z2563 u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z4114,Z909,Z909⟩,(R u32 Z1589 32),(R Z2615 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3820,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1091 70),Z1803,(R u117 Z2787 117)⟩,⟨⟨Z510,Z3934,Z510,Z510⟩,Z1297,(R u57 Z2083 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4015,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),Z2374,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z4139,Z954,Z954⟩,(R u65 Z1670 65),Z2647⟩,⟨⟨(R u65 Z396 65),Z3862,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R u117 Z1892 117),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3951,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2142 u46 46) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4036 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),(R u47 Z2394 47),Z3458⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3721,(R u6 Z262 6),(R u6 Z262 6)⟩,Z987,Z1707,Z2682⟩,⟨⟨Z437,Z3884,Z437,Z437⟩,(R u32 Z1174 32),(R u70 Z1949 70),(R u120 Z2889 120)⟩,⟨⟨Z599,Z3975,Z599,Z599⟩,Z1403,(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4057,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1531 u96 96),(R u121 Z2516 121),Z3522⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3778,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u117 Z1034 117),Z1751,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z469,Z3910,Z469,Z469⟩,(R u121 Z1246 121),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨(R Z631 u69 69),Z3993,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1449,Z2276,Z3355⟩,⟨⟨Z863,Z4080,Z863,Z863⟩,Z1550,Z2570,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z4121,Z919,Z919⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3825,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1099 70),(R Z1823 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z519,Z3938,Z519,Z519⟩,Z1306,(R u121 Z2098 121),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z688 7),(R Z4020 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,(R Z2379 u112 112),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z4152,Z963,Z963⟩,(R u65 Z1679 65),Z2655⟩,⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u6 Z1912 6),(R u120 Z2839 120)⟩,⟨⟨Z563,Z3957,Z563,Z563⟩,Z1350,Z2156,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z735 u111 111),Z4041,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1500,(R u47 Z2399 47),Z3491⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3735,(R u70 Z272 70),(R u70 Z272 70)⟩,Z993,Z1724,(R u120 Z2691 120)⟩,⟨⟨Z446,Z3897,Z446,Z446⟩,(R u120 Z1202 120),Z1958,(R u120 Z2896 120)⟩,⟨⟨Z607,Z3979,Z607,Z607⟩,Z1410,(R (R Z2219 u111 111) u123 123),Z3323⟩,⟨⟨(R u1 Z804 1),Z4063,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1536 32),(R u121 Z2528 121),Z3547⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3784,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,Z1763,Z2753⟩,⟨⟨Z478,(R Z3916 u100 100),Z478,Z478⟩,(R u121 Z1258 121),(R u48 Z2022 48),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z641 6),Z3997,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),Z2311,Z3376⟩,⟨⟨Z884,Z4087,Z884,Z884⟩,Z1571,Z2583,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u81 81),(R Z4104 u100 100),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1578,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3792,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1071 6),Z1784,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z493,Z3921,Z493,Z493⟩,Z1277,(R u57 Z2070 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4004,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,(R (R Z2328 u111 111) u125 125),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z4129,Z933,Z933⟩,Z1640,Z2639⟩,⟨⟨(R u1 Z373 1),Z3840,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R (R Z1876 u5 5) u53 53),Z2806⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,(R Z1320 u122 122),(R u121 Z2107 121),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u7 Z700 7),Z4026,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,(R u48 (R u47 Z2386 47) 48),Z3436⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨(R Z976 u28 28),Z4166,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1695,Z2663⟩,⟨⟨Z421,Z3877,Z421,Z421⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R u117 Z2845 117)⟩,⟨⟨Z575,Z3962,Z575,Z575⟩,Z1360,(R Z2167 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4048,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,Z2488,Z3509⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3760,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1000,(R Z1742 u100 100),(R u117 Z2733 117)⟩,⟨⟨Z454,Z3903,Z454,Z454⟩,(R u57 Z1225 57),(R u7 Z1977 7),(R u120 Z2907 120)⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,Z1421,Z2253,Z3335⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,(R u32 Z1541 32),Z2554,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,(R Z4111 u100 100),Z903,Z903⟩,(R Z1583 u96 96),Z2607⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3816,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1077 6),(R Z1795 u100 100),(R u117 Z2784 117)⟩,⟨⟨Z504,Z3927,Z504,Z504⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2078 57),Z3096⟩,⟨⟨(R u70 Z673 70),Z4012,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2363,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z950 u81 81),Z4134,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u1 Z1650 1),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3859,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R u117 Z1886 117),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3948,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1339,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3204⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4032,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1491,(R u48 (R u47 Z2390 47) 48),Z3443⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3715,(R u6 Z256 6),(R u6 Z256 6)⟩,Z981,Z1701,Z2677⟩,⟨⟨Z431,Z3881,Z431,Z431⟩,Z1158,(R u70 Z1944 70),Z2850⟩,⟨⟨Z579,Z3968,Z579,Z579⟩,(R Z1372 u123 123),(R u47 Z2181 47),(R u120 Z3301 120)⟩,⟨⟨Z766,Z4053,Z766,Z766⟩,(R Z1528 u96 96),(R u57 Z2502 57),Z3517⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3767,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1004,Z1746,(R u117 Z2742 117)⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,(R u57 Z1232 57),(R u71 Z1994 71),(R u120 Z2911 120)⟩,⟨⟨(R Z627 u69 69),Z3988,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u96 96),(R (R Z2271 u100 100) u112 112),Z3351⟩,⟨⟨Z856,Z4076,Z856,Z856⟩,Z1546,(R Z2565 u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4116,Z911,Z911⟩,(R u32 Z1590 32),(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3821,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1093 70),Z1806,(R u117 Z2788 117)⟩,⟨⟨Z512,Z3935,Z512,Z512⟩,Z1298,Z2086,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4016,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R Z2376 u112 112),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z955,Z4147,Z955,Z955⟩,(R u65 Z1673 65),Z2649⟩,⟨⟨(R u65 Z399 65),Z3863,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R u117 Z1895 117),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨Z556,Z3952,Z556,Z556⟩,(R (R Z1347 u28 28) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4037,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),(R u47 Z2395 47),Z3477⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3722,(R u6 Z263 6),(R u6 Z263 6)⟩,Z988,Z1710,(R u120 Z2684 120)⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,(R Z1186 u56 56),(R u70 Z1950 70),(R u120 Z2890 120)⟩,⟨⟨(R Z601 u5 5),Z3976,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1404,Z2198,Z3319⟩,⟨⟨(R u1 Z795 1),Z4060,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1533 u96 96),(R u121 (R u117 Z2519 117) 121),Z3524⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3780,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u117 Z1039 117),Z1752,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z472,Z3911,Z472,Z472⟩,(R u121 Z1249 121),(R Z2005 u111 111),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z633,Z3994,Z633,Z633⟩,(R Z1450 u61 61),(R (R Z2301 u46 46) u61 61),Z3372⟩,⟨⟨Z866,Z4081,Z866,Z866⟩,Z1552,Z2573,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3641,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z4122,Z921,Z921⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2623⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3830,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1100 70),(R Z1824 u44 44),(R u120 Z2793 120)⟩,⟨⟨Z521,Z3940,Z521,Z521⟩,Z1312,(R u121 Z2100 121),Z3158⟩,⟨⟨(R u7 Z691 7),Z4021,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),(R Z2381 u112 112),Z3427⟩⟩,⟨⟨⟨Z141,Z3699,Z141,Z141⟩,⟨Z964,Z4155,Z964,Z964⟩,(R u65 Z1682 65),Z2656⟩,⟨⟨(R u65 Z408 65),Z3873,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),(R u6 Z1915 6),(R u120 Z2840 120)⟩,⟨⟨Z566,Z3958,Z566,Z566⟩,Z1351,Z2158,Z3246⟩,⟨⟨Z739,Z4042,Z739,Z739⟩,Z1506,(R u47 Z2401 47),Z3498⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3737,(R u70 Z273 70),(R u70 Z273 70)⟩,Z995,Z1725,(R Z2697 u100 100)⟩,⟨⟨Z448,Z3898,Z448,Z448⟩,(R Z1210 u96 96),(R u47 (R u7 Z1967 7) 47),(R u120 Z2900 120)⟩,⟨⟨Z609,Z3980,Z609,Z609⟩,Z1411,(R Z2220 u123 123),Z3324⟩,⟨⟨(R u1 Z806 1),(R Z4065 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1537 32),(R u121 (R u117 Z2531 117) 121),Z3548⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3786,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1060 6),Z1768,Z2770⟩,⟨⟨Z480,Z3917,Z480,Z480⟩,(R u121 Z1261 121),(R Z2034 u56 56),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3998,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R (R Z2323 u111 111) u125 125),Z3378⟩,⟨⟨Z886,Z4088,Z886,Z886⟩,Z1572,Z2586,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,(R Z4106 u100 100),Z898,Z898⟩,Z1579,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3810,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),Z1786,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z496,Z3922,Z496,Z496⟩,Z1286,(R u57 Z2072 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2360,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z4130,Z942,Z942⟩,(R u1 Z1644 1),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3841,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R u117 Z1881 117),Z2823⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,(R Z1321 u122 122),(R u121 Z2109 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z4029,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1487,(R u48 (R u47 Z2387 47) 48),Z3437⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3710,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z977 u28 28),Z4167,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1696,Z2667⟩,⟨⟨Z424,Z3878,Z424,Z424⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R u117 Z2846 117)⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,Z1365,(R Z2168 u122 122),Z3291⟩,⟨⟨(R u48 Z752 48),Z4049,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1517,(R u57 Z2490 57),Z3510⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3762,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1001,(R Z1743 u100 100),(R u117 Z2736 117)⟩,⟨⟨Z457,Z3904,Z457,Z457⟩,(R u57 Z1226 57),(R u47 (R u7 Z1978 7) 47),(R u120 Z2908 120)⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,(R Z1422 u96 96),Z2259,Z3337⟩,⟨⟨Z847,Z4071,Z847,Z847⟩,(R u32 Z1543 32),Z2560,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4112 u100 100),Z905,Z905⟩,(R Z1584 u96 96),Z2610⟩,⟨⟨Z315,Z3817,Z315,Z315⟩,(R u70 Z1086 70),(R Z1796 u100 100),(R u117 Z2785 117)⟩,⟨⟨Z506,Z3928,Z506,Z506⟩,(R Z1294 u58 58),(R u57 Z2080 57),Z3097⟩,⟨⟨(R u70 Z674 70),Z4013,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1471,Z2365,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3660,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4137,Z951,Z951⟩,(R u1 Z1655 1),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z385 1),Z3860,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),Z1889,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3949,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1344 u28 28) u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4033,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),(R u48 (R u47 Z2392 47) 48),Z3445⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3716,(R u6 Z257 6),(R u6 Z257 6)⟩,Z982,Z1704,(R u120 Z2678 120)⟩,⟨⟨Z433,Z3882,Z433,Z433⟩,Z1163,(R u70 Z1946 70),(R u120 Z2886 120)⟩,⟨⟨Z580,Z3973,Z580,Z580⟩,(R Z1373 u123 123),(R u47 Z2183 47),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4054,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1529 u96 96),(R u57 Z2503 57),Z3519⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3775,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1027 u5 5) u53 53),Z1748,(R u117 Z2745 117)⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨(R Z628 u69 69),(R Z3991 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u96 96),(R (R Z2274 u100 100) u112 112),Z3352⟩,⟨⟨Z858,(R Z4078 u100 100),Z858,Z858⟩,Z1547,(R Z2566 u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3620,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z913,Z4117,Z913,Z913⟩,(R u32 Z1595 32),(R Z2618 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3823,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1095 70),(R Z1820 u44 44),(R u120 Z2790 120)⟩,⟨⟨Z513,Z3936,Z513,Z513⟩,Z1300,(R u121 Z2093 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z682,Z4017,Z682,Z682⟩,(R Z1479 u125 125),(R Z2377 u112 112),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z4150,Z957,Z957⟩,(R u65 Z1675 65),Z2650⟩,⟨⟨(R u65 Z402 65),Z3864,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R u120 Z2837 120)⟩,⟨⟨Z557,(R Z3955 u100 100),Z557,Z557⟩,(R Z1348 u59 59),Z2145,Z3211⟩,⟨⟨(R u71 Z726 71),Z4038,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),(R u47 Z2396 47),Z3488⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3724,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z990,Z1715,(R u120 Z2686 120)⟩,⟨⟨Z442,Z3886,Z442,Z442⟩,(R u120 Z1193 120),(R u70 Z1951 70),(R u120 Z2892 120)⟩,⟨⟨(R Z602 u5 5),Z3977,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1405,Z2205,Z3320⟩,⟨⟨(R u1 Z798 1),Z4061,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u121 Z2522 121),Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3782,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u117 Z1045 117),Z1754,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z474,Z3912,Z474,Z474⟩,(R u121 Z1252 121),Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z635 6),Z3995,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2307,Z3373⟩,⟨⟨Z868,Z4083,Z868,Z868⟩,Z1553,Z2577,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3642,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z923,Z4123,Z923,Z923⟩,(R (R u32 Z1611 32) u64 64),Z2626⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3833,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1102 70),(R Z1825 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z522,Z3941,Z522,Z522⟩,(R Z1317 u122 122),(R u121 Z2102 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4022,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),(R u48 (R u47 Z2383 47) 48),Z3432⟩⟩,⟨⟨⟨Z161,Z3701,Z161,Z161⟩,⟨Z967,Z4156,Z967,Z967⟩,(R u65 Z1685 65),Z2657⟩,⟨⟨(R u65 Z409 65),Z3874,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1146 71),(R u6 Z1918 6),(R u120 Z2841 120)⟩,⟨⟨Z569,Z3959,Z569,Z569⟩,Z1353,Z2161,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u32 Z745 32),Z4045,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,(R u47 Z2408 47),Z3501⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3754,(R u70 Z274 70),(R u70 Z274 70)⟩,Z997,Z1727,(R u117 Z2729 117)⟩,⟨⟨Z450,Z3900,Z450,Z450⟩,Z1216,(R u7 Z1968 7),(R u120 Z2902 120)⟩,⟨⟨Z612,Z3981,Z612,Z612⟩,Z1415,(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨⟨(R u1 Z808 1),Z4066,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1538 32),Z2541,Z3550⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3787,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1063 6),Z1769,Z2771⟩,⟨⟨Z481,Z3918,Z481,Z481⟩,(R Z1263 u81 81),(R (R Z2059 u100 100) u112 112),Z3052⟩,⟨⟨(R u6 Z647 6),Z4001,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,(R (R Z2325 u111 111) u125 125),Z3380⟩,⟨⟨Z889,Z4089,Z889,Z889⟩,Z1573,(R Z2588 u122 122),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,(R Z4107 u100 100),Z900,Z900⟩,(R Z1581 u96 96),Z2594⟩,⟨⟨(R u71 Z312 71),Z3811,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),Z1789,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z500,Z3925,Z500,Z500⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2074 57),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4010,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2361,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3654,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u81 81),Z4131,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u1 Z1647 1),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z377 1),Z3854,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),Z1883,Z2824⟩,⟨⟨Z532,Z3946,Z532,Z532⟩,Z1322,Z2117,Z3198⟩,⟨⟨(R u7 Z703 7),Z4030,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,(R u48 (R u47 Z2388 47) 48),Z3439⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3712,(R Z190 u100 100),(R Z190 u100 100)⟩,Z978,Z1698,(R u120 Z2674 120)⟩,⟨⟨Z425,Z3879,Z425,Z425⟩,(R u71 Z1155 71),(R u70 Z1940 70),(R u117 Z2847 117)⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,(R Z1370 u123 123),(R Z2169 u122 122),(R u120 Z3292 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4051 u100 100),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1525,(R u57 Z2496 57),Z3512⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3763,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1002,Z1744,(R u117 Z2738 117)⟩,⟨⟨Z459,Z3905,Z459,Z459⟩,(R u57 Z1229 57),(R u71 Z1988 71),(R u120 Z2909 120)⟩,⟨⟨Z622,Z3986,Z622,Z622⟩,(R Z1423 u96 96),Z2265,Z3339⟩,⟨⟨Z849,Z4074,Z849,Z849⟩,(R u32 Z1544 32),(R Z2562 u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4113,Z907,Z907⟩,(R Z1585 u96 96),Z2613⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3818,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1089 70),(R Z1797 u100 100),(R u117 Z2786 117)⟩,⟨⟨Z507,Z3933,Z507,Z507⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2081 57),Z3098⟩,⟨⟨(R u70 Z676 70),Z4014,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),Z2372,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4138,Z952,Z952⟩,Z1661,(R Z2646 u123 123)⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,(R u7 Z1126 7),(R u117 Z1890 117),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3950,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2141 u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4034,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),(R u47 Z2393 47),Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3718,(R u6 Z261 6),(R u6 Z261 6)⟩,Z986,Z1705,(R u120 Z2680 120)⟩,⟨⟨Z434,Z3883,Z434,Z434⟩,(R u32 Z1168 32),(R u70 Z1947 70),(R u120 Z2887 120)⟩,⟨⟨Z590,Z3974,Z590,Z590⟩,(R Z1374 u123 123),(R u47 Z2188 47),Z3317⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4056,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1530 u96 96),(R Z2511 u53 53),Z3521⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3776,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1028 u5 5) u53 53),Z1749,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z468,Z3909,Z468,Z468⟩,(R u57 Z1235 57),(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨(R Z630 u69 69),(R Z3992 u100 100),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R (R Z2275 u100 100) u112 112),Z3353⟩,⟨⟨Z860,Z4079,Z860,Z860⟩,Z1549,(R Z2567 u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3629,Z35,Z35⟩,⟨Z916,Z4120,Z916,Z916⟩,(R u32 Z1601 32),(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3824,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1097 70),(R Z1821 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z516,Z3937,Z516,Z516⟩,Z1303,(R u121 Z2096 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,(R Z1480 u125 125),(R Z2378 u112 112),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4151,Z958,Z958⟩,(R u65 Z1676 65),Z2651⟩,⟨⟨(R u65 Z403 65),Z3866,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1139 71),Z1905,(R u120 Z2838 120)⟩,⟨⟨Z560,(R Z3956 u100 100),Z560,Z560⟩,Z1349,Z2154,(R u47 Z3231 47)⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R u47 Z2398 47),Z3489⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3733,(R u70 Z271 70),(R u70 Z271 70)⟩,Z992,Z1716,Z2688⟩,⟨⟨Z443,Z3896,Z443,Z443⟩,(R u120 Z1196 120),Z1952,(R u120 Z2894 120)⟩,⟨⟨(R Z604 u5 5),Z3978,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1409,(R (R Z2217 u111 111) u123 123),Z3321⟩,⟨⟨(R u1 Z802 1),Z4062,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1535 32),(R u121 (R u117 Z2525 117) 121),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3783,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1051 u69 69) u81 81),Z1760,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z477,(R Z3915 u100 100),Z477,Z477⟩,(R u121 Z1255 121),(R u48 Z2016 48),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z638 6),Z3996,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2309,Z3375⟩,⟨⟨Z882,Z4084,Z882,Z882⟩,Z1560,Z2579,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3645,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z4125,Z929,Z929⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2632⟩,⟨⟨Z368,Z3835,Z368,Z368⟩,(R u70 Z1103 70),Z1852,Z2796⟩,⟨⟨Z524,Z3942,Z524,Z524⟩,(R Z1318 u122 122),(R u121 Z2104 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4023,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u32 Z1484 32),(R u48 (R u47 Z2384 47) 48),Z3433⟩⟩,⟨⟨⟨Z162,Z3703,Z162,Z162⟩,⟨(R Z973 u28 28),Z4157,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1687,Z2661⟩,⟨⟨(R u65 Z411 65),Z3875,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R u6 Z1921 6),(R u117 Z2843 117)⟩,⟨⟨Z572,Z3960,Z572,Z572⟩,Z1354,(R Z2164 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4046,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1513,(R u48 (R u47 Z2444 47) 48),Z3506⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3756,(R u70 Z275 70),(R u70 Z275 70)⟩,Z998,Z1736,(R u117 Z2730 117)⟩,⟨⟨Z451,Z3901,Z451,Z451⟩,(R u57 Z1220 57),(R u47 (R u7 Z1973 7) 47),(R u120 Z2903 120)⟩,⟨⟨Z613,Z3982,Z613,Z613⟩,Z1416,(R (R Z2222 u111 111) u123 123),Z3331⟩,⟨⟨(R u1 Z811 1),Z4067,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1539 32),Z2547,Z3563⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3789,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1065 6),Z1772,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z484,Z3919,Z484,Z484⟩,Z1269,Z2064,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4002,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,(R (R Z2326 u111 111) u125 125),Z3382⟩,⟨⟨(R Z892 u81 81),(R Z4102 u100 100),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1575,(R Z2589 u122 122),Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
